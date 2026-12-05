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

public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2307_01967.WordRAM.Primitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Sorted CSR Edge-Label Filter (`filterEdgesProg`)

Provides the certified `O(V + E)` single-pass sorted CSR edge filter producing `Char(v)` and the
skip lists `schar_only1`, `schar_only2`, `schar_both`, `schar_in1`, `schar_in2` while excluding
separator sinks and preserving strict character order (`main.tex:585-794`).

## Main definitions

* `Papers.arxiv_2307_01967.maskMatchesMode`: mode predicate on 2-bit masks.
* `Papers.arxiv_2307_01967.filterEdgesProg`: certified `O(V + E)` sorted CSR edge filter.

## Main results

* `Papers.arxiv_2307_01967.filterEdgesProg_realizes`,
  `Papers.arxiv_2307_01967.filterEdgesProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Pure predicate checking whether a non-separator target vertex with 2-bit mask `m` passes filter
`mode` (`0`: any, `1`: `m = 1`, `2`: `m = 2`, `3`: `m = 3`, `4`: `m = 1 ∨ m = 3`,
`5`: `m = 2 ∨ m = 3`). -/
@[expose] def maskMatchesMode (mode m : ℕ) : Bool :=
  if mode = 0 then true
  else if mode = 1 then decide (m = 1)
  else if mode = 2 then decide (m = 2)
  else if mode = 3 then decide (m = 3)
  else if mode = 4 then decide (m = 1 ∨ m = 3)
  else decide (m = 2 ∨ m = 3)

/-- Evaluation equation for `maskMatchesMode`. -/
theorem maskMatchesMode_val (mode m : ℕ) :
    maskMatchesMode mode m =
      (if mode = 0 then true
      else if mode = 1 then decide (m = 1)
      else if mode = 2 then decide (m = 2)
      else if mode = 3 then decide (m = 3)
      else if mode = 4 then decide (m = 1 ∨ m = 3)
      else decide (m = 2 ∨ m = 3)) := rfl

/-- Ten-word descriptor for `O(V + E)` sorted CSR edge-label filtering (`Char` and skip links). -/
structure FilterEdgesArgs where
  /-- Input CSR offsets `adjHead[0..V+1)` base address. -/
  adjHead : ℕ
  /-- Input sorted CSR characters `adjChar[0..E)` base address. -/
  adjChar : ℕ
  /-- Input CSR targets `adjDst[0..E)` base address. -/
  adjDst : ℕ
  /-- Input separator vertex flags `sepFlag[0..V)` base address. -/
  sepFlag : ℕ
  /-- Input 2-bit masks `mask[0..V)` base address. -/
  maskBase : ℕ
  /-- Output filtered CSR offsets `fHead[0..V+1)` base address. -/
  fHead : ℕ
  /-- Output filtered sorted characters `fChar[0..E)` base address. -/
  fChar : ℕ
  /-- Filter mode (`0..5`). -/
  mode : ℕ
  /-- Number of vertices `V`. -/
  V : ℕ
  /-- Upper bound `E` on edge count. -/
  E : ℕ

/-- Faithful ten-word encoding of `FilterEdgesArgs`. -/
word_enc_structure encFilterEdgesArgs : FilterEdgesArgs where
  adjHead : wordWords, adjChar : wordWords, adjDst : wordWords, sepFlag : wordWords,
  maskBase : wordWords, fHead : wordWords, fChar : wordWords, mode : wordWords,
  V : wordWords, E : wordWords

/-- Registered `WordEncoding` for `FilterEdgesArgs`. -/
instance : WordEncoding FilterEdgesArgs := ⟨10, encFilterEdgesArgs⟩

/-- Disjointness of writable `(fHead, fChar)` from all five read-only input arrays and each
other. -/
structure FilterEdgesDisjoint (d : FilterEdgesArgs) : Prop where
  /-- `adjHead` disjoint from `fHead`. -/
  hh : d.adjHead + (d.V + 1) ≤ d.fHead ∨ d.fHead + (d.V + 1) ≤ d.adjHead
  /-- `adjHead` disjoint from `fChar`. -/
  hc : d.adjHead + (d.V + 1) ≤ d.fChar ∨ d.fChar + d.E ≤ d.adjHead
  /-- `adjChar` disjoint from `fHead`. -/
  ch : d.adjChar + d.E ≤ d.fHead ∨ d.fHead + (d.V + 1) ≤ d.adjChar
  /-- `adjChar` disjoint from `fChar`. -/
  cc : d.adjChar + d.E ≤ d.fChar ∨ d.fChar + d.E ≤ d.adjChar
  /-- `adjDst` disjoint from `fHead`. -/
  dh : d.adjDst + d.E ≤ d.fHead ∨ d.fHead + (d.V + 1) ≤ d.adjDst
  /-- `adjDst` disjoint from `fChar`. -/
  dc : d.adjDst + d.E ≤ d.fChar ∨ d.fChar + d.E ≤ d.adjDst
  /-- `sepFlag` disjoint from `fHead`. -/
  sh : d.sepFlag + d.V ≤ d.fHead ∨ d.fHead + (d.V + 1) ≤ d.sepFlag
  /-- `sepFlag` disjoint from `fChar`. -/
  sc : d.sepFlag + d.V ≤ d.fChar ∨ d.fChar + d.E ≤ d.sepFlag
  /-- `maskBase` disjoint from `fHead`. -/
  mh : d.maskBase + d.V ≤ d.fHead ∨ d.fHead + (d.V + 1) ≤ d.maskBase
  /-- `maskBase` disjoint from `fChar`. -/
  mc : d.maskBase + d.V ≤ d.fChar ∨ d.fChar + d.E ≤ d.maskBase
  /-- `fHead` disjoint from `fChar`. -/
  fhfc : d.fHead + (d.V + 1) ≤ d.fChar ∨ d.fChar + d.E ≤ d.fHead

end

private structure FilterInnerState where
  p : ℕ
  outIdx : ℕ

private word_enc_structure encFilterInnerState : FilterInnerState where
  p : wordWords, outIdx : wordWords

private instance : WordEncoding FilterInnerState := ⟨2, encFilterInnerState⟩

private def filterInnerStep (x : FilterEdgesArgs × FilterInnerState) :
    Memory.Prog FilterInnerState := do
  let d := x.1
  let st := x.2
  let z ← Memory.read (d.adjDst + st.p)
  let sf ← Memory.read (d.sepFlag + z)
  if sf = 0 then
    let m ← Memory.read (d.maskBase + z)
    let keep : ℕ :=
      if d.mode = 0 then 1
      else if d.mode = 1 then (if m = 1 then 1 else 0)
      else if d.mode = 2 then (if m = 2 then 1 else 0)
      else if d.mode = 3 then (if m = 3 then 1 else 0)
      else if d.mode = 4 then (if m = 1 then 1 else if m = 3 then 1 else 0)
      else (if m = 2 then 1 else if m = 3 then 1 else 0)
    if keep = 1 then
      let ch ← Memory.read (d.adjChar + st.p)
      Memory.write (d.fChar + st.outIdx) ch
      pure ⟨st.p + 1, st.outIdx + 1⟩
    else
      pure ⟨st.p + 1, st.outIdx⟩
  else
    pure ⟨st.p + 1, st.outIdx⟩

private abbrev FilterInnerStepSafe (w : ℕ) (x : FilterEdgesArgs × FilterInnerState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let z := s.mem (d.adjDst + st.p)
  Fits w 5 ∧ Fits w (d.adjDst + st.p) ∧ Fits w (d.sepFlag + z) ∧ Fits w (d.maskBase + z) ∧
    Fits w (d.adjChar + st.p) ∧ Fits w (d.fChar + st.outIdx) ∧ Fits w (st.p + 1) ∧
    Fits w (st.outIdx + 1)

private theorem filterInnerStep_realizes :
    Realizes .exact filterInnerStep (appendWords encFilterEdgesArgs encFilterInnerState)
      encFilterInnerState FilterInnerStepSafe (fun _ _ => 0) := by
  unfold filterInnerStep
  realize
  all_goals
    rcases h with ⟨h5, h1, h2, h3, h4, h6, h7, h8⟩
    first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h6 | exact h7 | exact h8
      | exact h5.of_le (by omega)

private theorem one_le_memoryCost_filterInnerStep (x : FilterEdgesArgs × FilterInnerState)
    (s : Memory.State) : 1 ≤ memoryCost (filterInnerStep x) s := by
  unfold filterInnerStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private structure FilterInnerRun where
  lo : ℕ
  hi : ℕ
  outIdx : ℕ

private word_enc_structure encFilterInnerRun : FilterInnerRun where
  lo : wordWords, hi : wordWords, outIdx : wordWords

private instance : WordEncoding FilterInnerRun := ⟨3, encFilterInnerRun⟩

private def filterInnerProg (x : FilterEdgesArgs × FilterInnerRun) : Memory.Prog ℕ := do
  let st ← iterate filterInnerStep x.1 (x.2.hi - x.2.lo) ⟨x.2.lo, x.2.outIdx⟩
  pure st.outIdx

private def FilterInnerProgSafe (w : ℕ) (x : FilterEdgesArgs × FilterInnerRun)
    (s : Memory.State) : Prop :=
  x.2.lo ≤ x.2.hi ∧
    iterationSafe filterInnerStep FilterInnerStepSafe w x.1 (x.2.hi - x.2.lo)
      ⟨x.2.lo, x.2.outIdx⟩ s

private theorem iterationSafe_fst_fp {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (P : ℕ → α × γ → Memory.State → Prop) {w : ℕ} {a : α} {b : β} {n : ℕ} {st : γ}
    {s : Memory.State} (h : iterationSafe step P w a n st s) :
    iterationSafe (fun x : (α × β) × γ => step (x.1.1, x.2))
      (fun w x s => P w (x.1.1, x.2) s) w (a, b) n st s := by
  induction n generalizing st s with
  | zero => trivial
  | succ n ih => exact ⟨h.1, ih h.2⟩

private theorem memoryCost_iterate_fst_fp {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (a : α) (b : β) (n : ℕ) (st : γ) (s : Memory.State) :
    memoryCost (iterate (fun x : (α × β) × γ => step (x.1.1, x.2)) (a, b) n st) s =
      memoryCost (iterate step a n st) s := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih =>
    dsimp only [iterate]
    rw [memoryCost_bind', memoryCost_bind', ih]

private theorem filterInnerProg_realizes :
    Realizes .exact filterInnerProg (appendWords encFilterEdgesArgs encFilterInnerRun) wordWords
      FilterInnerProgSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact filterInnerProg
      (appendWords encFilterEdgesArgs encFilterInnerRun) wordWords FilterInnerProgSafe
      (fun x s => iterationWork (fun p : (FilterEdgesArgs × FilterInnerRun) × FilterInnerState =>
        filterInnerStep (p.1.1, p.2)) (fun _ _ => 0) x (x.2.hi - x.2.lo)
        ⟨x.2.lo, x.2.outIdx⟩ s) := by
    unfold filterInnerProg
    realize [filterInnerStep_realizes]
    all_goals
      rcases h with ⟨h1, h2⟩
      first | exact h1 | exact iterationSafe_fst_fp _ _ h2
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le
    (fun p : (FilterEdgesArgs × FilterInnerRun) × FilterInnerState =>
      filterInnerStep (p.1.1, p.2))
    (fun p s => one_le_memoryCost_filterInnerStep (p.1.1, p.2) s)
    x (x.2.hi - x.2.lo) ⟨x.2.lo, x.2.outIdx⟩ s
  rw [memoryCost_iterate_fst_fp] at hw
  unfold filterInnerProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

private structure FilterOuterState where
  u : ℕ
  outIdx : ℕ

private word_enc_structure encFilterOuterState : FilterOuterState where
  u : wordWords, outIdx : wordWords

private instance : WordEncoding FilterOuterState := ⟨2, encFilterOuterState⟩

private def filterOuterStep (x : FilterEdgesArgs × FilterOuterState) :
    Memory.Prog FilterOuterState := do
  let d := x.1
  let st := x.2
  Memory.write (d.fHead + st.u) st.outIdx
  let lo ← Memory.read (d.adjHead + st.u)
  let hi ← Memory.read (d.adjHead + (st.u + 1))
  let outIdx' ← filterInnerProg (d, ⟨lo, hi, st.outIdx⟩)
  pure ⟨st.u + 1, outIdx'⟩

private def FilterOuterStepSafe (w : ℕ) (x : FilterEdgesArgs × FilterOuterState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let s1 : Memory.State := ⟨Function.update s.mem (d.fHead + st.u) st.outIdx, s.frontier⟩
  let lo := s1.mem (d.adjHead + st.u)
  let hi := s1.mem (d.adjHead + (st.u + 1))
  Fits w (d.fHead + st.u) ∧ Fits w (d.adjHead + (st.u + 1)) ∧ Fits w (st.u + 1) ∧
    FilterInnerProgSafe w (d, ⟨lo, hi, st.outIdx⟩) s1

private theorem filterOuterStep_realizes :
    Realizes .exact filterOuterStep (appendWords encFilterEdgesArgs encFilterOuterState)
      encFilterOuterState FilterOuterStepSafe (fun _ _ => 0) := by
  unfold filterOuterStep
  realize [filterInnerProg_realizes]
  all_goals
    rcases h with ⟨h1, h2, h3, h4⟩
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h2.of_le (by omega)

public section

/-- `O(V + E)` sorted CSR edge-label filter writing `(fHead[0..V+1), fChar[0..fHead[V]))`. -/
def filterEdgesProg (d : FilterEdgesArgs) : Memory.Prog ℕ := do
  let st ← iterate filterOuterStep d d.V ⟨0, 0⟩
  Memory.write (d.fHead + d.V) st.outIdx
  pure st.outIdx

/-- Safety precondition for `filterEdgesProg`. -/
def FilterEdgesSafe (w : ℕ) (d : FilterEdgesArgs) (s : Memory.State) : Prop :=
  Fits w (d.fHead + d.V) ∧ iterationSafe filterOuterStep FilterOuterStepSafe w d d.V ⟨0, 0⟩ s

/-- `realize` certificate for `filterEdgesProg` (`Realizes .exact`, zero local work). -/
theorem filterEdgesProg_realizes :
    Realizes .exact filterEdgesProg encFilterEdgesArgs wordWords FilterEdgesSafe
      (fun _ _ => 0) := by
  unfold filterEdgesProg
  realize [filterOuterStep_realizes]
  all_goals
    rcases h with ⟨h1, h2⟩
    first | exact h1 | exact h2

/-- **Complete Linear-Time Specification of `filterEdgesProg`**:
Extracts for every vertex `u < d.V` the exact sublist of non-separator outgoing edge characters
whose target mask satisfies `maskMatchesMode d.mode`, preserving strict sorted order, in at most
`3 * d.V + 5 * d.E + 1` memory operations. -/
theorem filterEdgesProg_spec {w : ℕ} (d : FilterEdgesArgs) {s₀ : Memory.State}
    (hd : FilterEdgesDisjoint d)
    (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ u < d.V, s₀.mem (d.adjHead + u) ≤ s₀.mem (d.adjHead + (u + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) ≤ d.E)
    (hdst_lt : ∀ p < d.E, s₀.mem (d.adjDst + p) < d.V)
    (hchar_fit : ∀ p < d.E, Fits w (s₀.mem (d.adjChar + p)))
    (hchar_sort : ∀ u < d.V, ∀ p₁ p₂, s₀.mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
      p₂ < s₀.mem (d.adjHead + (u + 1)) → s₀.mem (d.adjChar + p₁) < s₀.mem (d.adjChar + p₂))
    (hfr_h : d.adjHead + (d.V + 1) ≤ s₀.frontier) (hfr_c : d.adjChar + d.E ≤ s₀.frontier)
    (hfr_d : d.adjDst + d.E ≤ s₀.frontier) (hfr_s : d.sepFlag + d.V ≤ s₀.frontier)
    (hfr_m : d.maskBase + d.V ≤ s₀.frontier) (hfr_fh : d.fHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_fc : d.fChar + d.E ≤ s₀.frontier)
    (hfit_h : Fits w (d.adjHead + (d.V + 1))) (hfit_c : Fits w (d.adjChar + d.E))
    (hfit_d : Fits w (d.adjDst + d.E)) (hfit_s : Fits w (d.sepFlag + d.V))
    (hfit_m : Fits w (d.maskBase + d.V)) (hfit_fh : Fits w (d.fHead + (d.V + 1)))
    (hfit_fc : Fits w (d.fChar + d.E)) (hfit5 : Fits w 5) :
    let s' := (Memory.spec 0).clientState s₀ (filterEdgesProg d)
    let total := (Memory.spec 0).clientResult s₀ (filterEdgesProg d)
    FilterEdgesSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (filterEdgesProg d)) ∧
      memoryCost (filterEdgesProg d) s₀ ≤ 3 * d.V + 5 * d.E + 1 ∧
      s'.frontier = s₀.frontier ∧ total = s'.mem (d.fHead + d.V) ∧ total ≤ d.E ∧
      (∀ a, ¬(d.fHead ≤ a ∧ a < d.fHead + (d.V + 1)) →
        ¬(d.fChar ≤ a ∧ a < d.fChar + d.E) → s'.mem a = s₀.mem a) ∧
      s'.mem (d.fHead + 0) = 0 ∧
      (∀ u < d.V, s'.mem (d.fHead + u) ≤ s'.mem (d.fHead + (u + 1))) ∧
      (∀ u < d.V, ∀ q, s'.mem (d.fHead + u) ≤ q → q < s'.mem (d.fHead + (u + 1)) →
        ∃ p, s₀.mem (d.adjHead + u) ≤ p ∧ p < s₀.mem (d.adjHead + (u + 1)) ∧
          s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 ∧
          maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true ∧
          s'.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
      (∀ u < d.V, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
        maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true →
        ∃ q, s'.mem (d.fHead + u) ≤ q ∧ q < s'.mem (d.fHead + (u + 1)) ∧
          s'.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
      (∀ u < d.V, ∀ q₁ q₂, s'.mem (d.fHead + u) ≤ q₁ → q₁ < q₂ →
        q₂ < s'.mem (d.fHead + (u + 1)) → s'.mem (d.fChar + q₁) < s'.mem (d.fChar + q₂)) := by
  have hah_le : ∀ v ≤ d.V, s₀.mem (d.adjHead + v) ≤ d.E := by
    intro v hv
    have aux : ∀ k, v + k ≤ d.V → s₀.mem (d.adjHead + v) ≤ s₀.mem (d.adjHead + (v + k)) := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro h; exact le_trans (ih (by omega)) (hah_mono (v + k) (by omega))
    exact le_trans (by simpa [Nat.add_sub_of_le hv] using aux (d.V - v) (by omega)) hah_end
  have hkeep_iff : ∀ m,
      ((if d.mode = 0 then (1 : ℕ)
        else if d.mode = 1 then (if m = 1 then 1 else 0)
        else if d.mode = 2 then (if m = 2 then 1 else 0)
        else if d.mode = 3 then (if m = 3 then 1 else 0)
        else if d.mode = 4 then (if m = 1 then 1 else if m = 3 then 1 else 0)
        else (if m = 2 then 1 else if m = 3 then 1 else 0)) = 1) ↔
        maskMatchesMode d.mode m = true := by
    intro m; unfold maskMatchesMode
    split_ifs <;> simp_all
  -- Inner loop specification for a single vertex `u`
  have hinner : ∀ u < d.V, ∀ out₀ (s : Memory.State),
      out₀ ≤ s₀.mem (d.adjHead + u) →
      s.frontier = s₀.frontier →
      (∀ a, ¬(d.fHead ≤ a ∧ a < d.fHead + (d.V + 1)) →
        ¬(d.fChar ≤ a ∧ a < d.fChar + d.E) → s.mem a = s₀.mem a) →
      let lo := s₀.mem (d.adjHead + u)
      let hi := s₀.mem (d.adjHead + (u + 1))
      let s' := (Memory.spec 0).clientState s (filterInnerProg (d, ⟨lo, hi, out₀⟩))
      let out₁ := (Memory.spec 0).clientResult s (filterInnerProg (d, ⟨lo, hi, out₀⟩))
      FilterInnerProgSafe w (d, ⟨lo, hi, out₀⟩) s ∧
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (filterInnerProg (d, ⟨lo, hi, out₀⟩))) ∧
        memoryCost (filterInnerProg (d, ⟨lo, hi, out₀⟩)) s ≤ 5 * (hi - lo) ∧
        s'.frontier = s₀.frontier ∧
        out₀ ≤ out₁ ∧ out₁ ≤ out₀ + (hi - lo) ∧
        (∀ a, ¬(d.fChar + out₀ ≤ a ∧ a < d.fChar + out₁) → s'.mem a = s.mem a) ∧
        (∀ q, out₀ ≤ q → q < out₁ →
          ∃ p, lo ≤ p ∧ p < hi ∧ s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 ∧
            maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true ∧
            s'.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
        (∀ p, lo ≤ p → p < hi → s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
          maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true →
          ∃ q, out₀ ≤ q ∧ q < out₁ ∧ s'.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
        (∀ q₁ q₂, out₀ ≤ q₁ → q₁ < q₂ → q₂ < out₁ →
          s'.mem (d.fChar + q₁) < s'.mem (d.fChar + q₂)) := by
    intro u hu out₀ s hout_le hsfr hframe
    set lo := s₀.mem (d.adjHead + u)
    set hi := s₀.mem (d.adjHead + (u + 1))
    have hlo_hi : lo ≤ hi := hah_mono u hu
    have hhi_E : hi ≤ d.E := hah_le (u + 1) (by omega)
    obtain ⟨hsf, hv, hmc, hfr_e, _, _, _, hge_e, hle_e, hmod_e, hfwd_e, hbwd_e, hsort_e⟩ :=
      iterate_spec filterInnerStep FilterInnerStepSafe w d 5 (hi - lo)
        (fun k st t => st.p = lo + k ∧ t.frontier = s₀.frontier ∧
          out₀ ≤ st.outIdx ∧ st.outIdx ≤ out₀ + k ∧
          (∀ a, ¬(d.fChar + out₀ ≤ a ∧ a < d.fChar + st.outIdx) → t.mem a = s.mem a) ∧
          (∀ q, out₀ ≤ q → q < st.outIdx →
            ∃ p, lo ≤ p ∧ p < lo + k ∧ s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 ∧
              maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true ∧
              t.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
          (∀ p, lo ≤ p → p < lo + k → s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
            maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true →
            ∃ q, out₀ ≤ q ∧ q < st.outIdx ∧ t.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
          (∀ q₁ q₂, out₀ ≤ q₁ → q₁ < q₂ → q₂ < st.outIdx →
            t.mem (d.fChar + q₁) < t.mem (d.fChar + q₂)))
        (fun a => d.fChar ≤ a ∧ a < d.fChar + d.E)
        (fun k hk st t ⟨hp, htfr, hge, hle, hmod, hfwd, hbwd, hsort⟩ => by
          have hpk_E : lo + k < d.E := by omega
          have hfr_orig : ∀ a, ¬(d.fHead ≤ a ∧ a < d.fHead + (d.V + 1)) →
              ¬(d.fChar ≤ a ∧ a < d.fChar + d.E) → t.mem a = s₀.mem a := fun a h1 h2 =>
            (hmod a (by omega)).trans (hframe a h1 h2)
          have hz_eq : t.mem (d.adjDst + st.p) = s₀.mem (d.adjDst + (lo + k)) := by
            rw [hp]; exact hfr_orig _ (by have := hd.dh; omega) (by have := hd.dc; omega)
          set z := s₀.mem (d.adjDst + (lo + k))
          have hz_lt : z < d.V := hdst_lt (lo + k) hpk_E
          have hsf_eq : t.mem (d.sepFlag + z) = s₀.mem (d.sepFlag + z) :=
            hfr_orig _ (by have := hd.sh; omega) (by have := hd.sc; omega)
          have hm_eq : t.mem (d.maskBase + z) = s₀.mem (d.maskBase + z) :=
            hfr_orig _ (by have := hd.mh; omega) (by have := hd.mc; omega)
          have hch_eq : t.mem (d.adjChar + (lo + k)) = s₀.mem (d.adjChar + (lo + k)) :=
            hfr_orig _ (by have := hd.ch; omega) (by have := hd.cc; omega)
          have hsafe : FilterInnerStepSafe w (d, st) t := by
            dsimp only [FilterInnerStepSafe]; rw [hz_eq, hp]
            exact ⟨hfit5, hfit_d.of_le (by omega), hfit_s.of_le (by omega),
              hfit_m.of_le (by omega), hfit_c.of_le (by omega), hfit_fc.of_le (by omega),
              hfit_d.of_le (by omega), hfit_fc.of_le (by omega)⟩
          have hkeep_eq := hkeep_iff (s₀.mem (d.maskBase + z))
          by_cases hsf0 : s₀.mem (d.sepFlag + z) = 0
          · by_cases hmk : maskMatchesMode d.mode (s₀.mem (d.maskBase + z)) = true
            · have hk1 : (if d.mode = 0 then (1 : ℕ)
                else if d.mode = 1 then (if s₀.mem (d.maskBase + z) = 1 then 1 else 0)
                else if d.mode = 2 then (if s₀.mem (d.maskBase + z) = 2 then 1 else 0)
                else if d.mode = 3 then (if s₀.mem (d.maskBase + z) = 3 then 1 else 0)
                else if d.mode = 4 then
                  (if s₀.mem (d.maskBase + z) = 1 then 1
                   else if s₀.mem (d.maskBase + z) = 3 then 1 else 0)
                else (if s₀.mem (d.maskBase + z) = 2 then 1
                      else if s₀.mem (d.maskBase + z) = 3 then 1 else 0)) = 1 :=
                hkeep_eq.mpr hmk
              have hst : (Memory.spec 0).clientState t (filterInnerStep (d, st)) =
                  ⟨Function.update t.mem (d.fChar + st.outIdx) (s₀.mem (d.adjChar + (lo + k))),
                    t.frontier⟩ := by
                unfold filterInnerStep; dsimp only
                rw [clientState_bind_read, hz_eq, clientState_bind_read, hsf_eq,
                  ite_eq_left hsf0, clientState_bind_read, hm_eq, ite_eq_left hk1,
                  clientState_bind_read, hp, hch_eq, clientState_bind_write, clientState_pure]
              have hres : (Memory.spec 0).clientResult t (filterInnerStep (d, st)) =
                  ⟨lo + (k + 1), st.outIdx + 1⟩ := by
                unfold filterInnerStep; dsimp only
                rw [clientResult_bind_read, hz_eq, clientResult_bind_read, hsf_eq,
                  ite_eq_left hsf0, clientResult_bind_read, hm_eq, ite_eq_left hk1,
                  clientResult_bind_read, hp, hch_eq, clientResult_bind_write, clientResult_pure]
                congr 1
              refine ⟨hsafe,
                by unfold filterInnerStep; dsimp only
                   refine validHistory_read_bind (by omega) ?_; rw [hz_eq]
                   refine validHistory_read_bind (by omega) ?_; rw [hsf_eq, ite_eq_left hsf0]
                   refine validHistory_read_bind (by omega) ?_; rw [hm_eq, ite_eq_left hk1]
                   refine validHistory_read_bind (by omega) ?_; rw [hp, hch_eq]
                   exact validHistory_write_bind (by omega) (hchar_fit _ hpk_E)
                     (validHistory_pure w _ _),
                by unfold filterInnerStep; dsimp only
                   rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                     hz_eq, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                     hsf_eq, ite_eq_left hsf0, memoryCost_bind', memoryCost_read,
                     clientResult_read, clientState_read, hm_eq, ite_eq_left hk1,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp,
                     hch_eq, memoryCost_bind', memoryCost_write, memoryCost_pure],
                by rw [hst],
                fun a ha => by rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)],
                by rw [hst, hres]; dsimp only
                   exact ⟨rfl, htfr, by omega, by omega,
                     fun a ha => by rw [Function.update_of_ne (by omega)]; exact hmod a (by omega),
                     fun q hq1 hq2 => by
                       rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | heq
                       · obtain ⟨p, hp1, hp2, h1, h2, h3⟩ := hfwd q hq1 hlt
                         exact ⟨p, hp1, by omega, h1, h2, by
                           rw [Function.update_of_ne (by omega)]; exact h3⟩
                       · subst heq
                         exact ⟨lo + k, by omega, by omega, hsf0, hmk,
                           by rw [Function.update_self]⟩,
                     fun p hp1 hp2 h1 h2 => by
                       rcases Nat.lt_succ_iff_lt_or_eq.mp (show p < (lo + k) + 1 by omega) with
                         hlt | heq
                       · obtain ⟨q, hq1, hq2, hq3⟩ := hbwd p hp1 hlt h1 h2
                         exact ⟨q, hq1, by omega,
                           by rw [Function.update_of_ne (by omega)]; exact hq3⟩
                       · subst heq
                         exact ⟨st.outIdx, by omega, by omega, by rw [Function.update_self]⟩,
                     fun q₁ q₂ h1 h12 h2 => by
                       rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
                       · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                         exact hsort q₁ q₂ h1 h12 hlt
                       · subst heq
                         rw [Function.update_of_ne (by omega), Function.update_self]
                         obtain ⟨p₁, hp1a, hp1b, _, _, hp1c⟩ := hfwd q₁ h1 h12
                         rw [hp1c]; exact hchar_sort u hu p₁ (lo + k) hp1a hp1b (by omega)⟩⟩
            · have hk0 : (if d.mode = 0 then (1 : ℕ)
                else if d.mode = 1 then (if s₀.mem (d.maskBase + z) = 1 then 1 else 0)
                else if d.mode = 2 then (if s₀.mem (d.maskBase + z) = 2 then 1 else 0)
                else if d.mode = 3 then (if s₀.mem (d.maskBase + z) = 3 then 1 else 0)
                else if d.mode = 4 then
                  (if s₀.mem (d.maskBase + z) = 1 then 1
                   else if s₀.mem (d.maskBase + z) = 3 then 1 else 0)
                else (if s₀.mem (d.maskBase + z) = 2 then 1
                      else if s₀.mem (d.maskBase + z) = 3 then 1 else 0)) ≠ 1 :=
                fun h => hmk (hkeep_eq.mp h)
              have hst : (Memory.spec 0).clientState t (filterInnerStep (d, st)) = t := by
                unfold filterInnerStep; dsimp only
                rw [clientState_bind_read, hz_eq, clientState_bind_read, hsf_eq,
                  ite_eq_left hsf0, clientState_bind_read, hm_eq, ite_eq_right hk0,
                  clientState_pure]
              have hres : (Memory.spec 0).clientResult t (filterInnerStep (d, st)) =
                  ⟨lo + (k + 1), st.outIdx⟩ := by
                unfold filterInnerStep; dsimp only
                rw [clientResult_bind_read, hz_eq, clientResult_bind_read, hsf_eq,
                  ite_eq_left hsf0, clientResult_bind_read, hm_eq, ite_eq_right hk0,
                  clientResult_pure]
                congr 1; omega
              refine ⟨hsafe,
                by unfold filterInnerStep; dsimp only
                   refine validHistory_read_bind (by omega) ?_; rw [hz_eq]
                   refine validHistory_read_bind (by omega) ?_; rw [hsf_eq, ite_eq_left hsf0]
                   refine validHistory_read_bind (by omega) ?_; rw [hm_eq, ite_eq_right hk0]
                   exact validHistory_pure w _ _,
                by unfold filterInnerStep; dsimp only
                   rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                     hz_eq, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                     hsf_eq, ite_eq_left hsf0, memoryCost_bind', memoryCost_read,
                     clientResult_read, clientState_read, hm_eq, ite_eq_right hk0,
                     memoryCost_pure]
                   omega,
                by rw [hst],
                fun _ _ => by rw [hst],
                by rw [hst, hres]; dsimp only
                   exact ⟨rfl, htfr, hge, by omega, hmod,
                     fun q hq1 hq2 => by
                       obtain ⟨p, hp1, hp2, h1, h2, h3⟩ := hfwd q hq1 hq2
                       exact ⟨p, hp1, by omega, h1, h2, h3⟩,
                     fun p hp1 hp2 h1 h2 => by
                       rcases Nat.lt_succ_iff_lt_or_eq.mp (show p < (lo + k) + 1 by omega) with
                         hlt | heq
                       · exact hbwd p hp1 hlt h1 h2
                       · subst heq; exact absurd h2 hmk,
                     hsort⟩⟩
          · have hst : (Memory.spec 0).clientState t (filterInnerStep (d, st)) = t := by
              unfold filterInnerStep; dsimp only
              rw [clientState_bind_read, hz_eq, clientState_bind_read, hsf_eq, ite_eq_right hsf0,
                clientState_pure]
            have hres : (Memory.spec 0).clientResult t (filterInnerStep (d, st)) =
                ⟨lo + (k + 1), st.outIdx⟩ := by
              unfold filterInnerStep; dsimp only
              rw [clientResult_bind_read, hz_eq, clientResult_bind_read, hsf_eq, ite_eq_right hsf0,
                clientResult_pure]
              congr 1; omega
            refine ⟨hsafe,
              by unfold filterInnerStep; dsimp only
                 refine validHistory_read_bind (by omega) ?_; rw [hz_eq]
                 refine validHistory_read_bind (by omega) ?_; rw [hsf_eq, ite_eq_right hsf0]
                 exact validHistory_pure w _ _,
              by unfold filterInnerStep; dsimp only
                 rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                   hz_eq, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                   hsf_eq, ite_eq_right hsf0, memoryCost_pure]
                 omega,
              by rw [hst],
              fun _ _ => by rw [hst],
              by rw [hst, hres]; dsimp only
                 exact ⟨rfl, htfr, hge, by omega, hmod,
                   fun q hq1 hq2 => by
                     obtain ⟨p, hp1, hp2, h1, h2, h3⟩ := hfwd q hq1 hq2
                     exact ⟨p, hp1, by omega, h1, h2, h3⟩,
                   fun p hp1 hp2 h1 h2 => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp (show p < (lo + k) + 1 by omega) with
                       hlt | heq
                     · exact hbwd p hp1 hlt h1 h2
                     · subst heq; exact absurd h1 hsf0,
                   hsort⟩⟩)
        ⟨lo, out₀⟩ s
        ⟨by dsimp only; omega, hsfr, le_rfl, by dsimp only; omega, fun _ _ => rfl,
          fun _ h1 h2 => absurd h2 (by dsimp only at h2; omega),
          fun _ h1 h2 => absurd h2 (by omega),
          fun _ _ h1 h12 h2 => absurd h2 (by dsimp only at h2; omega)⟩
    have hst_all : (Memory.spec 0).clientState s (filterInnerProg (d, ⟨lo, hi, out₀⟩)) =
        (Memory.spec 0).clientState s (iterate filterInnerStep d (hi - lo) ⟨lo, out₀⟩) := by
      unfold filterInnerProg; rw [clientState_bind, clientState_pure]
    have hres_all : (Memory.spec 0).clientResult s (filterInnerProg (d, ⟨lo, hi, out₀⟩)) =
        ((Memory.spec 0).clientResult s
          (iterate filterInnerStep d (hi - lo) ⟨lo, out₀⟩)).outIdx := by
      unfold filterInnerProg; rw [clientResult_bind, clientResult_pure]
    have hsum_hi : lo + (hi - lo) = hi := by omega
    rw [hsum_hi] at hfwd_e hbwd_e
    refine ⟨⟨hlo_hi, hsf⟩,
      by unfold filterInnerProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
      by unfold filterInnerProg; rw [memoryCost_bind', memoryCost_pure]; omega,
      by rw [hst_all, hfr_e]; exact hsfr,
      by rw [hres_all]; exact hge_e,
      by rw [hres_all]; exact hle_e,
      fun a ha => by rw [hst_all]; rw [hres_all] at ha; exact hmod_e a ha,
      fun q h1 h2 => by rw [hst_all]; rw [hres_all] at h2; exact hfwd_e q h1 h2,
      fun p h1 h2 h3 h4 => by rw [hst_all, hres_all]; exact hbwd_e p h1 h2 h3 h4,
      fun q₁ q₂ h1 h12 h2 => by rw [hst_all]; rw [hres_all] at h2; exact hsort_e q₁ q₂ h1 h12 h2⟩
  -- Outer loop with potential `Φ u = 5 * (s₀.mem (d.adjHead + d.V) - s₀.mem (d.adjHead + u))`
  let Inv : ℕ → FilterOuterState → Memory.State → Prop := fun rem st s =>
    st.u + rem = d.V ∧ s.frontier = s₀.frontier ∧
    st.outIdx ≤ s₀.mem (d.adjHead + st.u) ∧
    (∀ a, ¬(d.fHead ≤ a ∧ a < d.fHead + (d.V + 1)) →
      ¬(d.fChar ≤ a ∧ a < d.fChar + d.E) → s.mem a = s₀.mem a) ∧
    (∀ u < st.u, s.mem (d.fHead + u) ≤
      (if u + 1 < st.u then s.mem (d.fHead + (u + 1)) else st.outIdx)) ∧
    (0 < st.u → s.mem (d.fHead + 0) = 0) ∧
    (∀ u < st.u, ∀ q, s.mem (d.fHead + u) ≤ q →
      q < (if u + 1 < st.u then s.mem (d.fHead + (u + 1)) else st.outIdx) →
      ∃ p, s₀.mem (d.adjHead + u) ≤ p ∧ p < s₀.mem (d.adjHead + (u + 1)) ∧
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 ∧
        maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true ∧
        s.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
    (∀ u < st.u, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
      s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
      maskMatchesMode d.mode (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p))) = true →
      ∃ q, s.mem (d.fHead + u) ≤ q ∧
        q < (if u + 1 < st.u then s.mem (d.fHead + (u + 1)) else st.outIdx) ∧
        s.mem (d.fChar + q) = s₀.mem (d.adjChar + p)) ∧
    (∀ u < st.u, ∀ q₁ q₂, s.mem (d.fHead + u) ≤ q₁ → q₁ < q₂ →
      q₂ < (if u + 1 < st.u then s.mem (d.fHead + (u + 1)) else st.outIdx) →
      s.mem (d.fChar + q₁) < s.mem (d.fChar + q₂)) ∧
    (∀ u < st.u, (if u + 1 < st.u then s.mem (d.fHead + (u + 1)) else st.outIdx) ≤ st.outIdx)
  let Φ : FilterOuterState → Memory.State → ℕ := fun st _ =>
    5 * (s₀.mem (d.adjHead + d.V) - s₀.mem (d.adjHead + st.u))
  have hstep_all : ∀ rem st s, Inv (rem + 1) st s →
      FilterOuterStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (filterOuterStep (d, st))) ∧
      Inv rem ((Memory.spec 0).clientResult s (filterOuterStep (d, st)))
        ((Memory.spec 0).clientState s (filterOuterStep (d, st))) ∧
      memoryCost (filterOuterStep (d, st)) s +
        Φ ((Memory.spec 0).clientResult s (filterOuterStep (d, st)))
          ((Memory.spec 0).clientState s (filterOuterStep (d, st))) ≤ 3 + Φ st s := by
    intro rem st s ⟨hsum, hsfr, hout_le, hframe, hmono, h0, hfwd, hbwd, hsort, hle_cur⟩
    have hu_lt : st.u < d.V := by omega
    have hout_E : st.outIdx ≤ d.E := le_trans hout_le (hah_le st.u (by omega))
    let s1 : Memory.State := ⟨Function.update s.mem (d.fHead + st.u) st.outIdx, s.frontier⟩
    have hs1_frame : ∀ a, ¬(d.fHead ≤ a ∧ a < d.fHead + (d.V + 1)) →
        ¬(d.fChar ≤ a ∧ a < d.fChar + d.E) → s1.mem a = s₀.mem a := fun a h1 h2 => by
      dsimp only [s1]; rw [Function.update_of_ne (by omega)]; exact hframe a h1 h2
    have hlo_eq : s1.mem (d.adjHead + st.u) = s₀.mem (d.adjHead + st.u) :=
      hs1_frame _ (by have := hd.hh; omega) (by have := hd.hc; omega)
    have hhi_eq : s1.mem (d.adjHead + (st.u + 1)) = s₀.mem (d.adjHead + (st.u + 1)) :=
      hs1_frame _ (by have := hd.hh; omega) (by have := hd.hc; omega)
    set lo := s₀.mem (d.adjHead + st.u)
    set hi := s₀.mem (d.adjHead + (st.u + 1))
    obtain ⟨hsfi, hvi, hmci, hfri, hgei, hlei, hmodi, hfwdi, hbwdi, hsorti⟩ :=
      hinner st.u hu_lt st.outIdx s1 hout_le hsfr hs1_frame
    set s2 := (Memory.spec 0).clientState s1 (filterInnerProg (d, ⟨lo, hi, st.outIdx⟩))
      with hs2_def
    set out1 := (Memory.spec 0).clientResult s1 (filterInnerProg (d, ⟨lo, hi, st.outIdx⟩))
      with hout1_def
    have hlo_hi : lo ≤ hi := hah_mono st.u hu_lt
    have hhi_E : hi ≤ d.E := hah_le (st.u + 1) (by omega)
    have hout1_le_hi : out1 ≤ hi := by omega
    have hout1_E : out1 ≤ d.E := le_trans hout1_le_hi hhi_E
    have hst : (Memory.spec 0).clientState s (filterOuterStep (d, st)) = s2 := by
      unfold filterOuterStep; dsimp only
      rw [clientState_bind_write]
      change (Memory.spec 0).clientState s1 _ = s2
      rw [clientState_bind_read, hlo_eq, clientState_bind_read, hhi_eq, clientState_bind,
        ← hs2_def, clientState_pure]
    have hres : (Memory.spec 0).clientResult s (filterOuterStep (d, st)) = ⟨st.u + 1, out1⟩ := by
      unfold filterOuterStep; dsimp only
      rw [clientResult_bind_write]
      change (Memory.spec 0).clientResult s1 _ = _
      rw [clientResult_bind_read, hlo_eq, clientResult_bind_read, hhi_eq, clientResult_bind,
        ← hout1_def, clientResult_pure]
    have hs2_fh : ∀ v ≤ st.u, s2.mem (d.fHead + v) = s1.mem (d.fHead + v) := fun v hv =>
      hmodi _ (by have := hd.fhfc; omega)
    have hs2_fc_old : ∀ q < st.outIdx, s2.mem (d.fChar + q) = s.mem (d.fChar + q) :=
        fun q hq => by
      rw [hmodi _ (by omega)]; dsimp only [s1]
      rw [Function.update_of_ne (by have := hd.fhfc; omega)]
    have hhi_end : hi ≤ s₀.mem (d.adjHead + d.V) := by
      have aux : ∀ k, (st.u + 1) + k ≤ d.V →
          s₀.mem (d.adjHead + (st.u + 1)) ≤ s₀.mem (d.adjHead + ((st.u + 1) + k)) := by
        intro k; induction k with
        | zero => intro _; exact le_rfl
        | succ k ih => intro h; exact le_trans (ih (by omega)) (hah_mono _ (by omega))
      simpa [Nat.add_sub_of_le (show st.u + 1 ≤ d.V by omega)] using
        aux (d.V - (st.u + 1)) (by omega)
    refine ⟨by unfold FilterOuterStepSafe; dsimp only
               change Fits w (d.fHead + st.u) ∧ Fits w (d.adjHead + (st.u + 1)) ∧
                 Fits w (st.u + 1) ∧
                 FilterInnerProgSafe w (d, ⟨s1.mem (d.adjHead + st.u),
                   s1.mem (d.adjHead + (st.u + 1)), st.outIdx⟩) s1
               rw [hlo_eq, hhi_eq]
               exact ⟨hfit_fh.of_le (by omega), hfit_h.of_le (by omega), hfit_fh.of_le (by omega),
                 hsfi⟩,
      by unfold filterOuterStep; dsimp only
         refine validHistory_write_bind (by omega) (hfit_fc.of_le (by omega)) ?_
         change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
         refine validHistory_read_bind (by dsimp only [s1]; omega) ?_; rw [hlo_eq]
         refine validHistory_read_bind (by dsimp only [s1]; omega) ?_; rw [hhi_eq]
         exact validHistory_bind_step hvi (validHistory_pure w _ _),
      by rw [hst, hres]; dsimp only [Inv]
         have hbd : ∀ u < st.u,
             (if u + 1 < st.u + 1 then s2.mem (d.fHead + (u + 1)) else out1) =
               (if u + 1 < st.u then s.mem (d.fHead + (u + 1)) else st.outIdx) := fun u hu => by
           rw [ite_eq_left (by omega), hs2_fh (u + 1) (by omega)]
           dsimp only [s1]
           split_ifs with hlt
           · rw [Function.update_of_ne (by omega)]
           · have heq : u + 1 = st.u := by omega
             rw [heq, Function.update_self]
         refine ⟨by omega, hfri, hout1_le_hi,
           fun a h1 h2 => (hmodi a (by omega)).trans (hs1_frame a h1 h2),
           fun u hu => by
             rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
             · rw [hbd u hlt, hs2_fh u (by omega)]; dsimp only [s1]
               rw [Function.update_of_ne (by omega)]; exact hmono u hlt
             · subst heq; rw [ite_eq_right (by omega), hs2_fh st.u le_rfl]; dsimp only [s1]
               rw [Function.update_self]; exact hgei,
           fun _ => by
             rw [hs2_fh 0 (Nat.zero_le _)]; dsimp only [s1]
             rcases Nat.eq_zero_or_pos st.u with hz | hpos
             · dsimp only [lo] at hout_le
               rw [hz] at hout_le ⊢; rw [Function.update_self]; rw [hah0] at hout_le; omega
             · rw [Function.update_of_ne (by omega)]; exact h0 hpos,
           fun u hu q hq1 hq2 => by
             rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
             · rw [hbd u hlt] at hq2; rw [hs2_fh u (by omega)] at hq1; dsimp only [s1] at hq1
               rw [Function.update_of_ne (by omega)] at hq1
               have hq_old : q < st.outIdx := lt_of_lt_of_le hq2 (hle_cur u hlt)
               rw [hs2_fc_old q hq_old]; exact hfwd u hlt q hq1 hq2
             · subst heq; rw [ite_eq_right (by omega)] at hq2
               rw [hs2_fh st.u le_rfl] at hq1; dsimp only [s1] at hq1
               rw [Function.update_self] at hq1
               exact hfwdi q hq1 hq2,
           fun u hu p hp1 hp2 h1 h2 => by
             rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
             · rw [hbd u hlt, hs2_fh u (by omega)]; dsimp only [s1]
               rw [Function.update_of_ne (by omega)]
               obtain ⟨q, hq1, hq2, hq3⟩ := hbwd u hlt p hp1 hp2 h1 h2
               exact ⟨q, hq1, hq2, by
                 rw [hs2_fc_old q (lt_of_lt_of_le hq2 (hle_cur u hlt))]; exact hq3⟩
             · subst heq; rw [ite_eq_right (by omega), hs2_fh st.u le_rfl]; dsimp only [s1]
               rw [Function.update_self]; exact hbwdi p hp1 hp2 h1 h2,
           fun u hu q₁ q₂ h1 h12 h2 => by
             rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
             · rw [hbd u hlt] at h2; rw [hs2_fh u (by omega)] at h1; dsimp only [s1] at h1
               rw [Function.update_of_ne (by omega)] at h1
               have hq2_old : q₂ < st.outIdx := lt_of_lt_of_le h2 (hle_cur u hlt)
               rw [hs2_fc_old q₁ (lt_trans h12 hq2_old), hs2_fc_old q₂ hq2_old]
               exact hsort u hlt q₁ q₂ h1 h12 h2
             · subst heq; rw [ite_eq_right (by omega)] at h2
               rw [hs2_fh st.u le_rfl] at h1; dsimp only [s1] at h1
               rw [Function.update_self] at h1
               exact hsorti q₁ q₂ h1 h12 h2,
           fun u hu => by
             rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
             · rw [hbd u hlt]; exact le_trans (hle_cur u hlt) hgei
             · subst heq; rw [ite_eq_right (by omega)]⟩,
      by rw [hst, hres]
         have hmc_step : memoryCost (filterOuterStep (d, st)) s ≤ 3 + 5 * (hi - lo) := by
           unfold filterOuterStep; dsimp only
           rw [memoryCost_bind', memoryCost_write, clientState_write]
           change 1 + memoryCost _ s1 ≤ 3 + 5 * (hi - lo)
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlo_eq,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hhi_eq,
             memoryCost_bind', ← hs2_def, memoryCost_pure]
           change memoryCost (filterInnerProg (d, ⟨lo, hi, st.outIdx⟩)) s1 ≤ 5 * (hi - lo) at hmci
           omega
         dsimp only [Φ, lo, hi] at *; omega⟩
  have hInv0 : Inv d.V ⟨0, 0⟩ s₀ :=
    ⟨by dsimp only; omega, rfl, Nat.zero_le _, fun _ _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hsf : iterationSafe filterOuterStep FilterOuterStepSafe w d d.V ⟨0, 0⟩ s₀ :=
    iterationSafe_of_stepInv filterOuterStep FilterOuterStepSafe w d Inv
      (fun rem st s h => let ⟨hsf, _, hinv, _⟩ := hstep_all rem st s h; ⟨hsf, hinv⟩) hInv0
  have hv : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (iterate filterOuterStep d d.V ⟨0, 0⟩)) := by
    have aux : ∀ m st s, Inv m st s →
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (iterate filterOuterStep d m st)) := by
      intro m; induction m with
      | zero => intro _ _ _; exact validHistory_pure w _ _
      | succ m ih =>
        intro st s h; obtain ⟨_, hv_s, hinv_s, _⟩ := hstep_all m st s h
        exact validHistory_bind_step hv_s (ih _ _ hinv_s)
    exact aux d.V ⟨0, 0⟩ s₀ hInv0
  have hmc : memoryCost (iterate filterOuterStep d d.V ⟨0, 0⟩) s₀ ≤ 3 * d.V + Φ ⟨0, 0⟩ s₀ := by
    have h := memoryCost_iterate_le_potential filterOuterStep d Inv Φ 3
      (fun rem st s hi => let ⟨_, _, hinv, hcost⟩ := hstep_all rem st s hi; ⟨hinv, hcost⟩)
      d.V ⟨0, 0⟩ s₀ hInv0
    omega
  have hinv := iterate_invariant_of filterOuterStep d Inv
    (fun rem st s hi => (hstep_all rem st s hi).2.2.1) hInv0
  set s₁ := (Memory.spec 0).clientState s₀ (iterate filterOuterStep d d.V ⟨0, 0⟩) with hs₁_def
  set st₁ := (Memory.spec 0).clientResult s₀ (iterate filterOuterStep d d.V ⟨0, 0⟩) with hst₁_def
  rcases hinv with ⟨hu_e, hfr_e, hout_e, hframe_e, hmono_e, h0_e, hfwd_e, hbwd_e, hsort_e, _⟩
  have hu_eq : st₁.u = d.V := by omega
  rw [hu_eq] at hout_e hmono_e h0_e hfwd_e hbwd_e hsort_e
  have hout_E : st₁.outIdx ≤ d.E := le_trans hout_e hah_end
  have hst_all : (Memory.spec 0).clientState s₀ (filterEdgesProg d) =
      ⟨Function.update s₁.mem (d.fHead + d.V) st₁.outIdx, s₁.frontier⟩ := by
    unfold filterEdgesProg
    rw [clientState_bind, ← hs₁_def, ← hst₁_def, clientState_bind_write, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (filterEdgesProg d) = st₁.outIdx := by
    unfold filterEdgesProg
    rw [clientResult_bind, ← hs₁_def, ← hst₁_def, clientResult_bind_write, clientResult_pure]
  have hs'_fh_lt : ∀ u < d.V, (Function.update s₁.mem (d.fHead + d.V) st₁.outIdx) (d.fHead + u) =
      s₁.mem (d.fHead + u) := fun u hu => by
    rw [Function.update_of_ne (by omega)]
  have hs'_bd : ∀ u < d.V,
      (Function.update s₁.mem (d.fHead + d.V) st₁.outIdx) (d.fHead + (u + 1)) =
        (if u + 1 < d.V then s₁.mem (d.fHead + (u + 1)) else st₁.outIdx) := fun u hu => by
    split_ifs with hlt
    · rw [Function.update_of_ne (by omega)]
    · have heq : u + 1 = d.V := by omega
      rw [heq, Function.update_self]
  have hs'_fc : ∀ q < d.E, (Function.update s₁.mem (d.fHead + d.V) st₁.outIdx) (d.fChar + q) =
      s₁.mem (d.fChar + q) := fun q hq => by
    rw [Function.update_of_ne (by have := hd.fhfc; omega)]
  have hout_le_end : ∀ u < d.V,
      (if u + 1 < d.V then s₁.mem (d.fHead + (u + 1)) else st₁.outIdx) ≤ st₁.outIdx := by
    intro u hu
    have haux : ∀ k, u + 1 + k ≤ d.V →
        (if u + 1 < d.V then s₁.mem (d.fHead + (u + 1)) else st₁.outIdx) ≤
          (if u + 1 + k < d.V then s₁.mem (d.fHead + (u + 1 + k)) else st₁.outIdx) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        refine le_trans (ih (by omega)) ?_
        rw [ite_eq_left (by omega)]
        exact hmono_e (u + 1 + k) (by omega)
    simpa [Nat.add_sub_of_le (show u + 1 ≤ d.V by omega)] using haux (d.V - (u + 1)) (by omega)
  refine ⟨⟨hfit_fh.of_le (by omega), hsf⟩,
    by unfold filterEdgesProg
       refine validHistory_bind_step hv ?_; rw [← hs₁_def, ← hst₁_def]
       exact validHistory_write_bind (by omega) (hfit_fc.of_le (by omega))
         (validHistory_pure w _ _),
    by unfold filterEdgesProg
       rw [memoryCost_bind', ← hs₁_def, ← hst₁_def, memoryCost_bind', memoryCost_write,
         clientState_write, memoryCost_pure]
       dsimp only [Φ] at hmc; omega,
    by rw [hst_all]; exact hfr_e,
    by rw [hst_all, hres_all]; dsimp only; rw [Function.update_self],
    by rw [hres_all]; exact hout_E,
    fun a h1 h2 => by
      rw [hst_all]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe_e a h1 h2,
    by rw [hst_all]; dsimp only
       rcases Nat.eq_zero_or_pos d.V with hz | hpos
       · rw [hz, Function.update_self]; rw [hz, hah0] at hout_e; omega
       · rw [Function.update_of_ne (by omega)]; exact h0_e hpos,
    fun u hu => by rw [hst_all]; dsimp only; rw [hs'_fh_lt u hu, hs'_bd u hu]; exact hmono_e u hu,
    fun u hu q hq1 hq2 => by
      rw [hst_all] at hq1 hq2 ⊢; dsimp only at hq1 hq2 ⊢
      rw [hs'_fh_lt u hu] at hq1; rw [hs'_bd u hu] at hq2
      have hqE : q < d.E := lt_of_lt_of_le hq2 (le_trans (hout_le_end u hu) hout_E)
      rw [hs'_fc q hqE]
      exact hfwd_e u hu q hq1 hq2,
    fun u hu p hp1 hp2 h1 h2 => by
      rw [hst_all]; dsimp only; rw [hs'_fh_lt u hu, hs'_bd u hu]
      obtain ⟨q, hq1, hq2, hq3⟩ := hbwd_e u hu p hp1 hp2 h1 h2
      have hqE : q < d.E := lt_of_lt_of_le hq2 (le_trans (hout_le_end u hu) hout_E)
      exact ⟨q, hq1, hq2, by rw [hs'_fc q hqE]; exact hq3⟩,
    fun u hu q₁ q₂ h1 h12 h2 => by
      rw [hst_all] at h1 h2 ⊢; dsimp only at h1 h2 ⊢
      rw [hs'_fh_lt u hu] at h1; rw [hs'_bd u hu] at h2
      have hq2E : q₂ < d.E := lt_of_lt_of_le h2 (le_trans (hout_le_end u hu) hout_E)
      rw [hs'_fc q₁ (lt_trans h12 hq2E), hs'_fc q₂ hq2E]
      exact hsort_e u hu q₁ q₂ h1 h12 h2⟩

end

end Papers.arxiv_2307_01967
