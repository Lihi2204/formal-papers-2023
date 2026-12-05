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
public import Papers.arxiv_2307_01967.WordRAM.TwoStringEmitProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Write-Only `O(V + E)` Case (1) MAW Scanner (`emitCase1Prog`)

Scans all pruned edges `(v, b, z)` of non-root non-separator vertices `v` with `cls[v] = 3`
and emits `(origPos[Tlen - rep[v] - prefLen], prefLen, b)` whenever `sepFlag[z] = 0`,
`cls[z] = 2`, `depth[parent[z]] = depth[parent[v]] + 1`, and `cls[parent[z]] = 3` (`O(V + E)`
time and `O(1)` extra working space).

## Main definitions

* `Papers.arxiv_2307_01967.Case1EmitArgs`, `isCase1Edge`, `emitCase1Prog`, `Case1EmitSafe`.

## Main results

* `Papers.arxiv_2307_01967.emitCase1Prog_realizes`, `emitCase1Prog_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 3: Write-only `O(V + E)` Case (1) scanner (`emitCase1Prog`) -/

public section

/-- Eleven-word descriptor for `emitCase1Prog`: scans all edges `(v, b, z)` of non-root
non-separator nodes `v` with `cls[v] = 3` and emits `(origPos[Tlen - rep[v] - prefLen], prefLen, b)`
whenever `sepFlag[z] = 0`, `cls[z] = 2`, `depth[parent[z]] = prefLen`, and `cls[parent[z]] = 3`. -/
structure Case1EmitArgs where
  /-- Number of DAWG nodes `V` (`1 ≤ V`). -/
  V : ℕ
  /-- Concatenated string length `T'.length`. -/
  Tlen : ℕ
  /-- Base of `sepFlag[0..V)`. -/
  sepFlag : ℕ
  /-- Base of `parent[0..V)`. -/
  parent : ℕ
  /-- Base of `depth[0..V)`. -/
  depth : ℕ
  /-- Base of `rep[0..V)`. -/
  rep : ℕ
  /-- Base of `origPos[0..Tlen)` mapping `T'` positions to `concatStrings S` positions. -/
  origPos : ℕ
  /-- Base of `adjHead[0..V]`. -/
  adjHead : ℕ
  /-- Base of `adjChar[0..E)`. -/
  adjChar : ℕ
  /-- Base of `adjDst[0..E)`. -/
  adjDst : ℕ
  /-- Base of `cls[0..V)` (values in `{0, 1, 2, 3}`). -/
  cls : ℕ

/-- Faithful eleven-word encoding of `Case1EmitArgs`. -/
word_enc_structure encCase1EmitArgs : Case1EmitArgs where
  V : wordWords, Tlen : wordWords, sepFlag : wordWords, parent : wordWords,
  depth : wordWords, rep : wordWords, origPos : wordWords, adjHead : wordWords,
  adjChar : wordWords, adjDst : wordWords, cls : wordWords

/-- Registered `WordEncoding` for `Case1EmitArgs`. -/
instance : WordEncoding Case1EmitArgs := ⟨11, encCase1EmitArgs⟩

/-- Predicate selecting Case (1) edges `(v, e)` in `emitCase1Prog`. -/
@[expose] def isCase1Edge (d : Case1EmitArgs) (mem : ℕ → ℕ) (v e : ℕ) : Prop :=
  let prefLen := mem (d.depth + mem (d.parent + v)) + 1
  let z := mem (d.adjDst + e)
  let pz := mem (d.parent + z)
  1 ≤ v ∧ v < d.V ∧ mem (d.sepFlag + v) = 0 ∧ mem (d.cls + v) = 3 ∧
    mem (d.adjHead + v) ≤ e ∧ e < mem (d.adjHead + (v + 1)) ∧
    mem (d.sepFlag + z) = 0 ∧ mem (d.cls + z) = 2 ∧
    mem (d.depth + pz) = prefLen ∧ mem (d.cls + pz) = 3

end

private structure Case1InnerRun where
  lo : ℕ
  hi : ℕ
  startPos : ℕ
  prefLen : ℕ

private word_enc_structure encCase1InnerRun : Case1InnerRun where
  lo : wordWords, hi : wordWords, startPos : wordWords, prefLen : wordWords

private instance : WordEncoding Case1InnerRun := ⟨4, encCase1InnerRun⟩

private structure Case1InnerState where
  p : ℕ
  cnt : ℕ

private word_enc_structure encCase1InnerState : Case1InnerState where
  p : wordWords, cnt : wordWords

private instance : WordEncoding Case1InnerState := ⟨2, encCase1InnerState⟩

private def case1InnerStep (x : (Case1EmitArgs × Case1InnerRun) × Case1InnerState) :
    Memory.Prog Case1InnerState := do
  let d := x.1.1
  let run := x.1.2
  let st := x.2
  let z ← Memory.read (d.adjDst + st.p)
  let sfz ← Memory.read (d.sepFlag + z)
  let clsz ← Memory.read (d.cls + z)
  if sfz = 0 then
    if clsz = 2 then
      let pz ← Memory.read (d.parent + z)
      let dpz ← Memory.read (d.depth + pz)
      let clspz ← Memory.read (d.cls + pz)
      if dpz = run.prefLen then
        if clspz = 3 then
          let b ← Memory.read (d.adjChar + st.p)
          let ptr ← Memory.allocDirty 3
          Memory.write ptr run.startPos
          Memory.write (ptr + 1) run.prefLen
          Memory.write (ptr + 2) b
          pure ⟨st.p + 1, st.cnt + 1⟩
        else pure ⟨st.p + 1, st.cnt⟩
      else pure ⟨st.p + 1, st.cnt⟩
    else pure ⟨st.p + 1, st.cnt⟩
  else pure ⟨st.p + 1, st.cnt⟩

private abbrev Case1InnerStepSafe (w : ℕ)
    (x : (Case1EmitArgs × Case1InnerRun) × Case1InnerState) (s : Memory.State) : Prop :=
  let d := x.1.1
  let st := x.2
  let z := s.mem (d.adjDst + st.p)
  let pz := s.mem (d.parent + z)
  Fits w 3 ∧ Fits w (d.adjDst + st.p) ∧ Fits w (d.sepFlag + z) ∧ Fits w (d.cls + z) ∧
    Fits w (d.parent + z) ∧ Fits w (d.depth + pz) ∧ Fits w (d.cls + pz) ∧
    Fits w (d.adjChar + st.p) ∧ Fits w (s.frontier + 3) ∧
    Fits w (st.p + 1) ∧ Fits w (st.cnt + 1)

private theorem case1InnerStep_realizes :
    Realizes .exact case1InnerStep
      (appendWords (appendWords encCase1EmitArgs encCase1InnerRun) encCase1InnerState)
      encCase1InnerState Case1InnerStepSafe (fun _ _ => 0) := by
  unfold case1InnerStep
  realize
  all_goals
    rcases h with ⟨h3, had, hsf, hcz, hpz, hdp, hcp, hac, hfr, hp1, hc1⟩
    first
      | exact h3 | exact had | exact hsf | exact hcz | exact hpz | exact hdp | exact hcp
      | exact hac | exact hp1 | exact hc1 | exact h3.of_le (by omega) | exact hfr.of_le (by omega)

private theorem one_le_memoryCost_case1InnerStep
    (x : (Case1EmitArgs × Case1InnerRun) × Case1InnerState) (s : Memory.State) :
    1 ≤ memoryCost (case1InnerStep x) s := by
  unfold case1InnerStep; rw [memoryCost_bind', memoryCost_read]; omega

private def case1InnerProg (x : Case1EmitArgs × Case1InnerRun) : Memory.Prog ℕ := do
  let st ← iterate case1InnerStep x (x.2.hi - x.2.lo) ⟨x.2.lo, 0⟩
  pure st.cnt

private def Case1InnerProgSafe (w : ℕ) (x : Case1EmitArgs × Case1InnerRun)
    (s : Memory.State) : Prop :=
  x.2.lo ≤ x.2.hi ∧
    iterationSafe case1InnerStep Case1InnerStepSafe w x (x.2.hi - x.2.lo) ⟨x.2.lo, 0⟩ s

private theorem case1InnerProg_realizes :
    Realizes .exact case1InnerProg (appendWords encCase1EmitArgs encCase1InnerRun) wordWords
      Case1InnerProgSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact case1InnerProg (appendWords encCase1EmitArgs encCase1InnerRun)
      wordWords Case1InnerProgSafe
      (fun x s => iterationWork case1InnerStep (fun _ _ => 0) x
        (x.2.hi - x.2.lo) ⟨x.2.lo, 0⟩ s) := by
    unfold case1InnerProg
    realize [case1InnerStep_realizes]
    all_goals
      rcases h with ⟨h1, h2⟩
      first | exact h1 | exact h2
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le case1InnerStep one_le_memoryCost_case1InnerStep x
    (x.2.hi - x.2.lo) ⟨x.2.lo, 0⟩ s
  unfold case1InnerProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

private structure Case1OuterState where
  v : ℕ
  cnt : ℕ

private word_enc_structure encCase1OuterState : Case1OuterState where
  v : wordWords, cnt : wordWords

private instance : WordEncoding Case1OuterState := ⟨2, encCase1OuterState⟩

private def case1OuterStep (x : Case1EmitArgs × Case1OuterState) :
    Memory.Prog Case1OuterState := do
  let d := x.1
  let st := x.2
  let sf ← Memory.read (d.sepFlag + st.v)
  let cl ← Memory.read (d.cls + st.v)
  if sf = 0 then
    if cl = 3 then
      let p ← Memory.read (d.parent + st.v)
      let dp ← Memory.read (d.depth + p)
      let prefLen := dp + 1
      let rv ← Memory.read (d.rep + st.v)
      let startPos ← Memory.read (d.origPos + (d.Tlen - rv - prefLen))
      let lo ← Memory.read (d.adjHead + st.v)
      let hi ← Memory.read (d.adjHead + (st.v + 1))
      let c ← case1InnerProg (d, ⟨lo, hi, startPos, prefLen⟩)
      pure ⟨st.v + 1, st.cnt + c⟩
    else pure ⟨st.v + 1, st.cnt⟩
  else pure ⟨st.v + 1, st.cnt⟩

private abbrev Case1OuterStepSafe (w : ℕ) (x : Case1EmitArgs × Case1OuterState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let sf := s.mem (d.sepFlag + st.v)
  let cl := s.mem (d.cls + st.v)
  let p := s.mem (d.parent + st.v)
  let dp := s.mem (d.depth + p)
  let prefLen := dp + 1
  let rv := s.mem (d.rep + st.v)
  let startPos := s.mem (d.origPos + (d.Tlen - rv - prefLen))
  let lo := s.mem (d.adjHead + st.v)
  let hi := s.mem (d.adjHead + (st.v + 1))
  Fits w 3 ∧ Fits w (d.sepFlag + st.v) ∧ Fits w (d.cls + st.v) ∧ Fits w (st.v + 1) ∧
    (sf = 0 → cl = 3 →
      Fits w (d.parent + st.v) ∧ Fits w (d.depth + p) ∧ Fits w prefLen ∧
      Fits w (d.rep + st.v) ∧ rv + prefLen ≤ d.Tlen ∧
      Fits w (d.origPos + (d.Tlen - rv - prefLen)) ∧ Fits w (d.adjHead + (st.v + 1)) ∧
      Case1InnerProgSafe w (d, ⟨lo, hi, startPos, prefLen⟩) s ∧
      Fits w (st.cnt + (Memory.spec 0).clientResult s
        (case1InnerProg (d, ⟨lo, hi, startPos, prefLen⟩))))

private theorem case1OuterStep_realizes :
    Realizes .exact case1OuterStep (appendWords encCase1EmitArgs encCase1OuterState)
      encCase1OuterState Case1OuterStepSafe (fun _ _ => 0) := by
  unfold case1OuterStep
  realize [case1InnerProg_realizes]
  all_goals
    rcases h with ⟨h3, hsf, hcl, hv1, hcond⟩
    first
      | exact h3 | exact hsf | exact hcl | exact hv1
      | (have hc := hcond (by assumption) (by assumption)
         rcases hc with ⟨hp, hdp, hpl, hrp, hle, hop, hah, hin, hcnt⟩
         first
           | exact hp | exact hdp | exact hpl | exact hrp | exact hop | exact hah | exact hin
           | exact hcnt | exact hah.of_le (by omega) | omega)

private theorem one_le_memoryCost_case1OuterStep (x : Case1EmitArgs × Case1OuterState)
    (s : Memory.State) : 1 ≤ memoryCost (case1OuterStep x) s := by
  unfold case1OuterStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(V + E)` write-only Case (1) emitter scanning `v = 1 .. V - 1`. -/
def emitCase1Prog (d : Case1EmitArgs) : Memory.Prog ℕ := do
  let st ← iterate case1OuterStep d (d.V - 1) ⟨1, 0⟩
  pure st.cnt

/-- Safety precondition for `emitCase1Prog`. -/
def Case1EmitSafe (w : ℕ) (d : Case1EmitArgs) (s : Memory.State) : Prop :=
  1 ≤ d.V ∧ Fits w 1 ∧ iterationSafe case1OuterStep Case1OuterStepSafe w d (d.V - 1) ⟨1, 0⟩ s

/-- `realize` certificate for `emitCase1Prog` (`Realizes .exact`, zero local work). -/
theorem emitCase1Prog_realizes :
    Realizes .exact emitCase1Prog encCase1EmitArgs wordWords Case1EmitSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact emitCase1Prog encCase1EmitArgs wordWords Case1EmitSafe
      (fun d s => iterationWork case1OuterStep (fun _ _ => 0) d (d.V - 1) ⟨1, 0⟩ s) := by
    unfold emitCase1Prog
    realize [case1OuterStep_realizes]
    all_goals
      rcases h with ⟨h1, h2, h3⟩
      first | exact h1 | exact h2 | exact h3
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le case1OuterStep one_le_memoryCost_case1OuterStep d
    (d.V - 1) ⟨1, 0⟩ s
  unfold emitCase1Prog
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- **Complete Specification of `emitCase1Prog`**:
Emits `(origPos[Tlen - rep[v] - prefLen], prefLen, adjChar[e])` in `≤ 9 * V + 11 * E` memory
operations (strictly `O(1)` working space beyond `s₀.frontier`), with an exact order-preserving
bijection onto all pairs `(v, e)` satisfying `isCase1Edge d s₀.mem v e`. -/
theorem emitCase1Prog_spec {w E : ℕ} (d : Case1EmitArgs) {s₀ : Memory.State}
    (hV : 1 ≤ d.V)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier)
    (hfr_par : d.parent + d.V ≤ s₀.frontier)
    (hfr_dep : d.depth + d.V ≤ s₀.frontier)
    (hfr_rep : d.rep + d.V ≤ s₀.frontier)
    (hfr_op : d.origPos + d.Tlen ≤ s₀.frontier)
    (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + E ≤ s₀.frontier)
    (hfr_ad : d.adjDst + E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hpar_lt : ∀ v < d.V, s₀.mem (d.parent + v) < d.V)
    (hadj_lt : ∀ e < E, s₀.mem (d.adjDst + e) < d.V)
    (hah_mono : ∀ v < d.V, s₀.mem (d.adjHead + v) ≤ s₀.mem (d.adjHead + (v + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) ≤ E)
    (hpref_bd : ∀ v, 1 ≤ v → v < d.V → s₀.mem (d.sepFlag + v) = 0 →
      s₀.mem (d.rep + v) + (s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1) ≤ d.Tlen)
    (hfit_sf : Fits w (d.sepFlag + d.V))
    (hfit_par : Fits w (d.parent + d.V))
    (hfit_dep : Fits w (d.depth + d.V))
    (hfit_rep : Fits w (d.rep + d.V))
    (hfit_op : Fits w (d.origPos + d.Tlen))
    (hfit_ah : Fits w (d.adjHead + (d.V + 1)))
    (hfit_ac : Fits w (d.adjChar + E))
    (hfit_ad : Fits w (d.adjDst + E))
    (hfit_cls : Fits w (d.cls + d.V))
    (hfit_vals : ∀ e < E, Fits w (s₀.mem (d.adjChar + e)))
    (hfit_opv : ∀ p < d.Tlen, Fits w (s₀.mem (d.origPos + p)))
    (hfit_T : Fits w d.Tlen)
    (hfit_out : Fits w (s₀.frontier + 3 * E + 3))
    (hfit3 : Fits w 3) :
    let s' := (Memory.spec 0).clientState s₀ (emitCase1Prog d)
    let cnt := (Memory.spec 0).clientResult s₀ (emitCase1Prog d)
    Case1EmitSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (emitCase1Prog d)) ∧
      memoryCost (emitCase1Prog d) s₀ ≤ 9 * d.V + 11 * E ∧
      cnt ≤ E ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      (∀ t < cnt, ∃ v e, isCase1Edge d s₀.mem v e ∧
        let prefLen := s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1
        s'.mem (s₀.frontier + 3 * t) =
          s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
        s'.mem (s₀.frontier + 3 * t + 1) = prefLen ∧
        s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.adjChar + e)) ∧
      (∀ v e, isCase1Edge d s₀.mem v e →
        ∃ t < cnt,
          let prefLen := s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1
          s'.mem (s₀.frontier + 3 * t) =
            s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
          s'.mem (s₀.frontier + 3 * t + 1) = prefLen ∧
          s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.adjChar + e)) ∧
      (∃ idxOf : ℕ → ℕ × ℕ,
        (∀ t < cnt, isCase1Edge d s₀.mem (idxOf t).1 (idxOf t).2 ∧
          let v := (idxOf t).1; let e := (idxOf t).2
          let prefLen := s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1
          s'.mem (s₀.frontier + 3 * t) =
            s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
          s'.mem (s₀.frontier + 3 * t + 1) = prefLen ∧
          s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.adjChar + e)) ∧
        (∀ t₁ t₂, t₁ < t₂ → t₂ < cnt →
          (idxOf t₁).1 < (idxOf t₂).1 ∨
          ((idxOf t₁).1 = (idxOf t₂).1 ∧ (idxOf t₁).2 < (idxOf t₂).2)) ∧
        (∀ v e, isCase1Edge d s₀.mem v e → ∃ t < cnt, idxOf t = (v, e))) := by
  have hah_le : ∀ v ≤ d.V, s₀.mem (d.adjHead + v) ≤ E := by
    intro v hv
    have aux : ∀ k, v + k ≤ d.V → s₀.mem (d.adjHead + v) ≤ s₀.mem (d.adjHead + (v + k)) := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro h; exact le_trans (ih (by omega)) (hah_mono (v + k) (by omega))
    exact le_trans (by simpa [Nat.add_sub_of_le hv] using aux (d.V - v) (by omega)) hah_end
  -- Inner loop specification for a single qualifying vertex `v`
  have hinner : ∀ (v : ℕ), 1 ≤ v → v < d.V →
      s₀.mem (d.sepFlag + v) = 0 → s₀.mem (d.cls + v) = 3 →
      ∀ (s : Memory.State), s₀.frontier ≤ s.frontier →
      s.frontier + 3 * (s₀.mem (d.adjHead + (v + 1)) - s₀.mem (d.adjHead + v)) ≤
        s₀.frontier + 3 * E →
      (∀ a < s₀.frontier, s.mem a = s₀.mem a) →
      let p := s₀.mem (d.parent + v)
      let prefLen := s₀.mem (d.depth + p) + 1
      let startPos := s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen))
      let lo := s₀.mem (d.adjHead + v)
      let hi := s₀.mem (d.adjHead + (v + 1))
      let run : Case1InnerRun := ⟨lo, hi, startPos, prefLen⟩
      let s' := (Memory.spec 0).clientState s (case1InnerProg (d, run))
      let c := (Memory.spec 0).clientResult s (case1InnerProg (d, run))
      Case1InnerProgSafe w (d, run) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (case1InnerProg (d, run))) ∧
        memoryCost (case1InnerProg (d, run)) s ≤ 11 * (hi - lo) ∧
        c ≤ hi - lo ∧
        s'.frontier = s.frontier + 3 * c ∧
        (∀ a < s.frontier, s'.mem a = s.mem a) ∧
        (∃ edgeOf : ℕ → ℕ,
          (∀ t < c, isCase1Edge d s₀.mem v (edgeOf t) ∧
            s'.mem (s.frontier + 3 * t) = startPos ∧
            s'.mem (s.frontier + 3 * t + 1) = prefLen ∧
            s'.mem (s.frontier + 3 * t + 2) = s₀.mem (d.adjChar + edgeOf t)) ∧
          (∀ t₁ t₂, t₁ < t₂ → t₂ < c → edgeOf t₁ < edgeOf t₂) ∧
          (∀ e, isCase1Edge d s₀.mem v e → ∃ t < c, edgeOf t = e)) := by
    intro v hv1 hv_lt hsfv hclv s hsfr_ge hsfr_le hframe
    dsimp only
    set p := s₀.mem (d.parent + v)
    set prefLen := s₀.mem (d.depth + p) + 1
    set startPos := s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen))
    set lo := s₀.mem (d.adjHead + v)
    set hi := s₀.mem (d.adjHead + (v + 1))
    set run : Case1InnerRun := ⟨lo, hi, startPos, prefLen⟩
    have hlo_hi : lo ≤ hi := hah_mono v hv_lt
    have hhi_E : hi ≤ E := hah_le (v + 1) (by omega)
    have hpref_le : s₀.mem (d.rep + v) + prefLen ≤ d.Tlen := hpref_bd v hv1 hv_lt hsfv
    have hfit_sp : Fits w startPos := hfit_opv _ (by omega)
    have hfit_pl : Fits w prefLen := hfit_T.of_le (by omega)
    let Inv : ℕ → Case1InnerState → Memory.State → Prop := fun k st s_k =>
      st.p = lo + k ∧ st.cnt ≤ k ∧ k ≤ hi - lo ∧
      s_k.frontier = s.frontier + 3 * st.cnt ∧
      (∀ a < s.frontier, s_k.mem a = s.mem a) ∧
      ∃ edgeOf : ℕ → ℕ,
        (∀ t < st.cnt, lo ≤ edgeOf t ∧ edgeOf t < lo + k ∧ isCase1Edge d s₀.mem v (edgeOf t) ∧
          s_k.mem (s.frontier + 3 * t) = startPos ∧
          s_k.mem (s.frontier + 3 * t + 1) = prefLen ∧
          s_k.mem (s.frontier + 3 * t + 2) = s₀.mem (d.adjChar + edgeOf t)) ∧
        (∀ t₁ t₂, t₁ < t₂ → t₂ < st.cnt → edgeOf t₁ < edgeOf t₂) ∧
        (∀ e, lo ≤ e → e < lo + k → isCase1Edge d s₀.mem v e → ∃ t < st.cnt, edgeOf t = e)
    have hstep : ∀ k < hi - lo, ∀ st s_k, Inv k st s_k →
        Case1InnerStepSafe w ((d, run), st) s_k ∧
        (Memory.spec w).ValidHistory s_k
          ((Memory.spec w).clientHistory s_k (case1InnerStep ((d, run), st))) ∧
        memoryCost (case1InnerStep ((d, run), st)) s_k ≤ 11 ∧
        Inv (k + 1) ((Memory.spec 0).clientResult s_k (case1InnerStep ((d, run), st)))
          ((Memory.spec 0).clientState s_k (case1InnerStep ((d, run), st))) := by
      intro k hk st s_k ⟨hp_eq, hcnt_le, _, hk_fr, hk_frame, edgeOf, hfwd, hmono_e, hbwd⟩
      have hread : ∀ a < s₀.frontier, s_k.mem a = s₀.mem a := fun a ha =>
        (hk_frame a (by omega)).trans (hframe a ha)
      have he_lt : lo + k < E := by omega
      set z := s₀.mem (d.adjDst + (lo + k))
      have hz_lt : z < d.V := hadj_lt (lo + k) he_lt
      set pz := s₀.mem (d.parent + z)
      have hpz_lt : pz < d.V := hpar_lt z hz_lt
      have hz_m : s_k.mem (d.adjDst + st.p) = z := by rw [hp_eq]; exact hread _ (by omega)
      have hsfz_m : s_k.mem (d.sepFlag + z) = s₀.mem (d.sepFlag + z) := hread _ (by omega)
      have hcz_m : s_k.mem (d.cls + z) = s₀.mem (d.cls + z) := hread _ (by omega)
      have hpz_m : s_k.mem (d.parent + z) = pz := hread _ (by omega)
      have hdpz_m : s_k.mem (d.depth + pz) = s₀.mem (d.depth + pz) := hread _ (by omega)
      have hcpz_m : s_k.mem (d.cls + pz) = s₀.mem (d.cls + pz) := hread _ (by omega)
      have hb_m : s_k.mem (d.adjChar + st.p) = s₀.mem (d.adjChar + (lo + k)) := by
        rw [hp_eq]; exact hread _ (by omega)
      have hsafe : Case1InnerStepSafe w ((d, run), st) s_k := by
        dsimp only [Case1InnerStepSafe]; rw [hz_m, hpz_m]
        exact ⟨hfit3, hfit_ad.of_le (by omega), hfit_sf.of_le (by omega), hfit_cls.of_le (by omega),
          hfit_par.of_le (by omega), hfit_dep.of_le (by omega), hfit_cls.of_le (by omega),
          hfit_ac.of_le (by omega), hfit_out.of_le (by omega), hfit_ad.of_le (by omega),
          hfit_ad.of_le (by omega)⟩
      have hskip : ¬ isCase1Edge d s₀.mem v (lo + k) →
          Inv (k + 1) ⟨st.p + 1, st.cnt⟩ s_k := fun hnot =>
        ⟨by dsimp only; omega, by dsimp only; omega, by omega, hk_fr, hk_frame, edgeOf,
          fun t ht => let ⟨h1, h2, h3⟩ := hfwd t ht; ⟨h1, by omega, h3⟩, hmono_e,
          fun e he1 he2 he3 => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show e < (lo + k) + 1 by omega) with hlt | rfl
            · exact hbwd e he1 hlt he3
            · exact absurd he3 hnot⟩
      by_cases h1 : s₀.mem (d.sepFlag + z) = 0
      · by_cases h2 : s₀.mem (d.cls + z) = 2
        · by_cases h3 : s₀.mem (d.depth + pz) = prefLen
          · by_cases h4 : s₀.mem (d.cls + pz) = 3
            · have his_e : isCase1Edge d s₀.mem v (lo + k) :=
                ⟨hv1, hv_lt, hsfv, hclv, by omega, by omega, h1, h2, h3, h4⟩
              set b := s₀.mem (d.adjChar + (lo + k))
              have hst : (Memory.spec 0).clientState s_k (case1InnerStep ((d, run), st)) =
                  ⟨Function.update (Function.update (Function.update s_k.mem s_k.frontier startPos)
                    (s_k.frontier + 1) prefLen) (s_k.frontier + 2) b, s_k.frontier + 3⟩ := by
                unfold case1InnerStep; dsimp only [run]
                rw [clientState_bind_read, hz_m, clientState_bind_read, hsfz_m,
                  clientState_bind_read, hcz_m, ite_eq_left h1, ite_eq_left h2,
                  clientState_bind_read, hpz_m, clientState_bind_read, hdpz_m,
                  clientState_bind_read, hcpz_m, ite_eq_left h3, ite_eq_left h4,
                  clientState_bind_read, hb_m, clientState_bind, clientState_allocDirty,
                  clientResult_allocDirty, clientState_bind_write, clientState_bind_write,
                  clientState_bind_write, clientState_pure]
              have hres : (Memory.spec 0).clientResult s_k (case1InnerStep ((d, run), st)) =
                  ⟨st.p + 1, st.cnt + 1⟩ := by
                unfold case1InnerStep; dsimp only [run]
                rw [clientResult_bind_read, hz_m, clientResult_bind_read, hsfz_m,
                  clientResult_bind_read, hcz_m, ite_eq_left h1, ite_eq_left h2,
                  clientResult_bind_read, hpz_m, clientResult_bind_read, hdpz_m,
                  clientResult_bind_read, hcpz_m, ite_eq_left h3, ite_eq_left h4,
                  clientResult_bind_read, hb_m, clientResult_bind, clientState_allocDirty,
                  clientResult_allocDirty, clientResult_bind_write, clientResult_bind_write,
                  clientResult_bind_write, clientResult_pure]
              refine ⟨hsafe,
                by unfold case1InnerStep; dsimp only [run]
                   refine validHistory_read_bind (by omega) ?_; rw [hz_m]
                   refine validHistory_read_bind (by omega) ?_; rw [hsfz_m]
                   refine validHistory_read_bind (by omega) ?_
                   rw [hcz_m, ite_eq_left h1, ite_eq_left h2]
                   refine validHistory_read_bind (by omega) ?_; rw [hpz_m]
                   refine validHistory_read_bind (by omega) ?_; rw [hdpz_m]
                   refine validHistory_read_bind (by omega) ?_
                   rw [hcpz_m, ite_eq_left h3, ite_eq_left h4]
                   refine validHistory_read_bind (by omega) ?_; rw [hb_m]
                   refine validHistory_allocDirty_bind (hfit_out.of_le (by omega)) ?_
                   refine validHistory_write_bind (by dsimp only; omega) hfit_sp ?_
                   refine validHistory_write_bind (by dsimp only; omega) hfit_pl ?_
                   exact validHistory_write_bind (by dsimp only; omega) (hfit_vals _ he_lt)
                     (validHistory_pure w _ _),
                by unfold case1InnerStep; dsimp only [run]
                   rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsfz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcz_m,
                     ite_eq_left h1, ite_eq_left h2,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdpz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcpz_m,
                     ite_eq_left h3, ite_eq_left h4,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_m,
                     memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
                     clientState_allocDirty, memoryCost_bind', memoryCost_write, clientState_write,
                     memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
                     memoryCost_write, memoryCost_pure],
                by rw [hst, hres]; dsimp only [Inv]
                   refine ⟨by omega, by omega, by omega, by omega, fun a ha => ?_,
                     fun t => if t = st.cnt then lo + k else edgeOf t,
                     fun t ht => ?_, fun t₁ t₂ h12 h2 => ?_, fun e he1 he2 he3 => ?_⟩
                   · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                       Function.update_of_ne (by omega)]
                     exact hk_frame a ha
                   · dsimp only
                     rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
                     · rw [ite_eq_right (by omega)]
                       obtain ⟨ha, hb, hc, hd1, hd2, hd3⟩ := hfwd t hlt
                       refine ⟨ha, by omega, hc, ?_, ?_, ?_⟩
                       · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                           Function.update_of_ne (by omega)]; exact hd1
                       · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                           Function.update_of_ne (by omega)]; exact hd2
                       · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                           Function.update_of_ne (by omega)]; exact hd3
                     · rw [ite_eq_left rfl]
                       refine ⟨by omega, by omega, his_e,
                         by rw [← hk_fr, Function.update_of_ne (by omega),
                             Function.update_of_ne (by omega), Function.update_self],
                         by rw [← hk_fr, Function.update_of_ne (by omega), Function.update_self],
                         by rw [← hk_fr, Function.update_self]⟩
                   · dsimp only
                     rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
                     · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                       exact hmono_e t₁ t₂ h12 hlt
                     · rw [ite_eq_right (by omega), ite_eq_left rfl]
                       exact (hfwd t₁ h12).2.1
                   · rcases Nat.lt_succ_iff_lt_or_eq.mp (show e < (lo + k) + 1 by omega) with
                       hlt | rfl
                     · obtain ⟨t, ht, hteq⟩ := hbwd e he1 hlt he3
                       exact ⟨t, by omega, by dsimp only; rw [ite_eq_right (by omega)]; exact hteq⟩
                     · exact ⟨st.cnt, Nat.lt_succ_self _, by dsimp only; rw [ite_eq_left rfl]⟩⟩
            · refine ⟨hsafe,
                by unfold case1InnerStep; dsimp only [run]
                   refine validHistory_read_bind (by omega) ?_; rw [hz_m]
                   refine validHistory_read_bind (by omega) ?_; rw [hsfz_m]
                   refine validHistory_read_bind (by omega) ?_
                   rw [hcz_m, ite_eq_left h1, ite_eq_left h2]
                   refine validHistory_read_bind (by omega) ?_; rw [hpz_m]
                   refine validHistory_read_bind (by omega) ?_; rw [hdpz_m]
                   refine validHistory_read_bind (by omega) ?_
                   rw [hcpz_m, ite_eq_left h3, ite_eq_right h4]; exact validHistory_pure w _ _,
                by unfold case1InnerStep; dsimp only [run]
                   rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsfz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcz_m,
                     ite_eq_left h1, ite_eq_left h2,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdpz_m,
                     memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcpz_m,
                     ite_eq_left h3, ite_eq_right h4, memoryCost_pure]; omega,
                by have hst :
                       (Memory.spec 0).clientState s_k (case1InnerStep ((d, run), st)) = s_k := by
                     unfold case1InnerStep; dsimp only [run]
                     rw [clientState_bind_read, hz_m, clientState_bind_read, hsfz_m,
                       clientState_bind_read, hcz_m, ite_eq_left h1, ite_eq_left h2,
                       clientState_bind_read, hpz_m, clientState_bind_read, hdpz_m,
                       clientState_bind_read, hcpz_m, ite_eq_left h3, ite_eq_right h4,
                       clientState_pure]
                   have hres : (Memory.spec 0).clientResult s_k (case1InnerStep ((d, run), st)) =
                       ⟨st.p + 1, st.cnt⟩ := by
                     unfold case1InnerStep; dsimp only [run]
                     rw [clientResult_bind_read, hz_m, clientResult_bind_read, hsfz_m,
                       clientResult_bind_read, hcz_m, ite_eq_left h1, ite_eq_left h2,
                       clientResult_bind_read, hpz_m, clientResult_bind_read, hdpz_m,
                       clientResult_bind_read, hcpz_m, ite_eq_left h3, ite_eq_right h4,
                       clientResult_pure]
                   rw [hst, hres]; exact hskip (fun h => h4 h.2.2.2.2.2.2.2.2.2)⟩
          · refine ⟨hsafe,
              by unfold case1InnerStep; dsimp only [run]
                 refine validHistory_read_bind (by omega) ?_; rw [hz_m]
                 refine validHistory_read_bind (by omega) ?_; rw [hsfz_m]
                 refine validHistory_read_bind (by omega) ?_
                 rw [hcz_m, ite_eq_left h1, ite_eq_left h2]
                 refine validHistory_read_bind (by omega) ?_; rw [hpz_m]
                 refine validHistory_read_bind (by omega) ?_; rw [hdpz_m]
                 refine validHistory_read_bind (by omega) ?_
                 rw [hcpz_m, ite_eq_right h3]; exact validHistory_pure w _ _,
              by unfold case1InnerStep; dsimp only [run]
                 rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hz_m,
                   memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsfz_m,
                   memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcz_m,
                   ite_eq_left h1, ite_eq_left h2,
                   memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpz_m,
                   memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdpz_m,
                   memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcpz_m,
                   ite_eq_right h3, memoryCost_pure]; omega,
              by have hst :
                     (Memory.spec 0).clientState s_k (case1InnerStep ((d, run), st)) = s_k := by
                   unfold case1InnerStep; dsimp only [run]
                   rw [clientState_bind_read, hz_m, clientState_bind_read, hsfz_m,
                     clientState_bind_read, hcz_m, ite_eq_left h1, ite_eq_left h2,
                     clientState_bind_read, hpz_m, clientState_bind_read, hdpz_m,
                     clientState_bind_read, hcpz_m, ite_eq_right h3, clientState_pure]
                 have hres : (Memory.spec 0).clientResult s_k (case1InnerStep ((d, run), st)) =
                     ⟨st.p + 1, st.cnt⟩ := by
                   unfold case1InnerStep; dsimp only [run]
                   rw [clientResult_bind_read, hz_m, clientResult_bind_read, hsfz_m,
                     clientResult_bind_read, hcz_m, ite_eq_left h1, ite_eq_left h2,
                     clientResult_bind_read, hpz_m, clientResult_bind_read, hdpz_m,
                     clientResult_bind_read, hcpz_m, ite_eq_right h3, clientResult_pure]
                 rw [hst, hres]; exact hskip (fun h => h3 h.2.2.2.2.2.2.2.2.1)⟩
        · refine ⟨hsafe,
            by unfold case1InnerStep; dsimp only [run]
               refine validHistory_read_bind (by omega) ?_; rw [hz_m]
               refine validHistory_read_bind (by omega) ?_; rw [hsfz_m]
               refine validHistory_read_bind (by omega) ?_
               rw [hcz_m, ite_eq_left h1, ite_eq_right h2]; exact validHistory_pure w _ _,
            by unfold case1InnerStep; dsimp only [run]
               rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hz_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsfz_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcz_m,
                 ite_eq_left h1, ite_eq_right h2, memoryCost_pure]; omega,
            by have hst :
                   (Memory.spec 0).clientState s_k (case1InnerStep ((d, run), st)) = s_k := by
                 unfold case1InnerStep; dsimp only [run]
                 rw [clientState_bind_read, hz_m, clientState_bind_read, hsfz_m,
                   clientState_bind_read, hcz_m, ite_eq_left h1, ite_eq_right h2, clientState_pure]
               have hres : (Memory.spec 0).clientResult s_k (case1InnerStep ((d, run), st)) =
                   ⟨st.p + 1, st.cnt⟩ := by
                 unfold case1InnerStep; dsimp only [run]
                 rw [clientResult_bind_read, hz_m, clientResult_bind_read, hsfz_m,
                   clientResult_bind_read, hcz_m, ite_eq_left h1, ite_eq_right h2,
                   clientResult_pure]
               rw [hst, hres]; exact hskip (fun h => h2 h.2.2.2.2.2.2.2.1)⟩
      · refine ⟨hsafe,
          by unfold case1InnerStep; dsimp only [run]
             refine validHistory_read_bind (by omega) ?_; rw [hz_m]
             refine validHistory_read_bind (by omega) ?_; rw [hsfz_m]
             refine validHistory_read_bind (by omega) ?_
             rw [hcz_m, ite_eq_right h1]; exact validHistory_pure w _ _,
          by unfold case1InnerStep; dsimp only [run]
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hz_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsfz_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcz_m,
               ite_eq_right h1, memoryCost_pure]; omega,
          by have hst : (Memory.spec 0).clientState s_k (case1InnerStep ((d, run), st)) = s_k := by
               unfold case1InnerStep; dsimp only [run]
               rw [clientState_bind_read, hz_m, clientState_bind_read, hsfz_m,
                 clientState_bind_read, hcz_m, ite_eq_right h1, clientState_pure]
             have hres : (Memory.spec 0).clientResult s_k (case1InnerStep ((d, run), st)) =
                 ⟨st.p + 1, st.cnt⟩ := by
               unfold case1InnerStep; dsimp only [run]
               rw [clientResult_bind_read, hz_m, clientResult_bind_read, hsfz_m,
                 clientResult_bind_read, hcz_m, ite_eq_right h1, clientResult_pure]
             rw [hst, hres]; exact hskip (fun h => h1 h.2.2.2.2.2.2.1)⟩
    have hloop : ∀ m k, k + m ≤ hi - lo → ∀ st s_k, Inv k st s_k →
        iterationSafe case1InnerStep Case1InnerStepSafe w (d, run) m st s_k ∧
        (Memory.spec w).ValidHistory s_k
          ((Memory.spec w).clientHistory s_k (iterate case1InnerStep (d, run) m st)) ∧
        memoryCost (iterate case1InnerStep (d, run) m st) s_k ≤ 11 * m ∧
        Inv (k + m) ((Memory.spec 0).clientResult s_k (iterate case1InnerStep (d, run) m st))
          ((Memory.spec 0).clientState s_k (iterate case1InnerStep (d, run) m st)) := by
      intro m; induction m with
      | zero =>
        intro k _ st s_k hi'
        exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
          by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]
             exact hi'⟩
      | succ m ih =>
        intro k hkm st s_k hi'
        obtain ⟨hs1, hv1, hc1, hi1⟩ := hstep k (by omega) st s_k hi'
        obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (k + 1) (by omega) _ _ hi1
        refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
          by dsimp only [iterate]; rw [memoryCost_bind']; omega,
          by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
               show k + (m + 1) = k + 1 + m by omega]; exact hi2⟩
    obtain ⟨hsf, hv, hmc, _, hcnt_e, _, hfr_e, hframe_e, edgeOf, hfwd_e, hmono_e, hbwd_e⟩ :=
      hloop (hi - lo) 0 (by omega) ⟨lo, 0⟩ s
        ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega, fun _ _ => rfl,
          fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h1 h2 _ => by omega⟩
    rw [Nat.zero_add, Nat.add_sub_of_le hlo_hi] at hfwd_e hbwd_e
    rw [Nat.zero_add] at hcnt_e
    have hst_all : (Memory.spec 0).clientState s (case1InnerProg (d, run)) =
        (Memory.spec 0).clientState s (iterate case1InnerStep (d, run) (hi - lo) ⟨lo, 0⟩) := by
      unfold case1InnerProg; rw [clientState_bind, clientState_pure]
    have hres_all : (Memory.spec 0).clientResult s (case1InnerProg (d, run)) =
        ((Memory.spec 0).clientResult s
          (iterate case1InnerStep (d, run) (hi - lo) ⟨lo, 0⟩)).cnt := by
      unfold case1InnerProg; rw [clientResult_bind, clientResult_pure]
    refine ⟨⟨hlo_hi, hsf⟩,
      by unfold case1InnerProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
      by unfold case1InnerProg; rw [memoryCost_bind', memoryCost_pure]; omega,
      by rw [hres_all]; exact hcnt_e,
      by rw [hst_all, hres_all]; exact hfr_e,
      fun a ha => by rw [hst_all]; exact hframe_e a ha,
      edgeOf,
      fun t ht => by
        rw [hst_all]; rw [hres_all] at ht
        obtain ⟨_, _, h1, h2, h3, h4⟩ := hfwd_e t ht; exact ⟨h1, h2, h3, h4⟩,
      fun t₁ t₂ h12 h2 => by rw [hres_all] at h2; exact hmono_e t₁ t₂ h12 h2,
      fun e he => by
        rw [hres_all]; exact hbwd_e e he.2.2.2.2.1 he.2.2.2.2.2.1 he⟩
  -- Outer loop with potential `Φ st = 11 * (s₀.mem (d.adjHead + d.V) - s₀.mem (d.adjHead + st.v))`
  let InvO : ℕ → Case1OuterState → Memory.State → Prop := fun rem st s =>
    st.v + rem = d.V ∧ 1 ≤ st.v ∧
    st.cnt ≤ s₀.mem (d.adjHead + st.v) ∧
    s.frontier = s₀.frontier + 3 * st.cnt ∧
    (∀ a < s₀.frontier, s.mem a = s₀.mem a) ∧
    ∃ idxOf : ℕ → ℕ × ℕ,
      (∀ t < st.cnt, (idxOf t).1 < st.v ∧ isCase1Edge d s₀.mem (idxOf t).1 (idxOf t).2 ∧
        let v := (idxOf t).1; let e := (idxOf t).2
        let prefLen := s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1
        s.mem (s₀.frontier + 3 * t) =
          s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
        s.mem (s₀.frontier + 3 * t + 1) = prefLen ∧
        s.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.adjChar + e)) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < st.cnt →
        (idxOf t₁).1 < (idxOf t₂).1 ∨
        ((idxOf t₁).1 = (idxOf t₂).1 ∧ (idxOf t₁).2 < (idxOf t₂).2)) ∧
      (∀ v e, v < st.v → isCase1Edge d s₀.mem v e → ∃ t < st.cnt, idxOf t = (v, e))
  let Φ : Case1OuterState → Memory.State → ℕ := fun st _ =>
    11 * (s₀.mem (d.adjHead + d.V) - s₀.mem (d.adjHead + st.v))
  have hstepO : ∀ rem st s, InvO (rem + 1) st s →
      Case1OuterStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (case1OuterStep (d, st))) ∧
      InvO rem ((Memory.spec 0).clientResult s (case1OuterStep (d, st)))
        ((Memory.spec 0).clientState s (case1OuterStep (d, st))) ∧
      memoryCost (case1OuterStep (d, st)) s +
        Φ ((Memory.spec 0).clientResult s (case1OuterStep (d, st)))
          ((Memory.spec 0).clientState s (case1OuterStep (d, st))) ≤ 9 + Φ st s := by
    intro rem st s ⟨hsum, hv1, hcnt_le, hsfr, hframe, idxOf, hfwd, hmono_i, hbwd⟩
    have hv_lt : st.v < d.V := by omega
    have hsf_m : s.mem (d.sepFlag + st.v) = s₀.mem (d.sepFlag + st.v) := hframe _ (by omega)
    have hcl_m : s.mem (d.cls + st.v) = s₀.mem (d.cls + st.v) := hframe _ (by omega)
    have hlo_hi : s₀.mem (d.adjHead + st.v) ≤ s₀.mem (d.adjHead + (st.v + 1)) := hah_mono st.v hv_lt
    have hhi_end : s₀.mem (d.adjHead + (st.v + 1)) ≤ s₀.mem (d.adjHead + d.V) := by
      have aux : ∀ k, (st.v + 1) + k ≤ d.V →
          s₀.mem (d.adjHead + (st.v + 1)) ≤ s₀.mem (d.adjHead + ((st.v + 1) + k)) := by
        intro k; induction k with
        | zero => intro _; exact le_rfl
        | succ k ih => intro h; exact le_trans (ih (by omega)) (hah_mono _ (by omega))
      simpa [Nat.add_sub_of_le (show st.v + 1 ≤ d.V by omega)] using
        aux (d.V - (st.v + 1)) (by omega)
    have hskipO : (∀ e, ¬ isCase1Edge d s₀.mem st.v e) → InvO rem ⟨st.v + 1, st.cnt⟩ s :=
      fun hnone => ⟨by dsimp only; omega, by dsimp only; omega, le_trans hcnt_le hlo_hi, hsfr,
        hframe, idxOf,
        fun t ht => let ⟨h1, h2⟩ := hfwd t ht; ⟨by dsimp only; omega, h2⟩, hmono_i,
        fun v e hv he => by
          dsimp only at hv
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact hbwd v e hlt he
          · exact absurd he (hnone e)⟩
    by_cases h1 : s₀.mem (d.sepFlag + st.v) = 0
    · by_cases h2 : s₀.mem (d.cls + st.v) = 3
      · set p := s₀.mem (d.parent + st.v)
        have hp_lt : p < d.V := hpar_lt st.v hv_lt
        set prefLen := s₀.mem (d.depth + p) + 1
        have hpref_le : s₀.mem (d.rep + st.v) + prefLen ≤ d.Tlen := hpref_bd st.v hv1 hv_lt h1
        set startPos := s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + st.v) - prefLen))
        set lo := s₀.mem (d.adjHead + st.v)
        set hi := s₀.mem (d.adjHead + (st.v + 1))
        set run : Case1InnerRun := ⟨lo, hi, startPos, prefLen⟩
        have hp_m : s.mem (d.parent + st.v) = p := hframe _ (by omega)
        have hdp_m : s.mem (d.depth + p) = s₀.mem (d.depth + p) := hframe _ (by omega)
        have hrep_m : s.mem (d.rep + st.v) = s₀.mem (d.rep + st.v) := hframe _ (by omega)
        have hop_m : s.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + st.v) - prefLen)) = startPos :=
          hframe _ (by omega)
        have hlo_m : s.mem (d.adjHead + st.v) = lo := hframe _ (by omega)
        have hhi_m : s.mem (d.adjHead + (st.v + 1)) = hi := hframe _ (by omega)
        obtain ⟨hsfi, hvi, hmci, hci_le, hfri, hframei, edgeOf, hfwdi, hmonoi, hbwdi⟩ :=
          hinner st.v hv1 hv_lt h1 h2 s (by omega) (by have := hah_end; omega) hframe
        set s' := (Memory.spec 0).clientState s (case1InnerProg (d, run)) with hs'_def
        set c := (Memory.spec 0).clientResult s (case1InnerProg (d, run)) with hc_def
        have hst : (Memory.spec 0).clientState s (case1OuterStep (d, st)) = s' := by
          unfold case1OuterStep; dsimp only
          rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_left h1,
            ite_eq_left h2, clientState_bind_read, hp_m, clientState_bind_read, hdp_m,
            clientState_bind_read, hrep_m, clientState_bind_read, hop_m, clientState_bind_read,
            hlo_m, clientState_bind_read, hhi_m, clientState_bind, ← hs'_def, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (case1OuterStep (d, st)) =
            ⟨st.v + 1, st.cnt + c⟩ := by
          unfold case1OuterStep; dsimp only
          rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_left h1,
            ite_eq_left h2, clientResult_bind_read, hp_m, clientResult_bind_read, hdp_m,
            clientResult_bind_read, hrep_m, clientResult_bind_read, hop_m, clientResult_bind_read,
            hlo_m, clientResult_bind_read, hhi_m, clientResult_bind, ← hc_def, clientResult_pure]
        refine ⟨by dsimp only [Case1OuterStepSafe]
                   rw [hsf_m, hcl_m, hp_m, hdp_m, hrep_m, hop_m, hlo_m, hhi_m]
                   exact ⟨hfit3, hfit_sf.of_le (by omega), hfit_cls.of_le (by omega),
                     hfit_sf.of_le (by omega), fun _ _ =>
                       ⟨hfit_par.of_le (by omega), hfit_dep.of_le (by omega),
                        hfit_T.of_le (by omega), hfit_rep.of_le (by omega), hpref_le,
                        hfit_op.of_le (by omega), hfit_ah.of_le (by omega), hsfi,
                        hfit_out.of_le (by rw [← hc_def]; have := hah_end; omega)⟩⟩,
          by unfold case1OuterStep; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [hsf_m]
             refine validHistory_read_bind (by omega) ?_; rw [hcl_m, ite_eq_left h1, ite_eq_left h2]
             refine validHistory_read_bind (by omega) ?_; rw [hp_m]
             refine validHistory_read_bind (by omega) ?_; rw [hdp_m]
             refine validHistory_read_bind (by omega) ?_; rw [hrep_m]
             refine validHistory_read_bind (by omega) ?_; rw [hop_m]
             refine validHistory_read_bind (by omega) ?_; rw [hlo_m]
             refine validHistory_read_bind (by omega) ?_; rw [hhi_m]
             exact validHistory_bind_step hvi (validHistory_pure w _ _),
          by rw [hst, hres]; dsimp only [InvO]
             refine ⟨by omega, by omega, by omega, by omega,
               fun a ha => (hframei a (by omega)).trans (hframe a ha),
               fun t => if t < st.cnt then idxOf t else (st.v, edgeOf (t - st.cnt)),
               fun t ht => ?_, fun t₁ t₂ h12 h2' => ?_, fun v e hv he => ?_⟩
             · dsimp only
               by_cases hlt : t < st.cnt
               · rw [ite_eq_left hlt]
                 obtain ⟨hv_i, he_i, h1', h2', h3'⟩ := hfwd t hlt
                 refine ⟨by omega, he_i,
                   (hframei _ (by omega)).trans h1', (hframei _ (by omega)).trans h2',
                   (hframei _ (by omega)).trans h3'⟩
               · rw [ite_eq_right hlt]
                 obtain ⟨he_i, h1', h2', h3'⟩ := hfwdi (t - st.cnt) (by omega)
                 have ha0 : s₀.frontier + 3 * t = s.frontier + 3 * (t - st.cnt) := by omega
                 have ha1 : s₀.frontier + 3 * t + 1 = s.frontier + 3 * (t - st.cnt) + 1 := by omega
                 have ha2 : s₀.frontier + 3 * t + 2 = s.frontier + 3 * (t - st.cnt) + 2 := by omega
                 exact ⟨Nat.lt_succ_self _, he_i, by rw [ha0]; exact h1', by rw [ha1]; exact h2',
                   by rw [ha2]; exact h3'⟩
             · dsimp only
               by_cases h1lt : t₁ < st.cnt
               · by_cases h2lt : t₂ < st.cnt
                 · rw [ite_eq_left h1lt, ite_eq_left h2lt]; exact hmono_i t₁ t₂ h12 h2lt
                 · rw [ite_eq_left h1lt, ite_eq_right h2lt]; exact Or.inl (hfwd t₁ h1lt).1
               · have h2n : ¬ t₂ < st.cnt := by omega
                 rw [ite_eq_right h1lt, ite_eq_right h2n]
                 exact Or.inr ⟨rfl, hmonoi (t₁ - st.cnt) (t₂ - st.cnt) (by omega) (by omega)⟩
             · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
               · obtain ⟨t, ht, hteq⟩ := hbwd v e hlt he
                 exact ⟨t, by omega, by dsimp only; rw [ite_eq_left ht]; exact hteq⟩
               · obtain ⟨t, ht, hteq⟩ := hbwdi e he
                 exact ⟨st.cnt + t, by omega, by
                   dsimp only; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hteq]⟩,
          by rw [hst, hres]
             have hmc_s : memoryCost (case1OuterStep (d, st)) s ≤ 9 + 11 * (hi - lo) := by
               unfold case1OuterStep; dsimp only
               rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcl_m,
                 ite_eq_left h1, ite_eq_left h2,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdp_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hrep_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hop_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlo_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hhi_m,
                 memoryCost_bind', memoryCost_pure]
               change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
                 (memoryCost (case1InnerProg (d, run)) s + 0)))))))) ≤ 9 + 11 * (hi - lo)
               change memoryCost (case1InnerProg (d, run)) s ≤ 11 * (hi - lo) at hmci
               omega
             dsimp only [Φ, lo, hi] at *; omega⟩
      · refine ⟨by dsimp only [Case1OuterStepSafe]; rw [hsf_m, hcl_m]
                   exact ⟨hfit3, hfit_sf.of_le (by omega), hfit_cls.of_le (by omega),
                     hfit_sf.of_le (by omega), fun _ hc => absurd hc h2⟩,
          by unfold case1OuterStep; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [hsf_m]
             refine validHistory_read_bind (by omega) ?_
             rw [hcl_m, ite_eq_left h1, ite_eq_right h2]
             exact validHistory_pure w _ _,
          by have hst : (Memory.spec 0).clientState s (case1OuterStep (d, st)) = s := by
               unfold case1OuterStep; dsimp only
               rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_left h1,
                 ite_eq_right h2, clientState_pure]
             have hres : (Memory.spec 0).clientResult s (case1OuterStep (d, st)) =
                 ⟨st.v + 1, st.cnt⟩ := by
               unfold case1OuterStep; dsimp only
               rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_left h1,
                 ite_eq_right h2, clientResult_pure]
             rw [hst, hres]; exact hskipO (fun e he => h2 he.2.2.2.1),
          by have hst : (Memory.spec 0).clientState s (case1OuterStep (d, st)) = s := by
               unfold case1OuterStep; dsimp only
               rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_left h1,
                 ite_eq_right h2, clientState_pure]
             have hres : (Memory.spec 0).clientResult s (case1OuterStep (d, st)) =
                 ⟨st.v + 1, st.cnt⟩ := by
               unfold case1OuterStep; dsimp only
               rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_left h1,
                 ite_eq_right h2, clientResult_pure]
             have hmc : memoryCost (case1OuterStep (d, st)) s ≤ 2 := by
               unfold case1OuterStep; dsimp only
               rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcl_m,
                 ite_eq_left h1, ite_eq_right h2, memoryCost_pure]
             rw [hst, hres]; dsimp only [Φ]; omega⟩
    · refine ⟨by dsimp only [Case1OuterStepSafe]; rw [hsf_m, hcl_m]
                 exact ⟨hfit3, hfit_sf.of_le (by omega), hfit_cls.of_le (by omega),
                   hfit_sf.of_le (by omega), fun hs => absurd hs h1⟩,
        by unfold case1OuterStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hsf_m]
           refine validHistory_read_bind (by omega) ?_; rw [hcl_m, ite_eq_right h1]
           exact validHistory_pure w _ _,
        by have hst : (Memory.spec 0).clientState s (case1OuterStep (d, st)) = s := by
             unfold case1OuterStep; dsimp only
             rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_right h1,
               clientState_pure]
           have hres : (Memory.spec 0).clientResult s (case1OuterStep (d, st)) =
               ⟨st.v + 1, st.cnt⟩ := by
             unfold case1OuterStep; dsimp only
             rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_right h1,
               clientResult_pure]
           rw [hst, hres]; exact hskipO (fun e he => h1 he.2.2.1),
        by have hst : (Memory.spec 0).clientState s (case1OuterStep (d, st)) = s := by
             unfold case1OuterStep; dsimp only
             rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_right h1,
               clientState_pure]
           have hres : (Memory.spec 0).clientResult s (case1OuterStep (d, st)) =
               ⟨st.v + 1, st.cnt⟩ := by
             unfold case1OuterStep; dsimp only
             rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_right h1,
               clientResult_pure]
           have hmc : memoryCost (case1OuterStep (d, st)) s ≤ 2 := by
             unfold case1OuterStep; dsimp only
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcl_m,
               ite_eq_right h1, memoryCost_pure]
           rw [hst, hres]; dsimp only [Φ]; omega⟩
  have hInv0 : InvO (d.V - 1) ⟨1, 0⟩ s₀ :=
    ⟨by dsimp only; omega, le_rfl, Nat.zero_le _, by simp, fun _ _ => rfl,
      fun _ => (0, 0), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun v _ hv he => by
        dsimp only at hv; have := he.1; omega⟩
  have hsf := iterationSafe_of_stepInv case1OuterStep Case1OuterStepSafe w d InvO
    (fun rem st s h => let ⟨hs, _, hi, _⟩ := hstepO rem st s h; ⟨hs, hi⟩) hInv0
  have hv : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (iterate case1OuterStep d (d.V - 1) ⟨1, 0⟩)) := by
    have aux : ∀ m st s, InvO m st s →
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (iterate case1OuterStep d m st)) := by
      intro m; induction m with
      | zero => intro _ _ _; exact validHistory_pure w _ _
      | succ m ih =>
        intro st s hi; obtain ⟨_, hv1, hi1, _⟩ := hstepO m st s hi
        exact validHistory_bind_step hv1 (ih _ _ hi1)
    exact aux (d.V - 1) ⟨1, 0⟩ s₀ hInv0
  have hmc := memoryCost_iterate_le_potential case1OuterStep d InvO Φ 9
    (fun rem st s hi => let ⟨_, _, hi1, hc⟩ := hstepO rem st s hi; ⟨hi1, hc⟩)
    (d.V - 1) ⟨1, 0⟩ s₀ hInv0
  have hinv := iterate_invariant_of case1OuterStep d InvO
    (fun rem st s hi => (hstepO rem st s hi).2.2.1) hInv0
  rcases hinv with ⟨hv_e, _, hcnt_e, hfr_e, hframe_e, idxOf, hfwd_e, hmono_e, hbwd_e⟩
  have hv_eq : ((Memory.spec 0).clientResult s₀
      (iterate case1OuterStep d (d.V - 1) ⟨1, 0⟩)).v = d.V := by omega
  rw [hv_eq] at hcnt_e hbwd_e
  have hst_all : (Memory.spec 0).clientState s₀ (emitCase1Prog d) =
      (Memory.spec 0).clientState s₀ (iterate case1OuterStep d (d.V - 1) ⟨1, 0⟩) := by
    unfold emitCase1Prog; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (emitCase1Prog d) =
      ((Memory.spec 0).clientResult s₀ (iterate case1OuterStep d (d.V - 1) ⟨1, 0⟩)).cnt := by
    unfold emitCase1Prog; rw [clientResult_bind, clientResult_pure]
  refine ⟨⟨hV, hfit3.of_le (by omega), hsf⟩,
    by unfold emitCase1Prog; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold emitCase1Prog; rw [memoryCost_bind', memoryCost_pure]
       dsimp only [Φ] at hmc; have := hah_end; omega,
    by rw [hres_all]; exact le_trans hcnt_e hah_end,
    by rw [hst_all, hres_all]; exact hfr_e,
    fun a ha => by rw [hst_all]; exact hframe_e a ha,
    fun t ht => by
      rw [hst_all]; rw [hres_all] at ht
      obtain ⟨_, he, h1, h2, h3⟩ := hfwd_e t ht
      exact ⟨(idxOf t).1, (idxOf t).2, he, h1, h2, h3⟩,
    fun v e he => by
      obtain ⟨t, ht, hteq⟩ := hbwd_e v e he.2.1 he
      obtain ⟨_, _, h1, h2, h3⟩ := hfwd_e t ht
      rw [hteq] at h1 h2 h3
      exact ⟨t, by rw [hres_all]; exact ht, by rw [hst_all]; exact h1,
        by rw [hst_all]; exact h2, by rw [hst_all]; exact h3⟩,
    idxOf,
    fun t ht => by
      rw [hst_all]; rw [hres_all] at ht
      obtain ⟨_, h1, h2, h3, h4⟩ := hfwd_e t ht; exact ⟨h1, h2, h3, h4⟩,
    fun t₁ t₂ h12 h2 => by rw [hres_all] at h2; exact hmono_e t₁ t₂ h12 h2,
    fun v e he => by rw [hres_all]; exact hbwd_e v e he.2.1 he⟩


end

end Papers.arxiv_2307_01967
