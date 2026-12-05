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
# Write-Only `O(V + E + |MAW|)` Sorted Set-Difference Loop (`emitDiffLoopProg`)

Iterates over all non-root non-separator vertices `v` with `cls[v] = targetCls` and calls
`twoPointerEmitProg` on `L(parent[v]) \ U(v)` in `O(V + E + |MAW|)` time and `O(1)` extra
working space beyond `s₀.frontier`.

## Main definitions

* `Papers.arxiv_2307_01967.DiffLoopArgs`, `isDiffLoopPair`, `emitDiffLoopProg`, `DiffLoopSafe`.

## Main results

* `Papers.arxiv_2307_01967.emitDiffLoopProg_realizes`, `emitDiffLoopProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 4: Write-only `O(V + E + |MAW|)` sorted set-difference loop (`emitDiffLoopProg`) -/

public section

/-- Thirteen-word descriptor for `emitDiffLoopProg`: for each `v ∈ [1, V)` with `sepFlag[v] = 0`
and `cls[v] = targetCls`, emits `(origPos[Tlen - rep[v] - prefLen], prefLen, b)` for every
`b ∈ L(parent[v]) \ U(v)` using `twoPointerEmitProg`. -/
structure DiffLoopArgs where
  /-- Number of DAWG nodes `V` (`1 ≤ V`). -/
  V : ℕ
  /-- Concatenated string length `T'.length`. -/
  Tlen : ℕ
  /-- Target class code for `v` (e.g. `3` or `1`). -/
  targetCls : ℕ
  /-- Base of `sepFlag[0..V)`. -/
  sepFlag : ℕ
  /-- Base of `parent[0..V)`. -/
  parent : ℕ
  /-- Base of `depth[0..V)`. -/
  depth : ℕ
  /-- Base of `rep[0..V)`. -/
  rep : ℕ
  /-- Base of `origPos[0..Tlen)`. -/
  origPos : ℕ
  /-- Base of `cls[0..V)`. -/
  cls : ℕ
  /-- Base of `uHead[0..V]` (`Char(v)` CSR heads). -/
  uHead : ℕ
  /-- Base of `uChar[0..E)` (`Char(v)` sorted labels). -/
  uChar : ℕ
  /-- Base of `lHead[0..V]` (`L(p)` CSR heads). -/
  lHead : ℕ
  /-- Base of `lChar[0..E)` (`L(p)` sorted labels). -/
  lChar : ℕ

/-- Faithful thirteen-word encoding of `DiffLoopArgs`. -/
word_enc_structure encDiffLoopArgs : DiffLoopArgs where
  V : wordWords, Tlen : wordWords, targetCls : wordWords, sepFlag : wordWords,
  parent : wordWords, depth : wordWords, rep : wordWords, origPos : wordWords,
  cls : wordWords, uHead : wordWords, uChar : wordWords, lHead : wordWords, lChar : wordWords

/-- Registered `WordEncoding` for `DiffLoopArgs`. -/
instance : WordEncoding DiffLoopArgs := ⟨13, encDiffLoopArgs⟩

/-- Predicate selecting `(v, b)` pairs emitted by `emitDiffLoopProg`. -/
@[expose] def isDiffLoopPair (d : DiffLoopArgs) (mem : ℕ → ℕ) (v b : ℕ) : Prop :=
  let p := mem (d.parent + v)
  1 ≤ v ∧ v < d.V ∧ mem (d.sepFlag + v) = 0 ∧ mem (d.cls + v) = d.targetCls ∧
    (∃ i, mem (d.lHead + p) ≤ i ∧ i < mem (d.lHead + (p + 1)) ∧ mem (d.lChar + i) = b) ∧
    (∀ j, mem (d.uHead + v) ≤ j → j < mem (d.uHead + (v + 1)) → mem (d.uChar + j) ≠ b)

/-- Characterization of `isDiffLoopPair`. -/
theorem isDiffLoopPair_iff (d : DiffLoopArgs) (mem : ℕ → ℕ) (v b : ℕ) :
    isDiffLoopPair d mem v b ↔
      let p := mem (d.parent + v)
      1 ≤ v ∧ v < d.V ∧ mem (d.sepFlag + v) = 0 ∧ mem (d.cls + v) = d.targetCls ∧
        (∃ i, mem (d.lHead + p) ≤ i ∧ i < mem (d.lHead + (p + 1)) ∧ mem (d.lChar + i) = b) ∧
        (∀ j, mem (d.uHead + v) ≤ j → j < mem (d.uHead + (v + 1)) → mem (d.uChar + j) ≠ b) :=
  Iff.rfl

end

private structure DiffLoopState where
  v : ℕ
  cnt : ℕ

private word_enc_structure encDiffLoopState : DiffLoopState where
  v : wordWords, cnt : wordWords

private instance : WordEncoding DiffLoopState := ⟨2, encDiffLoopState⟩

private def diffLoopStep (x : DiffLoopArgs × DiffLoopState) : Memory.Prog DiffLoopState := do
  let d := x.1
  let st := x.2
  let sf ← Memory.read (d.sepFlag + st.v)
  let cl ← Memory.read (d.cls + st.v)
  if sf = 0 then
    if cl = d.targetCls then
      let p ← Memory.read (d.parent + st.v)
      let dp ← Memory.read (d.depth + p)
      let prefLen := dp + 1
      let rv ← Memory.read (d.rep + st.v)
      let startPos ← Memory.read (d.origPos + (d.Tlen - rv - prefLen))
      let uLo ← Memory.read (d.uHead + st.v)
      let uHi ← Memory.read (d.uHead + (st.v + 1))
      let lLo ← Memory.read (d.lHead + p)
      let lHi ← Memory.read (d.lHead + (p + 1))
      let c ← twoPointerEmitProg ⟨d.lChar, lLo, lHi, d.uChar, uLo, uHi, startPos, prefLen⟩
      pure ⟨st.v + 1, st.cnt + c⟩
    else pure ⟨st.v + 1, st.cnt⟩
  else pure ⟨st.v + 1, st.cnt⟩

private abbrev DiffLoopStepSafe (w : ℕ) (x : DiffLoopArgs × DiffLoopState)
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
  let uLo := s.mem (d.uHead + st.v)
  let uHi := s.mem (d.uHead + (st.v + 1))
  let lLo := s.mem (d.lHead + p)
  let lHi := s.mem (d.lHead + (p + 1))
  Fits w (d.sepFlag + st.v) ∧ Fits w (d.cls + st.v) ∧ Fits w (st.v + 1) ∧
    (sf = 0 → cl = d.targetCls →
      Fits w (d.parent + st.v) ∧ Fits w (d.depth + p) ∧ Fits w prefLen ∧
      Fits w (d.rep + st.v) ∧ rv + prefLen ≤ d.Tlen ∧
      Fits w (d.origPos + (d.Tlen - rv - prefLen)) ∧
      Fits w (d.uHead + (st.v + 1)) ∧ Fits w (d.lHead + (p + 1)) ∧
      TwoPointerEmitSafe w ⟨d.lChar, lLo, lHi, d.uChar, uLo, uHi, startPos, prefLen⟩ s ∧
      Fits w (st.cnt + (Memory.spec 0).clientResult s
        (twoPointerEmitProg ⟨d.lChar, lLo, lHi, d.uChar, uLo, uHi, startPos, prefLen⟩)))

private theorem diffLoopStep_realizes :
    Realizes .exact diffLoopStep (appendWords encDiffLoopArgs encDiffLoopState)
      encDiffLoopState DiffLoopStepSafe (fun _ _ => 0) := by
  unfold diffLoopStep
  realize [twoPointerEmitProg_realizes]
  all_goals
    rcases h with ⟨hsf, hcl, hv1, hcond⟩
    first
      | exact hsf | exact hcl | exact hv1
      | (have hc := hcond (by assumption) (by assumption)
         rcases hc with ⟨hp, hdp, hpl, hrp, hle, hop, huh, hlh, htp, hcnt⟩
         first
           | exact hp | exact hdp | exact hpl | exact hrp | exact hop | exact huh | exact hlh
           | exact htp | exact hcnt | exact huh.of_le (by omega) | exact hlh.of_le (by omega)
           | omega)

private theorem one_le_memoryCost_diffLoopStep (x : DiffLoopArgs × DiffLoopState)
    (s : Memory.State) : 1 ≤ memoryCost (diffLoopStep x) s := by
  unfold diffLoopStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(V + E + |MAW|)` write-only sorted set-difference loop over `v = 1 .. V - 1`. -/
def emitDiffLoopProg (d : DiffLoopArgs) : Memory.Prog ℕ := do
  let st ← iterate diffLoopStep d (d.V - 1) ⟨1, 0⟩
  pure st.cnt

/-- Safety precondition for `emitDiffLoopProg`. -/
def DiffLoopSafe (w : ℕ) (d : DiffLoopArgs) (s : Memory.State) : Prop :=
  1 ≤ d.V ∧ Fits w 1 ∧ iterationSafe diffLoopStep DiffLoopStepSafe w d (d.V - 1) ⟨1, 0⟩ s

/-- `realize` certificate for `emitDiffLoopProg` (`Realizes .exact`, zero local work). -/
theorem emitDiffLoopProg_realizes :
    Realizes .exact emitDiffLoopProg encDiffLoopArgs wordWords DiffLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact emitDiffLoopProg encDiffLoopArgs wordWords DiffLoopSafe
      (fun d s => iterationWork diffLoopStep (fun _ _ => 0) d (d.V - 1) ⟨1, 0⟩ s) := by
    unfold emitDiffLoopProg
    realize [diffLoopStep_realizes]
    all_goals
      rcases h with ⟨h1, h2, h3⟩
      first | exact h1 | exact h2 | exact h3
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le diffLoopStep one_le_memoryCost_diffLoopStep d
    (d.V - 1) ⟨1, 0⟩ s
  unfold emitDiffLoopProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- **Complete Output-Sensitive Specification of `emitDiffLoopProg`**:
Given `hfit_out : Fits w (s₀.frontier + 3 * cnt + 3 * E + 3)` (word width only fitting
`O(n + |MAW|)`!), runs in `≤ 10 * V + 12 * E + 6 * cnt` memory operations with `O(1)` extra
working space beyond `s₀.frontier`, and emits strictly `(v, b)`-ordered triples for the exact set
`{ (v, b) | isDiffLoopPair d s₀.mem v b }`. -/
theorem emitDiffLoopProg_spec {w E : ℕ} (d : DiffLoopArgs) {s₀ : Memory.State}
    (hV : 1 ≤ d.V) (hfr_pos : 1 ≤ s₀.frontier)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier)
    (hfr_par : d.parent + d.V ≤ s₀.frontier)
    (hfr_dep : d.depth + d.V ≤ s₀.frontier)
    (hfr_rep : d.rep + d.V ≤ s₀.frontier)
    (hfr_op : d.origPos + d.Tlen ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_uh : d.uHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_uc : d.uChar + E ≤ s₀.frontier)
    (hfr_lh : d.lHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_lc : d.lChar + E ≤ s₀.frontier)
    (hpar_lt : ∀ v < d.V, s₀.mem (d.parent + v) < d.V)
    (huh_mono : ∀ v < d.V, s₀.mem (d.uHead + v) ≤ s₀.mem (d.uHead + (v + 1)))
    (huh_end : s₀.mem (d.uHead + d.V) ≤ E)
    (hlh_mono : ∀ v < d.V, s₀.mem (d.lHead + v) ≤ s₀.mem (d.lHead + (v + 1)))
    (hlh_end : s₀.mem (d.lHead + d.V) ≤ E)
    (hu_sort : ∀ v < d.V, ∀ j₁ j₂, s₀.mem (d.uHead + v) ≤ j₁ → j₁ < j₂ →
      j₂ < s₀.mem (d.uHead + (v + 1)) → s₀.mem (d.uChar + j₁) < s₀.mem (d.uChar + j₂))
    (hl_sort : ∀ v < d.V, ∀ i₁ i₂, s₀.mem (d.lHead + v) ≤ i₁ → i₁ < i₂ →
      i₂ < s₀.mem (d.lHead + (v + 1)) → s₀.mem (d.lChar + i₁) < s₀.mem (d.lChar + i₂))
    (hpref_bd : ∀ v, 1 ≤ v → v < d.V → s₀.mem (d.sepFlag + v) = 0 →
      s₀.mem (d.rep + v) + (s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1) ≤ d.Tlen)
    (hfit_sf : Fits w (d.sepFlag + d.V))
    (hfit_par : Fits w (d.parent + d.V))
    (hfit_dep : Fits w (d.depth + d.V))
    (hfit_rep : Fits w (d.rep + d.V))
    (hfit_op : Fits w (d.origPos + d.Tlen))
    (hfit_cls : Fits w (d.cls + d.V))
    (hfit_uh : Fits w (d.uHead + (d.V + 1)))
    (hfit_uc : Fits w (d.uChar + E + 1))
    (hfit_lh : Fits w (d.lHead + (d.V + 1)))
    (hfit_lc : Fits w (d.lChar + E + 1))
    (hfit_lvals : ∀ i < s₀.mem (d.lHead + d.V), Fits w (s₀.mem (d.lChar + i)))
    (hfit_opv : ∀ p < d.Tlen, Fits w (s₀.mem (d.origPos + p)))
    (hfit_T : Fits w d.Tlen)
    (hfit_2E : Fits w (2 * E + 1))
    (hfit_out : Fits w (s₀.frontier +
      3 * (Memory.spec 0).clientResult s₀ (emitDiffLoopProg d) + 3 * E + 3))
    (hfit3 : Fits w 3) :
    let s' := (Memory.spec 0).clientState s₀ (emitDiffLoopProg d)
    let cnt := (Memory.spec 0).clientResult s₀ (emitDiffLoopProg d)
    DiffLoopSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (emitDiffLoopProg d)) ∧
      memoryCost (emitDiffLoopProg d) s₀ ≤ 10 * d.V + 12 * E + 6 * cnt ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      (∃ pairOf : ℕ → ℕ × ℕ,
        (∀ t < cnt, isDiffLoopPair d s₀.mem (pairOf t).1 (pairOf t).2 ∧
          let v := (pairOf t).1; let b := (pairOf t).2
          let prefLen := s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1
          s'.mem (s₀.frontier + 3 * t) =
            s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
          s'.mem (s₀.frontier + 3 * t + 1) = prefLen ∧
          s'.mem (s₀.frontier + 3 * t + 2) = b) ∧
        (∀ t₁ t₂, t₁ < t₂ → t₂ < cnt →
          (pairOf t₁).1 < (pairOf t₂).1 ∨
          ((pairOf t₁).1 = (pairOf t₂).1 ∧ (pairOf t₁).2 < (pairOf t₂).2)) ∧
        (∀ v b, isDiffLoopPair d s₀.mem v b → ∃ t < cnt, pairOf t = (v, b))) := by
  have huh_le : ∀ v ≤ d.V, s₀.mem (d.uHead + v) ≤ E := by
    intro v hv
    have aux : ∀ k, v + k ≤ d.V → s₀.mem (d.uHead + v) ≤ s₀.mem (d.uHead + (v + k)) := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro h; exact le_trans (ih (by omega)) (huh_mono (v + k) (by omega))
    exact le_trans (by simpa [Nat.add_sub_of_le hv] using aux (d.V - v) (by omega)) huh_end
  have hlh_leV : ∀ v ≤ d.V, s₀.mem (d.lHead + v) ≤ s₀.mem (d.lHead + d.V) := by
    intro v hv
    have aux : ∀ k, v + k ≤ d.V → s₀.mem (d.lHead + v) ≤ s₀.mem (d.lHead + (v + k)) := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro h; exact le_trans (ih (by omega)) (hlh_mono (v + k) (by omega))
    simpa [Nat.add_sub_of_le hv] using aux (d.V - v) (by omega)
  have hlh_le : ∀ v ≤ d.V, s₀.mem (d.lHead + v) ≤ E := fun v hv => le_trans (hlh_leV v hv) hlh_end
  have hst_all : (Memory.spec 0).clientState s₀ (emitDiffLoopProg d) =
      (Memory.spec 0).clientState s₀ (iterate diffLoopStep d (d.V - 1) ⟨1, 0⟩) := by
    unfold emitDiffLoopProg; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (emitDiffLoopProg d) =
      ((Memory.spec 0).clientResult s₀ (iterate diffLoopStep d (d.V - 1) ⟨1, 0⟩)).cnt := by
    unfold emitDiffLoopProg; rw [clientResult_bind, clientResult_pure]
  set finalCnt := (Memory.spec 0).clientResult s₀ (emitDiffLoopProg d) with hfinal_def
  -- Pass 1: pure width-independent (`Memory.spec 0`) semantics, monotonicity, and cost!
  let Inv0 : ℕ → DiffLoopState → Memory.State → Prop := fun rem st s =>
    st.v + rem = d.V ∧ 1 ≤ st.v ∧
    s.frontier = s₀.frontier + 3 * st.cnt ∧
    (∀ a < s₀.frontier, s.mem a = s₀.mem a) ∧
    ∃ pairOf : ℕ → ℕ × ℕ,
      (∀ t < st.cnt, (pairOf t).1 < st.v ∧ isDiffLoopPair d s₀.mem (pairOf t).1 (pairOf t).2 ∧
        let v := (pairOf t).1; let b := (pairOf t).2
        let prefLen := s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1
        s.mem (s₀.frontier + 3 * t) =
          s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
        s.mem (s₀.frontier + 3 * t + 1) = prefLen ∧
        s.mem (s₀.frontier + 3 * t + 2) = b) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < st.cnt →
        (pairOf t₁).1 < (pairOf t₂).1 ∨
        ((pairOf t₁).1 = (pairOf t₂).1 ∧ (pairOf t₁).2 < (pairOf t₂).2)) ∧
      (∀ v b, v < st.v → isDiffLoopPair d s₀.mem v b → ∃ t < st.cnt, pairOf t = (v, b))
  have hstep0 : ∀ rem st s, Inv0 (rem + 1) st s →
      let s' := (Memory.spec 0).clientState s (diffLoopStep (d, st))
      let st' := (Memory.spec 0).clientResult s (diffLoopStep (d, st))
      st.cnt ≤ st'.cnt ∧
      Inv0 rem st' s' ∧
      memoryCost (diffLoopStep (d, st)) s ≤
        10 + 12 * (s₀.mem (d.uHead + (st.v + 1)) - s₀.mem (d.uHead + st.v)) +
        6 * (st'.cnt - st.cnt) ∧
      (st'.cnt ≤ finalCnt →
        DiffLoopStepSafe w (d, st) s ∧
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (diffLoopStep (d, st)))) := by
    intro rem st s ⟨hsum, hv1, hsfr, hframe, pairOf, hfwd, hmono_p, hbwd⟩
    dsimp only
    have hv_lt : st.v < d.V := by omega
    have hsf_m : s.mem (d.sepFlag + st.v) = s₀.mem (d.sepFlag + st.v) := hframe _ (by omega)
    have hcl_m : s.mem (d.cls + st.v) = s₀.mem (d.cls + st.v) := hframe _ (by omega)
    have hskip0 : (∀ b, ¬ isDiffLoopPair d s₀.mem st.v b) → Inv0 rem ⟨st.v + 1, st.cnt⟩ s :=
      fun hnone => ⟨by dsimp only; omega, by dsimp only; omega, hsfr, hframe, pairOf,
        fun t ht => let ⟨h1, h2⟩ := hfwd t ht; ⟨by dsimp only; omega, h2⟩, hmono_p,
        fun v b hv he => by
          dsimp only at hv
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact hbwd v b hlt he
          · exact absurd he (hnone b)⟩
    by_cases h1 : s₀.mem (d.sepFlag + st.v) = 0
    · by_cases h2 : s₀.mem (d.cls + st.v) = d.targetCls
      · set p := s₀.mem (d.parent + st.v)
        have hp_lt : p < d.V := hpar_lt st.v hv_lt
        set prefLen := s₀.mem (d.depth + p) + 1
        have hpref_le : s₀.mem (d.rep + st.v) + prefLen ≤ d.Tlen := hpref_bd st.v hv1 hv_lt h1
        set startPos := s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + st.v) - prefLen))
        set uLo := s₀.mem (d.uHead + st.v)
        set uHi := s₀.mem (d.uHead + (st.v + 1))
        set lLo := s₀.mem (d.lHead + p)
        set lHi := s₀.mem (d.lHead + (p + 1))
        set tp : TwoPtrArgs := ⟨d.lChar, lLo, lHi, d.uChar, uLo, uHi, startPos, prefLen⟩
        have hp_m : s.mem (d.parent + st.v) = p := hframe _ (by omega)
        have hdp_m : s.mem (d.depth + p) = s₀.mem (d.depth + p) := hframe _ (by omega)
        have hrep_m : s.mem (d.rep + st.v) = s₀.mem (d.rep + st.v) := hframe _ (by omega)
        have hop_m : s.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + st.v) - prefLen)) = startPos :=
          hframe _ (by omega)
        have huLo_m : s.mem (d.uHead + st.v) = uLo := hframe _ (by omega)
        have huHi_m : s.mem (d.uHead + (st.v + 1)) = uHi := hframe _ (by omega)
        have hlLo_m : s.mem (d.lHead + p) = lLo := hframe _ (by omega)
        have hlHi_m : s.mem (d.lHead + (p + 1)) = lHi := hframe _ (by omega)
        have hu_le : uLo ≤ uHi := huh_mono st.v hv_lt
        have hu_E : uHi ≤ E := huh_le (st.v + 1) (by omega)
        have hl_le : lLo ≤ lHi := hlh_mono p hp_lt
        have hl_V : lHi ≤ s₀.mem (d.lHead + d.V) := hlh_leV (p + 1) (by omega)
        have hl_E : lHi ≤ E := hlh_le (p + 1) (by omega)
        -- Instantiate `twoPointerEmitProg_spec` at a huge `w0` for pure `Memory.spec 0` facts!
        set w0 := max w (s.frontier + 3 * E + 3 + d.lChar + d.uChar + d.Tlen + 2 * E + 4)
        have hfit_w0 : ∀ n ≤ s.frontier + 3 * E + 3 + d.lChar + d.uChar + d.Tlen + 2 * E + 4,
            Fits w0 n := fun n hn => by
          have : n < 2 ^ w0 := lt_of_le_of_lt hn (lt_of_le_of_lt (le_max_right _ _)
            Nat.lt_two_pow_self)
          exact this
        have htp_pure := twoPointerEmitProg_spec (w := w0) tp (s₀ := s) (workEnd := s₀.frontier)
          hl_le hu_le hfr_pos (by omega) (by dsimp only [tp]; omega) (by dsimp only [tp]; omega)
          (fun i₁ i₂ h1a h12 h2a => by
            dsimp only [tp] at *; rw [hframe _ (by omega), hframe _ (by omega)]
            exact hl_sort p hp_lt i₁ i₂ h1a h12 h2a)
          (fun j₁ j₂ h1a h12 h2a => by
            dsimp only [tp] at *; rw [hframe _ (by omega), hframe _ (by omega)]
            exact hu_sort st.v hv_lt j₁ j₂ h1a h12 h2a)
          (fun i hi1 hi2 => by
            dsimp only [tp] at *; rw [hframe _ (by omega)]
            exact (hfit_lvals i (by omega)).mono (le_max_left _ _))
          ((hfit_opv _ (by omega)).mono (le_max_left _ _))
          ((hfit_T.of_le (by dsimp only [tp]; omega)).mono (le_max_left _ _))
          (hfit_w0 _ (by dsimp only [tp]; omega))
          (hfit_w0 _ (by dsimp only [tp]; omega))
          (hfit_w0 _ (by dsimp only [tp]; omega))
          (hfit_w0 _ (by dsimp only [tp]; omega))
          (hfit_w0 _ (by omega))
        obtain ⟨_, _, hmctp, _, _, hfrtp, hframetp, hfwdtp, hbwdtp, hsorttp⟩ := htp_pure
        set s' := (Memory.spec 0).clientState s (twoPointerEmitProg tp) with hs'_def
        set c := (Memory.spec 0).clientResult s (twoPointerEmitProg tp) with hc_def
        have hst : (Memory.spec 0).clientState s (diffLoopStep (d, st)) = s' := by
          unfold diffLoopStep; dsimp only
          rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_left h1,
            ite_eq_left h2, clientState_bind_read, hp_m, clientState_bind_read, hdp_m,
            clientState_bind_read, hrep_m, clientState_bind_read, hop_m, clientState_bind_read,
            huLo_m, clientState_bind_read, huHi_m, clientState_bind_read, hlLo_m,
            clientState_bind_read, hlHi_m, clientState_bind, ← hs'_def, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (diffLoopStep (d, st)) =
            ⟨st.v + 1, st.cnt + c⟩ := by
          unfold diffLoopStep; dsimp only
          rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_left h1,
            ite_eq_left h2, clientResult_bind_read, hp_m, clientResult_bind_read, hdp_m,
            clientResult_bind_read, hrep_m, clientResult_bind_read, hop_m, clientResult_bind_read,
            huLo_m, clientResult_bind_read, huHi_m, clientResult_bind_read, hlLo_m,
            clientResult_bind_read, hlHi_m, clientResult_bind, ← hc_def, clientResult_pure]
        refine ⟨by rw [hres]; dsimp only; omega,
          by rw [hst, hres]; dsimp only [Inv0]
             refine ⟨by omega, by omega, by omega,
               fun a ha => (hframetp a (by omega)).trans (hframe a ha),
               fun t => if t < st.cnt then pairOf t
                 else (st.v, s'.mem (s.frontier + 3 * (t - st.cnt) + 2)),
               fun t ht => ?_, fun t₁ t₂ h12 h2' => ?_, fun v b hv hb => ?_⟩
             · dsimp only
               by_cases hlt : t < st.cnt
               · rw [ite_eq_left hlt]
                 obtain ⟨hv_i, hp_i, h1', h2', h3'⟩ := hfwd t hlt
                 refine ⟨by omega, hp_i,
                   (hframetp _ (by omega)).trans h1', (hframetp _ (by omega)).trans h2',
                   (hframetp _ (by omega)).trans h3'⟩
               · rw [ite_eq_right hlt]
                 obtain ⟨hsp, hpl, i, hi1, hi2, hbi, hne⟩ := hfwdtp (t - st.cnt) (by omega)
                 dsimp only [tp] at hi1 hi2 hsp hpl hbi hne
                 have ha0 : s₀.frontier + 3 * t = s.frontier + 3 * (t - st.cnt) := by omega
                 have ha1 : s₀.frontier + 3 * t + 1 = s.frontier + 3 * (t - st.cnt) + 1 := by omega
                 have ha2 : s₀.frontier + 3 * t + 2 = s.frontier + 3 * (t - st.cnt) + 2 := by omega
                 refine ⟨Nat.lt_succ_self _,
                   ⟨hv1, hv_lt, h1, h2,
                     ⟨i, hi1, hi2, by rw [hbi, hframe _ (by omega)]⟩,
                     fun j hj1 hj2 => by
                       have hj_lt : j < uHi := hj2
                       rw [hbi, ← hframe (d.uChar + j) (by omega)]
                       exact hne j hj1 hj2⟩,
                   by rw [ha0]; exact hsp, by rw [ha1]; exact hpl, by rw [ha2]⟩
             · dsimp only
               by_cases h1lt : t₁ < st.cnt
               · by_cases h2lt : t₂ < st.cnt
                 · rw [ite_eq_left h1lt, ite_eq_left h2lt]; exact hmono_p t₁ t₂ h12 h2lt
                 · rw [ite_eq_left h1lt, ite_eq_right h2lt]; exact Or.inl (hfwd t₁ h1lt).1
               · have h2n : ¬ t₂ < st.cnt := by omega
                 rw [ite_eq_right h1lt, ite_eq_right h2n]
                 exact Or.inr ⟨rfl, hsorttp (t₁ - st.cnt) (t₂ - st.cnt) (by omega) (by omega)⟩
             · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
               · obtain ⟨t, ht, hteq⟩ := hbwd v b hlt hb
                 exact ⟨t, by omega, by dsimp only; rw [ite_eq_left ht]; exact hteq⟩
               · obtain ⟨_, _, _, _, ⟨i, hi1, hi2, hbi⟩, hne⟩ := hb
                 have hi_lt : i < lHi := hi2
                 obtain ⟨t, ht, hteq⟩ := hbwdtp i hi1 hi2 (fun j hj1 hj2 => by
                   dsimp only [tp] at hj1 hj2
                   have hj_lt : j < uHi := hj2
                   rw [hframe (d.lChar + i) (by omega), hframe (d.uChar + j) (by omega), hbi]
                   exact hne j hj1 hj2)
                 exact ⟨st.cnt + t, by omega, by
                   dsimp only [tp] at hteq
                   dsimp only; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hteq,
                     hframe _ (by omega), hbi]⟩,
          by rw [hres]; dsimp only
             unfold diffLoopStep; dsimp only
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcl_m,
               ite_eq_left h1, ite_eq_left h2,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdp_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hrep_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hop_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, huLo_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, huHi_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlLo_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlHi_m,
               memoryCost_bind', memoryCost_pure]
             change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
               (memoryCost (twoPointerEmitProg tp) s + 0)))))))))) ≤ _
             change memoryCost (twoPointerEmitProg tp) s ≤ 6 * (2 * (uHi - uLo) + c) at hmctp
             omega,
          fun hle_final => by
            rw [hres] at hle_final; dsimp only at hle_final
            obtain ⟨hsftp, hvtp, _⟩ := twoPointerEmitProg_spec (w := w) tp (s₀ := s)
              (workEnd := s₀.frontier) hl_le hu_le hfr_pos (by omega)
              (by dsimp only [tp]; omega) (by dsimp only [tp]; omega)
              (fun i₁ i₂ h1a h12 h2a => by
                dsimp only [tp] at *; rw [hframe _ (by omega), hframe _ (by omega)]
                exact hl_sort p hp_lt i₁ i₂ h1a h12 h2a)
              (fun j₁ j₂ h1a h12 h2a => by
                dsimp only [tp] at *; rw [hframe _ (by omega), hframe _ (by omega)]
                exact hu_sort st.v hv_lt j₁ j₂ h1a h12 h2a)
              (fun i hi1 hi2 => by
                dsimp only [tp] at *; rw [hframe _ (by omega)]; exact hfit_lvals i (by omega))
              (hfit_opv _ (by omega)) (hfit_T.of_le (by dsimp only [tp]; omega))
              (hfit_lc.of_le (by dsimp only [tp]; omega))
              (hfit_uc.of_le (by dsimp only [tp]; omega))
              (hfit_out.of_le (by dsimp only [tp]; omega))
              (hfit_2E.of_le (by dsimp only [tp]; omega)) hfit3
            refine ⟨by dsimp only [DiffLoopStepSafe]
                       rw [hsf_m, hcl_m, hp_m, hdp_m, hrep_m, hop_m, huLo_m, huHi_m, hlLo_m, hlHi_m]
                       exact ⟨hfit_sf.of_le (by omega), hfit_cls.of_le (by omega),
                         hfit_sf.of_le (by omega), fun _ _ =>
                           ⟨hfit_par.of_le (by omega), hfit_dep.of_le (by omega),
                            hfit_T.of_le (by omega), hfit_rep.of_le (by omega), hpref_le,
                            hfit_op.of_le (by omega), hfit_uh.of_le (by omega),
                            hfit_lh.of_le (by omega), hsftp,
                            hfit_out.of_le (by rw [← hc_def]; omega)⟩⟩,
              by unfold diffLoopStep; dsimp only
                 refine validHistory_read_bind (by omega) ?_; rw [hsf_m]
                 refine validHistory_read_bind (by omega) ?_
                 rw [hcl_m, ite_eq_left h1, ite_eq_left h2]
                 refine validHistory_read_bind (by omega) ?_; rw [hp_m]
                 refine validHistory_read_bind (by omega) ?_; rw [hdp_m]
                 refine validHistory_read_bind (by omega) ?_; rw [hrep_m]
                 refine validHistory_read_bind (by omega) ?_; rw [hop_m]
                 refine validHistory_read_bind (by omega) ?_; rw [huLo_m]
                 refine validHistory_read_bind (by omega) ?_; rw [huHi_m]
                 refine validHistory_read_bind (by omega) ?_; rw [hlLo_m]
                 refine validHistory_read_bind (by omega) ?_; rw [hlHi_m]
                 exact validHistory_bind_step hvtp (validHistory_pure w _ _)⟩⟩
      · have hst : (Memory.spec 0).clientState s (diffLoopStep (d, st)) = s := by
          unfold diffLoopStep; dsimp only
          rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_left h1,
            ite_eq_right h2, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (diffLoopStep (d, st)) = ⟨st.v + 1, st.cnt⟩ := by
          unfold diffLoopStep; dsimp only
          rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_left h1,
            ite_eq_right h2, clientResult_pure]
        refine ⟨by rw [hres], by rw [hst, hres]; exact hskip0 (fun b hb => h2 hb.2.2.2.1),
          by unfold diffLoopStep; dsimp only
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcl_m,
               ite_eq_left h1, ite_eq_right h2, memoryCost_pure]; omega,
          fun _ => ⟨by dsimp only [DiffLoopStepSafe]; rw [hsf_m, hcl_m]
                       exact ⟨hfit_sf.of_le (by omega), hfit_cls.of_le (by omega),
                         hfit_sf.of_le (by omega), fun _ hc => absurd hc h2⟩,
            by unfold diffLoopStep; dsimp only
               refine validHistory_read_bind (by omega) ?_; rw [hsf_m]
               refine validHistory_read_bind (by omega) ?_
               rw [hcl_m, ite_eq_left h1, ite_eq_right h2]; exact validHistory_pure w _ _⟩⟩
    · have hst : (Memory.spec 0).clientState s (diffLoopStep (d, st)) = s := by
        unfold diffLoopStep; dsimp only
        rw [clientState_bind_read, hsf_m, clientState_bind_read, hcl_m, ite_eq_right h1,
          clientState_pure]
      have hres : (Memory.spec 0).clientResult s (diffLoopStep (d, st)) = ⟨st.v + 1, st.cnt⟩ := by
        unfold diffLoopStep; dsimp only
        rw [clientResult_bind_read, hsf_m, clientResult_bind_read, hcl_m, ite_eq_right h1,
          clientResult_pure]
      refine ⟨by rw [hres], by rw [hst, hres]; exact hskip0 (fun b hb => h1 hb.2.2.1),
        by unfold diffLoopStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcl_m,
             ite_eq_right h1, memoryCost_pure]; omega,
        fun _ => ⟨by dsimp only [DiffLoopStepSafe]; rw [hsf_m, hcl_m]
                     exact ⟨hfit_sf.of_le (by omega), hfit_cls.of_le (by omega),
                       hfit_sf.of_le (by omega), fun hs => absurd hs h1⟩,
          by unfold diffLoopStep; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [hsf_m]
             refine validHistory_read_bind (by omega) ?_
             rw [hcl_m, ite_eq_right h1]; exact validHistory_pure w _ _⟩⟩
  -- Combine monotonicity, cost, safety, and validity in a single reverse induction!
  have hloop : ∀ m st s, Inv0 m st s →
      let stEnd := (Memory.spec 0).clientResult s (iterate diffLoopStep d m st)
      let sEnd := (Memory.spec 0).clientState s (iterate diffLoopStep d m st)
      st.cnt ≤ stEnd.cnt ∧
      Inv0 0 stEnd sEnd ∧
      memoryCost (iterate diffLoopStep d m st) s ≤
        10 * m + 12 * (s₀.mem (d.uHead + d.V) - s₀.mem (d.uHead + st.v)) +
        6 * (stEnd.cnt - st.cnt) ∧
      (stEnd.cnt ≤ finalCnt →
        iterationSafe diffLoopStep DiffLoopStepSafe w d m st s ∧
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (iterate diffLoopStep d m st))) := by
    intro m; induction m with
    | zero =>
      intro st s hi
      dsimp only [iterate]
      rw [clientResult_pure, clientState_pure, memoryCost_pure]
      exact ⟨le_rfl, hi, by omega, fun _ => ⟨trivial, validHistory_pure w _ _⟩⟩
    | succ m ih =>
      intro st s hi
      obtain ⟨hmono1, hi1, hmc1, hsv1⟩ := hstep0 m st s hi
      obtain ⟨hmono2, hi2, hmc2, hsv2⟩ := ih _ _ hi1
      have hstep_v : ((Memory.spec 0).clientResult s (diffLoopStep (d, st))).v = st.v + 1 := by
        have h1 := hi.1; have h2 := hi1.1; omega
      have hu_mono_step : s₀.mem (d.uHead + st.v) ≤ s₀.mem (d.uHead + (st.v + 1)) :=
        huh_mono st.v (by have := hi.1; omega)
      have hu_end_step : s₀.mem (d.uHead + (st.v + 1)) ≤ s₀.mem (d.uHead + d.V) := by
        have aux : ∀ k, (st.v + 1) + k ≤ d.V →
            s₀.mem (d.uHead + (st.v + 1)) ≤ s₀.mem (d.uHead + ((st.v + 1) + k)) := by
          intro k; induction k with
          | zero => intro _; exact le_rfl
          | succ k ihk => intro h; exact le_trans (ihk (by omega)) (huh_mono _ (by omega))
        have hle' : st.v + 1 ≤ d.V := by have := hi.1; omega
        simpa [Nat.add_sub_of_le hle'] using aux (d.V - (st.v + 1)) (by omega)
      refine ⟨by dsimp only [iterate]; rw [clientResult_bind]; exact le_trans hmono1 hmono2,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind]; exact hi2,
        by dsimp only [iterate]; rw [memoryCost_bind', clientResult_bind]
           rw [hstep_v] at hmc2; omega,
        fun hle_f => by
          dsimp only [iterate] at hle_f ⊢
          rw [clientResult_bind] at hle_f
          obtain ⟨hs1, hv1⟩ := hsv1 (le_trans hmono2 hle_f)
          obtain ⟨hs2, hv2⟩ := hsv2 hle_f
          exact ⟨⟨hs1, hs2⟩, validHistory_bind_step hv1 hv2⟩⟩
  have hInv0 : Inv0 (d.V - 1) ⟨1, 0⟩ s₀ :=
    ⟨by dsimp only; omega, le_rfl, by simp, fun _ _ => rfl,
      fun _ => (0, 0), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun v _ hv hb => by
        dsimp only at hv; have := hb.1; omega⟩
  obtain ⟨_, ⟨hv_e, _, hfr_e, hframe_e, pairOf, hfwd_e, hmono_e, hbwd_e⟩, hmc_e, hsv_e⟩ :=
    hloop (d.V - 1) ⟨1, 0⟩ s₀ hInv0
  obtain ⟨hsf, hv⟩ := hsv_e (le_of_eq hres_all.symm)
  have hv_eq : ((Memory.spec 0).clientResult s₀
      (iterate diffLoopStep d (d.V - 1) ⟨1, 0⟩)).v = d.V := by omega
  rw [hv_eq] at hbwd_e
  refine ⟨⟨hV, hfit3.of_le (by omega), hsf⟩,
    by unfold emitDiffLoopProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold emitDiffLoopProg; rw [memoryCost_bind', memoryCost_pure, hres_all]
       dsimp only at hmc_e; omega,
    by rw [hst_all, hres_all]; exact hfr_e,
    fun a ha => by rw [hst_all]; exact hframe_e a ha,
    pairOf,
    fun t ht => by
      rw [hst_all]; rw [hres_all] at ht
      obtain ⟨_, h1, h2, h3, h4⟩ := hfwd_e t ht; exact ⟨h1, h2, h3, h4⟩,
    fun t₁ t₂ h12 h2 => by rw [hres_all] at h2; exact hmono_e t₁ t₂ h12 h2,
    fun v b hb => by rw [hres_all]; exact hbwd_e v b hb.2.1 hb⟩

end

end Papers.arxiv_2307_01967
