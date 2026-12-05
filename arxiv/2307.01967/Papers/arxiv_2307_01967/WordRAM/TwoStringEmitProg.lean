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
# Word-RAM Write-Only Two-Pointer Difference Emitter and Length-1 Gap Emitter

Provides two certified output-sensitive write-only Word-RAM kernels shared by the two-string and
general-`k` MAW algorithms (`main.tex:585-860`):
1. `twoPointerEmitProg`: certified Word-RAM implementation of the repaired 3-branch sorted list
   difference emitting `(startPos, prefLen, b)` triples to a write-only output stream via
   `Memory.allocDirty 3` in `O(|U| + |L \ U|)` memory ops with zero reads above the working region.
2. `gapEmitProg`: certified write-only length-1 gap emitter over `[0, σ) \ U` in
   `O(|U| + |[0, σ) \ U|)` memory ops and `O(1)` working space.

## Main definitions

* `Papers.arxiv_2307_01967.twoPointerEmitProg`: output-sensitive write-only two-pointer emitter.
* `Papers.arxiv_2307_01967.gapEmitProg`: output-sensitive write-only length-1 gap emitter.

## Main results

* `Papers.arxiv_2307_01967.twoPointerEmitProg_realizes`,
  `Papers.arxiv_2307_01967.twoPointerEmitProg_spec`.
* `Papers.arxiv_2307_01967.gapEmitProg_realizes`,
  `Papers.arxiv_2307_01967.gapEmitProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Write-only two-pointer sorted-list difference emitter (`twoPointerEmitProg`) -/

public section

/-- Eight-word descriptor for `twoPointerEmitProg`: computes `L[lLo..lHi) \ U[uLo..uHi)` and
appends `(startPos, prefLen, b)` triples to the write-only output stream via
`Memory.allocDirty 3`. -/
structure TwoPtrArgs where
  /-- Base address of sorted list `L`. -/
  lBase : ℕ
  /-- Start index `lLo` in `L`. -/
  lLo : ℕ
  /-- End index `lHi` in `L` (`lLo ≤ lHi`). -/
  lHi : ℕ
  /-- Base address of sorted list `U`. -/
  uBase : ℕ
  /-- Start index `uLo` in `U`. -/
  uLo : ℕ
  /-- End index `uHi` in `U` (`uLo ≤ uHi`). -/
  uHi : ℕ
  /-- Prefix start position `startPos` in `T` to emit with each absent character. -/
  startPos : ℕ
  /-- Prefix length `prefLen` to emit with each absent character. -/
  prefLen : ℕ

/-- Faithful eight-word encoding of `TwoPtrArgs`. -/
word_enc_structure encTwoPtrArgs : TwoPtrArgs where
  lBase : wordWords, lLo : wordWords, lHi : wordWords, uBase : wordWords, uLo : wordWords,
  uHi : wordWords, startPos : wordWords, prefLen : wordWords

/-- Registered `WordEncoding` for `TwoPtrArgs`. -/
instance : WordEncoding TwoPtrArgs := ⟨8, encTwoPtrArgs⟩

end

private structure TwoPtrState where
  i : ℕ
  j : ℕ
  cnt : ℕ

private word_enc_structure encTwoPtrState : TwoPtrState where
  i : wordWords, j : wordWords, cnt : wordWords

private instance : WordEncoding TwoPtrState := ⟨3, encTwoPtrState⟩

private def twoPtrStep (x : TwoPtrArgs × TwoPtrState) : Memory.Prog TwoPtrState := do
  let d := x.1
  let st := x.2
  if st.i < d.lHi then
    if st.j < d.uHi then
      let a ← Memory.read (d.lBase + st.i)
      let b ← Memory.read (d.uBase + st.j)
      if a < b then
        let p ← Memory.allocDirty 3
        Memory.write p d.startPos
        Memory.write (p + 1) d.prefLen
        Memory.write (p + 2) a
        pure ⟨st.i + 1, st.j, st.cnt + 1⟩
      else if a = b then
        pure ⟨st.i + 1, st.j + 1, st.cnt⟩
      else
        pure ⟨st.i, st.j + 1, st.cnt⟩
    else
      let a ← Memory.read (d.lBase + st.i)
      let p ← Memory.allocDirty 3
      Memory.write p d.startPos
      Memory.write (p + 1) d.prefLen
      Memory.write (p + 2) a
      pure ⟨st.i + 1, st.j, st.cnt + 1⟩
  else
    let _ ← Memory.read 0
    pure st

private abbrev TwoPtrStepSafe (w : ℕ) (x : TwoPtrArgs × TwoPtrState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  Fits w 3 ∧ Fits w (d.lBase + st.i) ∧ Fits w (d.uBase + st.j) ∧ Fits w (s.frontier + 3) ∧
    Fits w (st.i + 1) ∧ Fits w (st.j + 1) ∧ Fits w (st.cnt + 1)

private theorem twoPtrStep_realizes :
    Realizes .exact twoPtrStep (appendWords encTwoPtrArgs encTwoPtrState) encTwoPtrState
      TwoPtrStepSafe (fun _ _ => 0) := by
  unfold twoPtrStep
  realize
  all_goals
    rcases h with ⟨h3, h1, h2, hfr, hi, hj, hc⟩
    first
      | exact h3 | exact h1 | exact h2 | exact hi | exact hj | exact hc
      | exact hfr.of_le (by omega)

private theorem one_le_memoryCost_twoPtrStep (x : TwoPtrArgs × TwoPtrState)
    (s : Memory.State) : 1 ≤ memoryCost (twoPtrStep x) s := by
  unfold twoPtrStep; dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- Write-only output-sensitive Word-RAM kernel computing `L[lLo..lHi) \ U[uLo..uHi)` and
appending `(startPos, prefLen, a)` triples via `Memory.allocDirty 3`. -/
def twoPointerEmitProg (d : TwoPtrArgs) : Memory.Prog ℕ := do
  let st ← iterate twoPtrStep d ((d.lHi - d.lLo) + (d.uHi - d.uLo)) ⟨d.lLo, d.uLo, 0⟩
  pure st.cnt

/-- Safety precondition for `twoPointerEmitProg`. -/
def TwoPointerEmitSafe (w : ℕ) (d : TwoPtrArgs) (s : Memory.State) : Prop :=
  d.lLo ≤ d.lHi ∧ d.uLo ≤ d.uHi ∧ Fits w ((d.lHi - d.lLo) + (d.uHi - d.uLo)) ∧
    iterationSafe twoPtrStep TwoPtrStepSafe w d ((d.lHi - d.lLo) + (d.uHi - d.uLo))
      ⟨d.lLo, d.uLo, 0⟩ s

/-- `realize` certificate for `twoPointerEmitProg` (`Realizes .exact`, zero local work). -/
theorem twoPointerEmitProg_realizes :
    Realizes .exact twoPointerEmitProg encTwoPtrArgs wordWords TwoPointerEmitSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact twoPointerEmitProg encTwoPtrArgs wordWords TwoPointerEmitSafe
      (fun d s => iterationWork twoPtrStep (fun _ _ => 0) d
        ((d.lHi - d.lLo) + (d.uHi - d.uLo)) ⟨d.lLo, d.uLo, 0⟩ s) := by
    unfold twoPointerEmitProg
    realize [twoPtrStep_realizes]
    all_goals
      rcases h with ⟨h1, h2, h3, h4⟩
      first | exact h1 | exact h2 | exact h3 | exact h4
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le twoPtrStep one_le_memoryCost_twoPtrStep d
    ((d.lHi - d.lLo) + (d.uHi - d.uLo)) ⟨d.lLo, d.uLo, 0⟩ s
  unfold twoPointerEmitProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- **Complete Output-Sensitive Write-Only Specification of `twoPointerEmitProg`**:
Given strictly sorted `L[lLo..lHi)` and `U[uLo..uHi)` below `workEnd ≤ s₀.frontier`:
- Executes in `≤ 6 * (2 * |U| + cnt)` memory ops (simultaneously proving `|L| ≤ |U| + cnt`),
- Never modifies any address `< s₀.frontier`,
- Advances `s'.frontier = s₀.frontier + 3 * cnt`,
- Writes strictly increasing triples `(startPos, prefLen, a)` for the exact set difference
  `{ L[i] | lLo ≤ i < lHi } \ { U[j] | uLo ≤ j < uHi }`. -/
theorem twoPointerEmitProg_spec {w : ℕ} (d : TwoPtrArgs) {s₀ : Memory.State} {workEnd : ℕ}
    (hlo_l : d.lLo ≤ d.lHi) (hlo_u : d.uLo ≤ d.uHi)
    (hwe_pos : 1 ≤ workEnd) (hwe_le : workEnd ≤ s₀.frontier)
    (hl_we : d.lBase + d.lHi ≤ workEnd) (hu_we : d.uBase + d.uHi ≤ workEnd)
    (hl_sort : ∀ i₁ i₂, d.lLo ≤ i₁ → i₁ < i₂ → i₂ < d.lHi →
      s₀.mem (d.lBase + i₁) < s₀.mem (d.lBase + i₂))
    (hu_sort : ∀ j₁ j₂, d.uLo ≤ j₁ → j₁ < j₂ → j₂ < d.uHi →
      s₀.mem (d.uBase + j₁) < s₀.mem (d.uBase + j₂))
    (hl_fit : ∀ i, d.lLo ≤ i → i < d.lHi → Fits w (s₀.mem (d.lBase + i)))
    (hfit_sp : Fits w d.startPos) (hfit_pl : Fits w d.prefLen)
    (hfit_l : Fits w (d.lBase + d.lHi + 1)) (hfit_u : Fits w (d.uBase + d.uHi + 1))
    (hfit_out : Fits w (s₀.frontier + 3 * (d.lHi - d.lLo) + 3))
    (hfit_sum : Fits w ((d.lHi - d.lLo) + (d.uHi - d.uLo) + 1))
    (hfit3 : Fits w 3) :
    let s' := (Memory.spec 0).clientState s₀ (twoPointerEmitProg d)
    let cnt := (Memory.spec 0).clientResult s₀ (twoPointerEmitProg d)
    TwoPointerEmitSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (twoPointerEmitProg d)) ∧
      memoryCost (twoPointerEmitProg d) s₀ ≤ 6 * (2 * (d.uHi - d.uLo) + cnt) ∧
      d.lHi - d.lLo ≤ (d.uHi - d.uLo) + cnt ∧ cnt ≤ d.lHi - d.lLo ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      (∀ t < cnt, s'.mem (s₀.frontier + 3 * t) = d.startPos ∧
        s'.mem (s₀.frontier + 3 * t + 1) = d.prefLen ∧
        ∃ i, d.lLo ≤ i ∧ i < d.lHi ∧ s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.lBase + i) ∧
          ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ s₀.mem (d.lBase + i)) ∧
      (∀ i, d.lLo ≤ i → i < d.lHi →
        (∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ s₀.mem (d.lBase + i)) →
        ∃ t < cnt, s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.lBase + i)) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < cnt →
        s'.mem (s₀.frontier + 3 * t₁ + 2) < s'.mem (s₀.frontier + 3 * t₂ + 2)) := by
  set N := (d.lHi - d.lLo) + (d.uHi - d.uLo) with hN_def
  let Inv : ℕ → TwoPtrState → Memory.State → Prop := fun k st s =>
    d.lLo ≤ st.i ∧ st.i ≤ d.lHi ∧ d.uLo ≤ st.j ∧ st.j ≤ d.uHi ∧
    st.cnt ≤ st.i - d.lLo ∧ st.i - d.lLo ≤ (st.j - d.uLo) + st.cnt ∧
    (st.i = d.lHi ∨ (st.i - d.lLo) + (st.j - d.uLo) ≥ k) ∧
    s.frontier = s₀.frontier + 3 * st.cnt ∧
    (∀ a < s₀.frontier, s.mem a = s₀.mem a) ∧
    (∀ i, d.lLo ≤ i → i < st.i → ∀ j, st.j ≤ j → j < d.uHi →
      s₀.mem (d.lBase + i) < s₀.mem (d.uBase + j)) ∧
    (∀ j, d.uLo ≤ j → j < st.j → ∀ i, st.i ≤ i → i < d.lHi →
      s₀.mem (d.uBase + j) < s₀.mem (d.lBase + i)) ∧
    (∀ t < st.cnt, s.mem (s₀.frontier + 3 * t) = d.startPos ∧
      s.mem (s₀.frontier + 3 * t + 1) = d.prefLen ∧
      ∃ i, d.lLo ≤ i ∧ i < st.i ∧ s.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.lBase + i) ∧
        ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ s₀.mem (d.lBase + i)) ∧
    (∀ i, d.lLo ≤ i → i < st.i →
      (∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ s₀.mem (d.lBase + i)) →
      ∃ t < st.cnt, s.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.lBase + i)) ∧
    (∀ t₁ t₂, t₁ < t₂ → t₂ < st.cnt →
      s.mem (s₀.frontier + 3 * t₁ + 2) < s.mem (s₀.frontier + 3 * t₂ + 2))
  have hstep : ∀ k st s, Inv k st s →
      TwoPtrStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (twoPtrStep (d, st))) ∧
      memoryCost (twoPtrStep (d, st)) s ≤ 6 ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (twoPtrStep (d, st)))
        ((Memory.spec 0).clientState s (twoPtrStep (d, st))) := by
    intro k st s ⟨hi1, hi2, hj1, hj2, hcnt_le, hle_sum, hprog, hsfr, hframe, hlu, hul,
      hfwd, hbwd, hsort⟩
    have hsafe : TwoPtrStepSafe w (d, st) s := by
      dsimp only [TwoPtrStepSafe]
      exact ⟨hfit3, hfit_l.of_le (by omega), hfit_u.of_le (by omega), hfit_out.of_le (by omega),
        hfit_l.of_le (by omega), hfit_u.of_le (by omega), hfit_sum.of_le (by omega)⟩
    by_cases hi : st.i < d.lHi
    · have ha_eq : s.mem (d.lBase + st.i) = s₀.mem (d.lBase + st.i) := hframe _ (by omega)
      set a := s₀.mem (d.lBase + st.i)
      have ha_fit : Fits w a := hl_fit st.i hi1 hi
      have hemit_inv : ∀ (hb_gt : ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ a)
          (hlu_next : ∀ j, st.j ≤ j → j < d.uHi → a < s₀.mem (d.uBase + j)),
          Inv (k + 1) ⟨st.i + 1, st.j, st.cnt + 1⟩
            ⟨Function.update (Function.update (Function.update s.mem s.frontier d.startPos)
              (s.frontier + 1) d.prefLen) (s.frontier + 2) a, s.frontier + 3⟩ :=
          fun hb_gt hlu_next => by
        dsimp only [Inv]
        have hm'_old : ∀ q < s.frontier,
            (Function.update (Function.update (Function.update s.mem s.frontier d.startPos)
              (s.frontier + 1) d.prefLen) (s.frontier + 2) a) q = s.mem q := fun q hq => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        refine ⟨by omega, by omega, hj1, hj2, by omega, by omega,
          by
            rcases hprog with hdone | hge
            · omega
            · exact Or.inr (by omega),
          by omega, fun q hq => (hm'_old q (by omega)).trans (hframe q hq),
          fun i' hi'1 hi'2 j' hj'1 hj'2 => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi'2 with hlt | heq
            · exact hlu i' hi'1 hlt j' hj'1 hj'2
            · subst heq; exact hlu_next j' hj'1 hj'2,
          fun j' hj'1 hj'2 i' hi'1 hi'2 => hul j' hj'1 hj'2 i' (by omega) hi'2,
          fun t ht => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
            · rw [hm'_old _ (by omega), hm'_old _ (by omega), hm'_old _ (by omega)]
              obtain ⟨h1, h2, i', hi'1, hi'2, h3, h4⟩ := hfwd t hlt
              exact ⟨h1, h2, i', hi'1, by omega, h3, h4⟩
            · subst heq
              refine ⟨by rw [← hsfr, Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_self],
                by rw [← hsfr, Function.update_of_ne (by omega), Function.update_self],
                st.i, hi1, by omega, by rw [← hsfr, Function.update_self], hb_gt⟩,
          fun i' hi'1 hi'2 hne => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi'2 with hlt | heq
            · obtain ⟨t, ht, hteq⟩ := hbwd i' hi'1 hlt hne
              exact ⟨t, by omega, by rw [hm'_old _ (by omega)]; exact hteq⟩
            · subst heq
              exact ⟨st.cnt, by omega, by rw [← hsfr, Function.update_self]⟩,
          fun t₁ t₂ h12 h2 => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
            · rw [hm'_old _ (by omega), hm'_old _ (by omega)]; exact hsort t₁ t₂ h12 hlt
            · subst heq
              rw [hm'_old _ (by omega), ← hsfr, Function.update_self]
              obtain ⟨_, _, i₁, hi1a, hi1b, hi1c, _⟩ := hfwd t₁ h12
              rw [hi1c]; exact hl_sort i₁ st.i hi1a hi1b hi⟩
      by_cases hj : st.j < d.uHi
      · have hb_eq : s.mem (d.uBase + st.j) = s₀.mem (d.uBase + st.j) := hframe _ (by omega)
        set b := s₀.mem (d.uBase + st.j)
        by_cases hab : a < b
        · have hlu_next : ∀ j', st.j ≤ j' → j' < d.uHi → a < s₀.mem (d.uBase + j') :=
              fun j' h1 h2 => by
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact hab
            · exact lt_trans hab (hu_sort st.j j' hj1 hlt h2)
          have hne_a : ∀ j', d.uLo ≤ j' → j' < d.uHi → s₀.mem (d.uBase + j') ≠ a :=
              fun j' h1 h2 => by
            by_cases hlt : j' < st.j
            · exact ne_of_lt (hul j' h1 hlt st.i le_rfl hi)
            · exact ne_of_gt (hlu_next j' (by omega) h2)
          have hst : (Memory.spec 0).clientState s (twoPtrStep (d, st)) =
              ⟨Function.update (Function.update (Function.update s.mem s.frontier d.startPos)
                (s.frontier + 1) d.prefLen) (s.frontier + 2) a, s.frontier + 3⟩ := by
            unfold twoPtrStep; dsimp only
            rw [ite_eq_left hi, ite_eq_left hj, clientState_bind_read, ha_eq,
              clientState_bind_read, hb_eq, ite_eq_left hab, clientState_bind,
              clientState_allocDirty, clientResult_allocDirty, clientState_bind_write,
              clientState_bind_write, clientState_bind_write, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (twoPtrStep (d, st)) =
              ⟨st.i + 1, st.j, st.cnt + 1⟩ := by
            unfold twoPtrStep; dsimp only
            rw [ite_eq_left hi, ite_eq_left hj, clientResult_bind_read, ha_eq,
              clientResult_bind_read, hb_eq, ite_eq_left hab, clientResult_bind,
              clientState_allocDirty, clientResult_allocDirty, clientResult_bind_write,
              clientResult_bind_write, clientResult_bind_write, clientResult_pure]
          refine ⟨hsafe,
            by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_left hj]
               refine validHistory_read_bind (by omega) ?_; rw [ha_eq]
               refine validHistory_read_bind (by omega) ?_; rw [hb_eq, ite_eq_left hab]
               refine validHistory_allocDirty_bind (hfit_out.of_le (by omega)) ?_
               refine validHistory_write_bind (by dsimp only; omega) hfit_sp ?_
               refine validHistory_write_bind (by dsimp only; omega) hfit_pl ?_
               exact validHistory_write_bind (by dsimp only; omega) ha_fit
                 (validHistory_pure w _ _),
            by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_left hj]
               rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ha_eq,
                 memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_eq,
                 ite_eq_left hab, memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
                 clientState_allocDirty, memoryCost_bind', memoryCost_write, clientState_write,
                 memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
                 memoryCost_write, memoryCost_pure],
            by rw [hst, hres]; exact hemit_inv hne_a hlu_next⟩
        · by_cases heq : a = b
          · have hst : (Memory.spec 0).clientState s (twoPtrStep (d, st)) = s := by
              unfold twoPtrStep; dsimp only
              rw [ite_eq_left hi, ite_eq_left hj, clientState_bind_read, ha_eq,
                clientState_bind_read, hb_eq, ite_eq_right hab, ite_eq_left heq, clientState_pure]
            have hres : (Memory.spec 0).clientResult s (twoPtrStep (d, st)) =
                ⟨st.i + 1, st.j + 1, st.cnt⟩ := by
              unfold twoPtrStep; dsimp only
              rw [ite_eq_left hi, ite_eq_left hj, clientResult_bind_read, ha_eq,
                clientResult_bind_read, hb_eq, ite_eq_right hab, ite_eq_left heq, clientResult_pure]
            refine ⟨hsafe,
              by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_left hj]
                 refine validHistory_read_bind (by omega) ?_; rw [ha_eq]
                 refine validHistory_read_bind (by omega) ?_
                 rw [hb_eq, ite_eq_right hab, ite_eq_left heq]
                 exact validHistory_pure w _ _,
              by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_left hj]
                 rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ha_eq,
                   memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_eq,
                   ite_eq_right hab, ite_eq_left heq, memoryCost_pure]
                 omega,
              by rw [hst, hres]; dsimp only [Inv]
                 refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
                   by
                     rcases hprog with hdone | hge
                     · omega
                     · exact Or.inr (by omega),
                   hsfr, hframe,
                   fun i' hi'1 hi'2 j' hj'1 hj'2 => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hi'2 with hlt | hi'eq
                     · exact hlu i' hi'1 hlt j' (by omega) hj'2
                     · subst hi'eq; change a < _; rw [heq]
                       exact hu_sort st.j j' hj1 (by omega) hj'2,
                   fun j' hj'1 hj'2 i' hi'1 hi'2 => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hj'2 with hlt | hj'eq
                     · exact hul j' hj'1 hlt i' (by omega) hi'2
                     · subst hj'eq; change b < _; rw [← heq]
                       exact hl_sort st.i i' hi1 (by omega) hi'2,
                   fun t ht => by
                     obtain ⟨h1, h2, i', hi'1, hi'2, h3, h4⟩ := hfwd t ht
                     exact ⟨h1, h2, i', hi'1, by omega, h3, h4⟩,
                   fun i' hi'1 hi'2 hne => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hi'2 with hlt | hi'eq
                     · exact hbwd i' hi'1 hlt hne
                     · subst hi'eq; exact absurd heq.symm (hne st.j hj1 hj),
                   hsort⟩⟩
          · have hba : b < a := by omega
            have hst : (Memory.spec 0).clientState s (twoPtrStep (d, st)) = s := by
              unfold twoPtrStep; dsimp only
              rw [ite_eq_left hi, ite_eq_left hj, clientState_bind_read, ha_eq,
                clientState_bind_read, hb_eq, ite_eq_right hab, ite_eq_right heq, clientState_pure]
            have hres : (Memory.spec 0).clientResult s (twoPtrStep (d, st)) =
                ⟨st.i, st.j + 1, st.cnt⟩ := by
              unfold twoPtrStep; dsimp only
              rw [ite_eq_left hi, ite_eq_left hj, clientResult_bind_read, ha_eq,
                clientResult_bind_read, hb_eq, ite_eq_right hab, ite_eq_right heq,
                clientResult_pure]
            refine ⟨hsafe,
              by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_left hj]
                 refine validHistory_read_bind (by omega) ?_; rw [ha_eq]
                 refine validHistory_read_bind (by omega) ?_
                 rw [hb_eq, ite_eq_right hab, ite_eq_right heq]
                 exact validHistory_pure w _ _,
              by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_left hj]
                 rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ha_eq,
                   memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_eq,
                   ite_eq_right hab, ite_eq_right heq, memoryCost_pure]
                 omega,
              by rw [hst, hres]; dsimp only [Inv]
                 refine ⟨hi1, hi2, by omega, by omega, hcnt_le, by omega,
                   by
                     rcases hprog with hdone | hge
                     · omega
                     · exact Or.inr (by omega),
                   hsfr, hframe,
                   fun i' hi'1 hi'2 j' hj'1 hj'2 => hlu i' hi'1 hi'2 j' (by omega) hj'2,
                   fun j' hj'1 hj'2 i' hi'1 hi'2 => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hj'2 with hlt | hj'eq
                     · exact hul j' hj'1 hlt i' hi'1 hi'2
                     · subst hj'eq
                       rcases eq_or_lt_of_le hi'1 with rfl | hlt
                       · exact hba
                       · exact lt_trans hba (hl_sort st.i i' hi1 hlt hi'2),
                   hfwd, hbwd, hsort⟩⟩
      · have hj_eq : st.j = d.uHi := by omega
        have hne_a : ∀ j', d.uLo ≤ j' → j' < d.uHi → s₀.mem (d.uBase + j') ≠ a := fun j' h1 h2 =>
          ne_of_lt (hul j' h1 (by omega) st.i le_rfl hi)
        have hst : (Memory.spec 0).clientState s (twoPtrStep (d, st)) =
            ⟨Function.update (Function.update (Function.update s.mem s.frontier d.startPos)
              (s.frontier + 1) d.prefLen) (s.frontier + 2) a, s.frontier + 3⟩ := by
          unfold twoPtrStep; dsimp only
          rw [ite_eq_left hi, ite_eq_right hj, clientState_bind_read, ha_eq, clientState_bind,
            clientState_allocDirty, clientResult_allocDirty, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (twoPtrStep (d, st)) =
            ⟨st.i + 1, st.j, st.cnt + 1⟩ := by
          unfold twoPtrStep; dsimp only
          rw [ite_eq_left hi, ite_eq_right hj, clientResult_bind_read, ha_eq, clientResult_bind,
            clientState_allocDirty, clientResult_allocDirty, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        refine ⟨hsafe,
          by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_right hj]
             refine validHistory_read_bind (by omega) ?_; rw [ha_eq]
             refine validHistory_allocDirty_bind (hfit_out.of_le (by omega)) ?_
             refine validHistory_write_bind (by dsimp only; omega) hfit_sp ?_
             refine validHistory_write_bind (by dsimp only; omega) hfit_pl ?_
             exact validHistory_write_bind (by dsimp only; omega) ha_fit
               (validHistory_pure w _ _),
          by unfold twoPtrStep; dsimp only; rw [ite_eq_left hi, ite_eq_right hj]
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ha_eq,
               memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
               clientState_allocDirty, memoryCost_bind', memoryCost_write, clientState_write,
               memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
               memoryCost_write, memoryCost_pure]
             omega,
          by rw [hst, hres]; exact hemit_inv hne_a (fun _ h1 h2 => by omega)⟩
    · have hi_eq : st.i = d.lHi := by omega
      have hst : (Memory.spec 0).clientState s (twoPtrStep (d, st)) = s := by
        unfold twoPtrStep; dsimp only; rw [ite_eq_right hi, clientState_bind_read, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (twoPtrStep (d, st)) = st := by
        unfold twoPtrStep; dsimp only
        rw [ite_eq_right hi, clientResult_bind_read, clientResult_pure]
      refine ⟨hsafe,
        by unfold twoPtrStep; dsimp only; rw [ite_eq_right hi]
           exact validHistory_read_bind (by omega) (validHistory_pure w _ _),
        by unfold twoPtrStep; dsimp only; rw [ite_eq_right hi]
           rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
           omega,
        by rw [hst, hres]
           exact ⟨hi1, hi2, hj1, hj2, hcnt_le, hle_sum, Or.inl hi_eq, hsfr, hframe, hlu, hul,
             hfwd, hbwd, hsort⟩⟩
  have hloop : ∀ m k st s, Inv k st s →
      iterationSafe twoPtrStep TwoPtrStepSafe w d m st s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate twoPtrStep d m st)) ∧
      memoryCost (iterate twoPtrStep d m st) s ≤ 6 * m ∧
      Inv (k + m) ((Memory.spec 0).clientResult s (iterate twoPtrStep d m st))
        ((Memory.spec 0).clientState s (iterate twoPtrStep d m st)) := by
    intro m; induction m with
    | zero =>
      intro k st s hinv
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hinv⟩
    | succ m ih =>
      intro k st s hinv
      obtain ⟨hs1, hv1, hmc1, hinv1⟩ := hstep k st s hinv
      obtain ⟨hs2, hv2, hmc2, hinv2⟩ := ih (k + 1) _ _ hinv1
      refine ⟨⟨hs1, hs2⟩,
        by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']; omega,
        by dsimp only [iterate]
           rw [clientResult_bind, clientState_bind, show k + (m + 1) = k + 1 + m by omega]
           exact hinv2⟩
  obtain ⟨hsf, hv, hmc, hinv⟩ := hloop N 0 ⟨d.lLo, d.uLo, 0⟩ s₀
    ⟨le_rfl, hlo_l, le_rfl, hlo_u, Nat.zero_le _, by dsimp only; omega, Or.inr (Nat.zero_le _),
      by dsimp only; omega, fun _ _ => rfl, fun _ h1 h2 => absurd h2 (by dsimp only at h2; omega),
      fun _ h1 h2 => absurd h2 (by dsimp only at h2; omega),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h1 h2 => absurd h2 (by dsimp only at h2; omega),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rcases hinv with ⟨_, hi2, _, hj2, hcnt_le, hle_sum, hprog, hsfr, hframe, _, _, hfwd, hbwd, hsort⟩
  have hi_done : ((Memory.spec 0).clientResult s₀ (iterate twoPtrStep d N ⟨d.lLo, d.uLo, 0⟩)).i =
      d.lHi := by
    rcases hprog with h1 | h2
    · exact h1
    · omega
  rw [hi_done] at hcnt_le hle_sum hfwd hbwd
  have hst_all : (Memory.spec 0).clientState s₀ (twoPointerEmitProg d) =
      (Memory.spec 0).clientState s₀ (iterate twoPtrStep d N ⟨d.lLo, d.uLo, 0⟩) := by
    unfold twoPointerEmitProg; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (twoPointerEmitProg d) =
      ((Memory.spec 0).clientResult s₀ (iterate twoPtrStep d N ⟨d.lLo, d.uLo, 0⟩)).cnt := by
    unfold twoPointerEmitProg; rw [clientResult_bind, clientResult_pure]
  refine ⟨⟨hlo_l, hlo_u, hfit_sum.of_le (by omega), hsf⟩,
    by unfold twoPointerEmitProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [hres_all]; unfold twoPointerEmitProg
       rw [memoryCost_bind', memoryCost_pure]
       have := hle_sum; dsimp only [N] at hmc; omega,
    by rw [hres_all]; omega,
    by rw [hres_all]; exact hcnt_le,
    by rw [hst_all, hres_all]; exact hsfr,
    fun a ha => by rw [hst_all]; exact hframe a ha,
    fun t ht => by rw [hst_all]; rw [hres_all] at ht; exact hfwd t ht,
    fun i h1 h2 h3 => by rw [hst_all, hres_all]; exact hbwd i h1 h2 h3,
    fun t₁ t₂ h12 h2 => by rw [hst_all]; rw [hres_all] at h2; exact hsort t₁ t₂ h12 h2⟩

end

/-! ### Part 2: Write-only length-1 gap emitter (`gapEmitProg`) -/

public section

/-- Four-word descriptor for `gapEmitProg`: emits `(0, 0, c)` for every `c ∈ [0, σ) \ U[uLo..uHi)`
into the write-only output stream via `Memory.allocDirty 3`. -/
structure GapEmitArgs where
  /-- Base address of sorted root outgoing characters `U`. -/
  uBase : ℕ
  /-- Start index `uLo` in `U`. -/
  uLo : ℕ
  /-- End index `uHi` in `U` (`uLo ≤ uHi`). -/
  uHi : ℕ
  /-- Alphabet upper bound `σ`. -/
  sigma : ℕ

/-- Faithful four-word encoding of `GapEmitArgs`. -/
word_enc_structure encGapEmitArgs : GapEmitArgs where
  uBase : wordWords, uLo : wordWords, uHi : wordWords, sigma : wordWords

/-- Registered `WordEncoding` for `GapEmitArgs`. -/
instance : WordEncoding GapEmitArgs := ⟨4, encGapEmitArgs⟩

end

private structure GapEmitState where
  c : ℕ
  j : ℕ
  cnt : ℕ

private word_enc_structure encGapEmitState : GapEmitState where
  c : wordWords, j : wordWords, cnt : wordWords

private instance : WordEncoding GapEmitState := ⟨3, encGapEmitState⟩

private def gapEmitStep (x : GapEmitArgs × GapEmitState) : Memory.Prog GapEmitState := do
  let d := x.1
  let st := x.2
  if st.j < d.uHi then
    let b ← Memory.read (d.uBase + st.j)
    if st.c = b then
      pure ⟨st.c + 1, st.j + 1, st.cnt⟩
    else
      let p ← Memory.allocDirty 3
      Memory.write p 0
      Memory.write (p + 1) 0
      Memory.write (p + 2) st.c
      pure ⟨st.c + 1, st.j, st.cnt + 1⟩
  else
    let p ← Memory.allocDirty 3
    Memory.write p 0
    Memory.write (p + 1) 0
    Memory.write (p + 2) st.c
    pure ⟨st.c + 1, st.j, st.cnt + 1⟩

private abbrev GapEmitStepSafe (w : ℕ) (x : GapEmitArgs × GapEmitState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  Fits w 3 ∧ Fits w (d.uBase + st.j) ∧ Fits w (s.frontier + 3) ∧
    Fits w (st.c + 1) ∧ Fits w (st.j + 1) ∧ Fits w (st.cnt + 1)

private theorem gapEmitStep_realizes :
    Realizes .exact gapEmitStep (appendWords encGapEmitArgs encGapEmitState) encGapEmitState
      GapEmitStepSafe (fun _ _ => 0) := by
  unfold gapEmitStep
  realize
  all_goals
    rcases h with ⟨h3, hu, hfr, hc, hj, hcnt⟩
    first
      | exact h3 | exact hu | exact hc | exact hj | exact hcnt
      | exact hfr.of_le (by omega)

private theorem one_le_memoryCost_gapEmitStep (x : GapEmitArgs × GapEmitState)
    (s : Memory.State) : 1 ≤ memoryCost (gapEmitStep x) s := by
  unfold gapEmitStep; dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_allocDirty]; omega

public section

/-- Write-only output-sensitive Word-RAM kernel emitting `(0, 0, c)` for every
`c ∈ [0, d.sigma) \ U[d.uLo..d.uHi)` via `Memory.allocDirty 3`. -/
def gapEmitProg (d : GapEmitArgs) : Memory.Prog ℕ := do
  let st ← iterate gapEmitStep d d.sigma ⟨0, d.uLo, 0⟩
  pure st.cnt

/-- Safety precondition for `gapEmitProg`. -/
def GapEmitSafe (w : ℕ) (d : GapEmitArgs) (s : Memory.State) : Prop :=
  iterationSafe gapEmitStep GapEmitStepSafe w d d.sigma ⟨0, d.uLo, 0⟩ s

/-- `realize` certificate for `gapEmitProg` (`Realizes .exact`, zero local work). -/
theorem gapEmitProg_realizes :
    Realizes .exact gapEmitProg encGapEmitArgs wordWords GapEmitSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact gapEmitProg encGapEmitArgs wordWords GapEmitSafe
      (fun d s => iterationWork gapEmitStep (fun _ _ => 0) d d.sigma ⟨0, d.uLo, 0⟩ s) := by
    unfold gapEmitProg
    realize [gapEmitStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le gapEmitStep one_le_memoryCost_gapEmitStep d d.sigma
    ⟨0, d.uLo, 0⟩ s
  unfold gapEmitProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- **Complete Output-Sensitive Write-Only Specification of `gapEmitProg`**:
Given strictly sorted `U[uLo..uHi)` with values `< d.sigma` below `s₀.frontier`:
- Executes in `≤ 5 * ((d.uHi - d.uLo) + cnt)` memory ops (since `d.sigma = (d.uHi - d.uLo) + cnt`),
- Never modifies any address `< s₀.frontier`,
- Advances `s'.frontier = s₀.frontier + 3 * cnt`,
- Writes strictly increasing triples `(0, 0, c)` for the exact set
  `{ c < d.sigma | ∀ j ∈ [uLo, uHi), U[j] ≠ c }`. -/
theorem gapEmitProg_spec {w : ℕ} (d : GapEmitArgs) {s₀ : Memory.State}
    (hlo_u : d.uLo ≤ d.uHi)
    (hu_fr : d.uBase + d.uHi ≤ s₀.frontier)
    (hu_lt : ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) < d.sigma)
    (hu_sort : ∀ j₁ j₂, d.uLo ≤ j₁ → j₁ < j₂ → j₂ < d.uHi →
      s₀.mem (d.uBase + j₁) < s₀.mem (d.uBase + j₂))
    (hfit_u : Fits w (d.uBase + d.uHi + 1))
    (hfit_sig : Fits w (d.sigma + 1))
    (hfit_out : Fits w (s₀.frontier + 3 * d.sigma + 3))
    (hfit3 : Fits w 3) :
    let s' := (Memory.spec 0).clientState s₀ (gapEmitProg d)
    let cnt := (Memory.spec 0).clientResult s₀ (gapEmitProg d)
    GapEmitSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (gapEmitProg d)) ∧
      memoryCost (gapEmitProg d) s₀ ≤ 5 * ((d.uHi - d.uLo) + cnt) ∧
      d.sigma = (d.uHi - d.uLo) + cnt ∧ cnt ≤ d.sigma ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      (∀ t < cnt, s'.mem (s₀.frontier + 3 * t) = 0 ∧
        s'.mem (s₀.frontier + 3 * t + 1) = 0 ∧
        s'.mem (s₀.frontier + 3 * t + 2) < d.sigma ∧
        ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ s'.mem (s₀.frontier + 3 * t + 2)) ∧
      (∀ c < d.sigma, (∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ c) →
        ∃ t < cnt, s'.mem (s₀.frontier + 3 * t + 2) = c) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < cnt →
        s'.mem (s₀.frontier + 3 * t₁ + 2) < s'.mem (s₀.frontier + 3 * t₂ + 2)) := by
  let Inv : ℕ → GapEmitState → Memory.State → Prop := fun k st s =>
    st.c = k ∧ k ≤ d.sigma ∧ d.uLo ≤ st.j ∧ st.j ≤ d.uHi ∧
    st.c = (st.j - d.uLo) + st.cnt ∧
    s.frontier = s₀.frontier + 3 * st.cnt ∧
    (∀ a < s₀.frontier, s.mem a = s₀.mem a) ∧
    (∀ j, d.uLo ≤ j → j < st.j → s₀.mem (d.uBase + j) < st.c) ∧
    (∀ j, st.j ≤ j → j < d.uHi → st.c ≤ s₀.mem (d.uBase + j)) ∧
    (∀ t < st.cnt, s.mem (s₀.frontier + 3 * t) = 0 ∧ s.mem (s₀.frontier + 3 * t + 1) = 0 ∧
      s.mem (s₀.frontier + 3 * t + 2) < st.c ∧
      ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ s.mem (s₀.frontier + 3 * t + 2)) ∧
    (∀ c < st.c, (∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ c) →
      ∃ t < st.cnt, s.mem (s₀.frontier + 3 * t + 2) = c) ∧
    (∀ t₁ t₂, t₁ < t₂ → t₂ < st.cnt →
      s.mem (s₀.frontier + 3 * t₁ + 2) < s.mem (s₀.frontier + 3 * t₂ + 2))
  have hstep : ∀ k < d.sigma, ∀ st s, Inv k st s →
      GapEmitStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (gapEmitStep (d, st))) ∧
      memoryCost (gapEmitStep (d, st)) s ≤ 5 ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (gapEmitStep (d, st)))
        ((Memory.spec 0).clientState s (gapEmitStep (d, st))) := by
    intro k hk st s ⟨hc_k, _, hj1, hj2, hsum, hsfr, hframe, hlt_j, hge_j, hfwd, hbwd, hsort⟩
    have hsafe : GapEmitStepSafe w (d, st) s := by
      dsimp only [GapEmitStepSafe]
      exact ⟨hfit3, hfit_u.of_le (by omega), hfit_out.of_le (by omega), hfit_sig.of_le (by omega),
        hfit_u.of_le (by omega), hfit_sig.of_le (by omega)⟩
    have hemit_inv : ∀ (hne_c : ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ st.c)
        (hge_next : ∀ j, st.j ≤ j → j < d.uHi → st.c + 1 ≤ s₀.mem (d.uBase + j)),
        Inv (k + 1) ⟨st.c + 1, st.j, st.cnt + 1⟩
          ⟨Function.update (Function.update (Function.update s.mem s.frontier 0)
            (s.frontier + 1) 0) (s.frontier + 2) st.c, s.frontier + 3⟩ := fun hne_c hge_next => by
      dsimp only [Inv]
      have hm'_old : ∀ q < s.frontier,
          (Function.update (Function.update (Function.update s.mem s.frontier 0)
            (s.frontier + 1) 0) (s.frontier + 2) st.c) q = s.mem q := fun q hq => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      refine ⟨by omega, by omega, hj1, hj2, by omega, by omega,
        fun q hq => (hm'_old q (by omega)).trans (hframe q hq),
        fun j h1 h2 => lt_trans (hlt_j j h1 h2) (Nat.lt_succ_self _), hge_next,
        fun t ht => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
          · rw [hm'_old _ (by omega), hm'_old _ (by omega), hm'_old _ (by omega)]
            obtain ⟨h1, h2, h3, h4⟩ := hfwd t hlt
            exact ⟨h1, h2, by omega, h4⟩
          · subst heq
            refine ⟨by rw [← hsfr, Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_self],
              by rw [← hsfr, Function.update_of_ne (by omega), Function.update_self],
              by rw [← hsfr, Function.update_self]; omega,
              fun j h1 h2 => by rw [← hsfr, Function.update_self]; exact hne_c j h1 h2⟩,
        fun c hc hne => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
          · obtain ⟨t, ht, hteq⟩ := hbwd c hlt hne
            exact ⟨t, by omega, by rw [hm'_old _ (by omega)]; exact hteq⟩
          · subst heq; exact ⟨st.cnt, by omega, by rw [← hsfr, Function.update_self]⟩,
        fun t₁ t₂ h12 h2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
          · rw [hm'_old _ (by omega), hm'_old _ (by omega)]; exact hsort t₁ t₂ h12 hlt
          · subst heq
            rw [hm'_old _ (by omega), ← hsfr, Function.update_self]
            exact (hfwd t₁ h12).2.2.1⟩
    by_cases hj : st.j < d.uHi
    · have hb_eq : s.mem (d.uBase + st.j) = s₀.mem (d.uBase + st.j) := hframe _ (by omega)
      set b := s₀.mem (d.uBase + st.j)
      by_cases hcb : st.c = b
      · have hst : (Memory.spec 0).clientState s (gapEmitStep (d, st)) = s := by
          unfold gapEmitStep; dsimp only
          rw [ite_eq_left hj, clientState_bind_read, hb_eq, ite_eq_left hcb, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (gapEmitStep (d, st)) =
            ⟨st.c + 1, st.j + 1, st.cnt⟩ := by
          unfold gapEmitStep; dsimp only
          rw [ite_eq_left hj, clientResult_bind_read, hb_eq, ite_eq_left hcb, clientResult_pure]
        refine ⟨hsafe,
          by unfold gapEmitStep; dsimp only; rw [ite_eq_left hj]
             refine validHistory_read_bind (by omega) ?_; rw [hb_eq, ite_eq_left hcb]
             exact validHistory_pure w _ _,
          by unfold gapEmitStep; dsimp only; rw [ite_eq_left hj]
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_eq,
               ite_eq_left hcb, memoryCost_pure]
             omega,
          by rw [hst, hres]; dsimp only [Inv]
             refine ⟨by omega, by omega, by omega, by omega, by omega, hsfr, hframe,
               fun j h1 h2 => by
                 rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
                 · exact lt_trans (hlt_j j h1 hlt) (Nat.lt_succ_self _)
                 · subst heq; omega,
               fun j h1 h2 => by
                 have hlt := hu_sort st.j j hj1 (by omega) h2; omega,
               fun t ht => by
                 obtain ⟨h1, h2, h3, h4⟩ := hfwd t ht; exact ⟨h1, h2, by omega, h4⟩,
               fun c hc hne => by
                 rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
                 · exact hbwd c hlt hne
                 · subst heq; exact absurd hcb.symm (hne st.j hj1 hj),
               hsort⟩⟩
      · have hlt_cb : st.c < b := by have := hge_j st.j le_rfl hj; omega
        have hge_next : ∀ j, st.j ≤ j → j < d.uHi → st.c + 1 ≤ s₀.mem (d.uBase + j) :=
            fun j h1 h2 => by
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · omega
          · have := hu_sort st.j j hj1 hlt h2; omega
        have hne_c : ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ st.c := fun j h1 h2 => by
          by_cases hlt : j < st.j
          · exact ne_of_lt (hlt_j j h1 hlt)
          · have := hge_next j (by omega) h2; omega
        have hst : (Memory.spec 0).clientState s (gapEmitStep (d, st)) =
            ⟨Function.update (Function.update (Function.update s.mem s.frontier 0)
              (s.frontier + 1) 0) (s.frontier + 2) st.c, s.frontier + 3⟩ := by
          unfold gapEmitStep; dsimp only
          rw [ite_eq_left hj, clientState_bind_read, hb_eq, ite_eq_right hcb, clientState_bind,
            clientState_allocDirty, clientResult_allocDirty, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (gapEmitStep (d, st)) =
            ⟨st.c + 1, st.j, st.cnt + 1⟩ := by
          unfold gapEmitStep; dsimp only
          rw [ite_eq_left hj, clientResult_bind_read, hb_eq, ite_eq_right hcb, clientResult_bind,
            clientState_allocDirty, clientResult_allocDirty, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        refine ⟨hsafe,
          by unfold gapEmitStep; dsimp only; rw [ite_eq_left hj]
             refine validHistory_read_bind (by omega) ?_; rw [hb_eq, ite_eq_right hcb]
             refine validHistory_allocDirty_bind (hfit_out.of_le (by omega)) ?_
             refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
             refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
             exact validHistory_write_bind (by dsimp only; omega) (hfit_sig.of_le (by omega))
               (validHistory_pure w _ _),
          by unfold gapEmitStep; dsimp only; rw [ite_eq_left hj]
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_eq,
               ite_eq_right hcb, memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
               clientState_allocDirty, memoryCost_bind', memoryCost_write, clientState_write,
               memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
               memoryCost_write, memoryCost_pure],
          by rw [hst, hres]; exact hemit_inv hne_c hge_next⟩
    · have hj_eq : st.j = d.uHi := by omega
      have hne_c : ∀ j, d.uLo ≤ j → j < d.uHi → s₀.mem (d.uBase + j) ≠ st.c := fun j h1 h2 =>
        ne_of_lt (hlt_j j h1 (by omega))
      have hst : (Memory.spec 0).clientState s (gapEmitStep (d, st)) =
          ⟨Function.update (Function.update (Function.update s.mem s.frontier 0)
            (s.frontier + 1) 0) (s.frontier + 2) st.c, s.frontier + 3⟩ := by
        unfold gapEmitStep; dsimp only
        rw [ite_eq_right hj, clientState_bind, clientState_allocDirty, clientResult_allocDirty,
          clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (gapEmitStep (d, st)) =
          ⟨st.c + 1, st.j, st.cnt + 1⟩ := by
        unfold gapEmitStep; dsimp only
        rw [ite_eq_right hj, clientResult_bind, clientState_allocDirty, clientResult_allocDirty,
          clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      refine ⟨hsafe,
        by unfold gapEmitStep; dsimp only; rw [ite_eq_right hj]
           refine validHistory_allocDirty_bind (hfit_out.of_le (by omega)) ?_
           refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
           refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
           exact validHistory_write_bind (by dsimp only; omega) (hfit_sig.of_le (by omega))
             (validHistory_pure w _ _),
        by unfold gapEmitStep; dsimp only; rw [ite_eq_right hj]
           rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
             clientState_allocDirty, memoryCost_bind', memoryCost_write, clientState_write,
             memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
             memoryCost_write, memoryCost_pure]
           omega,
        by rw [hst, hres]; exact hemit_inv hne_c (fun _ h1 h2 => by omega)⟩
  have hloop : ∀ m k, k + m ≤ d.sigma → ∀ st s, Inv k st s →
      iterationSafe gapEmitStep GapEmitStepSafe w d m st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate gapEmitStep d m st)) ∧
      memoryCost (iterate gapEmitStep d m st) s ≤ 5 * m ∧
      Inv (k + m) ((Memory.spec 0).clientResult s (iterate gapEmitStep d m st))
        ((Memory.spec 0).clientState s (iterate gapEmitStep d m st)) := by
    intro m; induction m with
    | zero =>
      intro k _ st s hinv
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hinv⟩
    | succ m ih =>
      intro k hkm st s hinv
      obtain ⟨hs1, hv1, hmc1, hinv1⟩ := hstep k (by omega) st s hinv
      obtain ⟨hs2, hv2, hmc2, hinv2⟩ := ih (k + 1) (by omega) _ _ hinv1
      refine ⟨⟨hs1, hs2⟩,
        by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']; omega,
        by dsimp only [iterate]
           rw [clientResult_bind, clientState_bind, show k + (m + 1) = k + 1 + m by omega]
           exact hinv2⟩
  obtain ⟨hsf, hv, hmc, hinv⟩ := hloop d.sigma 0 (by omega) ⟨0, d.uLo, 0⟩ s₀
    ⟨rfl, Nat.zero_le _, le_rfl, hlo_u, by dsimp only; omega, by dsimp only; omega,
      fun _ _ => rfl, fun _ h1 h2 => absurd h2 (by dsimp only at h2; omega),
      fun _ _ _ => Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rcases hinv with ⟨hc_e, _, hj1, hj2, hsum, hsfr, hframe, _, hge_j, hfwd, hbwd, hsort⟩
  have hc_sig : ((Memory.spec 0).clientResult s₀ (iterate gapEmitStep d d.sigma ⟨0, d.uLo, 0⟩)).c =
      d.sigma := by omega
  have hj_done : ((Memory.spec 0).clientResult s₀ (iterate gapEmitStep d d.sigma ⟨0, d.uLo, 0⟩)).j =
      d.uHi := by
    by_contra hne
    have hlt := hu_lt _ hj1 (by omega)
    have hge := hge_j _ le_rfl (by omega)
    omega
  rw [hc_sig] at hsum hfwd hbwd
  rw [hj_done] at hsum
  have hst_all : (Memory.spec 0).clientState s₀ (gapEmitProg d) =
      (Memory.spec 0).clientState s₀ (iterate gapEmitStep d d.sigma ⟨0, d.uLo, 0⟩) := by
    unfold gapEmitProg; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (gapEmitProg d) =
      ((Memory.spec 0).clientResult s₀ (iterate gapEmitStep d d.sigma ⟨0, d.uLo, 0⟩)).cnt := by
    unfold gapEmitProg; rw [clientResult_bind, clientResult_pure]
  refine ⟨hsf,
    by unfold gapEmitProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold gapEmitProg
       rw [memoryCost_bind', memoryCost_pure, clientResult_bind, clientResult_pure]; omega,
    by rw [hres_all]; exact hsum,
    by rw [hres_all]; omega,
    by rw [hst_all, hres_all]; exact hsfr,
    fun a ha => by rw [hst_all]; exact hframe a ha,
    fun t ht => by rw [hst_all]; rw [hres_all] at ht; exact hfwd t ht,
    fun c h1 h2 => by rw [hst_all, hres_all]; exact hbwd c h1 h2,
    fun t₁ t₂ h12 h2 => by rw [hst_all]; rw [hres_all] at h2; exact hsort t₁ t₂ h12 h2⟩

end

end Papers.arxiv_2307_01967
