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
# Shared Write-Only Word-RAM MAW Emission Primitives (`swap12Prog`, `emitSingleListProg`)

Provides two output-sensitive Word-RAM kernels shared by both the two-string algorithms
(Lemmas 1–2, Theorem 2, Corollary 1) and the valid general-`k` Theorem 3 algorithms
(`B = 1^k` and `z = 1` zero bit):
1. `swap12Prog`: `O(V)` in-place involution swapping class codes `1 ↔ 2` (leaving `0, 3` fixed),
   allowing `B = 01` and `△`/`∪` to reuse the exact `B = 10` emission pipeline in-place.
2. `emitSingleListProg`: `O(cnt)` write-only length-1 emitter outputting `(0, 0, c)` for every
   `c` in a sorted slice `arr[lo..hi)` (used for length-1 MAWs of `B = 10`, `B = 01`, and `z = 1`).

## Main definitions

* `Papers.arxiv_2307_01967.Swap12Args`, `swapCode12`, `swap12Prog`, `Swap12Safe`.
* `Papers.arxiv_2307_01967.SingleEmitArgs`, `emitSingleListProg`, `SingleEmitSafe`.

## Main results

* `swap12Prog_realizes`, `swap12Prog_spec`.
* `emitSingleListProg_realizes`, `emitSingleListProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: In-place `1 ↔ 2` class involution (`swap12Prog`) -/

public section

/-- Two-word descriptor for `swap12Prog`. -/
structure Swap12Args where
  /-- Base address of class array. -/
  base : ℕ
  /-- Length of array. -/
  len : ℕ

/-- Faithful two-word encoding of `Swap12Args`. -/
word_enc_structure encSwap12Args : Swap12Args where
  base : wordWords, len : wordWords

/-- Registered `WordEncoding` for `Swap12Args`. -/
instance : WordEncoding Swap12Args := ⟨2, encSwap12Args⟩

/-- Swap class codes `1 ↔ 2` while fixing `0`, `3`, and all values `≥ 3`. -/
@[expose] def swapCode12 (x : ℕ) : ℕ :=
  if x = 1 then 2 else if x = 2 then 1 else x

/-- Evaluation equation for `swapCode12`. -/
theorem swapCode12_val (x : ℕ) :
    swapCode12 x = if x = 1 then 2 else if x = 2 then 1 else x := rfl

end

private def swap12Step (x : Swap12Args × ℕ) : Memory.Prog ℕ := do
  let d := x.1
  let i := x.2
  let v ← Memory.read (d.base + i)
  if v = 1 then
    Memory.write (d.base + i) 2
    pure (i + 1)
  else if v = 2 then
    Memory.write (d.base + i) 1
    pure (i + 1)
  else
    pure (i + 1)

private abbrev Swap12StepSafe (w : ℕ) (x : Swap12Args × ℕ) (_ : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (x.1.base + x.2) ∧ Fits w (x.2 + 1)

private theorem swap12Step_realizes :
    Realizes .exact swap12Step (appendWords encSwap12Args wordWords) wordWords
      Swap12StepSafe (fun _ _ => 0) := by
  unfold swap12Step
  realize
  all_goals
    rcases h with ⟨h2, hb, hi⟩
    first | exact h2 | exact hb | exact hi | exact h2.of_le (by omega)

private theorem one_le_memoryCost_swap12Step (x : Swap12Args × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (swap12Step x) s := by
  unfold swap12Step; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(len)` in-place involution swapping `1 ↔ 2` in `[base, base + len)`. -/
def swap12Prog (d : Swap12Args) : Memory.Prog ℕ :=
  iterate swap12Step d d.len 0

/-- Safety precondition for `swap12Prog`. -/
def Swap12Safe (w : ℕ) (d : Swap12Args) (s : Memory.State) : Prop :=
  iterationSafe swap12Step Swap12StepSafe w d d.len 0 s

/-- `realize` certificate for `swap12Prog` (`Realizes .exact`, zero local work). -/
theorem swap12Prog_realizes :
    Realizes .exact swap12Prog encSwap12Args wordWords Swap12Safe (fun _ _ => 0) := by
  have hraw : Realizes .exact swap12Prog encSwap12Args wordWords Swap12Safe
      (fun d s => iterationWork swap12Step (fun _ _ => 0) d d.len 0 s) := by
    unfold swap12Prog
    realize [swap12Step_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le swap12Step one_le_memoryCost_swap12Step d d.len 0 s
  unfold swap12Prog
  omega

/-- Specification of `swap12Prog`: `≤ 2 * d.len` ops, swaps `1 ↔ 2` in `[base, base + len)`,
and leaves frontier and all outside addresses unchanged. -/
theorem swap12Prog_spec {w : ℕ} (d : Swap12Args) {s₀ : Memory.State}
    (hfr : d.base + d.len ≤ s₀.frontier)
    (hfit : Fits w (d.base + d.len)) (hfit2 : Fits w 2) :
    let s' := (Memory.spec 0).clientState s₀ (swap12Prog d)
    Swap12Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (swap12Prog d)) ∧
      memoryCost (swap12Prog d) s₀ ≤ 2 * d.len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.base ≤ a ∧ a < d.base + d.len) → s'.mem a = s₀.mem a) ∧
      (∀ i < d.len, s'.mem (d.base + i) = swapCode12 (s₀.mem (d.base + i))) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun k idx s =>
    k = idx ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.base ≤ a ∧ a < d.base + k) → s.mem a = s₀.mem a) ∧
    (∀ i < k, s.mem (d.base + i) = swapCode12 (s₀.mem (d.base + i)))
  have hstep : ∀ k < d.len, ∀ idx s, Inv k idx s →
      Swap12StepSafe w (d, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (swap12Step (d, idx))) ∧
      memoryCost (swap12Step (d, idx)) s ≤ 2 ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (swap12Step (d, idx)))
        ((Memory.spec 0).clientState s (swap12Step (d, idx))) := by
    intro k hk idx s ⟨rfl, hsfr, hframe, hdone⟩
    have hv_eq : s.mem (d.base + k) = s₀.mem (d.base + k) := hframe _ (by omega)
    set v := s₀.mem (d.base + k)
    have hsafe : Swap12StepSafe w (d, k) s := by
      dsimp only [Swap12StepSafe]
      exact ⟨hfit2, hfit.of_le (by omega), hfit.of_le (by omega)⟩
    by_cases h1 : v = 1
    · have hst : (Memory.spec 0).clientState s (swap12Step (d, k)) =
          ⟨Function.update s.mem (d.base + k) 2, s.frontier⟩ := by
        unfold swap12Step; dsimp only
        rw [clientState_bind_read, hv_eq, ite_eq_left h1, clientState_bind_write, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (swap12Step (d, k)) = k + 1 := by
        unfold swap12Step; dsimp only
        rw [clientResult_bind_read, hv_eq, ite_eq_left h1, clientResult_bind_write,
          clientResult_pure]
      refine ⟨hsafe,
        by unfold swap12Step; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hv_eq, ite_eq_left h1]
           exact validHistory_write_bind (by omega) hfit2 (validHistory_pure w _ _),
        by unfold swap12Step; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_eq,
             ite_eq_left h1, memoryCost_bind', memoryCost_write, memoryCost_pure],
        by rw [hst, hres]; refine ⟨rfl, hsfr, fun a ha => ?_, fun i hi => ?_⟩
           · dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
           · dsimp only
             rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
             · rw [Function.update_of_ne (by omega)]; exact hdone i hlt
             · rw [Function.update_self]; simp [swapCode12, v, h1]⟩
    · by_cases h2 : v = 2
      · have hst : (Memory.spec 0).clientState s (swap12Step (d, k)) =
            ⟨Function.update s.mem (d.base + k) 1, s.frontier⟩ := by
          unfold swap12Step; dsimp only
          rw [clientState_bind_read, hv_eq, ite_eq_right h1, ite_eq_left h2,
            clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (swap12Step (d, k)) = k + 1 := by
          unfold swap12Step; dsimp only
          rw [clientResult_bind_read, hv_eq, ite_eq_right h1, ite_eq_left h2,
            clientResult_bind_write, clientResult_pure]
        refine ⟨hsafe,
          by unfold swap12Step; dsimp only
             refine validHistory_read_bind (by omega) ?_
             rw [hv_eq, ite_eq_right h1, ite_eq_left h2]
             exact validHistory_write_bind (by omega) (hfit2.of_le (by omega))
               (validHistory_pure w _ _),
          by unfold swap12Step; dsimp only
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_eq,
               ite_eq_right h1, ite_eq_left h2, memoryCost_bind', memoryCost_write,
               memoryCost_pure],
          by rw [hst, hres]; refine ⟨rfl, hsfr, fun a ha => ?_, fun i hi => ?_⟩
             · dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
             · dsimp only
               rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
               · rw [Function.update_of_ne (by omega)]; exact hdone i hlt
               · rw [Function.update_self]; simp [swapCode12, v, h2]⟩
      · have hst : (Memory.spec 0).clientState s (swap12Step (d, k)) = s := by
          unfold swap12Step; dsimp only
          rw [clientState_bind_read, hv_eq, ite_eq_right h1, ite_eq_right h2, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (swap12Step (d, k)) = k + 1 := by
          unfold swap12Step; dsimp only
          rw [clientResult_bind_read, hv_eq, ite_eq_right h1, ite_eq_right h2, clientResult_pure]
        refine ⟨hsafe,
          by unfold swap12Step; dsimp only
             refine validHistory_read_bind (by omega) ?_
             rw [hv_eq, ite_eq_right h1, ite_eq_right h2]; exact validHistory_pure w _ _,
          by unfold swap12Step; dsimp only
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_eq,
               ite_eq_right h1, ite_eq_right h2, memoryCost_pure]; omega,
          by rw [hst, hres]; refine ⟨rfl, hsfr, fun a ha => ?_, fun i hi => ?_⟩
             · exact hframe a (by omega)
             · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
               · exact hdone i hlt
               · rw [hv_eq]; simp [swapCode12, v, h1, h2]⟩
  have hloop : ∀ m k, k + m ≤ d.len → ∀ idx s, Inv k idx s →
      iterationSafe swap12Step Swap12StepSafe w d m idx s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate swap12Step d m idx)) ∧
      memoryCost (iterate swap12Step d m idx) s ≤ 2 * m ∧
      Inv (k + m) ((Memory.spec 0).clientResult s (iterate swap12Step d m idx))
        ((Memory.spec 0).clientState s (iterate swap12Step d m idx)) := by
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
    hloop d.len 0 (by omega) 0 s₀
      ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [Nat.zero_add] at hframe' hdone'
  exact ⟨hsf, hv, hmc, hfr', hframe', hdone'⟩


end

/-! ### Part 2: Write-only length-1 slice emitter (`emitSingleListProg`) -/

public section

/-- Three-word descriptor for `emitSingleListProg`: emits `(0, 0, arr[p])` for `p ∈ [lo, hi)`. -/
structure SingleEmitArgs where
  /-- Base address of character array. -/
  arrBase : ℕ
  /-- Start index `lo`. -/
  lo : ℕ
  /-- End index `hi` (`lo ≤ hi`). -/
  hi : ℕ

/-- Faithful three-word encoding of `SingleEmitArgs`. -/
word_enc_structure encSingleEmitArgs : SingleEmitArgs where
  arrBase : wordWords, lo : wordWords, hi : wordWords

/-- Registered `WordEncoding` for `SingleEmitArgs`. -/
instance : WordEncoding SingleEmitArgs := ⟨3, encSingleEmitArgs⟩

end

private structure SingleEmitState where
  i : ℕ
  cnt : ℕ

private word_enc_structure encSingleEmitState : SingleEmitState where
  i : wordWords, cnt : wordWords

private instance : WordEncoding SingleEmitState := ⟨2, encSingleEmitState⟩

private def singleEmitStep (x : SingleEmitArgs × SingleEmitState) :
    Memory.Prog SingleEmitState := do
  let d := x.1
  let st := x.2
  let c ← Memory.read (d.arrBase + st.i)
  let p ← Memory.allocDirty 3
  Memory.write p 0
  Memory.write (p + 1) 0
  Memory.write (p + 2) c
  pure ⟨st.i + 1, st.cnt + 1⟩

private abbrev SingleEmitStepSafe (w : ℕ) (x : SingleEmitArgs × SingleEmitState)
    (s : Memory.State) : Prop :=
  Fits w 3 ∧ Fits w (x.1.arrBase + x.2.i) ∧ Fits w (s.frontier + 3) ∧
    Fits w (x.2.i + 1) ∧ Fits w (x.2.cnt + 1)

private theorem singleEmitStep_realizes :
    Realizes .exact singleEmitStep (appendWords encSingleEmitArgs encSingleEmitState)
      encSingleEmitState SingleEmitStepSafe (fun _ _ => 0) := by
  unfold singleEmitStep
  realize
  all_goals
    rcases h with ⟨h3, ha, hfr, hi, hc⟩
    first | exact h3 | exact ha | exact hi | exact hc | exact hfr.of_le (by omega)

private theorem one_le_memoryCost_singleEmitStep (x : SingleEmitArgs × SingleEmitState)
    (s : Memory.State) : 1 ≤ memoryCost (singleEmitStep x) s := by
  unfold singleEmitStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- Write-only `O(hi - lo)` emitter outputting `(0, 0, arr[p])` for `p ∈ [lo, hi)`. -/
def emitSingleListProg (d : SingleEmitArgs) : Memory.Prog ℕ := do
  let st ← iterate singleEmitStep d (d.hi - d.lo) ⟨d.lo, 0⟩
  pure st.cnt

/-- Safety precondition for `emitSingleListProg`. -/
def SingleEmitSafe (w : ℕ) (d : SingleEmitArgs) (s : Memory.State) : Prop :=
  d.lo ≤ d.hi ∧ iterationSafe singleEmitStep SingleEmitStepSafe w d (d.hi - d.lo) ⟨d.lo, 0⟩ s

/-- `realize` certificate for `emitSingleListProg` (`Realizes .exact`, zero local work). -/
theorem emitSingleListProg_realizes :
    Realizes .exact emitSingleListProg encSingleEmitArgs wordWords SingleEmitSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact emitSingleListProg encSingleEmitArgs wordWords SingleEmitSafe
      (fun d s => iterationWork singleEmitStep (fun _ _ => 0) d (d.hi - d.lo) ⟨d.lo, 0⟩ s) := by
    unfold emitSingleListProg
    realize [singleEmitStep_realizes]
    all_goals
      rcases h with ⟨h1, h2⟩
      first | exact h1 | exact h2
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le singleEmitStep one_le_memoryCost_singleEmitStep d
    (d.hi - d.lo) ⟨d.lo, 0⟩ s
  unfold emitSingleListProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- Specification of `emitSingleListProg`: `≤ 5 * (hi - lo)` ops, returns `hi - lo`,
advances `frontier` by `3 * (hi - lo)`, preserves all addresses `< s₀.frontier`, and writes
`(0, 0, s₀.mem (arrBase + (lo + t)))` at `s₀.frontier + 3 * t`. -/
theorem emitSingleListProg_spec {w : ℕ} (d : SingleEmitArgs) {s₀ : Memory.State}
    (hle : d.lo ≤ d.hi) (hfr : d.arrBase + d.hi ≤ s₀.frontier)
    (hfit_vals : ∀ p, d.lo ≤ p → p < d.hi → Fits w (s₀.mem (d.arrBase + p)))
    (hfit_arr : Fits w (d.arrBase + d.hi))
    (hfit_out : Fits w (s₀.frontier + 3 * (d.hi - d.lo) + 3)) (hfit3 : Fits w 3) :
    let s' := (Memory.spec 0).clientState s₀ (emitSingleListProg d)
    let cnt := (Memory.spec 0).clientResult s₀ (emitSingleListProg d)
    SingleEmitSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (emitSingleListProg d)) ∧
      memoryCost (emitSingleListProg d) s₀ ≤ 5 * (d.hi - d.lo) ∧
      cnt = d.hi - d.lo ∧
      s'.frontier = s₀.frontier + 3 * (d.hi - d.lo) ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      (∀ t < d.hi - d.lo, s'.mem (s₀.frontier + 3 * t) = 0 ∧
        s'.mem (s₀.frontier + 3 * t + 1) = 0 ∧
        s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.arrBase + (d.lo + t))) := by
  let Inv : ℕ → SingleEmitState → Memory.State → Prop := fun k st s =>
    st.i = d.lo + k ∧ st.cnt = k ∧ k ≤ d.hi - d.lo ∧
    s.frontier = s₀.frontier + 3 * k ∧
    (∀ a < s₀.frontier, s.mem a = s₀.mem a) ∧
    (∀ t < k, s.mem (s₀.frontier + 3 * t) = 0 ∧ s.mem (s₀.frontier + 3 * t + 1) = 0 ∧
      s.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.arrBase + (d.lo + t)))
  have hstep : ∀ k < d.hi - d.lo, ∀ st s, Inv k st s →
      SingleEmitStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (singleEmitStep (d, st))) ∧
      memoryCost (singleEmitStep (d, st)) s ≤ 5 ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (singleEmitStep (d, st)))
        ((Memory.spec 0).clientState s (singleEmitStep (d, st))) := by
    intro k hk st s ⟨hi_eq, hc_eq, _, hsfr, hframe, hdone⟩
    have hc_mem : s.mem (d.arrBase + st.i) = s₀.mem (d.arrBase + (d.lo + k)) := by
      rw [hi_eq]; exact hframe _ (by omega)
    set c := s₀.mem (d.arrBase + (d.lo + k))
    have hst : (Memory.spec 0).clientState s (singleEmitStep (d, st)) =
        ⟨Function.update (Function.update (Function.update s.mem s.frontier 0)
          (s.frontier + 1) 0) (s.frontier + 2) c, s.frontier + 3⟩ := by
      unfold singleEmitStep; dsimp only
      rw [clientState_bind_read, hc_mem, clientState_bind, clientState_allocDirty,
        clientResult_allocDirty, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, clientState_pure]
    have hres : (Memory.spec 0).clientResult s (singleEmitStep (d, st)) =
        ⟨d.lo + k + 1, k + 1⟩ := by
      unfold singleEmitStep; dsimp only
      rw [clientResult_bind_read, hc_mem, clientResult_bind, clientState_allocDirty,
        clientResult_allocDirty, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, clientResult_pure, hi_eq, hc_eq]
    refine ⟨by dsimp only [SingleEmitStepSafe]; rw [hi_eq, hc_eq]
               exact ⟨hfit3, hfit_arr.of_le (by omega), hfit_out.of_le (by omega),
                 hfit_arr.of_le (by omega), hfit_arr.of_le (by omega)⟩,
      by unfold singleEmitStep; dsimp only; rw [hi_eq]
         refine validHistory_read_bind (by omega) ?_
         have hc_mem' : s.mem (d.arrBase + (d.lo + k)) = c := by rw [← hi_eq]; exact hc_mem
         rw [hc_mem']
         refine validHistory_allocDirty_bind (hfit_out.of_le (by omega)) ?_
         refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
         refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
         exact validHistory_write_bind (by dsimp only; omega) (hfit_vals (d.lo + k) (by omega)
           (by omega)) (validHistory_pure w _ _),
      by unfold singleEmitStep; dsimp only
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hc_mem,
           memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
           memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
           memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
           memoryCost_pure],
      by rw [hst, hres]; dsimp only [Inv]
         refine ⟨by omega, rfl, by omega, by omega, fun a ha => ?_, fun t ht => ?_⟩
         · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega)]
           exact hframe a ha
         · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
           · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               Function.update_of_ne (by omega)]
             have := hdone t hlt
             refine ⟨this.1, ?_, ?_⟩
             · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                 Function.update_of_ne (by omega)]
               exact this.2.1
             · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                 Function.update_of_ne (by omega)]
               exact this.2.2
           · refine ⟨by rw [← hsfr, Function.update_of_ne (by omega),
                 Function.update_of_ne (by omega), Function.update_self],
               by rw [← hsfr, Function.update_of_ne (by omega), Function.update_self],
               by rw [← hsfr, Function.update_self]⟩⟩
  have hloop : ∀ m k, k + m ≤ d.hi - d.lo → ∀ st s, Inv k st s →
      iterationSafe singleEmitStep SingleEmitStepSafe w d m st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate singleEmitStep d m st)) ∧
      memoryCost (iterate singleEmitStep d m st) s ≤ 5 * m ∧
      Inv (k + m) ((Memory.spec 0).clientResult s (iterate singleEmitStep d m st))
        ((Memory.spec 0).clientState s (iterate singleEmitStep d m st)) := by
    intro m; induction m with
    | zero =>
      intro k _ st s hi
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ m ih =>
      intro k hkm st s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstep k (by omega) st s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (k + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show k + (m + 1) = k + 1 + m by omega]; exact hi2⟩
  obtain ⟨hsf, hv, hmc, _, hc_e, _, hfr_e, hframe_e, hdone_e⟩ :=
    hloop (d.hi - d.lo) 0 (by omega) ⟨d.lo, 0⟩ s₀
      ⟨by dsimp only; omega, rfl, Nat.zero_le _, by omega, fun _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [Nat.zero_add] at hc_e hfr_e hdone_e
  have hst_all : (Memory.spec 0).clientState s₀ (emitSingleListProg d) =
      (Memory.spec 0).clientState s₀ (iterate singleEmitStep d (d.hi - d.lo) ⟨d.lo, 0⟩) := by
    unfold emitSingleListProg; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (emitSingleListProg d) =
      ((Memory.spec 0).clientResult s₀ (iterate singleEmitStep d (d.hi - d.lo) ⟨d.lo, 0⟩)).cnt := by
    unfold emitSingleListProg; rw [clientResult_bind, clientResult_pure]
  refine ⟨⟨hle, hsf⟩,
    by unfold emitSingleListProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold emitSingleListProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    by rw [hres_all, hc_e], by rw [hst_all, hfr_e],
    fun a ha => by rw [hst_all]; exact hframe_e a ha,
    fun t ht => by rw [hst_all]; exact hdone_e t ht⟩


end

end Papers.arxiv_2307_01967
