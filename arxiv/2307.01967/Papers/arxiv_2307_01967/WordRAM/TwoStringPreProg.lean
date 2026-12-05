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

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2307_01967.WordRAM.DAWGProg
public import Papers.arxiv_2307_01967.WordRAM.MawPipelineB10
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases
import Papers.arxiv_2307_01967.LCPTree
import Papers.arxiv_2307_01967.SuffixTreeDAWG

/-!
# Shared Bridges, Two-String Preprocessing, and Dispatch Programs

Provides reusable pure bridges (`outputList_eq_readMemSlice`, `readMemSlice_add`,
`decodeMawTriples_slice_add`, `ncard_eq_length_of_nodup`, `hasUniqueEndMarkers_appendSeps`,
`sigma_add_k_le_pow`, `not_infix_of_isSepNodeBool`, `oneZeroNodeClass_eq_zero_of_isSepNodeBool`,
`MawDawgState.congr_below`), the `O(V)` separator-node masking kernel `maskByNonSepProg`, the
certified `O(c · n)` preprocessing stage `twoStringPreProg`, and the `realize`-certified dispatch
programs (`twoStringDispatchProg`, `twoStringFixedProg`, `twoStringTheorem2Prog`) underlying
Lemmas 1–2, Theorem 2, and Corollary 1 in `TwoStringMawProg`.

## Main definitions

* `Papers.arxiv_2307_01967.encodeTwoStringInput`,
  `Papers.arxiv_2307_01967.encodeTwoStringWithBits`: canonical flat Word-RAM input encodings.
* `Papers.arxiv_2307_01967.maskByNonSepProg`: `O(V)` separator-node class zeroing kernel.
* `Papers.arxiv_2307_01967.twoStringPreProg`, `twoStringDispatchProg`, `twoStringFixedProg`,
  `twoStringTheorem2Prog`.

## Main results

* `Papers.arxiv_2307_01967.maskByNonSepProg_realizes`, `maskByNonSepProg_spec`.
* `Papers.arxiv_2307_01967.twoStringPreProg_realizes`, `twoStringPreProg_spec`.
* `Papers.arxiv_2307_01967.twoStringDispatchProg_realizes`, `twoStringFixedProg_realizes`,
  `twoStringTheorem2Prog_realizes`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Shared pure bridges (reused by `GeneralKMawProg`) -/

public section

/-- `outputList mem ptr` equals `readMemSlice mem (ptr + 1) len` when `mem ptr = len`. -/
theorem outputList_eq_readMemSlice {mem : ℕ → ℕ} {ptr len : ℕ} (h : mem ptr = len) :
    outputList mem ptr = readMemSlice mem (ptr + 1) len := by
  simp only [outputList, readMemSlice_val, h]

/-- `readMemSlice` splits over an additive length `a + b`. -/
theorem readMemSlice_add (mem : ℕ → ℕ) (base a b : ℕ) :
    readMemSlice mem base (a + b) =
      readMemSlice mem base a ++ readMemSlice mem (base + a) b := by
  rw [readMemSlice_val]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left
  intro i _; dsimp only [Function.comp_apply]; congr 1; omega

/-- `decodeMawTriples` over a concatenated slice splits into the two decoded lists. -/
theorem decodeMawTriples_slice_add (T : List ℕ) (mem : ℕ → ℕ) (base a b : ℕ) :
    decodeMawTriples T (readMemSlice mem base (3 * (a + b))) =
      decodeMawTriples T (readMemSlice mem base (3 * a)) ++
      decodeMawTriples T (readMemSlice mem (base + 3 * a) (3 * b)) := by
  apply List.ext_getElem
  · simp [decodeMawTriples_val, readMemSlice_val]
  · intro i hi1 hi2
    have hi : i < a + b := by simp [decodeMawTriples_val, readMemSlice_val] at hi1; omega
    rw [getElem_decodeMawTriples_slice T mem base (a + b) hi]
    have hlenA : (decodeMawTriples T (readMemSlice mem base (3 * a))).length = a := by
      simp [decodeMawTriples_val, readMemSlice_val]
    by_cases hia : i < a
    · rw [List.getElem_append_left (by omega), getElem_decodeMawTriples_slice T mem base a hia]
    · rw [List.getElem_append_right (by omega)]
      have hib : i - a < b := by omega
      have hsub : i - (decodeMawTriples T (readMemSlice mem base (3 * a))).length = i - a := by
        omega
      simp only [hsub, getElem_decodeMawTriples_slice T mem (base + 3 * a) b hib]
      have h0 : base + 3 * i = base + 3 * a + 3 * (i - a) := by omega
      rw [h0]

/-- Length of `decodeMawTriples T (readMemSlice mem base (3 * cnt))` is `cnt`. -/
theorem length_decodeMawTriples_slice (T : List ℕ) (mem : ℕ → ℕ) (base cnt : ℕ) :
    (decodeMawTriples T (readMemSlice mem base (3 * cnt))).length = cnt := by
  simp [decodeMawTriples_val, readMemSlice_val]

/-- `Set.ncard` of a set enumerated without duplicates by a list `l` equals `l.length`. -/
theorem ncard_eq_length_of_nodup {α : Type*} {s : Set α} {l : List α}
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ s) : s.ncard = l.length :=
  Set.ncard_eq_of_bijective (fun i hi => l[i]'hi)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem a).mpr ha); exact ⟨i, hi, rfl⟩)
    (fun i hi => (hmem _).mp (List.getElem_mem hi))
    (fun i j hi hj heq =>
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))

/-- Appending fresh sentinels `fun i => σ + i.val` to strings over `[0, σ)` satisfies
`HasUniqueEndMarkers`. -/
theorem hasUniqueEndMarkers_appendSeps_add {k σ : ℕ} {S : Fin k → List ℕ}
    (hchar : ∀ i : Fin k, ∀ c ∈ S i, c < σ) :
    HasUniqueEndMarkers (appendSeps S (fun i => σ + i.val)) (fun i => σ + i.val) :=
  hasUniqueEndMarkers_appendSeps S (fun i => σ + i.val)
    (fun i j c hc => lt_of_lt_of_le (hchar j c hc) (by omega))
    (fun i j h => Fin.ext (by dsimp only at h; omega))

/-- Polynomial alphabet bound lifts cleanly across `k` appended unique end-markers:
`σ ≤ (n + 1)^c → σ + k ≤ (n + k + 1)^(c + 1)`. -/
theorem sigma_add_k_le_pow {n k c σ : ℕ} (hσ : σ ≤ (n + 1) ^ c) :
    σ + k ≤ (n + k + 1) ^ (c + 1) := by
  by_cases hk : k = 0
  · subst hk; rw [Nat.add_zero, Nat.add_zero, Nat.pow_succ]
    calc σ ≤ (n + 1) ^ c := hσ
      _ = (n + 1) ^ c * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) ^ c * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  · cases c with
    | zero =>
      simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one] at hσ ⊢
      omega
    | succ c' =>
      have h1 : (n + 1) ^ (c' + 1) ≤ (n + k + 1) ^ (c' + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have h2 : k ≤ (n + k + 1) ^ (c' + 1) :=
        le_trans (by omega : k ≤ n + k + 1) (Nat.le_self_pow (by omega) (n + k + 1))
      have h3 : 2 ≤ n + k + 1 := by omega
      rw [Nat.pow_succ]
      calc σ + k ≤ (n + k + 1) ^ (c' + 1) + (n + k + 1) ^ (c' + 1) :=
            Nat.add_le_add (le_trans hσ h1) h2
        _ = (n + k + 1) ^ (c' + 1) * 2 := by ring
        _ ≤ (n + k + 1) ^ (c' + 1) * (n + k + 1) := Nat.mul_le_mul_left _ h3

/-- Any reachable separator node's `shortestNodeStr` cannot be a substring of any original `S i`. -/
theorem not_infix_of_isSepNodeBool {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {v : ℕ}
    (hrv : dawgReachable (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v)
    (hsf : isSepNodeBool (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps v = true) :
    ∀ i : Fin k, ¬ shortestNodeStr (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) v <:+: S i := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  intro i hsub
  have hw_lt : ∀ c ∈ shortestNodeStr T'.reverse tTree v, c < σ := fun c hc => by
    obtain ⟨pre, suf, hps⟩ := hsub
    exact hchar i c (by rw [← hps]; simp [hc])
  have hv0 : 0 < v := (isSepNodeBool_eq_true.mp hsf).1
  have hw_ne : shortestNodeStr T'.reverse tTree v ≠ [] := by
    intro hnil
    have hiso := spine_pruning_isomorphism hsep (isSuffixArray_suffixArray T'.reverse)
    dsimp only at hiso; rw [← ht_def] at hiso
    have := hiso.2.2.1 v 0 hrv ⟨[], .nil 0⟩ (by
      rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass, hnil,
        shortestNodeStr_zero])
    omega
  have hns := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep hw_ne hw_lt hrv
    (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' _)
  rw [← ht_def] at hns; rw [hns] at hsf; cases hsf

/-- Every character in `w <:+: S i` is `< σ`, hence `oneZeroNodeClass` vanishes on separator
nodes. -/
theorem oneZeroNodeClass_eq_zero_of_isSepNodeBool {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ} (i₀ : Fin k) (hne : ∃ j : Fin k, j ≠ i₀)
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {v : ℕ}
    (hrv : dawgReachable (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v)
    (hsf : isSepNodeBool (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps v = true) :
    oneZeroNodeClass S i₀ (shortestNodeStr (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) v) = 0 := by
  have hno := not_infix_of_isSepNodeBool hchar hsep_ge hsep hrv hsf
  obtain ⟨j, hj⟩ := hne
  set w := shortestNodeStr (concatStrings (appendSeps S seps)).reverse
    (buildLCPTree (concatStrings (appendSeps S seps)).length
      (suffixArray (concatStrings (appendSeps S seps)).reverse)
      (lcpArray (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse))) v
  have hle := oneZeroNodeClass_le_three S i₀ w
  have hne3 : oneZeroNodeClass S i₀ w ≠ 3 := fun h => hno i₀ (oneZeroNodeClass_eq_three_iff.mp h i₀)
  have hne1 : oneZeroNodeClass S i₀ w ≠ 1 := fun h =>
    hno j ((oneZeroNodeClass_eq_one_iff.mp h).1 j hj)
  have hne2 : oneZeroNodeClass S i₀ w ≠ 2 := fun h =>
    hno i₀ ((oneZeroNodeClass_eq_two_iff ⟨j, hj⟩).mp h).1
  omega

/-- Canonical flat Word-RAM input encoding for fixed-mode two-string queries:
`[σ, |S₀|, |S₁|] ++ S₀ ++ S₁`. -/
@[expose] def encodeTwoStringInput (S₀ S₁ : List ℕ) (σ : ℕ) : List ℕ :=
  [σ, S₀.length, S₁.length] ++ S₀ ++ S₁

/-- Evaluation equation for `encodeTwoStringInput`. -/
theorem encodeTwoStringInput_val (S₀ S₁ : List ℕ) (σ : ℕ) :
    encodeTwoStringInput S₀ S₁ σ = [σ, S₀.length, S₁.length] ++ S₀ ++ S₁ := rfl

/-- Canonical flat Word-RAM input encoding for Theorem 2 (including `B ∈ {0,1}²`):
`[σ, B 0, B 1, |S₀|, |S₁|] ++ S₀ ++ S₁`. -/
@[expose] def encodeTwoStringWithBits (S₀ S₁ : List ℕ) (B : Fin 2 → Bool) (σ : ℕ) : List ℕ :=
  [σ, if B 0 then 1 else 0, if B 1 then 1 else 0, S₀.length, S₁.length] ++ S₀ ++ S₁

/-- Evaluation equation for `encodeTwoStringWithBits`. -/
theorem encodeTwoStringWithBits_val (S₀ S₁ : List ℕ) (B : Fin 2 → Bool) (σ : ℕ) :
    encodeTwoStringWithBits S₀ S₁ B σ =
      [σ, if B 0 then 1 else 0, if B 1 then 1 else 0, S₀.length, S₁.length] ++ S₀ ++ S₁ := rfl

/-- Length of `encodeTwoStringInput`. -/
theorem length_encodeTwoStringInput (S₀ S₁ : List ℕ) (σ : ℕ) :
    (encodeTwoStringInput S₀ S₁ σ).length = 3 + S₀.length + S₁.length := by
  simp [encodeTwoStringInput]; omega

/-- Length of `encodeTwoStringWithBits`. -/
theorem length_encodeTwoStringWithBits (S₀ S₁ : List ℕ) (B : Fin 2 → Bool) (σ : ℕ) :
    (encodeTwoStringWithBits S₀ S₁ B σ).length = 5 + S₀.length + S₁.length := by
  simp [encodeTwoStringWithBits]; omega

end

/-! ### Part 2: `maskByNonSepProg` — zero `cls[v]` on separator vertices -/

private def maskByNonSepStep (x : MaskByReachArgs × ℕ) : Memory.Prog ℕ := do
  let d := x.1
  let v := x.2
  let sf ← Memory.read (d.reachBase + v)
  if sf = 0 then
    pure (v + 1)
  else
    Memory.write (d.clsBase + v) 0
    pure (v + 1)

private abbrev MaskByNonSepStepSafe (w : ℕ) (x : MaskByReachArgs × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.reachBase + x.2) ∧ Fits w (x.1.clsBase + x.2) ∧ Fits w (x.2 + 1)

private theorem maskByNonSepStep_realizes :
    Realizes .exact maskByNonSepStep (appendWords encMaskByReachArgs wordWords) wordWords
      MaskByNonSepStepSafe (fun _ _ => 0) := by
  unfold maskByNonSepStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3⟩
    first | exact h1 | exact h2 | exact h3

private theorem one_le_memoryCost_maskByNonSepStep (x : MaskByReachArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (maskByNonSepStep x) s := by
  unfold maskByNonSepStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(V)` in-place pass zeroing `clsBase[v]` whenever `sepFlag[v] ≠ 0` (`reachBase` holds
`sepFlag`). -/
def maskByNonSepProg (d : MaskByReachArgs) : Memory.Prog ℕ :=
  iterate maskByNonSepStep d d.V 0

/-- Safety precondition for `maskByNonSepProg`. -/
def MaskByNonSepSafe (w : ℕ) (d : MaskByReachArgs) (s : Memory.State) : Prop :=
  iterationSafe maskByNonSepStep MaskByNonSepStepSafe w d d.V 0 s

/-- `realize` certificate for `maskByNonSepProg` (`Realizes .exact`, zero local work). -/
theorem maskByNonSepProg_realizes :
    Realizes .exact maskByNonSepProg encMaskByReachArgs wordWords MaskByNonSepSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact maskByNonSepProg encMaskByReachArgs wordWords MaskByNonSepSafe
      (fun d s => iterationWork maskByNonSepStep (fun _ _ => 0) d d.V 0 s) := by
    unfold maskByNonSepProg
    realize [maskByNonSepStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le maskByNonSepStep one_le_memoryCost_maskByNonSepStep d d.V 0 s
  unfold maskByNonSepProg; omega

/-- Complete specification of `maskByNonSepProg`: runs in `≤ 2 * V` ops, preserves `frontier` and
all addresses outside `[clsBase, clsBase + V)`, zeroes `clsBase[v]` when `sepFlag[v] ≠ 0`, and
preserves `clsBase[v]` when `sepFlag[v] = 0`. -/
theorem maskByNonSepProg_spec {w : ℕ} (d : MaskByReachArgs) {s₀ : Memory.State}
    (hdisj : d.reachBase + d.V ≤ d.clsBase ∨ d.clsBase + d.V ≤ d.reachBase)
    (hfr_r : d.reachBase + d.V ≤ s₀.frontier) (hfr_c : d.clsBase + d.V ≤ s₀.frontier)
    (hfit_r : Fits w (d.reachBase + d.V)) (hfit_c : Fits w (d.clsBase + d.V)) :
    let s' := (Memory.spec 0).clientState s₀ (maskByNonSepProg d)
    MaskByNonSepSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (maskByNonSepProg d)) ∧
      memoryCost (maskByNonSepProg d) s₀ ≤ 2 * d.V ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.clsBase ≤ a ∧ a < d.clsBase + d.V) → s'.mem a = s₀.mem a) ∧
      (∀ v < d.V, s'.mem (d.clsBase + v) =
        if s₀.mem (d.reachBase + v) = 0 then s₀.mem (d.clsBase + v) else 0) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun k idx s =>
    k = idx ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.clsBase ≤ a ∧ a < d.clsBase + k) → s.mem a = s₀.mem a) ∧
    (∀ v < k, s.mem (d.clsBase + v) =
      if s₀.mem (d.reachBase + v) = 0 then s₀.mem (d.clsBase + v) else 0)
  have hstep : ∀ k < d.V, ∀ idx s, Inv k idx s →
      MaskByNonSepStepSafe w (d, idx) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (maskByNonSepStep (d, idx))) ∧
      memoryCost (maskByNonSepStep (d, idx)) s ≤ 2 ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (maskByNonSepStep (d, idx)))
        ((Memory.spec 0).clientState s (maskByNonSepStep (d, idx))) := by
    intro k hk idx s ⟨rfl, hsfr, hframe, hdone⟩
    have hr_m : s.mem (d.reachBase + k) = s₀.mem (d.reachBase + k) := hframe _ (by omega)
    have hsafe : MaskByNonSepStepSafe w (d, k) s := by
      dsimp only [MaskByNonSepStepSafe]
      exact ⟨hfit_r.of_le (by omega), hfit_c.of_le (by omega), hfit_c.of_le (by omega)⟩
    by_cases hr0 : s₀.mem (d.reachBase + k) = 0
    · have hst : (Memory.spec 0).clientState s (maskByNonSepStep (d, k)) = s := by
        unfold maskByNonSepStep; dsimp only
        rw [clientState_bind_read, hr_m, ite_eq_left hr0, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (maskByNonSepStep (d, k)) = k + 1 := by
        unfold maskByNonSepStep; dsimp only
        rw [clientResult_bind_read, hr_m, ite_eq_left hr0, clientResult_pure]
      refine ⟨hsafe,
        by unfold maskByNonSepStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hr_m, ite_eq_left hr0]
           exact validHistory_pure w _ _,
        by unfold maskByNonSepStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_m,
             ite_eq_left hr0, memoryCost_pure]; omega,
        by rw [hst, hres]; dsimp only [Inv]
           refine ⟨rfl, hsfr, fun a ha => hframe a (by omega), fun v hv => ?_⟩
           rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
           · exact hdone v hlt
           · rw [ite_eq_left hr0]; exact hframe _ (by omega)⟩
    · have hst : (Memory.spec 0).clientState s (maskByNonSepStep (d, k)) =
          ⟨Function.update s.mem (d.clsBase + k) 0, s.frontier⟩ := by
        unfold maskByNonSepStep; dsimp only
        rw [clientState_bind_read, hr_m, ite_eq_right hr0, clientState_bind_write, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (maskByNonSepStep (d, k)) = k + 1 := by
        unfold maskByNonSepStep; dsimp only
        rw [clientResult_bind_read, hr_m, ite_eq_right hr0, clientResult_bind_write,
          clientResult_pure]
      refine ⟨hsafe,
        by unfold maskByNonSepStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hr_m, ite_eq_right hr0]
           exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _),
        by unfold maskByNonSepStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_m,
             ite_eq_right hr0, memoryCost_bind', memoryCost_write, memoryCost_pure],
        by rw [hst, hres]; dsimp only [Inv]
           refine ⟨rfl, hsfr, fun a ha => ?_, fun v hv => ?_⟩
           · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
           · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
             · rw [Function.update_of_ne (by omega)]; exact hdone v hlt
             · rw [Function.update_self, ite_eq_right hr0]⟩
  have hloop : ∀ m k, k + m ≤ d.V → ∀ idx s, Inv k idx s →
      iterationSafe maskByNonSepStep MaskByNonSepStepSafe w d m idx s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate maskByNonSepStep d m idx)) ∧
      memoryCost (iterate maskByNonSepStep d m idx) s ≤ 2 * m ∧
      Inv (k + m) ((Memory.spec 0).clientResult s (iterate maskByNonSepStep d m idx))
        ((Memory.spec 0).clientState s (iterate maskByNonSepStep d m idx)) := by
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

/-! ### Part 3: Two-string preprocessing and dispatch programs -/

/-- Stage 1 of two-string preprocessing: reads input dimensions, allocates a single contiguous
`94 * n' + 18`-word buffer, appends `$₀, $₁`, and constructs `DAWG(S₀$₀, S₁$₁)`. -/
def twoStringStage1Prog (hdr : ℕ) : Memory.Prog (((ℕ × ℕ) × ℕ) × DAWGCoreOut) := do
  let sigma ← Memory.read 1
  let len0 ← Memory.read (2 + hdr)
  let len1 ← Memory.read (3 + hdr)
  let n := len0 + len1
  let n' := n + 2
  let base ← Memory.allocDirty (94 * n' + 18)
  let outTextBase := base + 2
  let origPosBase := base + n' + 2
  let sepRevPosBase := base + 2 * n' + 2
  let revPosToStrBase := base + 2 * n' + 4
  let arenaBase := base + 3 * n' + 4
  let _ ← appendSepsProg ⟨2, n, sigma, 2 + hdr, 4 + hdr, base, outTextBase, origPosBase,
    sepRevPosBase, revPosToStrBase⟩
  let out ← dawgCoreProg ⟨outTextBase, sepRevPosBase, arenaBase, n', 2⟩
  pure (((base, n'), sigma), out)

/-- Safety precondition for `twoStringStage1Prog`. -/
def TwoStringStage1Safe (w : ℕ) (hdr : ℕ) (s₀ : Memory.State) : Prop :=
  let sigma := s₀.mem 1
  let len0 := s₀.mem (2 + hdr)
  let len1 := s₀.mem (3 + hdr)
  let n := len0 + len1
  let n' := n + 2
  let base := s₀.frontier
  let outTextBase := base + 2
  let origPosBase := base + n' + 2
  let sepRevPosBase := base + 2 * n' + 2
  let revPosToStrBase := base + 2 * n' + 4
  let arenaBase := base + 3 * n' + 4
  let sA : Memory.State := ⟨s₀.mem, base + (94 * n' + 18)⟩
  let pApp := appendSepsProg ⟨2, n, sigma, 2 + hdr, 4 + hdr, base, outTextBase, origPosBase,
    sepRevPosBase, revPosToStrBase⟩
  let s1 := (Memory.spec 0).clientState sA pApp
  Fits w (4 + hdr) ∧ Fits w (base + (94 * n' + 18)) ∧
    AppendSepsSafe w ⟨2, n, sigma, 2 + hdr, 4 + hdr, base, outTextBase, origPosBase,
      sepRevPosBase, revPosToStrBase⟩ sA ∧
    DAWGCoreSafe w ⟨outTextBase, sepRevPosBase, arenaBase, n', 2⟩ s1

/-- `realize` certificate for `twoStringStage1Prog` (`Realizes .exact`, zero local work). -/
theorem twoStringStage1Prog_realizes :
    Realizes .exact twoStringStage1Prog wordWords
      (appendWords (appendWords (appendWords wordWords wordWords) wordWords) encDAWGCoreOut)
      TwoStringStage1Safe (fun _ _ => 0) := by
  unfold twoStringStage1Prog
  realize [appendSepsProg_realizes, dawgCoreProg_realizes]
  all_goals
    rcases h with ⟨h4h, htot, hApp, hCore⟩
    first | exact hApp | exact hCore | exact h4h.of_le (by omega) | exact htot.of_le (by omega)

/-- Five-word output descriptor returned by `twoStringPreProg`. -/
structure TwoPreOut where
  /-- Base address of the contiguous `(94 * n' + 18)`-word workspace. -/
  base : ℕ
  /-- Extended concatenated string length `n' = |S₀| + |S₁| + 2`. -/
  n' : ℕ
  /-- Alphabet upper bound `σ`. -/
  sigma : ℕ
  /-- Number of LCP-tree nodes `V`. -/
  V : ℕ
  /-- Number of pruned DAWG edges `prunedE`. -/
  prunedE : ℕ

/-- Faithful five-word encoding of `TwoPreOut`. -/
word_enc_structure encTwoPreOut : TwoPreOut where
  base : wordWords, n' : wordWords, sigma : wordWords, V : wordWords, prunedE : wordWords

/-- Registered `WordEncoding` for `TwoPreOut`. -/
instance : WordEncoding TwoPreOut := ⟨5, encTwoPreOut⟩

/-- Build the `Case1EmitArgs` descriptor from `TwoPreOut`. -/
abbrev TwoPreOut.toCase1Args (p : TwoPreOut) : Case1EmitArgs :=
  let arenaBase := p.base + 3 * p.n' + 4
  ⟨p.V, p.n', arenaBase + 30 * p.n', arenaBase + 7 * p.n', arenaBase + 5 * p.n',
    arenaBase + 13 * p.n', p.base + p.n' + 2, arenaBase + 32 * p.n',
    arenaBase + 34 * p.n' + 2, arenaBase + 37 * p.n' + 2, p.base + 72 * p.n' + 14⟩

/-- Build the `MawScratchArgs` descriptor from `TwoPreOut`. -/
abbrev TwoPreOut.toScratchArgs (p : TwoPreOut) : MawScratchArgs :=
  ⟨p.prunedE, p.base + 74 * p.n' + 14⟩

/-- Vertex count projection of `TwoPreOut.toCase1Args`. -/
theorem TwoPreOut.toCase1Args_V (p : TwoPreOut) : p.toCase1Args.V = p.V := rfl

/-- Edge count projection of `TwoPreOut.toScratchArgs`. -/
theorem TwoPreOut.toScratchArgs_E (p : TwoPreOut) : p.toScratchArgs.E = p.prunedE := rfl

/-- Preprocessing stage for two-string MAW computation parameterized by header offset `hdr`
(`0` for `encodeTwoStringInput`, `2` for `encodeTwoStringWithBits`). Runs `twoStringStage1Prog`,
computes bottom-up 2-bit node classes, and masks out unreachable and separator vertices. -/
def twoStringPreProg (hdr : ℕ) : Memory.Prog TwoPreOut := do
  let st1 ← twoStringStage1Prog hdr
  let base := st1.1.1.1
  let n' := st1.1.1.2
  let sigma := st1.1.2
  let out := st1.2
  let sepRevPosBase := base + 2 * n' + 2
  let arenaBase := base + 3 * n' + 4
  let clsBase := base + 72 * n' + 14
  let sepRevPos0 ← Memory.read sepRevPosBase
  let _ ← twoStringMaskProg ⟨arenaBase + 30 * n', arenaBase + 13 * n', arenaBase + 32 * n',
    arenaBase + 37 * n' + 2, arenaBase + 67 * n' + 10, clsBase, sepRevPos0, out.V⟩
  let _ ← maskByReachProg ⟨arenaBase + 40 * n' + 2, clsBase, out.V⟩
  let _ ← maskByNonSepProg ⟨arenaBase + 30 * n', clsBase, out.V⟩
  pure ⟨base, n', sigma, out.V, out.prunedE⟩

/-- Safety precondition for `twoStringPreProg`. -/
def TwoStringPreSafe (w : ℕ) (hdr : ℕ) (s₀ : Memory.State) : Prop :=
  let st1 := (Memory.spec 0).clientResult s₀ (twoStringStage1Prog hdr)
  let s2 := (Memory.spec 0).clientState s₀ (twoStringStage1Prog hdr)
  let base := st1.1.1.1
  let n' := st1.1.1.2
  let out := st1.2
  let sepRevPosBase := base + 2 * n' + 2
  let arenaBase := base + 3 * n' + 4
  let clsBase := base + 72 * n' + 14
  let sepRevPos0 := s2.mem sepRevPosBase
  let pMask := twoStringMaskProg ⟨arenaBase + 30 * n', arenaBase + 13 * n', arenaBase + 32 * n',
    arenaBase + 37 * n' + 2, arenaBase + 67 * n' + 10, clsBase, sepRevPos0, out.V⟩
  let s3 := (Memory.spec 0).clientState s2 pMask
  let pReach := maskByReachProg ⟨arenaBase + 40 * n' + 2, clsBase, out.V⟩
  let s4 := (Memory.spec 0).clientState s3 pReach
  Fits w 74 ∧ Fits w (base + (94 * n' + 18)) ∧ TwoStringStage1Safe w hdr s₀ ∧
    TwoMaskSafe w ⟨arenaBase + 30 * n', arenaBase + 13 * n', arenaBase + 32 * n',
      arenaBase + 37 * n' + 2, arenaBase + 67 * n' + 10, clsBase, sepRevPos0, out.V⟩ s2 ∧
    MaskByReachSafe w ⟨arenaBase + 40 * n' + 2, clsBase, out.V⟩ s3 ∧
    MaskByNonSepSafe w ⟨arenaBase + 30 * n', clsBase, out.V⟩ s4

/-- `realize` certificate for `twoStringPreProg` (`Realizes .exact`, zero local work). -/
theorem twoStringPreProg_realizes :
    Realizes .exact twoStringPreProg wordWords encTwoPreOut TwoStringPreSafe (fun _ _ => 0) := by
  unfold twoStringPreProg
  realize [twoStringStage1Prog_realizes, twoStringMaskProg_realizes,
    maskByReachProg_realizes, maskByNonSepProg_realizes]
  all_goals
    rcases h with ⟨h74, htot, hS1, hMask, hReach, hNS⟩
    first
      | exact hS1 | exact hMask | exact hReach | exact hNS
      | exact htot.of_le (by omega) | exact h74.of_le (by omega)

/-- Output-emitting dispatch stage for all 5 two-string query modes:
- `0`: `B = 10` (`MAW(S₀) \ MAW(S₁)`)
- `1`: `B = 01` (`MAW(S₁) \ MAW(S₀)`)
- `2`: `B = 11` (`MAW(S₀) ∩ MAW(S₁)`)
- `3`: symmetric difference (`MAW(S₀) △ MAW(S₁)`)
- `≥ 4`: union (`MAW(S₀) ∪ MAW(S₁)`). -/
@[expose] def twoStringDispatchProg
    (x : ((Case1EmitArgs × MawScratchArgs) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let d := x.1.1.1
  let sc := x.1.1.2
  let sigma := x.1.2
  let mode := x.2
  let outPtr ← Memory.allocDirty 1
  if mode = 0 then
    let c ← runB10Pipeline (d, sc)
    Memory.write outPtr (3 * c)
    pure outPtr
  else if mode = 1 then
    let _ ← swap12Prog ⟨d.cls, d.V⟩
    let c ← runB10Pipeline (d, sc)
    Memory.write outPtr (3 * c)
    pure outPtr
  else if mode = 2 then
    let c ← runB11Pipeline ((d, sc), sigma)
    Memory.write outPtr (3 * c)
    pure outPtr
  else if mode = 3 then
    let c1 ← runB10Pipeline (d, sc)
    let _ ← swap12Prog ⟨d.cls, d.V⟩
    let c2 ← runB10Pipeline (d, sc)
    Memory.write outPtr (3 * (c1 + c2))
    pure outPtr
  else
    let c1 ← runB10Pipeline (d, sc)
    let _ ← swap12Prog ⟨d.cls, d.V⟩
    let c2 ← runB10Pipeline (d, sc)
    let c3 ← runB11Pipeline ((d, sc), sigma)
    Memory.write outPtr (3 * (c1 + c2 + c3))
    pure outPtr

/-- Safety precondition for `twoStringDispatchProg`. -/
def TwoStringDispatchSafe (w : ℕ) (x : ((Case1EmitArgs × MawScratchArgs) × ℕ) × ℕ)
    (s₀ : Memory.State) : Prop :=
  let d := x.1.1.1
  let sc := x.1.1.2
  let sigma := x.1.2
  let mode := x.2
  let s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
  Fits w 3 ∧
  if mode = 0 then
    let c := (Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc))
    B10PipelineSafe w (d, sc) s1 ∧ Fits w (3 * c)
  else if mode = 1 then
    let s2 := (Memory.spec 0).clientState s1 (swap12Prog ⟨d.cls, d.V⟩)
    let c := (Memory.spec 0).clientResult s2 (runB10Pipeline (d, sc))
    Swap12Safe w ⟨d.cls, d.V⟩ s1 ∧ B10PipelineSafe w (d, sc) s2 ∧ Fits w (3 * c)
  else if mode = 2 then
    let c := (Memory.spec 0).clientResult s1 (runB11Pipeline ((d, sc), sigma))
    B11PipelineSafe w ((d, sc), sigma) s1 ∧ Fits w (3 * c)
  else if mode = 3 then
    let c1 := (Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc))
    let s2 := (Memory.spec 0).clientState s1 (runB10Pipeline (d, sc))
    let s3 := (Memory.spec 0).clientState s2 (swap12Prog ⟨d.cls, d.V⟩)
    let c2 := (Memory.spec 0).clientResult s3 (runB10Pipeline (d, sc))
    B10PipelineSafe w (d, sc) s1 ∧ Swap12Safe w ⟨d.cls, d.V⟩ s2 ∧
      B10PipelineSafe w (d, sc) s3 ∧ Fits w (3 * (c1 + c2))
  else
    let c1 := (Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc))
    let s2 := (Memory.spec 0).clientState s1 (runB10Pipeline (d, sc))
    let s3 := (Memory.spec 0).clientState s2 (swap12Prog ⟨d.cls, d.V⟩)
    let c2 := (Memory.spec 0).clientResult s3 (runB10Pipeline (d, sc))
    let s4 := (Memory.spec 0).clientState s3 (runB10Pipeline (d, sc))
    let c3 := (Memory.spec 0).clientResult s4 (runB11Pipeline ((d, sc), sigma))
    B10PipelineSafe w (d, sc) s1 ∧ Swap12Safe w ⟨d.cls, d.V⟩ s2 ∧
      B10PipelineSafe w (d, sc) s3 ∧ B11PipelineSafe w ((d, sc), sigma) s4 ∧
      Fits w (3 * (c1 + c2 + c3))

/-- `realize` certificate for `twoStringDispatchProg` (`Realizes .exact`, zero local work). -/
theorem twoStringDispatchProg_realizes :
    Realizes .exact twoStringDispatchProg
      (appendWords (appendWords (appendWords encCase1EmitArgs encMawScratchArgs) wordWords)
        wordWords)
      wordWords TwoStringDispatchSafe (fun _ _ => 0) := by
  unfold twoStringDispatchProg
  realize [runB10Pipeline_realizes, runB11Pipeline_realizes, swap12Prog_realizes]
  all_goals
    dsimp only [TwoStringDispatchSafe] at h
    first
      | exact h.1.of_le (by omega)
      | (have hbody := h.2
         simp only [*, ↓reduceIte] at hbody
         first
           | exact hbody.1
           | exact hbody.2
           | exact hbody.2.1
           | exact hbody.2.2
           | exact hbody.2.2.1
           | exact hbody.2.2.2
           | exact hbody.2.2.2.1
           | exact hbody.2.2.2.2
           | exact hbody.2.2.2.2.of_le (by omega)
           | exact hbody.2.2.2.of_le (by omega))

/-- Adapter expanding `TwoPreOut` into `(Case1EmitArgs, MawScratchArgs, σ)` and calling
`twoStringDispatchProg`. -/
@[expose] def twoStringDispatchFromPre (x : TwoPreOut × ℕ) : Memory.Prog ℕ :=
  let p := x.1
  let arenaBase := p.base + 3 * p.n' + 4
  let d : Case1EmitArgs :=
    ⟨p.V, p.n', arenaBase + 30 * p.n', arenaBase + 7 * p.n', arenaBase + 5 * p.n',
      arenaBase + 13 * p.n', p.base + p.n' + 2, arenaBase + 32 * p.n',
      arenaBase + 34 * p.n' + 2, arenaBase + 37 * p.n' + 2, p.base + 72 * p.n' + 14⟩
  twoStringDispatchProg (((d, ⟨p.prunedE, p.base + 74 * p.n' + 14⟩), p.sigma), x.2)

/-- Safety precondition for `twoStringDispatchFromPre`. -/
def TwoStringDispatchFromPreSafe (w : ℕ) (x : TwoPreOut × ℕ) (s₀ : Memory.State) : Prop :=
  Fits w 74 ∧ Fits w (x.1.base + (94 * x.1.n' + 18)) ∧
    TwoStringDispatchSafe w (((x.1.toCase1Args, x.1.toScratchArgs), x.1.sigma), x.2) s₀

/-- `realize` certificate for `twoStringDispatchFromPre`. -/
theorem twoStringDispatchFromPre_realizes :
    Realizes .exact twoStringDispatchFromPre (appendWords encTwoPreOut wordWords) wordWords
      TwoStringDispatchFromPreSafe (fun _ _ => 0) := by
  unfold twoStringDispatchFromPre
  realize [twoStringDispatchProg_realizes]
  all_goals
    rcases h with ⟨h74, htot, hd⟩
    first | exact hd | exact htot.of_le (by omega) | exact h74.of_le (by omega)

/-- Fixed-mode two-string MAW program reading `encodeTwoStringInput S₀ S₁ σ`. -/
@[expose] def twoStringFixedProg (mode : ℕ) (_ : Unit) : Memory.Prog ℕ := do
  let st ← twoStringPreProg 0
  twoStringDispatchFromPre (st, mode)

/-- Safety precondition for `twoStringFixedProg`. -/
def TwoStringFixedSafe (mode : ℕ) (w : ℕ) (_ : Unit) (s₀ : Memory.State) : Prop :=
  Fits w mode ∧ TwoStringPreSafe w 0 s₀ ∧
    TwoStringDispatchFromPreSafe w ((Memory.spec 0).clientResult s₀ (twoStringPreProg 0), mode)
      ((Memory.spec 0).clientState s₀ (twoStringPreProg 0))

/-- `realize` certificate for `twoStringFixedProg mode`. -/
theorem twoStringFixedProg_realizes (mode : ℕ) :
    Realizes .exact (twoStringFixedProg mode) unitWords wordWords (TwoStringFixedSafe mode)
      (fun _ _ => 0) := by
  unfold twoStringFixedProg
  realize [twoStringPreProg_realizes, twoStringDispatchFromPre_realizes]
  all_goals
    rcases h with ⟨hm, hp, hd⟩
    first | exact hm | exact hp | exact hd

/-- Uniform Theorem 2 program reading `encodeTwoStringWithBits S₀ S₁ B σ` and handling all
`B ∈ {01, 10, 11}`. -/
@[expose] def twoStringTheorem2Prog (_ : Unit) : Memory.Prog ℕ := do
  let b0 ← Memory.read 2
  let b1 ← Memory.read 3
  let mode := if b0 = 1 then (if b1 = 1 then 2 else 0) else 1
  let st ← twoStringPreProg 2
  twoStringDispatchFromPre (st, mode)

/-- Safety precondition for `twoStringTheorem2Prog`. -/
def TwoStringTheorem2Safe (w : ℕ) (_ : Unit) (s₀ : Memory.State) : Prop :=
  let b0 := s₀.mem 2
  let b1 := s₀.mem 3
  let mode := if b0 = 1 then (if b1 = 1 then 2 else 0) else 1
  Fits w 3 ∧ TwoStringPreSafe w 2 s₀ ∧
    TwoStringDispatchFromPreSafe w ((Memory.spec 0).clientResult s₀ (twoStringPreProg 2), mode)
      ((Memory.spec 0).clientState s₀ (twoStringPreProg 2))

/-- `realize` certificate for `twoStringTheorem2Prog`. -/
theorem twoStringTheorem2Prog_realizes :
    Realizes .exact twoStringTheorem2Prog unitWords wordWords TwoStringTheorem2Safe
      (fun _ _ => 0) := by
  unfold twoStringTheorem2Prog
  realize [twoStringPreProg_realizes, twoStringDispatchFromPre_realizes]
  all_goals
    rcases h with ⟨h3, hp, hd⟩
    first | exact h3 | exact hp | exact hd | exact h3.of_le (by omega)

/-- Constructor for `TwoStringDispatchSafe` when `mode = 0`. -/
theorem twoStringDispatchSafe_mode0 {w σ : ℕ} {d : Case1EmitArgs} {sc : MawScratchArgs}
    {s₀ : Memory.State} : let s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
    Fits w 3 → B10PipelineSafe w (d, sc) s1 →
    Fits w (3 * (Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc))) →
    TwoStringDispatchSafe w (((d, sc), σ), 0) s₀ := fun h3 h1 hc => ⟨h3, h1, hc⟩

/-- Constructor for `TwoStringDispatchSafe` when `mode = 1`. -/
theorem twoStringDispatchSafe_mode1 {w σ : ℕ} {d : Case1EmitArgs} {sc : MawScratchArgs}
    {s₀ : Memory.State} : let s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
    let s2 := (Memory.spec 0).clientState s1 (swap12Prog ⟨d.cls, d.V⟩)
    Fits w 3 → Swap12Safe w ⟨d.cls, d.V⟩ s1 → B10PipelineSafe w (d, sc) s2 →
    Fits w (3 * (Memory.spec 0).clientResult s2 (runB10Pipeline (d, sc))) →
    TwoStringDispatchSafe w (((d, sc), σ), 1) s₀ := fun h3 h1 h2 hc => ⟨h3, h1, h2, hc⟩

/-- Constructor for `TwoStringDispatchSafe` when `mode = 2`. -/
theorem twoStringDispatchSafe_mode2 {w σ : ℕ} {d : Case1EmitArgs} {sc : MawScratchArgs}
    {s₀ : Memory.State} : let s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
    Fits w 3 → B11PipelineSafe w ((d, sc), σ) s1 →
    Fits w (3 * (Memory.spec 0).clientResult s1 (runB11Pipeline ((d, sc), σ))) →
    TwoStringDispatchSafe w (((d, sc), σ), 2) s₀ := fun h3 h1 hc => ⟨h3, h1, hc⟩

/-- Constructor for `TwoStringDispatchSafe` when `mode = 3`. -/
theorem twoStringDispatchSafe_mode3 {w σ : ℕ} {d : Case1EmitArgs} {sc : MawScratchArgs}
    {s₀ : Memory.State} : let s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
    let s2 := (Memory.spec 0).clientState s1 (runB10Pipeline (d, sc))
    let s3 := (Memory.spec 0).clientState s2 (swap12Prog ⟨d.cls, d.V⟩)
    Fits w 3 → B10PipelineSafe w (d, sc) s1 → Swap12Safe w ⟨d.cls, d.V⟩ s2 →
    B10PipelineSafe w (d, sc) s3 →
    Fits w (3 * ((Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc)) +
      (Memory.spec 0).clientResult s3 (runB10Pipeline (d, sc)))) →
    TwoStringDispatchSafe w (((d, sc), σ), 3) s₀ := fun h3 h1 h2 h4 hc => ⟨h3, h1, h2, h4, hc⟩

/-- Constructor for `TwoStringDispatchSafe` when `mode ≥ 4`. -/
theorem twoStringDispatchSafe_mode_other {w σ mode : ℕ} {d : Case1EmitArgs} {sc : MawScratchArgs}
    {s₀ : Memory.State} (hm0 : mode ≠ 0) (hm1 : mode ≠ 1) (hm2 : mode ≠ 2) (hm3 : mode ≠ 3) :
    let s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
    let s2 := (Memory.spec 0).clientState s1 (runB10Pipeline (d, sc))
    let s3 := (Memory.spec 0).clientState s2 (swap12Prog ⟨d.cls, d.V⟩)
    let s4 := (Memory.spec 0).clientState s3 (runB10Pipeline (d, sc))
    Fits w 3 → B10PipelineSafe w (d, sc) s1 → Swap12Safe w ⟨d.cls, d.V⟩ s2 →
    B10PipelineSafe w (d, sc) s3 → B11PipelineSafe w ((d, sc), σ) s4 →
    Fits w (3 * ((Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc)) +
      (Memory.spec 0).clientResult s3 (runB10Pipeline (d, sc)) +
      (Memory.spec 0).clientResult s4 (runB11Pipeline ((d, sc), σ)))) →
    TwoStringDispatchSafe w (((d, sc), σ), mode) s₀ := fun h3 h1 h2 h4 h5 hc => by
  refine ⟨h3, ?_⟩; dsimp only
  rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3]
  exact ⟨h1, h2, h4, h5, hc⟩

/-- Constructor for `TwoStringFixedSafe`. -/
theorem twoStringFixedSafe_of {mode w : ℕ} {s₀ : Memory.State} :
    let r := (Memory.spec 0).clientResult s₀ (twoStringPreProg 0)
    let s := (Memory.spec 0).clientState s₀ (twoStringPreProg 0)
    Fits w mode → TwoStringPreSafe w 0 s₀ → Fits w 74 → Fits w (r.base + (94 * r.n' + 18)) →
    TwoStringDispatchSafe w (((r.toCase1Args, r.toScratchArgs), r.sigma), mode) s →
    TwoStringFixedSafe mode w () s₀ := fun hm hp h74 htot hd => ⟨hm, hp, h74, htot, hd⟩

/-- Constructor for `TwoStringTheorem2Safe`. -/
theorem twoStringTheorem2Safe_of {w : ℕ} {s₀ : Memory.State} :
    let r := (Memory.spec 0).clientResult s₀ (twoStringPreProg 2)
    let s := (Memory.spec 0).clientState s₀ (twoStringPreProg 2)
    let mode := if s₀.mem 2 = 1 then (if s₀.mem 3 = 1 then 2 else 0) else 1
    Fits w 3 → TwoStringPreSafe w 2 s₀ → Fits w 74 → Fits w (r.base + (94 * r.n' + 18)) →
    TwoStringDispatchSafe w (((r.toCase1Args, r.toScratchArgs), r.sigma), mode) s →
    TwoStringTheorem2Safe w () s₀ := fun h3 hp h74 htot hd => ⟨h3, hp, h74, htot, hd⟩

/-- Expansion equation for `twoStringDispatchProg`. -/
theorem twoStringDispatchProg_val (x : ((Case1EmitArgs × MawScratchArgs) × ℕ) × ℕ) :
    twoStringDispatchProg x = (do
      let d := x.1.1.1
      let sc := x.1.1.2
      let sigma := x.1.2
      let mode := x.2
      let outPtr ← Memory.allocDirty 1
      if mode = 0 then
        let c ← runB10Pipeline (d, sc)
        Memory.write outPtr (3 * c)
        pure outPtr
      else if mode = 1 then
        let _ ← swap12Prog ⟨d.cls, d.V⟩
        let c ← runB10Pipeline (d, sc)
        Memory.write outPtr (3 * c)
        pure outPtr
      else if mode = 2 then
        let c ← runB11Pipeline ((d, sc), sigma)
        Memory.write outPtr (3 * c)
        pure outPtr
      else if mode = 3 then
        let c1 ← runB10Pipeline (d, sc)
        let _ ← swap12Prog ⟨d.cls, d.V⟩
        let c2 ← runB10Pipeline (d, sc)
        Memory.write outPtr (3 * (c1 + c2))
        pure outPtr
      else
        let c1 ← runB10Pipeline (d, sc)
        let _ ← swap12Prog ⟨d.cls, d.V⟩
        let c2 ← runB10Pipeline (d, sc)
        let c3 ← runB11Pipeline ((d, sc), sigma)
        Memory.write outPtr (3 * (c1 + c2 + c3))
        pure outPtr) := rfl

/-- Expansion of `twoStringDispatchFromPre`. -/
theorem twoStringDispatchFromPre_val (p : TwoPreOut) (mode : ℕ) :
    twoStringDispatchFromPre (p, mode) =
      twoStringDispatchProg (((p.toCase1Args, p.toScratchArgs), p.sigma), mode) := rfl

/-- Expansion of `twoStringFixedProg`. -/
theorem twoStringFixedProg_val (mode : ℕ) :
    twoStringFixedProg mode () = (do
      let st ← twoStringPreProg 0
      twoStringDispatchFromPre (st, mode)) := rfl

/-- Expansion of `twoStringTheorem2Prog`. -/
theorem twoStringTheorem2Prog_val :
    twoStringTheorem2Prog () = (do
      let b0 ← Memory.read 2
      let b1 ← Memory.read 3
      let mode := if b0 = 1 then (if b1 = 1 then 2 else 0) else 1
      let st ← twoStringPreProg 2
      twoStringDispatchFromPre (st, mode)) := rfl

end

/-! ### Part 4: Stage specification (`twoStringPreProg_spec`) and `MawDawgState.congr_below` -/

public section

/-- `MawDawgState` is preserved whenever memory agrees on all addresses strictly below `cut`
and all eight read-only DAWG arrays lie below `cut`. -/
theorem MawDawgState.congr_below {k : ℕ} {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    {d : Case1EmitArgs} {E cut : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hD : MawDawgState S seps d E mem₁)
    (heq : ∀ a < cut, mem₂ a = mem₁ a)
    (hsf : d.sepFlag + d.V ≤ cut) (hpar : d.parent + d.V ≤ cut)
    (hdep : d.depth + d.V ≤ cut) (hrep : d.rep + d.V ≤ cut)
    (hop : d.origPos + d.Tlen ≤ cut) (hah : d.adjHead + (d.V + 1) ≤ cut)
    (hac : d.adjChar + E ≤ cut) (had : d.adjDst + E ≤ cut) :
    MawDawgState S seps d E mem₂ where
  hTlen := hD.hTlen
  hV := hD.hV
  hsep v hv := by rw [heq _ (by omega)]; exact hD.hsep v hv
  hpar v hv := by rw [heq _ (by omega)]; exact hD.hpar v hv
  hdep v hv := by rw [heq _ (by omega)]; exact hD.hdep v hv
  hrep v hv := by rw [heq _ (by omega)]; exact hD.hrep v hv
  horig i r hr := by
    have hlt : stringOffset (appendSeps S seps) i + r < d.Tlen := by
      have := stringOffset_add_length_le (appendSeps S seps) i
      have hlenj : (appendSeps S seps i).length = (S i).length + 1 := by simp [appendSeps_apply]
      rw [hD.hTlen]; omega
    rw [heq _ (by omega)]; exact hD.horig i r hr
  hah0 := by rw [heq _ (by omega)]; exact hD.hah0
  hah_mono v hv := by rw [heq _ (by omega), heq _ (by omega)]; exact hD.hah_mono v hv
  hah_end := by rw [heq _ (by omega)]; exact hD.hah_end
  hadj_fwd u hu p hp1 hp2 := by
    rw [heq _ (by omega)] at hp1; rw [heq _ (by omega)] at hp2
    have hpE : p < E := lt_of_lt_of_le hp2
      (le_trans (head_mono_le hD.hah_mono (show u + 1 ≤ d.V by omega) le_rfl) hD.hah_end.le)
    rw [heq _ (by omega), heq _ (by omega)]; exact hD.hadj_fwd u hu p hp1 hp2
  hadj_bwd u hu ch y hcy := by
    obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hD.hadj_bwd u hu ch y hcy
    have hpE : p < E := lt_of_lt_of_le hp2
      (le_trans (head_mono_le hD.hah_mono (show u + 1 ≤ d.V by omega) le_rfl) hD.hah_end.le)
    exact ⟨p, by rw [heq _ (by omega)]; exact hp1, by rw [heq _ (by omega)]; exact hp2,
      by rw [heq _ (by omega)]; exact hpc, by rw [heq _ (by omega)]; exact hpd⟩
  hadj_sort u hu p₁ p₂ hp1 h12 hp2 := by
    rw [heq _ (by omega)] at hp1; rw [heq _ (by omega)] at hp2
    have hp2E : p₂ < E := lt_of_lt_of_le hp2
      (le_trans (head_mono_le hD.hah_mono (show u + 1 ≤ d.V by omega) le_rfl) hD.hah_end.le)
    rw [heq _ (by omega), heq _ (by omega)]; exact hD.hadj_sort u hu p₁ p₂ hp1 h12 hp2

/-- Complete `O(c · n)` preprocessing specification for `twoStringPreProg`. -/
theorem twoStringPreProg_spec {w c hdr : ℕ} (S₀ S₁ : List ℕ) (σ : ℕ) {s₀ : Memory.State}
    (hchar0 : ∀ ch ∈ S₀, ch < σ) (hchar1 : ∀ ch ∈ S₁, ch < σ)
    (hσ_pow : σ ≤ (S₀.length + S₁.length + 1) ^ c)
    (hm1 : s₀.mem 1 = σ) (hml0 : s₀.mem (2 + hdr) = S₀.length)
    (hml1 : s₀.mem (3 + hdr) = S₁.length)
    (hmtext : ∀ p (hp : p < (S₀ ++ S₁).length), s₀.mem (4 + hdr + p) = (S₀ ++ S₁)[p])
    (hfr_eq : s₀.frontier = 4 + hdr + (S₀.length + S₁.length))
    (hhdr_le : hdr ≤ 2)
    (hfit_ws : Fits w (220 * (S₀.length + S₁.length + 1)))
    (hfit_sig : Fits w (σ + 2)) :
    let S : Fin 2 → List ℕ := ![S₀, S₁]
    let seps : Fin 2 → ℕ := fun i => σ + i.val
    let n := S₀.length + S₁.length
    let n' := n + 2
    let S' := appendSeps S seps
    let T' := concatStrings S'
    let sa := suffixArray T'.reverse
    let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
    let raw := rawDawgEdges T'.reverse sa tTree
    let res := (Memory.spec 0).clientResult s₀ (twoStringPreProg hdr)
    let s' := (Memory.spec 0).clientState s₀ (twoStringPreProg hdr)
    let d := res.toCase1Args
    let sc := res.toScratchArgs
    TwoStringPreSafe w hdr s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (twoStringPreProg hdr)) ∧
      memoryCost (twoStringPreProg hdr) s₀ ≤ (16 * n' + 3) * (c + 1) + 835 * n' + 120 ∧
      res.base = s₀.frontier ∧ res.n' = n' ∧ res.sigma = σ ∧
      s'.frontier = s₀.frontier + (94 * n' + 18) ∧
      d.Tlen = n' ∧ 1 ≤ d.V ∧ d.V ≤ 2 * n' ∧ sc.E ≤ 3 * n' ∧
      MawDawgState S seps d sc.E s'.mem ∧
      MawScratchDisjoint d sc ∧
      d.sepFlag + d.V ≤ d.cls ∧ d.parent + d.V ≤ d.cls ∧ d.depth + d.V ≤ d.cls ∧
      d.rep + d.V ≤ d.cls ∧ d.origPos + d.Tlen ≤ d.cls ∧ d.adjHead + (d.V + 1) ≤ d.cls ∧
      d.adjChar + sc.E ≤ d.cls ∧ d.adjDst + sc.E ≤ d.cls ∧ d.cls + d.V ≤ sc.scBase ∧
      sc.scBase + mawScratchSize d.V sc.E ≤ s'.frontier ∧
      (∀ p < sc.E, s'.mem (d.adjChar + p) < σ + 2) ∧
      (∀ p < d.Tlen, s'.mem (d.origPos + p) ≤ n) ∧
      (∀ v < d.V, dawgReachable T'.reverse tTree seps raw v →
        s'.mem (d.cls + v) = oneZeroNodeClass S 1 (shortestNodeStr T'.reverse tTree v)) ∧
      (∀ v < d.V, ¬ dawgReachable T'.reverse tTree seps raw v → s'.mem (d.cls + v) = 0) := by
  dsimp only
  set S : Fin 2 → List ℕ := ![S₀, S₁]
  set seps : Fin 2 → ℕ := fun i => σ + i.val
  set n := S₀.length + S₁.length
  set n' := n + 2
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa tTree
  have hT_eq : concatStrings S = S₀ ++ S₁ := by
    have h0 : (List.finRange 2).take 0 = [] := by decide
    have h1 : (List.finRange 2).drop 1 = [(1 : Fin 2)] := by decide
    simpa [S, h0, h1] using concatStrings_split S 0
  have htot : totalLen S = n := by
    rw [← length_concatStrings, hT_eq, List.length_append]
  have hT'_len : T'.length = n' := by rw [length_concatStrings_appendSeps, htot]
  have hchar : ∀ i : Fin 2, ∀ ch ∈ S i, ch < σ := fun i => by
    fin_cases i
    · exact hchar0
    · exact hchar1
  have hsep_ge : ∀ i : Fin 2, σ ≤ seps i := fun i => by dsimp only [seps]; omega
  have hsep : HasUniqueEndMarkers S' seps := hasUniqueEndMarkers_appendSeps_add hchar
  have hfw : ∀ m ≤ 220 * (n + 1), Fits w m := fun _ hm => hfit_ws.of_le hm
  -- Sub-buffer offsets inside the single `(94 * n' + 18)`-word allocation
  set outLensBase := s₀.frontier
  set outTextBase := outLensBase + 2
  set origPosBase := outLensBase + n' + 2
  set sepRevPosBase := outLensBase + 2 * n' + 2
  set revPosToStrBase := outLensBase + 2 * n' + 4
  set arenaBase := outLensBase + 3 * n' + 4
  set clsBase := outLensBase + 72 * n' + 14
  set scBase := outLensBase + 74 * n' + 14
  let sA : Memory.State := ⟨s₀.mem, outLensBase + (94 * n' + 18)⟩
  have hsA_fr : sA.frontier = s₀.frontier + (94 * n' + 18) := rfl
  have hsA_le : sA.frontier ≤ 220 * (n + 1) := by dsimp only [sA, outLensBase]; omega
  -- Step 1: `appendSepsProg`
  let appD : AppendSepsArgs := ⟨2, n, σ, 2 + hdr, 4 + hdr, outLensBase, outTextBase, origPosBase,
    sepRevPosBase, revPosToStrBase⟩
  have hAppDisj : AppendSepsDisjoint appD := by
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
    · dsimp only [appD, revPosToStrBase, sepRevPosBase, origPosBase, outTextBase, outLensBase]
      omega
  obtain ⟨hsf1, hv1, hmc1, _, hfr1, hmod1, _, hoT1, hoP1, hsR1, _⟩ :=
    appendSepsProg_spec (w := w) appD (S := S) (s₀ := sA) hAppDisj htot.symm
      (fun i => by
        fin_cases i
        · simpa [appD, S] using hml0
        · dsimp only [appD, S, Matrix.cons_val_one, Matrix.cons_val_zero]
          change s₀.mem (2 + hdr + 1) = S₁.length
          rw [show 2 + hdr + 1 = 3 + hdr by omega]; exact hml1)
      (fun p hp => by
        have hp' : p < (S₀ ++ S₁).length := by rwa [← hT_eq]
        simpa only [appD, hT_eq] using hmtext p hp')
      (by dsimp only [appD, sA]; omega) (by dsimp only [appD, sA]; omega)
      (by dsimp only [appD, sA]; omega) (by dsimp only [appD, sA]; omega)
      (by dsimp only [appD, sA]; omega) (by dsimp only [appD, sA]; omega)
      (by dsimp only [appD, sA]; omega)
      (hfw _ (by dsimp only [appD]; omega)) (hfw _ (by dsimp only [appD]; omega))
      (hfw _ (by dsimp only [appD, outLensBase]; omega))
      (hfw _ (by dsimp only [appD, outTextBase, outLensBase]; omega))
      (hfw _ (by dsimp only [appD, origPosBase, outTextBase, outLensBase]; omega))
      (hfw _ (by dsimp only [appD, sepRevPosBase, origPosBase, outTextBase, outLensBase]; omega))
      (hfw _ (by dsimp only [appD, revPosToStrBase, sepRevPosBase, origPosBase, outTextBase,
        outLensBase]; omega))
      hfit_sig (fun i ch hch =>
        hfit_sig.of_le (le_of_lt (lt_of_lt_of_le (hchar i ch hch) (by omega))))
  obtain ⟨s₁, hs₁_def⟩ : ∃ s₁, (Memory.spec 0).clientState sA (appendSepsProg appD) = s₁ := ⟨_, rfl⟩
  rw [hs₁_def] at hfr1 hmod1 hoT1 hoP1 hsR1
  -- Step 2: `dawgCoreProg`
  let coreD : DAWGCoreArgs := ⟨outTextBase, sepRevPosBase, arenaBase, n', 2⟩
  have hCoreDisj : DAWGCoreDisjoint coreD :=
    ⟨Or.inl (by dsimp only [coreD, arenaBase, revPosToStrBase, sepRevPosBase, origPosBase,
       outTextBase]; omega),
     Or.inl (by dsimp only [coreD, arenaBase, revPosToStrBase, sepRevPosBase]; omega)⟩
  have hS'_char_lt : ∀ p (hp : p < T'.length), T'[p] < σ + 2 := fun p hp => by
    obtain ⟨⟨i, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S' hp
    dsimp only at hr hsum
    have hval : T'[p]'hp = (S' i)[r]'hr := by
      convert getElem_concatStrings_at S' i hr using 2; exact hsum.symm
    rw [hval]
    have hlen_i : (S' i).length = (S i).length + 1 := by simp [S', appendSeps_apply]
    by_cases hlt : r < (S i).length
    · have h1 : (S' i)[r]'hr = (S i)[r]'hlt := by
        simp only [S', appendSeps_apply]; exact List.getElem_append_left hlt
      rw [h1]; exact lt_of_lt_of_le (hchar i _ (List.getElem_mem hlt)) (by omega)
    · have hreq : r = (S i).length := by omega
      have h1 : (S' i)[r]'hr = σ + i.val := by subst hreq; simp [S', appendSeps_apply, seps]
      rw [h1]; omega
  have hpow_lift : σ + 2 ≤ (n' + 1) ^ (c + 1) := sigma_add_k_le_pow hσ_pow
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hV2, hV2_pos, hV2_le, _, hE2_le, hprE2, hprE2_le, _,
    hdep2, hpar2, hrep2, hsep2, hah0_2, hah_mono_2, hadj_fwd_2, hadj_bwd_2, hadj_sort_2,
    hreach2, htp_lt_2, htp_surj_2, htp_mono_2⟩ :=
    dawgCoreProg_spec (w := w) (c := c + 1) coreD (S := S') (seps := seps) hsep (s₀ := s₁)
      hCoreDisj hT'_len
      (fun i => by
        change s₁.mem (outTextBase + i.val) = (concatStrings S')[i.val]'i.isLt
        have hoT := hoT1 i.val i.isLt
        dsimp only [appD] at hoT; exact hoT)
      (fun i hi => by
        dsimp only [coreD] at hi ⊢
        have hi' : i < T'.length := by omega
        have hoT := hoT1 i hi'; dsimp only [appD] at hoT; rw [hoT]
        exact hfit_sig.of_le (le_of_lt (hS'_char_lt i hi')))
      (fun i hi => by
        dsimp only [coreD] at hi ⊢
        have hi' : i < T'.length := by omega
        have hoT := hoT1 i hi'; dsimp only [appD] at hoT; rw [hoT]
        exact lt_of_lt_of_le (hS'_char_lt i hi') hpow_lift)
      (fun j => by
        dsimp only [coreD]
        have hsj : s₁.mem (sepRevPosBase + j.val) =
            T'.length - 1 - (stringOffset S' j + (S j).length) := hsR1 j
        have hlenj : (S' j).length = (S j).length + 1 := by simp [S', appendSeps_apply]
        have hoff_lt : stringOffset S' j + (S j).length < T'.length := by
          have := stringOffset_add_length_le S' j
          change stringOffset S' j + (S' j).length ≤ T'.length at this; omega
        refine ⟨by rw [hsj]; omega, ?_⟩
        rw [hsj, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_reverse]; change _ < T'.length; omega),
          Option.getD_some, List.getElem_reverse]
        have hget := getElem_concatStrings_at S' j (p := (S j).length) (by omega)
        have h1 : T'[T'.length - 1 - (T'.length - 1 - (stringOffset S' j + (S j).length))]'
            (by omega) = (S' j)[(S j).length]'(by omega) := by
          convert hget using 2; omega
        rw [h1]; simp [S', appendSeps_apply, seps])
      (by rw [hfr1]; dsimp only [coreD, sA, outTextBase]; omega)
      (by rw [hfr1]; dsimp only [coreD, sA, sepRevPosBase]; omega)
      (by rw [hfr1]; simp only [coreD, sA, arenaBase, dawgArenaSize_val]; omega)
      (hfw _ (by dsimp only [coreD, outTextBase, outLensBase]; omega))
      (hfw _ (by dsimp only [coreD, sepRevPosBase, outLensBase]; omega))
      (hfw _ (by simp only [coreD, arenaBase, outLensBase, dawgArenaSize_val]; omega))
  obtain ⟨s₂, hs₂_def⟩ : ∃ s₂, (Memory.spec 0).clientState s₁ (dawgCoreProg coreD) = s₂ := ⟨_, rfl⟩
  obtain ⟨out, hout_def⟩ : ∃ out, (Memory.spec 0).clientResult s₁ (dawgCoreProg coreD) = out :=
    ⟨_, rfl⟩
  simp only [coreD, dawgDepthBase_val, dawgParentBase_val, dawgRepBase_val, dawgSepFlagBase_val]
    at hV2 hV2_le hE2_le hprE2 hdep2 hpar2 hrep2 hsep2
  simp only [coreD, dawgAdjHeadBase_val, dawgAdjCharBase_val, dawgAdjDstBase_val,
    dawgReachBase_val, dawgTopoBase_val]
    at hah0_2 hah_mono_2 hadj_fwd_2 hadj_bwd_2 hadj_sort_2 hreach2 htp_lt_2 htp_surj_2 htp_mono_2
  rw [hs₂_def] at hfr2 hmod2 hprE2 hdep2 hpar2 hrep2 hsep2 hah0_2 hah_mono_2
  rw [hs₂_def] at hadj_fwd_2 hadj_bwd_2 hadj_sort_2 hreach2 htp_lt_2 htp_surj_2 htp_mono_2
  rw [hout_def] at hV2 hV2_pos hV2_le hE2_le hprE2 hprE2_le
  have hprE_le_3n' : out.prunedE ≤ 3 * n' := le_trans hprE2_le hE2_le
  -- Check `sepRevPos0 = s₂.mem sepRevPosBase = T'.length - (S' 0).length`
  have hs₂_sepRev0 : s₂.mem sepRevPosBase = T'.length - (S' 0).length := by
    rw [hmod2 sepRevPosBase (by
      simp only [coreD, arenaBase, sepRevPosBase, dawgArenaSize_val]; omega)]
    have h0 : s₁.mem (sepRevPosBase + 0) = T'.length - 1 - (stringOffset S' 0 + (S 0).length) :=
      hsR1 0
    rw [Nat.add_zero] at h0
    have hoff0 : stringOffset S' 0 = 0 := by simp [stringOffset_eq_length_take]
    have hlen0 : (S' 0).length = (S 0).length + 1 := by simp [S', appendSeps_apply]
    omega
  have ht_eq : buildLCPTree n' (suffixArray (concatStrings S').reverse)
      (lcpArray (concatStrings S').reverse (suffixArray (concatStrings S').reverse)) = tTree := by
    rw [ht_def, hT'_len]
  -- Equivalence `S' = ![S' 0, S' 1]` and `seps = ![seps 0, seps 1]` for `twoStringMaskProg_spec`
  have hS'_vec : S' = ![S' 0, S' 1] := by
    ext i; fin_cases i <;> rfl
  have hseps_vec : seps = ![seps 0, seps 1] := by
    ext i; fin_cases i <;> rfl
  -- Step 3: `twoStringMaskProg`
  let maskD : TwoMaskArgs :=
    ⟨arenaBase + 30 * n', arenaBase + 13 * n', arenaBase + 32 * n', arenaBase + 37 * n' + 2,
      arenaBase + 67 * n' + 10, clsBase, s₂.mem sepRevPosBase, out.V⟩
  have hMaskDisj : TwoMaskDisjoint maskD out.prunedE :=
    ⟨Or.inl (by dsimp only [maskD, clsBase, arenaBase]; omega),
     Or.inl (by dsimp only [maskD, clsBase, arenaBase]; omega),
     Or.inl (by dsimp only [maskD, clsBase, arenaBase]; omega),
     Or.inl (by dsimp only [maskD, clsBase, arenaBase]; omega),
     Or.inl (by dsimp only [maskD, clsBase, arenaBase]; omega)⟩
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, _, hmask3⟩ :=
    twoStringMaskProg_spec (w := w) maskD (E := out.prunedE) (S₀ := S' 0) (S₁ := S' 1)
      (sep₀ := seps 0) (sep₁ := seps 1) (hS'_vec ▸ hseps_vec ▸ hsep) (s₀ := s₂) hMaskDisj
      (by dsimp only [maskD]; rw [hV2, ← hT'_len, ← hS'_vec, ← ht_def])
      (by dsimp only [maskD]; rw [hs₂_sepRev0, ← hS'_vec])
      (fun v hv => by
        dsimp only [maskD] at hv ⊢
        have hv' := hsep2 v (by rw [← hV2]; exact hv)
        simpa only [← hS'_vec, ← hseps_vec, ← hT'_len] using hv')
      (fun v hv => by
        dsimp only [maskD] at hv ⊢
        have hv' := hrep2 v (by rw [← hV2]; exact hv)
        simpa only [← hS'_vec, ← hT'_len] using hv')
      (by dsimp only [maskD]; exact hah0_2)
      (fun v hv => by
        dsimp only [maskD] at hv ⊢
        exact hah_mono_2 v (by rw [← hV2]; exact hv))
      (by dsimp only [maskD]; rw [← hprE2])
      (fun u hu p hp1 hp2 => by
        dsimp only [maskD] at hu hp1 hp2 ⊢
        obtain ⟨hpr, hz⟩ := hadj_fwd_2 u (by rw [← hV2]; exact hu) p hp1 hp2
        refine ⟨⟨s₂.mem (arenaBase + 34 * n' + 2 + p), ?_⟩, by rw [hV2]; exact hz⟩
        rw [← hS'_vec, ← hseps_vec]
        simpa only [← hT'_len] using hpr)
      (fun u hu c y hcy => by
        dsimp only [maskD] at hu ⊢
        have hcy' : (u, c, y) ∈ prunedDawgEdges (concatStrings S').reverse
            (buildLCPTree n' (suffixArray (concatStrings S').reverse)
              (lcpArray (concatStrings S').reverse (suffixArray (concatStrings S').reverse))) seps
            (rawDawgEdges (concatStrings S').reverse (suffixArray (concatStrings S').reverse)
              (buildLCPTree n' (suffixArray (concatStrings S').reverse)
                (lcpArray (concatStrings S').reverse
                  (suffixArray (concatStrings S').reverse)))) := by
          simpa only [← hS'_vec, ← hseps_vec, ← hT'_len] using hcy
        obtain ⟨p, hp1, hp2, _, hpd⟩ := hadj_bwd_2 u (by rw [← hV2]; exact hu) c y hcy'
        exact ⟨p, hp1, hp2, hpd⟩)
      (fun p hp => by
        dsimp only [maskD] at hp ⊢; rw [hV2]; exact htp_lt_2 p (by rw [← hV2]; exact hp))
      (fun u hu => by
        dsimp only [maskD] at hu ⊢; rw [hV2]; exact htp_surj_2 u (by rw [← hV2]; exact hu))
      (fun p₁ p₂ h12 hp2 => by
        dsimp only [maskD] at hp2 ⊢
        have h := htp_mono_2 p₁ p₂ h12 (by rw [← hV2]; exact hp2)
        simpa only [← hS'_vec, ← hT'_len] using h)
      (by rw [hfr2, hfr1]; dsimp only [maskD, sA, arenaBase]; omega)
      (by rw [hfr2, hfr1]; dsimp only [maskD, sA, arenaBase]; omega)
      (by rw [hfr2, hfr1]; dsimp only [maskD, sA, arenaBase]; omega)
      (by rw [hfr2, hfr1]; dsimp only [maskD, sA, arenaBase]; omega)
      (by rw [hfr2, hfr1]; dsimp only [maskD, sA, arenaBase]; omega)
      (by rw [hfr2, hfr1]; dsimp only [maskD, sA, clsBase]; omega)
      (hfw _ (by dsimp only [maskD, arenaBase, outLensBase]; omega))
      (hfw _ (by dsimp only [maskD, arenaBase, outLensBase]; omega))
      (hfw _ (by dsimp only [maskD, arenaBase, outLensBase]; omega))
      (hfw _ (by dsimp only [maskD, arenaBase, outLensBase]; omega))
      (hfw _ (by dsimp only [maskD, arenaBase, outLensBase]; omega))
      (hfw _ (by dsimp only [maskD, clsBase, outLensBase]; omega))
      (hfw 3 (by omega))
  obtain ⟨s₃, hs₃_def⟩ : ∃ s₃, (Memory.spec 0).clientState s₂ (twoStringMaskProg maskD) = s₃ :=
    ⟨_, rfl⟩
  rw [hs₃_def] at hfr3 hmod3 hmask3
  -- Step 4: `maskByReachProg`
  let reachD : MaskByReachArgs := ⟨arenaBase + 40 * n' + 2, clsBase, out.V⟩
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hdone4⟩ :=
    maskByReachProg_spec (w := w) reachD (s₀ := s₃)
      (Or.inl (by dsimp only [reachD, clsBase, arenaBase]; omega))
      (by rw [hfr3, hfr2, hfr1]; dsimp only [reachD, sA, arenaBase]; omega)
      (by rw [hfr3, hfr2, hfr1]; dsimp only [reachD, sA, clsBase]; omega)
      (hfw _ (by dsimp only [reachD, arenaBase, outLensBase]; omega))
      (hfw _ (by dsimp only [reachD, clsBase, outLensBase]; omega))
  obtain ⟨s₄, hs₄_def⟩ : ∃ s₄, (Memory.spec 0).clientState s₃ (maskByReachProg reachD) = s₄ :=
    ⟨_, rfl⟩
  rw [hs₄_def] at hfr4 hmod4 hdone4
  -- Step 5: `maskByNonSepProg`
  let nsD : MaskByReachArgs := ⟨arenaBase + 30 * n', clsBase, out.V⟩
  obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, hdone5⟩ :=
    maskByNonSepProg_spec (w := w) nsD (s₀ := s₄)
      (Or.inl (by dsimp only [nsD, clsBase, arenaBase]; omega))
      (by rw [hfr4, hfr3, hfr2, hfr1]; dsimp only [nsD, sA, arenaBase]; omega)
      (by rw [hfr4, hfr3, hfr2, hfr1]; dsimp only [nsD, sA, clsBase]; omega)
      (hfw _ (by dsimp only [nsD, arenaBase, outLensBase]; omega))
      (hfw _ (by dsimp only [nsD, clsBase, outLensBase]; omega))
  obtain ⟨s₅, hs₅_def⟩ : ∃ s₅, (Memory.spec 0).clientState s₄ (maskByNonSepProg nsD) = s₅ :=
    ⟨_, rfl⟩
  rw [hs₅_def] at hfr5 hmod5 hdone5
  -- Memory preservation across steps 3–5 outside `clsBase[0..out.V)`
  have hs5_ne_cls : ∀ a, ¬(clsBase ≤ a ∧ a < clsBase + out.V) → s₅.mem a = s₂.mem a :=
    fun a ha => (hmod5 a ha).trans ((hmod4 a ha).trans (hmod3 a ha))
  -- Build the final `Case1EmitArgs` and `MawScratchArgs`
  let d : Case1EmitArgs :=
    ⟨out.V, n', arenaBase + 30 * n', arenaBase + 7 * n', arenaBase + 5 * n',
      arenaBase + 13 * n', origPosBase, arenaBase + 32 * n', arenaBase + 34 * n' + 2,
      arenaBase + 37 * n' + 2, clsBase⟩
  let sc : MawScratchArgs := ⟨out.prunedE, scBase⟩
  -- Unfold `twoStringStage1Prog hdr`
  have hst1 : (Memory.spec 0).clientState s₀ (twoStringStage1Prog hdr) = s₂ := by
    unfold twoStringStage1Prog
    rw [clientState_bind_read, hm1, clientState_bind_read, hml0, clientState_bind_read, hml1,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientState sA _ = s₂
    rw [clientState_bind, hs₁_def, clientState_bind, hs₂_def, hout_def, clientState_pure]
  have hres1 : (Memory.spec 0).clientResult s₀ (twoStringStage1Prog hdr) =
      (((outLensBase, n'), σ), out) := by
    unfold twoStringStage1Prog
    rw [clientResult_bind_read, hm1, clientResult_bind_read, hml0, clientResult_bind_read, hml1,
      clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientResult sA _ = (((outLensBase, n'), σ), out)
    rw [clientResult_bind, hs₁_def, clientResult_bind, hs₂_def, hout_def, clientResult_pure]
  have hsf_s1 : TwoStringStage1Safe w hdr s₀ := by
    unfold TwoStringStage1Safe; dsimp only
    rw [hm1, hml0, hml1]
    change Fits w (4 + hdr) ∧ Fits w (outLensBase + (94 * n' + 18)) ∧
      AppendSepsSafe w appD sA ∧
      DAWGCoreSafe w coreD ((Memory.spec 0).clientState sA (appendSepsProg appD))
    rw [hs₁_def]
    exact ⟨hfw _ (by omega), hfw _ (by dsimp only [outLensBase]; omega), hsf1, hsf2⟩
  have hv_s1 : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (twoStringStage1Prog hdr)) := by
    unfold twoStringStage1Prog
    refine validHistory_read_bind (by omega) ?_; rw [hm1]
    refine validHistory_read_bind (by omega) ?_; rw [hml0]
    refine validHistory_read_bind (by omega) ?_; rw [hml1]
    refine validHistory_allocDirty_bind (hfw _ (by omega)) ?_
    change (Memory.spec w).ValidHistory sA ((Memory.spec w).clientHistory sA _)
    refine validHistory_bind_step hv1 ?_; rw [hs₁_def]
    exact validHistory_bind_step hv2 (validHistory_pure w _ _)
  have hmc_s1 : memoryCost (twoStringStage1Prog hdr) s₀ ≤
      4 + memoryCost (appendSepsProg appD) sA + memoryCost (dawgCoreProg coreD) s₁ := by
    unfold twoStringStage1Prog
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hm1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hml0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hml1,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + (1 + (1 + (1 + memoryCost _ sA))) ≤ _
    rw [memoryCost_bind', hs₁_def, memoryCost_bind', hs₂_def, hout_def, memoryCost_pure]
    change 1 + (1 + (1 + (1 + (memoryCost (appendSepsProg appD) sA +
      (memoryCost (dawgCoreProg coreD) s₁ + 0))))) ≤ _
    omega
  -- Unfold `twoStringPreProg hdr`
  have hst_all : (Memory.spec 0).clientState s₀ (twoStringPreProg hdr) = s₅ := by
    unfold twoStringPreProg
    rw [clientState_bind, hst1, hres1, clientState_bind_read, clientState_bind, hs₃_def,
      clientState_bind, hs₄_def, clientState_bind, hs₅_def, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (twoStringPreProg hdr) =
      ⟨outLensBase, n', σ, out.V, out.prunedE⟩ := by
    unfold twoStringPreProg
    rw [clientResult_bind, hst1, hres1, clientResult_bind_read, clientResult_bind, hs₃_def,
      clientResult_bind, hs₄_def, clientResult_bind, hs₅_def, clientResult_pure]
  have hsf_all : TwoStringPreSafe w hdr s₀ := by
    unfold TwoStringPreSafe; dsimp only
    rw [hst1, hres1]
    change Fits w 74 ∧ Fits w (outLensBase + (94 * n' + 18)) ∧ TwoStringStage1Safe w hdr s₀ ∧
      TwoMaskSafe w maskD s₂ ∧
      MaskByReachSafe w reachD ((Memory.spec 0).clientState s₂ (twoStringMaskProg maskD)) ∧
      MaskByNonSepSafe w nsD ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s₂ (twoStringMaskProg maskD)) (maskByReachProg reachD))
    rw [hs₃_def, hs₄_def]
    exact ⟨hfw 74 (by omega), hfw _ (by dsimp only [outLensBase]; omega),
      hsf_s1, hsf3, hsf4, hsf5⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (twoStringPreProg hdr)) := by
    unfold twoStringPreProg
    refine validHistory_bind_step hv_s1 ?_; rw [hst1, hres1]
    refine validHistory_read_bind (by
      rw [hfr2, hfr1]; dsimp only [sA, sepRevPosBase, outLensBase]; omega) ?_
    refine validHistory_bind_step hv3 ?_; rw [hs₃_def]
    refine validHistory_bind_step hv4 ?_; rw [hs₄_def]
    exact validHistory_bind_step hv5 (validHistory_pure w _ _)
  have hmc_all :
      memoryCost (twoStringPreProg hdr) s₀ ≤ (16 * n' + 3) * (c + 1) + 835 * n' + 120 := by
    unfold twoStringPreProg
    rw [memoryCost_bind', hst1, hres1, memoryCost_bind', memoryCost_read, clientResult_read,
      clientState_read, memoryCost_bind', hs₃_def, memoryCost_bind', hs₄_def, memoryCost_bind',
      hs₅_def, memoryCost_pure]
    change memoryCost (twoStringStage1Prog hdr) s₀ + (1 + (memoryCost (twoStringMaskProg maskD) s₂ +
      (memoryCost (maskByReachProg reachD) s₃ + (memoryCost (maskByNonSepProg nsD) s₄ + 0)))) ≤ _
    have h1 : memoryCost (appendSepsProg appD) sA ≤ 6 * 2 + 3 * n := hmc1
    have h2 : memoryCost (dawgCoreProg coreD) s₁ ≤ (16 * n' + 3) * (c + 1) + 800 * n' + 70 := hmc2
    have h3 : memoryCost (twoStringMaskProg maskD) s₂ ≤ 6 * out.V + 2 * out.prunedE := hmc3
    have h4 : memoryCost (maskByReachProg reachD) s₃ ≤ 2 * out.V := hmc4
    have h5 : memoryCost (maskByNonSepProg nsD) s₄ ≤ 2 * out.V := hmc5
    omega
  -- Verify `MawDawgState` at `s₅`
  have hD : MawDawgState S seps d sc.E s₅.mem := {
    hTlen := hT'_len.symm
    hV := by dsimp only [d]; rw [hV2, ← hT'_len]
    hsep := fun v hv => by
      dsimp only [d] at hv ⊢
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      simpa only [← hT'_len] using hsep2 v (by rw [← hV2]; exact hv)
    hpar := fun v hv => by
      dsimp only [d] at hv ⊢
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      simpa only [← hT'_len] using hpar2 v (by rw [← hV2]; exact hv)
    hdep := fun v hv => by
      dsimp only [d] at hv ⊢
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      simpa only [← hT'_len] using hdep2 v (by rw [← hV2]; exact hv)
    hrep := fun v hv => by
      dsimp only [d] at hv ⊢
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      simpa only [← hT'_len] using hrep2 v (by rw [← hV2]; exact hv)
    horig := fun i r hr => by
      dsimp only [d]
      have hlt : stringOffset S' i + r < n' := by
        have := stringOffset_add_length_le S' i
        have hlenj : (S' i).length = (S i).length + 1 := by simp [S', appendSeps_apply]
        change stringOffset S' i + (S' i).length ≤ T'.length at this; omega
      have hne1 : ¬(clsBase ≤ origPosBase + (stringOffset S' i + r) ∧
          origPosBase + (stringOffset S' i + r) < clsBase + out.V) := by
        dsimp only [clsBase, origPosBase]; omega
      have hne2 : ¬(coreD.arenaBase ≤ origPosBase + (stringOffset S' i + r) ∧
          origPosBase + (stringOffset S' i + r) < coreD.arenaBase + dawgArenaSize coreD.n) := by
        simp only [coreD, arenaBase, origPosBase, dawgArenaSize_val]; omega
      rw [hs5_ne_cls _ hne1, hmod2 _ hne2]
      exact hoP1 i r (le_of_lt hr)
    hah0 := by
      dsimp only [d]; rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]; exact hah0_2
    hah_mono := fun v hv => by
      dsimp only [d] at hv ⊢
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega),
        hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      exact hah_mono_2 v (by rw [← hV2]; exact hv)
    hah_end := by
      dsimp only [d, sc]; rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      exact hprE2.symm
    hadj_fwd := fun u hu p hp1 hp2 => by
      dsimp only [d] at hu hp1 hp2 ⊢
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)] at hp1
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)] at hp2
      have hpE : p < out.prunedE := lt_of_lt_of_le hp2
        (le_trans (head_mono_le (fun v hv => hah_mono_2 v (by rw [← hV2]; exact hv))
          (show u + 1 ≤ out.V by omega) le_rfl) hprE2.symm.le)
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega),
        hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      obtain ⟨hpr, hz⟩ := hadj_fwd_2 u (by rw [← hV2]; exact hu) p hp1 hp2
      exact ⟨by simpa only [← hT'_len] using hpr, by rw [hV2]; exact hz⟩
    hadj_bwd := fun u hu ch y hcy => by
      dsimp only [d] at hu ⊢
      have hcy' : (u, ch, y) ∈ prunedDawgEdges T'.reverse tTree seps raw := hcy
      dsimp only [T', raw] at hcy'; rw [← ht_eq] at hcy'
      obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hadj_bwd_2 u (by rw [← hV2]; exact hu) ch y hcy'
      have hpE : p < out.prunedE := lt_of_lt_of_le hp2
        (le_trans (head_mono_le (fun v hv => hah_mono_2 v (by rw [← hV2]; exact hv))
          (show u + 1 ≤ out.V by omega) le_rfl) hprE2.symm.le)
      exact ⟨p, by rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]; exact hp1,
        by rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]; exact hp2,
        by rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]; exact hpc,
        by rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]; exact hpd⟩
    hadj_sort := fun u hu p₁ p₂ hp1 h12 hp2 => by
      dsimp only [d] at hu hp1 hp2 ⊢
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)] at hp1
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)] at hp2
      have hp2E : p₂ < out.prunedE := lt_of_lt_of_le hp2
        (le_trans (head_mono_le (fun v hv => hah_mono_2 v (by rw [← hV2]; exact hv))
          (show u + 1 ≤ out.V by omega) le_rfl) hprE2.symm.le)
      rw [hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega),
        hs5_ne_cls _ (by dsimp only [clsBase, arenaBase]; omega)]
      exact hadj_sort_2 u (by rw [← hV2]; exact hu) p₁ p₂ hp1 h12 hp2 }
  have hdisj : MawScratchDisjoint d sc := by
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      Or.inl ?_, Or.inl ?_⟩ <;>
    · dsimp only [d, sc, scBase, arenaBase, origPosBase, clsBase]; omega
  -- `adjChar` values are `< σ + 2` (they are characters of `T'`)
  have hadjC_lt : ∀ p < sc.E, s₅.mem (d.adjChar + p) < σ + 2 := fun p hp => by
    obtain ⟨u, hu, hp1, hp2⟩ :=
      csr_locate (head := fun i => s₅.mem (d.adjHead + i)) hD.hah0 hD.hah_end hp
    obtain ⟨hpr, _⟩ := hD.hadj_fwd u hu p hp1 hp2
    have hraw := List.mem_of_mem_filter hpr
    have hm := (mem_rawDawgEdges_iff (isSuffixArray_suffixArray T'.reverse) (by omega)).mp hraw
    obtain ⟨w, b, _, hw_sub, heq⟩ := mem_dawgEdges_iff.mp hm.2.2
    simp only [Prod.mk.injEq] at heq
    rw [heq.2.1]
    obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp hw_sub
    have hi0 : i = 0 := Fin.eq_zero i; subst hi0
    dsimp only [Matrix.cons_val_zero] at hi
    have hb_in : b ∈ T' := by
      obtain ⟨pre, suf, hps⟩ := hi; rw [← hps]; simp
    obtain ⟨q, hq, hqb⟩ := List.getElem_of_mem hb_in
    rw [← hqb]; exact hS'_char_lt q hq
  -- `origPos` values are `≤ n`
  have horig_le : ∀ p < d.Tlen, s₅.mem (d.origPos + p) ≤ n := fun p hp => by
    have hp' : p < T'.length := by dsimp only [d] at hp; omega
    obtain ⟨⟨i, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S' hp'
    dsimp only at hr hsum
    have hlenj : (S' i).length = (S i).length + 1 := by simp [S', appendSeps_apply]
    dsimp only [d]
    have hne1 : ¬(clsBase ≤ origPosBase + p ∧ origPosBase + p < clsBase + out.V) := by
      dsimp only [clsBase, origPosBase]; omega
    have hne2 : ¬(coreD.arenaBase ≤ origPosBase + p ∧
        origPosBase + p < coreD.arenaBase + dawgArenaSize coreD.n) := by
      simp only [coreD, arenaBase, origPosBase, dawgArenaSize_val]; omega
    rw [hs5_ne_cls _ hne1, hmod2 _ hne2, ← hsum, hoP1 i r (by omega)]
    have := stringOffset_add_length_le S i
    rw [length_concatStrings, htot] at this; omega
  -- `cls[v]` invariant at `s₅`
  have hcls_reach : ∀ v < d.V, dawgReachable T'.reverse tTree seps raw v →
      s₅.mem (d.cls + v) = oneZeroNodeClass S 1 (shortestNodeStr T'.reverse tTree v) := by
    intro v hv hrv
    dsimp only [d] at hv ⊢
    rw [hdone5 v hv]
    dsimp only [nsD]
    rw [hmod4 _ (by dsimp only [reachD, clsBase, arenaBase]; omega),
      hmod3 _ (by dsimp only [maskD, clsBase, arenaBase]; omega)]
    have hsep_v := hsep2 v (by rw [← hV2]; exact hv)
    rw [ht_eq] at hsep_v
    rw [hsep_v]
    cases hsb : isSepNodeBool T'.reverse tTree seps v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdone4 v hv]
      dsimp only [reachD]
      rw [hmod3 _ (by dsimp only [maskD, clsBase, arenaBase]; omega)]
      have hr1 : s₂.mem (arenaBase + 40 * n' + 2 + v) = 1 := by
        have := (hreach2 v (by rw [← hV2]; exact hv)).1
        rw [ht_eq] at this
        exact this.mpr hrv
      rw [hr1]; simp only [one_ne_zero, ↓reduceIte]
      have hmk := hmask3 v hv (by simpa only [← hS'_vec, ← hseps_vec] using hrv)
      dsimp only [maskD] at hmk
      rw [hmk, oneZeroNodeClass_two_one]
      have hw_lt := shortestNodeStr_nonsep_chars_lt hchar hsep hrv hsb
      rw [← ht_def] at hw_lt
      have hlbl_eq : wordTwoLabel (S' 0) (S' 1) (shortestNodeStr T'.reverse tTree v) =
          wordTwoLabel S₀ S₁ (shortestNodeStr T'.reverse tTree v) :=
        wordTwoLabel_append_seps_eq
          (fun hm => by have := hw_lt _ hm; dsimp only [seps] at *; omega)
          (fun hm => by have := hw_lt _ hm; dsimp only [seps] at *; omega)
      simpa only [← hS'_vec] using congrArg twoLabelCode hlbl_eq
    · simp only [↓reduceIte, one_ne_zero]
      exact (oneZeroNodeClass_eq_zero_of_isSepNodeBool 1 ⟨0, by decide⟩ hchar hsep_ge hsep
        hrv hsb).symm
  have hcls_unreach : ∀ v < d.V, ¬ dawgReachable T'.reverse tTree seps raw v →
      s₅.mem (d.cls + v) = 0 := by
    intro v hv hnr
    dsimp only [d] at hv ⊢
    rw [hdone5 v hv]
    dsimp only [nsD]
    split_ifs
    · rw [hdone4 v hv]
      dsimp only [reachD]
      rw [hmod3 _ (by dsimp only [maskD, clsBase, arenaBase]; omega)]
      have hr0 : s₂.mem (arenaBase + 40 * n' + 2 + v) = 0 := by
        have h := hreach2 v (by rw [← hV2]; exact hv)
        rw [ht_eq] at h
        rcases h.2 with h0 | h1
        · exact h0
        · exact absurd (h.1.mp h1) hnr
      rw [hr0]; simp
    · rfl
  rw [hst_all, hres_all]
  refine ⟨hsf_all, hv_all, hmc_all, rfl, rfl, rfl,
    by rw [hfr5, hfr4, hfr3, hfr2, hfr1, hsA_fr], rfl, hV2_pos, hV2_le, hprE_le_3n', hD, hdisj,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, clsBase, arenaBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, clsBase, arenaBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, clsBase, arenaBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, clsBase, arenaBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, clsBase, origPosBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, clsBase, arenaBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, clsBase, arenaBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, clsBase, arenaBase]; omega,
    by dsimp only [TwoPreOut.toCase1Args, TwoPreOut.toScratchArgs, scBase, clsBase]; omega,
    by rw [hfr5, hfr4, hfr3, hfr2, hfr1]; simp only [sA, mawScratchSize_val]; omega,
    hadjC_lt, horig_le, hcls_reach, hcls_unreach⟩

end

end Papers.arxiv_2307_01967
