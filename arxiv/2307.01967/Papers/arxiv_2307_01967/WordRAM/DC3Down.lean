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

public import Papers.arxiv_2307_01967.DC3
public import Papers.arxiv_2307_01967.WordRAM.Primitives

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Word-RAM DC3 Downward Phase Subroutines

Single-level `Memory.Prog` building blocks for the downward phase of Kärkkäinen–Sanders DC3
(`Papers.arxiv_2307_01967.DC3`), each certified with `Realizes .exact` (zero unabsorbed local
work) and linear `O(n + K)` memory cost:

* `readOrZeroProg`: bounds-checked character read `if idx < len then mem[base + idx] else 0`.
* `fillSamplePosProg`: writes `dc3SamplePos n` into `outBase[0..dc3N12 n)`.
* `dc3RadixPassProg`: one stable counting-sort pass of `idxA[0..len)` by `s.getD (i + offset) 0`
  (reused for all 3 triplet passes and for `B₀` sorting in `WordRAM.DC3Up`).
* `dc3SortSampleProg`: 3-pass LSD radix sort of `dc3SamplePos n` by `dc3Triple s`.
* `nameTriplesProg`: linear 1-based lexicographic naming of sorted sample triples into `s12Base`.
* `mapPosTo12Prog`: direct `sa12` write when all sample triple names are distinct.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem list_getD_eq_default {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

public section

/-- Canonical `0`-word encoding for `Unit` results. -/
abbrev unitWords : Unit ↪ Fin 0 → ℕ :=
  (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding

/-! ### 1. Bounds-checked character read -/

/-- Arguments for `readOrZeroProg`. -/
structure ReadOrZeroArgs where
  /-- Base address of the string array. -/
  base : ℕ
  /-- String length. -/
  len : ℕ
  /-- Offset to read (`0` returned if `idx ≥ len`). -/
  idx : ℕ

/-- Word encoding for `ReadOrZeroArgs`. -/
word_enc_structure encReadOrZeroArgs : ReadOrZeroArgs where
  base : wordWords, len : wordWords, idx : wordWords

instance : WordEncoding ReadOrZeroArgs := ⟨3, encReadOrZeroArgs⟩

/-- Read `base[idx]` if `idx < len`, otherwise return `0`. -/
def readOrZeroProg (d : ReadOrZeroArgs) : Memory.Prog ℕ :=
  if d.idx < d.len then Memory.read (d.base + d.idx) else pure 0

/-- Word-width safety predicate for `readOrZeroProg`. -/
def ReadOrZeroSafe (w : ℕ) (d : ReadOrZeroArgs) (_ : Memory.State) : Prop :=
  d.idx < d.len → Fits w (d.base + d.idx)

/-- `realize` certificate for `readOrZeroProg`. -/
theorem readOrZeroProg_realizes :
    Realizes .exact readOrZeroProg encReadOrZeroArgs wordWords ReadOrZeroSafe (fun _ _ => 0) := by
  unfold readOrZeroProg
  realize
  exact h (by assumption)

/-- `readOrZeroProg` never modifies memory state. -/
theorem clientState_readOrZeroProg (d : ReadOrZeroArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (readOrZeroProg d) = s := by
  unfold readOrZeroProg
  split_ifs
  · exact clientState_read 0 s _
  · rfl

/-- Exact specification of `readOrZeroProg`. -/
theorem readOrZeroProg_spec {w : ℕ} (d : ReadOrZeroArgs) {s₀ : Memory.State} {S : List ℕ}
    (hS_len : S.length = d.len) (hS_mem : Block.HoldsList d.base S s₀.mem)
    (hfr : d.base + d.len ≤ s₀.frontier) (hfit : Fits w (d.base + d.len)) :
    ReadOrZeroSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (readOrZeroProg d)) ∧
      memoryCost (readOrZeroProg d) s₀ ≤ 1 ∧
      (Memory.spec 0).clientState s₀ (readOrZeroProg d) = s₀ ∧
      (Memory.spec 0).clientResult s₀ (readOrZeroProg d) = S.getD d.idx 0 := by
  unfold readOrZeroProg ReadOrZeroSafe
  by_cases hlt : d.idx < d.len
  · simp only [hlt, ↓reduceIte]
    refine ⟨fun _ => hfit.of_le (by omega), validHistory_read (by omega), by simp [memoryCost_read],
      clientState_read 0 s₀ _, ?_⟩
    rw [clientResult_read, list_getD_eq_getElem (by omega)]
    exact hS_mem.get d.idx (by omega)
  · simp only [hlt, ↓reduceIte]
    refine ⟨fun h => False.elim h, validHistory_pure w _ _, by simp [memoryCost_pure],
      rfl, ?_⟩
    rw [clientResult_pure, list_getD_eq_default (by omega)]

/-! ### 2. Filling `dc3SamplePos n` -/

/-- Arguments for `fillSamplePosProg`. -/
structure FillSampleArgs where
  /-- Output array base address (size `dc3N12 n`). -/
  outBase : ℕ
  /-- String length `n`. -/
  n : ℕ

/-- Word encoding for `FillSampleArgs`. -/
word_enc_structure encFillSampleArgs : FillSampleArgs where
  outBase : wordWords, n : wordWords

instance : WordEncoding FillSampleArgs := ⟨2, encFillSampleArgs⟩

end

private def fillSampleStep (x : FillSampleArgs × ℕ) : Memory.Prog ℕ := do
  let n0 := (x.1.n + 2) / 3
  let pos := if x.2 < n0 then 3 * x.2 + 1 else 3 * (x.2 - n0) + 2
  Memory.write (x.1.outBase + x.2) pos
  pure (x.2 + 1)

private def FillSampleStepSafe (w : ℕ) (x : FillSampleArgs × ℕ) (_ : Memory.State) : Prop :=
  let n0 := (x.1.n + 2) / 3
  Fits w 2 ∧ Fits w 3 ∧ Fits w (x.1.n + 2) ∧ Fits w (x.1.outBase + x.2) ∧
    (x.2 < n0 → Fits w (3 * x.2 + 1)) ∧
    (¬ x.2 < n0 → Fits w (3 * (x.2 - n0) + 2)) ∧
    Fits w (x.2 + 1)

private theorem fillSampleStep_realizes :
    Realizes .exact fillSampleStep (appendWords encFillSampleArgs wordWords) wordWords
      FillSampleStepSafe (fun _ _ => 0) := by
  unfold fillSampleStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, hlt, hge, _⟩
    first
    | decide
    | omega
    | exact (hlt (by omega)).of_le (by omega)
    | exact (hge (by omega)).of_le (by omega)

public section

/-- Write `dc3SamplePos d.n` into `d.outBase[0..dc3N12 d.n)` in `dc3N12 d.n` ops. -/
def fillSamplePosProg (d : FillSampleArgs) : Memory.Prog ℕ :=
  iterate fillSampleStep d ((d.n + 2) / 3 + d.n / 3) 0

/-- Word-width safety predicate for `fillSamplePosProg`. -/
def FillSampleSafe (w : ℕ) (d : FillSampleArgs) (s₀ : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w 3 ∧ Fits w (d.n + 2) ∧ Fits w ((d.n + 2) / 3 + d.n / 3) ∧
    iterationSafe fillSampleStep FillSampleStepSafe w d ((d.n + 2) / 3 + d.n / 3) 0 s₀

/-- `realize` certificate for `fillSamplePosProg`. -/
theorem fillSamplePosProg_realizes :
    Realizes .exact fillSamplePosProg encFillSampleArgs wordWords
      FillSampleSafe (fun _ _ => 0) := by
  unfold fillSamplePosProg
  realize [fillSampleStep_realizes]
  all_goals
    rcases h with ⟨_, h3, hn2, hn12, his⟩
    first
    | decide
    | exact h3
    | exact hn2
    | exact hn12
    | exact his

/-- Specification of `fillSamplePosProg`. -/
theorem fillSamplePosProg_spec {w : ℕ} (d : FillSampleArgs) {s₀ : Memory.State}
    (hfr : d.outBase + dc3N12 d.n ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_n2 : Fits w (d.n + 2))
    (hfit_out : Fits w (d.outBase + dc3N12 d.n)) :
    let s' := (Memory.spec 0).clientState s₀ (fillSamplePosProg d)
    FillSampleSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillSamplePosProg d)) ∧
      memoryCost (fillSamplePosProg d) s₀ ≤ dc3N12 d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.outBase ≤ a ∧ a < d.outBase + dc3N12 d.n) → s'.mem a = s₀.mem a) ∧
      (List.ofFn fun i : Fin (dc3N12 d.n) => s'.mem (d.outBase + i.val)) = dc3SamplePos d.n := by
  have hn12_eq : (d.n + 2) / 3 + d.n / 3 = dc3N12 d.n := rfl
  have hfit2 : Fits w 2 := hfit3.of_le (by omega)
  have hfit_n12 : Fits w (dc3N12 d.n) := hfit_out.of_le (by omega)
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, _, _, hvals⟩ :=
    iterate_spec fillSampleStep FillSampleStepSafe w d 1 (dc3N12 d.n)
      (fun m idx s => idx = m ∧ s.frontier = s₀.frontier ∧
        ∀ j < m, s.mem (d.outBase + j) = dc3From12 d.n j)
      (fun a => d.outBase ≤ a ∧ a < d.outBase + dc3N12 d.n)
      (fun m hm idx s ⟨hidx, hsfr, hv_s⟩ => by
        subst idx
        have hpos_eq : (if m < (d.n + 2) / 3 then 3 * m + 1 else 3 * (m - (d.n + 2) / 3) + 2) =
            dc3From12 d.n m := rfl
        have hpos_le : dc3From12 d.n m ≤ d.n := dc3From12_le hm
        have hst : (Memory.spec 0).clientState s (fillSampleStep (d, m)) =
            ⟨Function.update s.mem (d.outBase + m) (dc3From12 d.n m), s.frontier⟩ := by
          unfold fillSampleStep; dsimp only; rw [hpos_eq, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (fillSampleStep (d, m)) = m + 1 := by
          unfold fillSampleStep; dsimp only; rw [clientResult_bind_write, clientResult_pure]
        refine ⟨⟨hfit2, hfit3, hfit_n2, hfit_out.of_le (by dsimp only; omega),
            fun hlt => hfit_n2.of_le (by
              dsimp only at hlt ⊢; rw [dc3From12_val, dc3N0_val] at hpos_le
              simp [hlt] at hpos_le; omega),
            fun hge => hfit_n2.of_le (by
              dsimp only at hge ⊢; rw [dc3From12_val, dc3N0_val] at hpos_le
              simp [hge] at hpos_le; omega),
            hfit_n12.of_le (by dsimp only; omega)⟩,
          by unfold fillSampleStep; dsimp only; rw [hpos_eq]
             exact validHistory_write_bind (by omega) (hfit_n2.of_le (by omega))
               (validHistory_pure w _ _),
          by unfold fillSampleStep; dsimp only; exact memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres, by rw [hst]; exact hsfr, fun j hj => by
            rw [hst]; dsimp only
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [Function.update_of_ne (by omega)]; exact hv_s j hlt
            · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hlist : (List.ofFn fun i : Fin (dc3N12 d.n) =>
      ((Memory.spec 0).clientState s₀ (iterate fillSampleStep d (dc3N12 d.n) 0)).mem
        (d.outBase + i.val)) = dc3SamplePos d.n := by
    rw [← map_dc3From12_range d.n]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    rw [List.length_ofFn] at hj₁
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact hvals j hj₁
  refine ⟨⟨hfit2, hfit3, hfit_n2, hfit_n12, hsafe⟩, hv,
    by unfold fillSamplePosProg; rw [hn12_eq]; omega, hfr_end, hmod, hlist⟩

/-! ### 3. Single DC3 radix pass (`fillTripletKeyProg` + `countingSortKeysProg` + `copyProg`) -/

/-- Arguments for `fillTripletKeyProg`. -/
structure FillTripletArgs where
  /-- Base address of string `s`. -/
  sBase : ℕ
  /-- Input position array `idxBase[0..len)`. -/
  idxBase : ℕ
  /-- Output key array `keyBase[0..len)`. -/
  keyBase : ℕ
  /-- String length `n`. -/
  n : ℕ
  /-- Number of positions to extract keys for. -/
  len : ℕ
  /-- Offset added to each position (`0`, `1`, or `2`). -/
  offset : ℕ

/-- Word encoding for `FillTripletArgs`. -/
word_enc_structure encFillTripletArgs : FillTripletArgs where
  sBase : wordWords, idxBase : wordWords, keyBase : wordWords,
  n : wordWords, len : wordWords, offset : wordWords

instance : WordEncoding FillTripletArgs := ⟨6, encFillTripletArgs⟩

end

private def fillTripletKeyStep (x : FillTripletArgs × ℕ) : Memory.Prog ℕ := do
  let pos ← Memory.read (x.1.idxBase + x.2)
  let c ← readOrZeroProg ⟨x.1.sBase, x.1.n, pos + x.1.offset⟩
  Memory.write (x.1.keyBase + x.2) c
  pure (x.2 + 1)

private def FillTripletStepSafe (w : ℕ) (x : FillTripletArgs × ℕ) (s : Memory.State) : Prop :=
  let pos := s.mem (x.1.idxBase + x.2)
  Fits w (x.1.idxBase + x.2) ∧ Fits w (pos + x.1.offset) ∧
    ReadOrZeroSafe w ⟨x.1.sBase, x.1.n, pos + x.1.offset⟩ s ∧
    Fits w (x.1.keyBase + x.2) ∧ Fits w (x.2 + 1)

private theorem fillTripletKeyStep_realizes :
    Realizes .exact fillTripletKeyStep (appendWords encFillTripletArgs wordWords) wordWords
      FillTripletStepSafe (fun _ _ => 0) := by
  unfold fillTripletKeyStep
  realize [readOrZeroProg_realizes]
  all_goals
    rcases h with ⟨hidx, hpo, hrz, hkey, hx1⟩
    first | exact hidx | exact hpo | exact hrz | exact hkey | exact hx1

public section

/-- Fill `keyBase[t] := s.getD (idxBase[t] + offset) 0` for `t < len` in `≤ 3 * len` ops. -/
def fillTripletKeyProg (d : FillTripletArgs) : Memory.Prog ℕ :=
  iterate fillTripletKeyStep d d.len 0

/-- Word-width safety predicate for `fillTripletKeyProg`. -/
def FillTripletKeySafe (w : ℕ) (d : FillTripletArgs) (s₀ : Memory.State) : Prop :=
  iterationSafe fillTripletKeyStep FillTripletStepSafe w d d.len 0 s₀

/-- `realize` certificate for `fillTripletKeyProg`. -/
theorem fillTripletKeyProg_realizes :
    Realizes .exact fillTripletKeyProg encFillTripletArgs wordWords
      FillTripletKeySafe (fun _ _ => 0) := by
  unfold fillTripletKeyProg
  realize [fillTripletKeyStep_realizes]
  exact h

/-- Specification of `fillTripletKeyProg`. -/
theorem fillTripletKeyProg_spec {w : ℕ} (d : FillTripletArgs) {S : List ℕ} {s₀ : Memory.State}
    (hS_len : S.length = d.n) (hS_mem : Block.HoldsList d.sBase S s₀.mem)
    (hdisj_sk : d.sBase + d.n ≤ d.keyBase ∨ d.keyBase + d.len ≤ d.sBase)
    (hdisj_ik : d.idxBase + d.len ≤ d.keyBase ∨ d.keyBase + d.len ≤ d.idxBase)
    (hfr_s : d.sBase + d.n ≤ s₀.frontier)
    (hfr_i : d.idxBase + d.len ≤ s₀.frontier)
    (hfr_k : d.keyBase + d.len ≤ s₀.frontier)
    (hfit_s : Fits w (d.sBase + d.n))
    (hfit_i : Fits w (d.idxBase + d.len))
    (hfit_k : Fits w (d.keyBase + d.len))
    (hfit_po : ∀ t < d.len, Fits w (s₀.mem (d.idxBase + t) + d.offset))
    (hfit_K : ∀ x ∈ S, Fits w x) :
    let s' := (Memory.spec 0).clientState s₀ (fillTripletKeyProg d)
    FillTripletKeySafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillTripletKeyProg d)) ∧
      memoryCost (fillTripletKeyProg d) s₀ ≤ 3 * d.len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.keyBase ≤ a ∧ a < d.keyBase + d.len) → s'.mem a = s₀.mem a) ∧
      (∀ t < d.len, s'.mem (d.keyBase + t) = S.getD (s₀.mem (d.idxBase + t) + d.offset) 0) := by
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, _, _, _, hkeys⟩ :=
    iterate_spec fillTripletKeyStep FillTripletStepSafe w d 3 d.len
      (fun m idx s => idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.keyBase ≤ a ∧ a < d.keyBase + d.len) → s.mem a = s₀.mem a) ∧
        ∀ t < m, s.mem (d.keyBase + t) = S.getD (s₀.mem (d.idxBase + t) + d.offset) 0)
      (fun a => d.keyBase ≤ a ∧ a < d.keyBase + d.len)
      (fun m hm idx s ⟨hidx, hsfr, hfr_s0, hks⟩ => by
        subst idx
        have hpos_m : s.mem (d.idxBase + m) = s₀.mem (d.idxBase + m) :=
          hfr_s0 _ (by omega)
        have hSm : Block.HoldsList d.sBase S s.mem :=
          hS_mem.frame fun a ha1 ha2 => hfr_s0 a (by rw [hS_len] at ha2; omega)
        let dr : ReadOrZeroArgs := ⟨d.sBase, d.n, s₀.mem (d.idxBase + m) + d.offset⟩
        obtain ⟨hrz_sf, hrz_v, hrz_mc, hrz_st, hrz_res⟩ :=
          readOrZeroProg_spec (w := w) dr hS_len hSm (by dsimp only [dr]; omega) hfit_s
        dsimp only [dr] at hrz_sf hrz_v hrz_mc hrz_st hrz_res
        have hfit_val : Fits w (S.getD (s₀.mem (d.idxBase + m) + d.offset) 0) := by
          by_cases hlt : s₀.mem (d.idxBase + m) + d.offset < S.length
          · rw [list_getD_eq_getElem hlt]; exact hfit_K _ (List.getElem_mem hlt)
          · rw [list_getD_eq_default (not_lt.mp hlt)]; exact fits_zero w
        have hst : (Memory.spec 0).clientState s (fillTripletKeyStep (d, m)) =
            ⟨Function.update s.mem (d.keyBase + m) (S.getD (s₀.mem (d.idxBase + m) + d.offset) 0),
              s.frontier⟩ := by
          unfold fillTripletKeyStep; dsimp only
          rw [clientState_bind_read, hpos_m, clientState_bind, hrz_st, hrz_res,
            clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (fillTripletKeyStep (d, m)) = m + 1 := by
          unfold fillTripletKeyStep; dsimp only
          rw [clientResult_bind_read, hpos_m, clientResult_bind, hrz_st, hrz_res,
            clientResult_bind_write, clientResult_pure]
        have hmc_s : memoryCost (fillTripletKeyStep (d, m)) s ≤ 3 := by
          unfold fillTripletKeyStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpos_m,
            memoryCost_bind', hrz_st, hrz_res, memoryCost_bind', memoryCost_write,
            memoryCost_pure]
          omega
        refine ⟨⟨hfit_i.of_le (by dsimp only; omega),
            by dsimp only; rw [hpos_m]; exact hfit_po m hm,
            by dsimp only; rw [hpos_m]; exact hrz_sf,
            hfit_k.of_le (by dsimp only; omega),
            hfit_k.of_le (by dsimp only; omega)⟩,
          by unfold fillTripletKeyStep; dsimp only
             refine validHistory_read_bind (by omega) ?_
             rw [hpos_m]
             refine validHistory_bind_step hrz_v ?_
             rw [hrz_st, hrz_res]
             exact validHistory_write_bind (by omega) hfit_val (validHistory_pure w _ _),
          hmc_s,
          by rw [hst],
          fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres, by rw [hst]; exact hsfr,
            fun a ha => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr_s0 a ha,
            fun t ht => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
              · rw [Function.update_of_ne (by omega)]; exact hks t hlt
              · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsafe, hv, by unfold fillTripletKeyProg; omega, hfr_end, hmod, hkeys⟩

/-- Arguments for one stable DC3 radix pass `dc3RadixPassProg`. -/
structure DC3PassArgs where
  /-- Base address of string `s`. -/
  sBase : ℕ
  /-- In-place position buffer `idxA[0..len)`. -/
  idxA : ℕ
  /-- Auxiliary position buffer `idxB[0..len)`. -/
  idxB : ℕ
  /-- Key buffer `keyBuf[0..len)`. -/
  keyBuf : ℕ
  /-- Counting-sort histogram buffer `cntBuf[0..K+1)`. -/
  cntBuf : ℕ
  /-- String length `n`. -/
  n : ℕ
  /-- Number of positions in `idxA`. -/
  len : ℕ
  /-- Alphabet upper bound `K` (keys lie in `[0, K]`). -/
  K : ℕ
  /-- Offset added to each position (`0`, `1`, or `2`). -/
  offset : ℕ

/-- Word encoding for `DC3PassArgs`. -/
word_enc_structure encDC3PassArgs : DC3PassArgs where
  sBase : wordWords, idxA : wordWords, idxB : wordWords, keyBuf : wordWords,
  cntBuf : wordWords, n : wordWords, len : wordWords, K : wordWords, offset : wordWords

instance : WordEncoding DC3PassArgs := ⟨9, encDC3PassArgs⟩

/-- Disjointness bundle for `DC3PassArgs`. -/
structure DC3PassDisjoint (d : DC3PassArgs) : Prop where
  /-- `sBase` disjoint from `idxA`. -/
  sa : d.sBase + d.n ≤ d.idxA ∨ d.idxA + d.len ≤ d.sBase
  /-- `sBase` disjoint from `idxB`. -/
  sb : d.sBase + d.n ≤ d.idxB ∨ d.idxB + d.len ≤ d.sBase
  /-- `sBase` disjoint from `keyBuf`. -/
  sk : d.sBase + d.n ≤ d.keyBuf ∨ d.keyBuf + d.len ≤ d.sBase
  /-- `sBase` disjoint from `cntBuf`. -/
  sc : d.sBase + d.n ≤ d.cntBuf ∨ d.cntBuf + (d.K + 1) ≤ d.sBase
  /-- `idxA` disjoint from `idxB`. -/
  ab : d.idxA + d.len ≤ d.idxB ∨ d.idxB + d.len ≤ d.idxA
  /-- `idxA` disjoint from `keyBuf`. -/
  ak : d.idxA + d.len ≤ d.keyBuf ∨ d.keyBuf + d.len ≤ d.idxA
  /-- `idxA` disjoint from `cntBuf`. -/
  ac : d.idxA + d.len ≤ d.cntBuf ∨ d.cntBuf + (d.K + 1) ≤ d.idxA
  /-- `idxB` disjoint from `keyBuf`. -/
  bk : d.idxB + d.len ≤ d.keyBuf ∨ d.keyBuf + d.len ≤ d.idxB
  /-- `idxB` disjoint from `cntBuf`. -/
  bc : d.idxB + d.len ≤ d.cntBuf ∨ d.cntBuf + (d.K + 1) ≤ d.idxB
  /-- `keyBuf` disjoint from `cntBuf`. -/
  kc : d.keyBuf + d.len ≤ d.cntBuf ∨ d.cntBuf + (d.K + 1) ≤ d.keyBuf

/-- One stable counting-sort pass of `idxA[0..len)` by `s.getD (pos + offset) 0`. -/
def dc3RadixPassProg (d : DC3PassArgs) : Memory.Prog Unit := do
  let _ ← fillTripletKeyProg ⟨d.sBase, d.idxA, d.keyBuf, d.n, d.len, d.offset⟩
  let _ ← countingSortKeysProg ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.len, d.K + 1⟩
  let _ ← copyProg ⟨d.idxB, d.idxA, d.len⟩
  pure ()

/-- Word-width safety predicate for `dc3RadixPassProg`. -/
def DC3RadixPassSafe (w : ℕ) (d : DC3PassArgs) (s₀ : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s₀
    (fillTripletKeyProg ⟨d.sBase, d.idxA, d.keyBuf, d.n, d.len, d.offset⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (countingSortKeysProg ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.len, d.K + 1⟩)
  Fits w (d.K + 1) ∧
    FillTripletKeySafe w ⟨d.sBase, d.idxA, d.keyBuf, d.n, d.len, d.offset⟩ s₀ ∧
    CountSortSafe w ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.len, d.K + 1⟩ s₁ ∧
    CopySafe w ⟨d.idxB, d.idxA, d.len⟩ s₂

/-- `realize` certificate for `dc3RadixPassProg`. -/
theorem dc3RadixPassProg_realizes :
    Realizes .exact dc3RadixPassProg encDC3PassArgs unitWords
      DC3RadixPassSafe (fun _ _ => 0) := by
  unfold dc3RadixPassProg
  realize [fillTripletKeyProg_realizes, countingSortKeysProg_realizes, copyProg_realizes]
  all_goals
    rcases h with ⟨hK1, hft, hcs, hcp⟩
    first | exact hK1 | exact hft | exact hcs | exact hcp

/-- Exact specification of `dc3RadixPassProg`: stably sorts `idxA[0..len)` by
`fun i => S.getD (i + d.offset) 0` in `≤ 13 * d.len + 3 * d.K + 3` ops. -/
theorem dc3RadixPassProg_spec {w : ℕ} (d : DC3PassArgs) {S : List ℕ} {s₀ : Memory.State}
    {R : ℕ → ℕ → Prop}
    (hd : DC3PassDisjoint d)
    (hS_len : S.length = d.n) (hS_mem : Block.HoldsList d.sBase S s₀.mem)
    (hS_K : ∀ x ∈ S, x ≤ d.K)
    (hfr_s : d.sBase + d.n ≤ s₀.frontier)
    (hfr_a : d.idxA + d.len ≤ s₀.frontier)
    (hfr_b : d.idxB + d.len ≤ s₀.frontier)
    (hfr_k : d.keyBuf + d.len ≤ s₀.frontier)
    (hfr_c : d.cntBuf + (d.K + 1) ≤ s₀.frontier)
    (hfit_s : Fits w (d.sBase + d.n))
    (hfit_a : Fits w (d.idxA + d.len))
    (hfit_b : Fits w (d.idxB + d.len))
    (hfit_k : Fits w (d.keyBuf + d.len))
    (hfit_c : Fits w (d.cntBuf + (d.K + 1)))
    (hfit_po : ∀ t < d.len, Fits w (s₀.mem (d.idxA + t) + d.offset))
    (hpw : (List.ofFn fun t : Fin d.len => s₀.mem (d.idxA + t.val)).Pairwise R) :
    let s' := (Memory.spec 0).clientState s₀ (dc3RadixPassProg d)
    DC3RadixPassSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dc3RadixPassProg d)) ∧
      memoryCost (dc3RadixPassProg d) s₀ ≤ 13 * d.len + 3 * d.K + 3 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.idxA ≤ a ∧ a < d.idxA + d.len) →
        ¬(d.idxB ≤ a ∧ a < d.idxB + d.len) →
        ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + d.len) →
        ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + (d.K + 1)) → s'.mem a = s₀.mem a) ∧
      (List.ofFn fun t : Fin d.len => s'.mem (d.idxA + t.val)).Perm
        (List.ofFn fun t : Fin d.len => s₀.mem (d.idxA + t.val)) ∧
      (List.ofFn fun t : Fin d.len => s'.mem (d.idxA + t.val)).Pairwise
        (fun a b => S.getD (a + d.offset) 0 < S.getD (b + d.offset) 0 ∨
          (S.getD (a + d.offset) 0 = S.getD (b + d.offset) 0 ∧ R a b)) := by
  have hfit_K1 : Fits w (d.K + 1) := hfit_c.of_le (by omega)
  have hfit_S : ∀ x ∈ S, Fits w x := fun x hx => hfit_K1.of_le (by have := hS_K x hx; omega)
  let d_ft : FillTripletArgs := ⟨d.sBase, d.idxA, d.keyBuf, d.n, d.len, d.offset⟩
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hkey1⟩ :=
    fillTripletKeyProg_spec (w := w) d_ft hS_len hS_mem hd.sk hd.ak hfr_s hfr_a hfr_k
      hfit_s hfit_a hfit_k hfit_po hfit_S
  dsimp only [d_ft] at hsf1 hv1 hmc1 hfr1 hmod1 hkey1
  set s₁ := (Memory.spec 0).clientState s₀
    (fillTripletKeyProg ⟨d.sBase, d.idxA, d.keyBuf, d.n, d.len, d.offset⟩) with hs₁_def
  have hvals1 : ∀ t < d.len, Fits w (s₁.mem (d.idxA + t)) := fun t ht => by
    rw [hmod1 _ (by have := hd.ak; omega)]
    exact (hfit_po t ht).of_le (by omega)
  have hkeys1 : ∀ t < d.len, s₁.mem (d.keyBuf + t) < d.K + 1 := fun t ht => by
    rw [hkey1 t ht]
    by_cases hlt : s₀.mem (d.idxA + t) + d.offset < S.length
    · rw [list_getD_eq_getElem hlt]; have := hS_K _ (List.getElem_mem hlt); omega
    · rw [list_getD_eq_default (not_lt.mp hlt)]; omega
  let d_cs : CountSortArgs := ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.len, d.K + 1⟩
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hout2⟩ :=
    countingSortKeysProg_spec (w := w) d_cs hd.kc hd.bk.symm hd.ac hd.ab hd.bc
      (by dsimp only [d_cs]; rw [hfr1]; omega) (by dsimp only [d_cs]; rw [hfr1]; omega)
      (by dsimp only [d_cs]; rw [hfr1]; omega) (by dsimp only [d_cs]; rw [hfr1]; omega)
      hfit_a hfit_k hfit_b hfit_c hvals1 hkeys1
  dsimp only [d_cs] at hsf2 hv2 hmc2 hfr2 hmod2 hout2
  set s₂ := (Memory.spec 0).clientState s₁
    (countingSortKeysProg ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.len, d.K + 1⟩) with hs₂_def
  have hvals2 : ∀ p < d.len, Fits w (s₂.mem (d.idxB + p)) := by
    intro p hp
    let keyFn : ℕ → ℕ := fun i => s₁.mem (d.keyBuf + i)
    obtain ⟨i, hi⟩ := (position_bijective keyFn d.len).surjective ⟨p, hp⟩
    have hpeq : position keyFn d.len i.val = p := congrArg Fin.val hi
    rw [← hpeq, hout2 i.val i.isLt]
    exact hvals1 i.val i.isLt
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, hout3⟩ :=
    copyProg_spec (w := w) (src := d.idxB) (dst := d.idxA) (len := d.len) (s₀ := s₂)
      hd.ab.symm (by rw [hfr2, hfr1]; omega) (by rw [hfr2, hfr1]; omega)
      hfit_b hfit_a hvals2
  set s₃ := (Memory.spec 0).clientState s₂ (copyProg ⟨d.idxB, d.idxA, d.len⟩) with hs₃_def
  have hst_all : (Memory.spec 0).clientState s₀ (dc3RadixPassProg d) = s₃ := by
    unfold dc3RadixPassProg
    rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, clientState_bind, ← hs₃_def,
      clientState_pure]
  have hsf_all : DC3RadixPassSafe w d s₀ := by
    unfold DC3RadixPassSafe; dsimp only; rw [← hs₁_def, ← hs₂_def]
    exact ⟨hfit_K1, hsf1, hsf2, hsf3⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dc3RadixPassProg d)) := by
    unfold dc3RadixPassProg
    refine validHistory_bind_step hv1 ?_
    rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_
    rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_
    rw [← hs₃_def]
    exact validHistory_pure w _ _
  have hmc_all : memoryCost (dc3RadixPassProg d) s₀ ≤ 13 * d.len + 3 * d.K + 3 := by
    unfold dc3RadixPassProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def,
      memoryCost_pure]
    omega
  clear_value s₁ s₂ s₃
  let xs : List ℕ := List.ofFn fun t : Fin d.len => s₀.mem (d.idxA + t.val)
  let kfn : ℕ → ℕ := fun a => S.getD (a + d.offset) 0
  have hxlen : xs.length = d.len := List.length_ofFn
  have hkey_eq : ∀ i < d.len, s₁.mem (d.keyBuf + i) = kfn (xs.getD i 0) := by
    intro i hi
    rw [hkey1 i hi]
    dsimp only [kfn]
    rw [list_getD_eq_getElem (l := xs) (by rw [hxlen]; exact hi)]
    dsimp only [xs]; rw [List.getElem_ofFn]
  have hpos_eq : ∀ i < d.len,
      position (fun j => s₁.mem (d.keyBuf + j)) d.len i =
        position (fun j => kfn (xs.getD j 0)) xs.length i := by
    intro i hi
    rw [hxlen]; simp only [position]
    have hc1 : ∀ m ≤ d.len,
        Nat.count (fun j => s₁.mem (d.keyBuf + j) < s₁.mem (d.keyBuf + i)) m =
        Nat.count (fun j => kfn (xs.getD j 0) < kfn (xs.getD i 0)) m := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Nat.count_succ, Nat.count_succ, ihm (by omega), hkey_eq m (by omega), hkey_eq i hi]
    have hc2 : ∀ m ≤ d.len,
        Nat.count (fun j => s₁.mem (d.keyBuf + j) = s₁.mem (d.keyBuf + i)) m =
        Nat.count (fun j => kfn (xs.getD j 0) = kfn (xs.getD i 0)) m := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Nat.count_succ, Nat.count_succ, ihm (by omega), hkey_eq m (by omega), hkey_eq i hi]
    rw [hc1 d.len le_rfl, hc2 i (by omega)]
  have hout_3 : ∀ i (hi : i < xs.length),
      s₃.mem (d.idxA + position (fun j => kfn (xs.getD j 0)) xs.length i) = xs[i] := by
    intro i hi
    have hi' : i < d.len := hxlen ▸ hi
    rw [← hpos_eq i hi']
    have hplt := position_lt (fun j => s₁.mem (d.keyBuf + j)) hi'
    rw [hout3 _ hplt, hout2 i hi', hmod1 _ (by have := hd.ak; omega)]
    dsimp only [xs]; rw [List.getElem_ofFn]
  obtain ⟨hperm_3, hpw_3⟩ :=
    ofFn_countingSort_perm_and_pairwise hpw kfn 0 (fun p => s₃.mem (d.idxA + p)) hout_3
  have hcast : (List.ofFn fun t : Fin d.len => s₃.mem (d.idxA + t.val)) =
      List.ofFn (fun t : Fin xs.length => s₃.mem (d.idxA + t.val)) := by
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hxlen]) fun j _ _ => ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all, hfr3, hfr2, hfr1], ?_, ?_, ?_⟩
  · intro a ha hb hk hc
    rw [hst_all]
    exact (hmod3 a ha).trans ((hmod2 a hb hc).trans (hmod1 a hk))
  · rw [hst_all, hcast]; exact hperm_3
  · rw [hst_all, hcast]; exact hpw_3

/-! ### 4. Full 3-pass triplet sort of `dc3SamplePos n` -/

/-- Arguments for `dc3SortSampleProg`. -/
structure DC3SortSampleArgs where
  /-- Base address of string `s`. -/
  sBase : ℕ
  /-- Position buffer `idxA[0..dc3N12 n)` receiving sorted sample positions. -/
  idxA : ℕ
  /-- Auxiliary buffer `idxB[0..dc3N12 n)`. -/
  idxB : ℕ
  /-- Key buffer `keyBuf[0..dc3N12 n)`. -/
  keyBuf : ℕ
  /-- Counting-sort histogram `cntBuf[0..K+1)`. -/
  cntBuf : ℕ
  /-- String length `n`. -/
  n : ℕ
  /-- Alphabet upper bound `K`. -/
  K : ℕ

/-- Word encoding for `DC3SortSampleArgs`. -/
word_enc_structure encDC3SortSampleArgs : DC3SortSampleArgs where
  sBase : wordWords, idxA : wordWords, idxB : wordWords, keyBuf : wordWords,
  cntBuf : wordWords, n : wordWords, K : wordWords

instance : WordEncoding DC3SortSampleArgs := ⟨7, encDC3SortSampleArgs⟩

/-- Build `dc3SamplePos d.n` in `idxA` and stably radix-sort by `dc3Triple s`. -/
def dc3SortSampleProg (d : DC3SortSampleArgs) : Memory.Prog Unit := do
  let n12 := (d.n + 2) / 3 + d.n / 3
  let _ ← fillSamplePosProg ⟨d.idxA, d.n⟩
  let _ ← dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 2⟩
  let _ ← dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 1⟩
  dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 0⟩

/-- `dc3SortSampleProg` issues at least one memory operation whenever `1 ≤ d.n`. -/
theorem one_le_memoryCost_dc3SortSampleProg (d : DC3SortSampleArgs) (hn : 1 ≤ d.n)
    (s : Memory.State) : 1 ≤ memoryCost (dc3SortSampleProg d) s := by
  unfold dc3SortSampleProg fillSamplePosProg
  dsimp only
  rw [memoryCost_bind']
  have hn12 : 1 ≤ (d.n + 2) / 3 + d.n / 3 := by omega
  cases hm : (d.n + 2) / 3 + d.n / 3 with
  | zero => omega
  | succ m =>
    rw [iterate, memoryCost_bind']
    unfold fillSampleStep
    dsimp only
    rw [memoryCost_bind', memoryCost_write]
    omega

/-- Word-width safety predicate for `dc3SortSampleProg`. -/
def DC3SortSampleSafe (w : ℕ) (d : DC3SortSampleArgs) (s₀ : Memory.State) : Prop :=
  let n12 := (d.n + 2) / 3 + d.n / 3
  let s₁ := (Memory.spec 0).clientState s₀ (fillSamplePosProg ⟨d.idxA, d.n⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 2⟩)
  let s₃ := (Memory.spec 0).clientState s₂
    (dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 1⟩)
  Fits w 2 ∧ Fits w 3 ∧ Fits w (d.n + 2) ∧ Fits w n12 ∧
    FillSampleSafe w ⟨d.idxA, d.n⟩ s₀ ∧
    DC3RadixPassSafe w ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 2⟩ s₁ ∧
    DC3RadixPassSafe w ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 1⟩ s₂ ∧
    DC3RadixPassSafe w ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 0⟩ s₃

/-- `realize` certificate for `dc3SortSampleProg`. -/
theorem dc3SortSampleProg_realizes :
    Realizes .exact dc3SortSampleProg encDC3SortSampleArgs unitWords
      DC3SortSampleSafe (fun _ _ => 0) := by
  unfold dc3SortSampleProg
  realize [fillSamplePosProg_realizes, dc3RadixPassProg_realizes]
  all_goals
    rcases h with ⟨h2, h3, hn2, hn12, hfs, hp2, hp1, hp0⟩
    first
    | decide
    | exact h2 | exact h3 | exact hn2 | exact hn12
    | exact h2.of_le (by omega)
    | exact hfs | exact hp2 | exact hp1 | exact hp0

/-- Exact specification of `dc3SortSampleProg`. -/
theorem dc3SortSampleProg_spec {w : ℕ} (d : DC3SortSampleArgs) {S : List ℕ} {s₀ : Memory.State}
    (hd : DC3PassDisjoint
      ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, dc3N12 d.n, d.K, 0⟩)
    (hS_len : S.length = d.n) (hS_mem : Block.HoldsList d.sBase S s₀.mem)
    (hS_K : ∀ x ∈ S, x ≤ d.K)
    (hfr_s : d.sBase + d.n ≤ s₀.frontier)
    (hfr_a : d.idxA + dc3N12 d.n ≤ s₀.frontier)
    (hfr_b : d.idxB + dc3N12 d.n ≤ s₀.frontier)
    (hfr_k : d.keyBuf + dc3N12 d.n ≤ s₀.frontier)
    (hfr_c : d.cntBuf + (d.K + 1) ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_n2 : Fits w (d.n + 2))
    (hfit_s : Fits w (d.sBase + d.n))
    (hfit_a : Fits w (d.idxA + dc3N12 d.n))
    (hfit_b : Fits w (d.idxB + dc3N12 d.n))
    (hfit_k : Fits w (d.keyBuf + dc3N12 d.n))
    (hfit_c : Fits w (d.cntBuf + (d.K + 1))) :
    let s' := (Memory.spec 0).clientState s₀ (dc3SortSampleProg d)
    DC3SortSampleSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dc3SortSampleProg d)) ∧
      memoryCost (dc3SortSampleProg d) s₀ ≤ 40 * dc3N12 d.n + 9 * d.K + 9 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.idxA ≤ a ∧ a < d.idxA + dc3N12 d.n) →
        ¬(d.idxB ≤ a ∧ a < d.idxB + dc3N12 d.n) →
        ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + dc3N12 d.n) →
        ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + (d.K + 1)) → s'.mem a = s₀.mem a) ∧
      (List.ofFn fun t : Fin (dc3N12 d.n) => s'.mem (d.idxA + t.val)).Perm (dc3SamplePos d.n) ∧
      (List.ofFn fun t : Fin (dc3N12 d.n) => s'.mem (d.idxA + t.val)).Pairwise
        (fun a b => tripleLe (dc3Triple S a) (dc3Triple S b)) := by
  let n12 := dc3N12 d.n
  have hn12_eq : (d.n + 2) / 3 + d.n / 3 = n12 := rfl
  have hfit2 : Fits w 2 := hfit3.of_le (by omega)
  have hfit_n12 : Fits w n12 := hfit_a.of_le (by omega)
  have hd_any : ∀ off, DC3PassDisjoint
      ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, off⟩ := fun _ =>
    ⟨hd.sa, hd.sb, hd.sk, hd.sc, hd.ab, hd.ak, hd.ac, hd.bk, hd.bc, hd.kc⟩
  -- Step 1: fillSamplePosProg
  let d_fs : FillSampleArgs := ⟨d.idxA, d.n⟩
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hlist1⟩ :=
    fillSamplePosProg_spec (w := w) d_fs hfr_a hfit3 hfit_n2 hfit_a
  dsimp only [d_fs] at hsf1 hv1 hmc1 hfr1 hmod1 hlist1
  set s₁ := (Memory.spec 0).clientState s₀ (fillSamplePosProg ⟨d.idxA, d.n⟩) with hs₁_def
  have hS1 : Block.HoldsList d.sBase S s₁.mem :=
    hS_mem.frame fun a ha1 ha2 => hmod1 a (by
      rw [hS_len] at ha2; have := hd.sa; dsimp only at this; omega)
  have hpo_of_perm : ∀ (s : Memory.State) (off : ℕ), off ≤ 2 →
      (List.ofFn fun t : Fin n12 => s.mem (d.idxA + t.val)).Perm (dc3SamplePos d.n) →
      ∀ t < n12, Fits w (s.mem (d.idxA + t) + off) := by
    intro s off hoff hpm t ht
    have hmem : s.mem (d.idxA + t) ∈ dc3SamplePos d.n :=
      hpm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨t, ht⟩, rfl⟩)
    have hle : s.mem (d.idxA + t) ≤ d.n := by
      rcases mem_dc3SamplePos_iff.mp hmem with ⟨_, hlt⟩ | ⟨_, hlt⟩
      · rw [dc3N0_val] at hlt; omega
      · rw [dc3N2_val] at hlt; omega
    exact hfit_n2.of_le (by omega)
  have hperm1 : (List.ofFn fun t : Fin n12 => s₁.mem (d.idxA + t.val)).Perm (dc3SamplePos d.n) := by
    rw [hlist1]
  -- Step 2: pass offset 2
  let dp2 : DC3PassArgs := ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 2⟩
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hperm2, hpw2⟩ :=
    dc3RadixPassProg_spec (w := w) dp2 (R := fun _ _ => True) (hd_any 2) hS_len hS1 hS_K
      (by dsimp only [dp2]; omega) (by dsimp only [dp2]; omega)
      (by dsimp only [dp2]; omega) (by dsimp only [dp2]; omega)
      (by dsimp only [dp2]; omega) hfit_s hfit_a hfit_b hfit_k hfit_c
      (hpo_of_perm s₁ 2 le_rfl hperm1)
      (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)
  dsimp only [dp2] at hsf2 hv2 hmc2 hfr2 hmod2 hperm2 hpw2
  set s₂ := (Memory.spec 0).clientState s₁
    (dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 2⟩) with hs₂_def
  have hperm2' : (List.ofFn fun t : Fin n12 => s₂.mem (d.idxA + t.val)).Perm (dc3SamplePos d.n) :=
    hperm2.trans hperm1
  have hS2 : Block.HoldsList d.sBase S s₂.mem :=
    hS1.frame fun a ha1 ha2 => hmod2 a
      (by rw [hS_len] at ha2; have := hd.sa; dsimp only at this; omega)
      (by rw [hS_len] at ha2; have := hd.sb; dsimp only at this; omega)
      (by rw [hS_len] at ha2; have := hd.sk; dsimp only at this; omega)
      (by rw [hS_len] at ha2; have := hd.sc; dsimp only at this; omega)
  -- Step 3: pass offset 1
  let dp1 : DC3PassArgs := ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 1⟩
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, hperm3, hpw3⟩ :=
    dc3RadixPassProg_spec (w := w) dp1 (hd_any 1) hS_len hS2 hS_K
      (by dsimp only [dp1]; omega) (by dsimp only [dp1]; omega)
      (by dsimp only [dp1]; omega) (by dsimp only [dp1]; omega)
      (by dsimp only [dp1]; omega) hfit_s hfit_a hfit_b hfit_k hfit_c
      (hpo_of_perm s₂ 1 (by omega) hperm2') hpw2
  dsimp only [dp1] at hsf3 hv3 hmc3 hfr3 hmod3 hperm3 hpw3
  set s₃ := (Memory.spec 0).clientState s₂
    (dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 1⟩) with hs₃_def
  have hperm3' : (List.ofFn fun t : Fin n12 => s₃.mem (d.idxA + t.val)).Perm (dc3SamplePos d.n) :=
    hperm3.trans hperm2'
  have hS3 : Block.HoldsList d.sBase S s₃.mem :=
    hS2.frame fun a ha1 ha2 => hmod3 a
      (by rw [hS_len] at ha2; have := hd.sa; dsimp only at this; omega)
      (by rw [hS_len] at ha2; have := hd.sb; dsimp only at this; omega)
      (by rw [hS_len] at ha2; have := hd.sk; dsimp only at this; omega)
      (by rw [hS_len] at ha2; have := hd.sc; dsimp only at this; omega)
  -- Step 4: pass offset 0
  let dp0 : DC3PassArgs := ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 0⟩
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hperm4, hpw4⟩ :=
    dc3RadixPassProg_spec (w := w) dp0 (hd_any 0) hS_len hS3 hS_K
      (by dsimp only [dp0]; omega) (by dsimp only [dp0]; omega)
      (by dsimp only [dp0]; omega) (by dsimp only [dp0]; omega)
      (by dsimp only [dp0]; omega) hfit_s hfit_a hfit_b hfit_k hfit_c
      (hpo_of_perm s₃ 0 (by omega) hperm3') hpw3
  dsimp only [dp0] at hsf4 hv4 hmc4 hfr4 hmod4 hperm4 hpw4
  set s₄ := (Memory.spec 0).clientState s₃
    (dc3RadixPassProg ⟨d.sBase, d.idxA, d.idxB, d.keyBuf, d.cntBuf, d.n, n12, d.K, 0⟩) with hs₄_def
  have hst_all : (Memory.spec 0).clientState s₀ (dc3SortSampleProg d) = s₄ := by
    unfold dc3SortSampleProg; dsimp only
    rw [hn12_eq, clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def,
      clientState_bind, ← hs₃_def, ← hs₄_def]
  have hsf_all : DC3SortSampleSafe w d s₀ := by
    unfold DC3SortSampleSafe; dsimp only; rw [hn12_eq, ← hs₁_def, ← hs₂_def, ← hs₃_def]
    exact ⟨hfit2, hfit3, hfit_n2, hfit_n12, hsf1, hsf2, hsf3, hsf4⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dc3SortSampleProg d)) := by
    unfold dc3SortSampleProg; dsimp only; rw [hn12_eq]
    refine validHistory_bind_step hv1 ?_
    rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_
    rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_
    rw [← hs₃_def]
    exact hv4
  have hmc_all : memoryCost (dc3SortSampleProg d) s₀ ≤ 40 * n12 + 9 * d.K + 9 := by
    unfold dc3SortSampleProg; dsimp only; rw [hn12_eq]
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def]
    omega
  clear_value s₁ s₂ s₃ s₄
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all, hfr4, hfr3, hfr2, hfr1], ?_, ?_, ?_⟩
  · intro a ha hb hk hc
    rw [hst_all]
    exact (hmod4 a ha hb hk hc).trans ((hmod3 a ha hb hk hc).trans
      ((hmod2 a ha hb hk hc).trans (hmod1 a ha)))
  · rw [hst_all]; exact hperm4.trans hperm3'
  · rw [hst_all]
    refine hpw4.imp fun {a b} hab => ?_
    simp only [tripleLe_iff, tripleLt_iff, dc3Triple_val]
    rw [Nat.add_zero, Nat.add_zero] at hab
    rcases hab with h0 | ⟨heq0, h1 | ⟨heq1, h2 | ⟨heq2, _⟩⟩⟩
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr ⟨heq0, Or.inl h1⟩)
    · exact Or.inl (Or.inr ⟨heq0, Or.inr ⟨heq1, h2⟩⟩)
    · exact Or.inr (Prod.ext heq0 (Prod.ext heq1 heq2))

/-! ### 5. Lexicographic triple naming (`nameTriplesProg`) -/

/-- Arguments for `nameTriplesProg`. -/
structure NameTriplesArgs where
  /-- Base address of string `s`. -/
  sBase : ℕ
  /-- Sorted sample position array `idxBase[0..dc3N12 n)`. -/
  idxBase : ℕ
  /-- Output reduced-string array `s12Base[0..dc3N12 n)`. -/
  s12Base : ℕ
  /-- String length `n`. -/
  n : ℕ

/-- Word encoding for `NameTriplesArgs`. -/
word_enc_structure encNameTriplesArgs : NameTriplesArgs where
  sBase : wordWords, idxBase : wordWords, s12Base : wordWords, n : wordWords

instance : WordEncoding NameTriplesArgs := ⟨4, encNameTriplesArgs⟩

end

private structure NameTriplesState where
  idx : ℕ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  curName : ℕ

private word_enc_structure encNameTriplesState : NameTriplesState where
  idx : wordWords, p0 : wordWords, p1 : wordWords, p2 : wordWords, curName : wordWords

private instance : WordEncoding NameTriplesState := ⟨5, encNameTriplesState⟩

private def nameTriplesStep (x : NameTriplesArgs × NameTriplesState) :
    Memory.Prog NameTriplesState := do
  let d := x.1
  let st := x.2
  let pos ← Memory.read (d.idxBase + st.idx)
  let c0 ← readOrZeroProg ⟨d.sBase, d.n, pos⟩
  let c1 ← readOrZeroProg ⟨d.sBase, d.n, pos + 1⟩
  let c2 ← readOrZeroProg ⟨d.sBase, d.n, pos + 2⟩
  let nm := if st.curName = 0 then 1
    else if c0 = st.p0 ∧ c1 = st.p1 ∧ c2 = st.p2 then st.curName
    else st.curName + 1
  let n0 := (d.n + 2) / 3
  let j := if pos % 3 = 1 then pos / 3 else n0 + pos / 3
  Memory.write (d.s12Base + j) nm
  pure ⟨st.idx + 1, c0, c1, c2, nm⟩

private def NameTriplesStepSafe (w : ℕ) (x : NameTriplesArgs × NameTriplesState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let pos := s.mem (d.idxBase + st.idx)
  let n0 := (d.n + 2) / 3
  let j := if pos % 3 = 1 then pos / 3 else n0 + pos / 3
  Fits w 3 ∧ Fits w (d.n + 2) ∧ Fits w (d.idxBase + st.idx) ∧ Fits w (pos + 2) ∧
    ReadOrZeroSafe w ⟨d.sBase, d.n, pos⟩ s ∧
    ReadOrZeroSafe w ⟨d.sBase, d.n, pos + 1⟩ s ∧
    ReadOrZeroSafe w ⟨d.sBase, d.n, pos + 2⟩ s ∧
    Fits w (st.curName + 1) ∧ Fits w (n0 + pos / 3) ∧
    Fits w (d.s12Base + j) ∧ Fits w (st.idx + 1)

private theorem nameTriplesStep_realizes :
    Realizes .exact nameTriplesStep (appendWords encNameTriplesArgs encNameTriplesState)
      encNameTriplesState NameTriplesStepSafe (fun _ _ => 0) := by
  unfold nameTriplesStep
  realize [readOrZeroProg_realizes]
  all_goals
    rcases h with ⟨h3, hn2, hidx, hp2, hrz0, hrz1, hrz2, hcn, hnj, hs12, hi1⟩
    first
    | decide
    | exact h3 | exact hn2 | exact hidx | exact hp2
    | exact hrz0 | exact hrz1 | exact hrz2 | exact hcn | exact hi1
    | exact h3.of_le (by omega)
    | exact hp2.of_le (by omega)
    | (split_ifs at hs12; exact hs12)

private def nameTriplesLoopProg (d : NameTriplesArgs) : Memory.Prog NameTriplesState :=
  iterate nameTriplesStep d ((d.n + 2) / 3 + d.n / 3) ⟨0, 0, 0, 0, 0⟩

private def NameTriplesLoopSafe (w : ℕ) (d : NameTriplesArgs) (s₀ : Memory.State) : Prop :=
  Fits w 3 ∧ Fits w (d.n + 2) ∧ Fits w ((d.n + 2) / 3 + d.n / 3) ∧
    iterationSafe nameTriplesStep NameTriplesStepSafe w d ((d.n + 2) / 3 + d.n / 3)
      ⟨0, 0, 0, 0, 0⟩ s₀

private theorem nameTriplesLoopProg_realizes :
    Realizes .exact nameTriplesLoopProg encNameTriplesArgs encNameTriplesState
      NameTriplesLoopSafe (fun _ _ => 0) := by
  unfold nameTriplesLoopProg
  realize [nameTriplesStep_realizes]
  all_goals
    rcases h with ⟨h3, hn2, hn12, his⟩
    first
    | decide
    | exact h3 | exact hn2 | exact hn12 | exact his

public section

/-- Assign 1-based lexicographic names to sorted sample triples in `idxBase[0..dc3N12 n)`,
writing `s12Base[dc3PosTo12 n pos] := name` and returning `numNames` (`≤ 5 * dc3N12 n` ops). -/
def nameTriplesProg (d : NameTriplesArgs) : Memory.Prog ℕ := do
  let st ← nameTriplesLoopProg d
  pure st.curName

/-- Word-width safety predicate for `nameTriplesProg`. -/
def NameTriplesSafe (w : ℕ) (d : NameTriplesArgs) (s₀ : Memory.State) : Prop :=
  NameTriplesLoopSafe w d s₀

/-- `realize` certificate for `nameTriplesProg`. -/
theorem nameTriplesProg_realizes :
    Realizes .exact nameTriplesProg encNameTriplesArgs wordWords
      NameTriplesSafe (fun _ _ => 0) := by
  unfold nameTriplesProg
  realize [nameTriplesLoopProg_realizes]
  exact h

/-- Exact specification of `nameTriplesProg`. -/
theorem nameTriplesProg_spec {w : ℕ} (d : NameTriplesArgs) {S : List ℕ} {s₀ : Memory.State}
    (hS_len : S.length = d.n) (hS_mem : Block.HoldsList d.sBase S s₀.mem)
    (hdisj_s : d.sBase + d.n ≤ d.s12Base ∨ d.s12Base + dc3N12 d.n ≤ d.sBase)
    (hdisj_i : d.idxBase + dc3N12 d.n ≤ d.s12Base ∨ d.s12Base + dc3N12 d.n ≤ d.idxBase)
    (hfr_s : d.sBase + d.n ≤ s₀.frontier)
    (hfr_i : d.idxBase + dc3N12 d.n ≤ s₀.frontier)
    (hfr_12 : d.s12Base + dc3N12 d.n ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_n2 : Fits w (d.n + 2))
    (hfit_s : Fits w (d.sBase + d.n))
    (hfit_i : Fits w (d.idxBase + dc3N12 d.n))
    (hfit_12 : Fits w (d.s12Base + dc3N12 d.n))
    (hperm : (List.ofFn fun t : Fin (dc3N12 d.n) => s₀.mem (d.idxBase + t.val)).Perm
      (dc3SamplePos d.n))
    (hpw : (List.ofFn fun t : Fin (dc3N12 d.n) => s₀.mem (d.idxBase + t.val)).Pairwise
      (fun a b => tripleLe (dc3Triple S a) (dc3Triple S b))) :
    let s' := (Memory.spec 0).clientState s₀ (nameTriplesProg d)
    let numNames := (Memory.spec 0).clientResult s₀ (nameTriplesProg d)
    NameTriplesSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (nameTriplesProg d)) ∧
      memoryCost (nameTriplesProg d) s₀ ≤ 5 * dc3N12 d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.s12Base ≤ a ∧ a < d.s12Base + dc3N12 d.n) → s'.mem a = s₀.mem a) ∧
      numNames ≤ dc3N12 d.n ∧
      (∀ j < dc3N12 d.n, 1 ≤ s'.mem (d.s12Base + j) ∧ s'.mem (d.s12Base + j) ≤ numNames) ∧
      (∀ j₁ < dc3N12 d.n, ∀ j₂ < dc3N12 d.n,
        (s'.mem (d.s12Base + j₁) < s'.mem (d.s12Base + j₂) ↔
          tripleLt (dc3Triple S (dc3From12 d.n j₁)) (dc3Triple S (dc3From12 d.n j₂))) ∧
        (s'.mem (d.s12Base + j₁) = s'.mem (d.s12Base + j₂) ↔
          dc3Triple S (dc3From12 d.n j₁) = dc3Triple S (dc3From12 d.n j₂))) ∧
      (numNames = dc3N12 d.n →
        (List.ofFn fun t : Fin (dc3N12 d.n) =>
          dc3PosTo12 d.n (s₀.mem (d.idxBase + t.val))).Pairwise
          (fun a b =>
            tripleLt (dc3Triple S (dc3From12 d.n a)) (dc3Triple S (dc3From12 d.n b)))) := by
  let n12 := dc3N12 d.n
  have hn12_eq : (d.n + 2) / 3 + d.n / 3 = n12 := rfl
  have hfit_n12 : Fits w n12 := hfit_12.of_le (by omega)
  let posFn : ℕ → ℕ := fun t => s₀.mem (d.idxBase + t)
  have hpos_mem : ∀ t < n12, posFn t ∈ dc3SamplePos d.n := fun t ht =>
    hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨t, ht⟩, rfl⟩)
  have hpos_lt12 : ∀ t < n12, dc3PosTo12 d.n (posFn t) < n12 := fun t ht =>
    dc3PosTo12_lt (mem_dc3SamplePos_iff.mp (hpos_mem t ht))
  have hpos_le_n : ∀ t < n12, posFn t ≤ d.n := fun t ht => by
    rcases mem_dc3SamplePos_iff.mp (hpos_mem t ht) with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · rw [dc3N0_val] at hlt; omega
    · rw [dc3N2_val] at hlt; omega
  have hfrom_pos : ∀ t < n12, dc3From12 d.n (dc3PosTo12 d.n (posFn t)) = posFn t := fun t ht =>
    dc3From12_posTo12 (mem_dc3SamplePos_iff.mp (hpos_mem t ht))
  have hnod_pos : (List.ofFn fun t : Fin n12 => posFn t.val).Nodup := by
    refine hperm.nodup_iff.mpr ?_
    rw [← map_dc3From12_range d.n]
    exact List.nodup_range.map_on fun a ha b hb hab => by
      rw [List.mem_range] at ha hb
      have := congrArg (dc3PosTo12 d.n) hab
      rwa [dc3PosTo12_from12 ha, dc3PosTo12_from12 hb] at this
  have hpos_inj : ∀ p < n12, ∀ q < n12, dc3PosTo12 d.n (posFn p) = dc3PosTo12 d.n (posFn q) →
      p = q := by
    intro p hp q hq heq
    have hpeq : posFn p = posFn q := by
      have := congrArg (dc3From12 d.n) heq
      rwa [hfrom_pos p hp, hfrom_pos q hq] at this
    have hnd := List.nodup_iff_injective_getElem.mp hnod_pos
    exact Fin.mk.inj (@hnd ⟨p, by rw [List.length_ofFn]; exact hp⟩
      ⟨q, by rw [List.length_ofFn]; exact hq⟩ (by simp [hpeq]))
  have hpw_idx : ∀ p < n12, ∀ q < n12, p < q →
      tripleLe (dc3Triple S (posFn p)) (dc3Triple S (posFn q)) := by
    intro p hp q hq hpq
    have h := List.pairwise_iff_getElem.mp hpw p q
      (by rw [List.length_ofFn]; exact hp) (by rw [List.length_ofFn]; exact hq) hpq
    simpa [posFn] using h
  have hsurj : ∀ j < n12, ∃ t < n12, dc3PosTo12 d.n (posFn t) = j := by
    intro j hj
    have hm : dc3From12 d.n j ∈ List.ofFn (fun t : Fin n12 => posFn t.val) :=
      hperm.mem_iff.mpr (dc3From12_mem_samplePos hj)
    obtain ⟨⟨t, ht⟩, heq⟩ := List.mem_ofFn.mp hm
    exact ⟨t, ht, by rw [heq, dc3PosTo12_from12 hj]⟩
  let Inv : ℕ → NameTriplesState → Memory.State → Prop := fun m st s =>
    st.idx = m ∧ s.frontier = s₀.frontier ∧
    (m = 0 → st.curName = 0) ∧ (0 < m → 1 ≤ st.curName) ∧ st.curName ≤ m ∧
    (0 < m → (st.p0, st.p1, st.p2) = dc3Triple S (posFn (m - 1))) ∧
    (∀ a, ¬(d.s12Base ≤ a ∧ a < d.s12Base + n12) → s.mem a = s₀.mem a) ∧
    (∀ t < m, 1 ≤ s.mem (d.s12Base + dc3PosTo12 d.n (posFn t)) ∧
      s.mem (d.s12Base + dc3PosTo12 d.n (posFn t)) ≤ st.curName) ∧
    (∀ t < m, (dc3Triple S (posFn t) = dc3Triple S (posFn (m - 1)) →
        s.mem (d.s12Base + dc3PosTo12 d.n (posFn t)) = st.curName) ∧
      (tripleLt (dc3Triple S (posFn t)) (dc3Triple S (posFn (m - 1))) →
        s.mem (d.s12Base + dc3PosTo12 d.n (posFn t)) < st.curName)) ∧
    (∀ p < m, ∀ q < m, p < q →
      (s.mem (d.s12Base + dc3PosTo12 d.n (posFn p)) <
          s.mem (d.s12Base + dc3PosTo12 d.n (posFn q)) ↔
        tripleLt (dc3Triple S (posFn p)) (dc3Triple S (posFn q))) ∧
      (s.mem (d.s12Base + dc3PosTo12 d.n (posFn p)) =
          s.mem (d.s12Base + dc3PosTo12 d.n (posFn q)) ↔
        dc3Triple S (posFn p) = dc3Triple S (posFn q))) ∧
    (st.curName = m → ∀ p < m, ∀ q < m, p < q →
      tripleLt (dc3Triple S (posFn p)) (dc3Triple S (posFn q)))
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, hres_eq, _, _, _, hcn_le, _, _, hbd_end, _, hord_end,
      hfull_end⟩ :=
    iterate_spec nameTriplesStep NameTriplesStepSafe w d 5 n12 Inv
      (fun a => d.s12Base ≤ a ∧ a < d.s12Base + n12)
      (fun m hm st s ⟨hidx, hsfr, hm0, hmpos, hcn, hprev, hfr0, hbd, hlast, hord, hfull⟩ => by
        have hpos_m : s.mem (d.idxBase + m) = posFn m := hfr0 _ (by omega)
        have hSm : Block.HoldsList d.sBase S s.mem :=
          hS_mem.frame fun a ha1 ha2 => hfr0 a (by rw [hS_len] at ha2; omega)
        have hj_lt : dc3PosTo12 d.n (posFn m) < n12 := hpos_lt12 m hm
        have hp_le : posFn m ≤ d.n := hpos_le_n m hm
        let dr0 : ReadOrZeroArgs := ⟨d.sBase, d.n, posFn m⟩
        let dr1 : ReadOrZeroArgs := ⟨d.sBase, d.n, posFn m + 1⟩
        let dr2 : ReadOrZeroArgs := ⟨d.sBase, d.n, posFn m + 2⟩
        obtain ⟨hrz0_sf, hrz0_v, hrz0_mc, hrz0_st, hrz0_res⟩ :=
          readOrZeroProg_spec (w := w) dr0 hS_len hSm (by dsimp only [dr0]; omega) hfit_s
        obtain ⟨hrz1_sf, hrz1_v, hrz1_mc, hrz1_st, hrz1_res⟩ :=
          readOrZeroProg_spec (w := w) dr1 hS_len hSm (by dsimp only [dr1]; omega) hfit_s
        obtain ⟨hrz2_sf, hrz2_v, hrz2_mc, hrz2_st, hrz2_res⟩ :=
          readOrZeroProg_spec (w := w) dr2 hS_len hSm (by dsimp only [dr2]; omega) hfit_s
        dsimp only [dr0] at hrz0_sf hrz0_v hrz0_mc hrz0_st hrz0_res
        dsimp only [dr1] at hrz1_sf hrz1_v hrz1_mc hrz1_st hrz1_res
        dsimp only [dr2] at hrz2_sf hrz2_v hrz2_mc hrz2_st hrz2_res
        let c0 := S.getD (posFn m) 0
        let c1 := S.getD (posFn m + 1) 0
        let c2 := S.getD (posFn m + 2) 0
        let nm := if st.curName = 0 then 1
          else if c0 = st.p0 ∧ c1 = st.p1 ∧ c2 = st.p2 then st.curName
          else st.curName + 1
        have hnm_ge : 1 ≤ nm := by dsimp only [nm]; split_ifs <;> omega
        have hnm_le : nm ≤ m + 1 := by dsimp only [nm]; split_ifs <;> omega
        have hcn_le_nm : st.curName ≤ nm := by dsimp only [nm]; split_ifs <;> omega
        have hst : (Memory.spec 0).clientState s (nameTriplesStep (d, st)) =
            ⟨Function.update s.mem (d.s12Base + dc3PosTo12 d.n (posFn m)) nm, s.frontier⟩ := by
          unfold nameTriplesStep; dsimp only; rw [hidx]
          rw [clientState_bind_read, hpos_m, clientState_bind, hrz0_st, hrz0_res,
            clientState_bind, hrz1_st, hrz1_res, clientState_bind, hrz2_st, hrz2_res,
            clientState_bind_write, clientState_pure]
          rfl
        have hres : (Memory.spec 0).clientResult s (nameTriplesStep (d, st)) =
            ⟨m + 1, c0, c1, c2, nm⟩ := by
          unfold nameTriplesStep; dsimp only; rw [hidx]
          rw [clientResult_bind_read, hpos_m, clientResult_bind, hrz0_st, hrz0_res,
            clientResult_bind, hrz1_st, hrz1_res, clientResult_bind, hrz2_st, hrz2_res,
            clientResult_bind_write, clientResult_pure]
        have hmc_s : memoryCost (nameTriplesStep (d, st)) s ≤ 5 := by
          unfold nameTriplesStep; dsimp only; rw [hidx]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpos_m,
            memoryCost_bind', hrz0_st, hrz0_res, memoryCost_bind', hrz1_st, hrz1_res,
            memoryCost_bind', hrz2_st, hrz2_res, memoryCost_bind', memoryCost_write,
            memoryCost_pure]
          omega
        have hne_j : ∀ t < m, dc3PosTo12 d.n (posFn t) ≠ dc3PosTo12 d.n (posFn m) :=
          fun t ht heq => by have := hpos_inj t (by omega) m hm heq; omega
        have htrip_eq : (c0, c1, c2) = dc3Triple S (posFn m) := rfl
        have hnm_rel : ∀ t < m,
            (dc3Triple S (posFn t) = dc3Triple S (posFn m) →
              s.mem (d.s12Base + dc3PosTo12 d.n (posFn t)) = nm) ∧
            (tripleLt (dc3Triple S (posFn t)) (dc3Triple S (posFn m)) →
              s.mem (d.s12Base + dc3PosTo12 d.n (posFn t)) < nm) := by
          intro t ht
          have hm_pos : 0 < m := by omega
          have hcn_pos : st.curName ≠ 0 := by have := hmpos hm_pos; omega
          have hpr := hprev hm_pos
          have hle_pm := hpw_idx (m - 1) (by omega) m hm (by omega)
          have hle_tp : tripleLe (dc3Triple S (posFn t)) (dc3Triple S (posFn (m - 1))) := by
            rcases Nat.lt_or_eq_of_le (show t ≤ m - 1 by omega) with hlt | rfl
            · exact hpw_idx t (by omega) (m - 1) (by omega) hlt
            · exact Or.inr rfl
          have hceq_iff : (c0 = st.p0 ∧ c1 = st.p1 ∧ c2 = st.p2) ↔
              dc3Triple S (posFn m) = dc3Triple S (posFn (m - 1)) := by
            rw [← hpr, ← htrip_eq, Prod.mk.injEq, Prod.mk.injEq]
          by_cases hsame : dc3Triple S (posFn m) = dc3Triple S (posFn (m - 1))
          · have hnm_eq : nm = st.curName := by
              dsimp only [nm]; rw [ite_eq_right hcn_pos, ite_eq_left (hceq_iff.mpr hsame)]
            rw [hnm_eq, hsame]
            exact hlast t ht
          · have hlt_pm : tripleLt (dc3Triple S (posFn (m - 1))) (dc3Triple S (posFn m)) := by
              rcases hle_pm with h1 | h1
              · exact h1
              · exact absurd h1.symm hsame
            have hnm_eq : nm = st.curName + 1 := by
              dsimp only [nm]
              rw [ite_eq_right hcn_pos, ite_eq_right (fun h => hsame (hceq_iff.mp h))]
            have hlt_tm : tripleLt (dc3Triple S (posFn t)) (dc3Triple S (posFn m)) := by
              rcases hle_tp with h1 | h1
              · exact tripleLt_trans h1 hlt_pm
              · exact h1.symm ▸ hlt_pm
            exact ⟨fun heq => absurd (heq ▸ hlt_tm) (tripleLt_irrefl _),
              fun _ => by have := (hbd t ht).2; omega⟩
        have hj_eq : (if posFn m % 3 = 1 then posFn m / 3 else (d.n + 2) / 3 + posFn m / 3) =
            dc3PosTo12 d.n (posFn m) := rfl
        refine ⟨⟨hfit3, hfit_n2, by dsimp only; rw [hidx]; exact hfit_i.of_le (by omega),
            by dsimp only; rw [hidx, hpos_m]; exact hfit_n2.of_le (by omega),
            by dsimp only; rw [hidx, hpos_m]; exact hrz0_sf,
            by dsimp only; rw [hidx, hpos_m]; exact hrz1_sf,
            by dsimp only; rw [hidx, hpos_m]; exact hrz2_sf,
            by dsimp only; exact hfit_n12.of_le (by omega),
            by dsimp only; rw [hidx, hpos_m]; exact hfit_n2.of_le (by omega),
            by dsimp only; rw [hidx, hpos_m, hj_eq]; exact hfit_12.of_le (by omega),
            by dsimp only; rw [hidx]; exact hfit_n12.of_le (by omega)⟩,
          by unfold nameTriplesStep; dsimp only; rw [hidx]
             refine validHistory_read_bind (by omega) ?_
             rw [hpos_m]
             refine validHistory_bind_step hrz0_v ?_
             rw [hrz0_st, hrz0_res]
             refine validHistory_bind_step hrz1_v ?_
             rw [hrz1_st, hrz1_res]
             refine validHistory_bind_step hrz2_v ?_
             rw [hrz2_st, hrz2_res]
             have hnm_fit : Fits w nm := hfit_n12.of_le (by omega)
             rw [hj_eq]
             exact validHistory_write_bind (by omega) hnm_fit (validHistory_pure w _ _),
          hmc_s,
          by rw [hst],
          fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨by rw [hres], by rw [hst]; exact hsfr,
            fun h => by omega, fun _ => by rw [hres]; exact hnm_ge,
            by rw [hres]; exact hnm_le,
            fun _ => by rw [hres]; dsimp only; rw [Nat.add_sub_cancel]; exact htrip_eq,
            fun a ha => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
            fun t ht => by
              rw [hst, hres]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hte
              · rw [Function.update_of_ne (by have := hne_j t hlt; omega)]
                have := hbd t hlt; omega
              · rw [hte, Function.update_self]; exact ⟨hnm_ge, le_rfl⟩,
            fun t ht => by
              rw [hst, hres]; dsimp only; rw [Nat.add_sub_cancel]
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hte
              · rw [Function.update_of_ne (by have := hne_j t hlt; omega)]
                exact hnm_rel t hlt
              · rw [hte, Function.update_self]
                exact ⟨fun _ => rfl, fun h => absurd h (tripleLt_irrefl _)⟩,
            fun p hp q hq hpq => by
              rw [hst]; dsimp only
              have hpm : p < m := by omega
              rw [Function.update_of_ne (by have := hne_j p hpm; omega)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hqm | hqe
              · rw [Function.update_of_ne (by have := hne_j q hqm; omega)]
                exact hord p hpm q hqm hpq
              · rw [hqe, Function.update_self]
                obtain ⟨heq_d, hlt_d⟩ := hnm_rel p hpm
                have hle_pm := hpw_idx p (by omega) m hm (by omega)
                refine ⟨⟨fun hlt_v => ?_, hlt_d⟩, ⟨fun heq_v => ?_, heq_d⟩⟩
                · rcases hle_pm with h1 | h1
                  · exact h1
                  · exact absurd (heq_d h1) (ne_of_lt hlt_v)
                · rcases hle_pm with h1 | h1
                  · exact absurd heq_v (ne_of_lt (hlt_d h1))
                  · exact h1,
            fun hfull1 p hp q hq hpq => by
              rw [hres] at hfull1; dsimp only at hfull1
              have hcn_eq_m : st.curName = m := by
                dsimp only [nm] at hfull1; split_ifs at hfull1 <;> omega
              rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hqm | hqe
              · exact hfull hcn_eq_m p (by omega) q hqm hpq
              · rw [hqe]
                have hpm : p < m := by omega
                have hm_pos : 0 < m := by omega
                have hcn_pos : st.curName ≠ 0 := by have := hmpos hm_pos; omega
                have hne_prev : dc3Triple S (posFn m) ≠ dc3Triple S (posFn (m - 1)) := by
                  intro heq
                  have hpr := hprev hm_pos
                  have hceq : c0 = st.p0 ∧ c1 = st.p1 ∧ c2 = st.p2 := by
                    have h1 : (c0, c1, c2) = (st.p0, st.p1, st.p2) :=
                      htrip_eq.trans (heq.trans hpr.symm)
                    exact ⟨congrArg Prod.fst h1, congrArg (fun z => z.2.1) h1,
                      congrArg (fun z => z.2.2) h1⟩
                  dsimp only [nm] at hfull1
                  rw [ite_eq_right hcn_pos, ite_eq_left hceq] at hfull1; omega
                have hlt_last : tripleLt (dc3Triple S (posFn (m - 1))) (dc3Triple S (posFn m)) := by
                  rcases hpw_idx (m - 1) (by omega) m hm (by omega) with h1 | h1
                  · exact h1
                  · exact absurd h1.symm hne_prev
                rcases Nat.lt_or_eq_of_le (show p ≤ m - 1 by omega) with hltp | hpe
                · exact tripleLt_trans (hfull hcn_eq_m p hpm (m - 1) (by omega) hltp) hlt_last
                · rw [hpe]; exact hlt_last⟩⟩)
      ⟨0, 0, 0, 0, 0⟩ s₀
      ⟨rfl, rfl, fun _ => rfl, fun h => by omega, le_rfl, fun h => by omega,
        fun _ _ => rfl, fun _ h => by omega, fun _ h => by omega,
        fun _ h => by omega, fun _ _ h => by omega⟩
  have hst_all : (Memory.spec 0).clientState s₀ (nameTriplesProg d) =
      (Memory.spec 0).clientState s₀ (iterate nameTriplesStep d n12 ⟨0, 0, 0, 0, 0⟩) := by
    unfold nameTriplesProg nameTriplesLoopProg; rw [hn12_eq, clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (nameTriplesProg d) =
      ((Memory.spec 0).clientResult s₀ (iterate nameTriplesStep d n12 ⟨0, 0, 0, 0,
        0⟩)).curName := by
    unfold nameTriplesProg nameTriplesLoopProg; rw [hn12_eq, clientResult_bind, clientResult_pure]
  refine ⟨⟨hfit3, hfit_n2, hfit_n12, hsafe⟩,
    by unfold nameTriplesProg nameTriplesLoopProg; rw [hn12_eq]
       exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold nameTriplesProg nameTriplesLoopProg; rw [hn12_eq, memoryCost_bind',
      memoryCost_pure]; omega,
    by rw [hst_all]; exact hfr_end,
    fun a ha => by rw [hst_all]; exact hmod a ha,
    by rw [hres_all]; exact hcn_le, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨t, ht, hteq⟩ := hsurj j hj
    rw [hst_all, hres_all, ← hteq]
    exact hbd_end t ht
  · intro j₁ hj₁ j₂ hj₂
    obtain ⟨p, hp, rfl⟩ := hsurj j₁ hj₁
    obtain ⟨q, hq, rfl⟩ := hsurj j₂ hj₂
    rw [hst_all, hfrom_pos p hp, hfrom_pos q hq]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact hord_end p hp q hq hpq
    · exact ⟨⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (tripleLt_irrefl _)⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · obtain ⟨hlt, heq⟩ := hord_end q hq p hp hqp
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => (heq.mp h.symm).symm,
        fun h => (heq.mpr h.symm).symm⟩⟩
      · exfalso
        rcases hpw_idx q hq p hp hqp with h1 | h1
        · exact lt_asymm h (hlt.mpr h1)
        · exact ne_of_lt h (heq.mpr h1).symm
      · exfalso
        rcases hpw_idx q hq p hp hqp with h1 | h1
        · exact tripleLt_irrefl _ (tripleLt_trans h h1)
        · exact tripleLt_irrefl _ (h1 ▸ h)
  · intro hfull
    rw [hres_all] at hfull
    refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
    rw [List.length_ofFn] at hp hq
    simp only [List.getElem_ofFn]
    rw [hfrom_pos p hp, hfrom_pos q hq]
    exact hfull_end hfull p hp q hq hpq

/-! ### 6. Direct `sa12` write when all triple names are unique (`mapPosTo12Prog`) -/

/-- Arguments for `mapPosTo12Prog`. -/
structure MapPos12Args where
  /-- Input sorted sample position array `idxBase[0..dc3N12 n)`. -/
  idxBase : ℕ
  /-- Output `sa12Base[0..dc3N12 n)`. -/
  sa12Base : ℕ
  /-- String length `n`. -/
  n : ℕ

/-- Word encoding for `MapPos12Args`. -/
word_enc_structure encMapPos12Args : MapPos12Args where
  idxBase : wordWords, sa12Base : wordWords, n : wordWords

instance : WordEncoding MapPos12Args := ⟨3, encMapPos12Args⟩

end

private def mapPosTo12Step (x : MapPos12Args × ℕ) : Memory.Prog ℕ := do
  let pos ← Memory.read (x.1.idxBase + x.2)
  let n0 := (x.1.n + 2) / 3
  let j := if pos % 3 = 1 then pos / 3 else n0 + pos / 3
  Memory.write (x.1.sa12Base + x.2) j
  pure (x.2 + 1)

private def MapPos12StepSafe (w : ℕ) (x : MapPos12Args × ℕ) (s : Memory.State) : Prop :=
  let pos := s.mem (x.1.idxBase + x.2)
  let n0 := (x.1.n + 2) / 3
  Fits w 3 ∧ Fits w (x.1.n + 2) ∧ Fits w (x.1.idxBase + x.2) ∧
    Fits w (x.1.sa12Base + x.2) ∧ Fits w (n0 + pos / 3) ∧ Fits w (x.2 + 1)

private theorem mapPosTo12Step_realizes :
    Realizes .exact mapPosTo12Step (appendWords encMapPos12Args wordWords) wordWords
      MapPos12StepSafe (fun _ _ => 0) := by
  unfold mapPosTo12Step
  realize
  all_goals
    rcases h with ⟨h3, hn2, hi, hs, hnj, hx1⟩
    first
    | decide
    | exact h3 | exact hn2 | exact hi | exact hs | exact hnj | exact hx1
    | exact h3.of_le (by omega)

public section

/-- Write `sa12Base[t] := dc3PosTo12 d.n (idxBase[t])` for `t < dc3N12 d.n` in
`2 * dc3N12 d.n` ops. -/
def mapPosTo12Prog (d : MapPos12Args) : Memory.Prog ℕ :=
  iterate mapPosTo12Step d ((d.n + 2) / 3 + d.n / 3) 0

/-- Word-width safety predicate for `mapPosTo12Prog`. -/
def MapPos12Safe (w : ℕ) (d : MapPos12Args) (s₀ : Memory.State) : Prop :=
  Fits w 3 ∧ Fits w (d.n + 2) ∧ Fits w ((d.n + 2) / 3 + d.n / 3) ∧
    iterationSafe mapPosTo12Step MapPos12StepSafe w d ((d.n + 2) / 3 + d.n / 3) 0 s₀

/-- `realize` certificate for `mapPosTo12Prog`. -/
theorem mapPosTo12Prog_realizes :
    Realizes .exact mapPosTo12Prog encMapPos12Args wordWords MapPos12Safe (fun _ _ => 0) := by
  unfold mapPosTo12Prog
  realize [mapPosTo12Step_realizes]
  all_goals
    rcases h with ⟨h3, hn2, hn12, his⟩
    first
    | decide
    | exact h3 | exact hn2 | exact hn12 | exact his

/-- Specification of `mapPosTo12Prog`. -/
theorem mapPosTo12Prog_spec {w : ℕ} (d : MapPos12Args) {s₀ : Memory.State}
    (hdisj : d.idxBase + dc3N12 d.n ≤ d.sa12Base ∨ d.sa12Base + dc3N12 d.n ≤ d.idxBase)
    (hfr_i : d.idxBase + dc3N12 d.n ≤ s₀.frontier)
    (hfr_s : d.sa12Base + dc3N12 d.n ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_n2 : Fits w (d.n + 2))
    (hfit_i : Fits w (d.idxBase + dc3N12 d.n))
    (hfit_s : Fits w (d.sa12Base + dc3N12 d.n))
    (hperm : (List.ofFn fun t : Fin (dc3N12 d.n) => s₀.mem (d.idxBase + t.val)).Perm
      (dc3SamplePos d.n)) :
    let s' := (Memory.spec 0).clientState s₀ (mapPosTo12Prog d)
    MapPos12Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (mapPosTo12Prog d)) ∧
      memoryCost (mapPosTo12Prog d) s₀ ≤ 2 * dc3N12 d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.sa12Base ≤ a ∧ a < d.sa12Base + dc3N12 d.n) → s'.mem a = s₀.mem a) ∧
      (∀ t < dc3N12 d.n, s'.mem (d.sa12Base + t) = dc3PosTo12 d.n (s₀.mem (d.idxBase + t))) := by
  let n12 := dc3N12 d.n
  have hn12_eq : (d.n + 2) / 3 + d.n / 3 = n12 := rfl
  have hfit_n12 : Fits w n12 := hfit_s.of_le (by omega)
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, _, _, _, hout⟩ :=
    iterate_spec mapPosTo12Step MapPos12StepSafe w d 2 n12
      (fun m idx s => idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.sa12Base ≤ a ∧ a < d.sa12Base + n12) → s.mem a = s₀.mem a) ∧
        ∀ t < m, s.mem (d.sa12Base + t) = dc3PosTo12 d.n (s₀.mem (d.idxBase + t)))
      (fun a => d.sa12Base ≤ a ∧ a < d.sa12Base + n12)
      (fun m hm idx s ⟨hidx, hsfr, hfr0, ho⟩ => by
        subst idx
        have hpm : s.mem (d.idxBase + m) = s₀.mem (d.idxBase + m) := hfr0 _ (by omega)
        have hmem : s₀.mem (d.idxBase + m) ∈ dc3SamplePos d.n :=
          hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨m, hm⟩, rfl⟩)
        have hle_n : s₀.mem (d.idxBase + m) ≤ d.n := by
          rcases mem_dc3SamplePos_iff.mp hmem with ⟨_, hlt⟩ | ⟨_, hlt⟩
          · rw [dc3N0_val] at hlt; omega
          · rw [dc3N2_val] at hlt; omega
        have hj_lt : dc3PosTo12 d.n (s₀.mem (d.idxBase + m)) < n12 :=
          dc3PosTo12_lt (mem_dc3SamplePos_iff.mp hmem)
        have hst : (Memory.spec 0).clientState s (mapPosTo12Step (d, m)) =
            ⟨Function.update s.mem (d.sa12Base + m) (dc3PosTo12 d.n (s₀.mem (d.idxBase + m))),
              s.frontier⟩ := by
          unfold mapPosTo12Step; dsimp only
          rw [clientState_bind_read, hpm, clientState_bind_write, clientState_pure]; rfl
        have hres : (Memory.spec 0).clientResult s (mapPosTo12Step (d, m)) = m + 1 := by
          unfold mapPosTo12Step; dsimp only
          rw [clientResult_bind_read, hpm, clientResult_bind_write, clientResult_pure]
        refine ⟨⟨hfit3, hfit_n2, hfit_i.of_le (by dsimp only; omega),
            hfit_s.of_le (by dsimp only; omega),
            by dsimp only; rw [hpm]; exact hfit_n2.of_le (by omega),
            hfit_n12.of_le (by dsimp only; omega)⟩,
          by unfold mapPosTo12Step; dsimp only
             refine validHistory_read_bind (by omega) ?_
             rw [hpm]
             exact validHistory_write_bind (by omega) (hfit_n12.of_le (by exact le_of_lt hj_lt))
               (validHistory_pure w _ _),
          by unfold mapPosTo12Step; dsimp only
             exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres, by rw [hst]; exact hsfr,
            fun a ha => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
            fun t ht => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
              · rw [Function.update_of_ne (by omega)]; exact ho t hlt
              · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨⟨hfit3, hfit_n2, hfit_n12, hsafe⟩, hv,
    by unfold mapPosTo12Prog; rw [hn12_eq]; omega, hfr_end, hmod, hout⟩

end

end Papers.arxiv_2307_01967
