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

public import Papers.arxiv_2307_01967.WordRAM.DC3Down

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Word-RAM DC3 Upward Phase Subroutines

Single-level upward-phase `Memory.Prog` building blocks for Kärkkäinen–Sanders DC3:
given `sa12` (sorted sample indices `B₁' ∪ B₂`), builds the 1-based rank array `rk12`,
collects and sorts `B₀`, filters `sa12` to `B₁₂ = {i < n | i % 3 ≠ 0}`, and merges `B₀` and
`B₁₂` in linear `O(n + K)` memory operations to produce `IsSuffixArray S sa`.

* `invRank12Prog`: writes `rkBase[sa12[r]] := r + 1` for `r < dc3N12 n`.
* `collectB0Prog`: filters `sa12` to `j < dc3N0 n` and maps `j ↦ 3 * j`.
* `collectSa12PosProg`: maps `sa12` by `dc3From12 n` and filters `< n`.
* `dc3CmpProg`: `O(1)` memory comparator between `i ∈ B₀` and `j ∈ B₁₂`.
* `dc3MergeProg`: linear two-pointer merge (`iterate` of exact length `n`).
* `dc3CombineLevelProg`: complete single-level DC3 merge yielding `IsSuffixArray S sa`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem list_getD_eq_default {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem cons_lt_cons_iff {a b : ℕ} {u v : List ℕ} :
    (a :: u < b :: v) ↔ a < b ∨ (a = b ∧ u < v) := by
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons htail => exact Or.inr ⟨rfl, htail⟩
  · rintro (hlt | ⟨rfl, htail⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons htail

private theorem memRank_lt_iff {S : List ℕ} {sa12 : List ℕ} {rk : ℕ → ℕ}
    (hperm : sa12.Perm (List.range (dc3N12 S.length)))
    (hsort : sa12.Pairwise
      (fun a b => S.drop (dc3From12 S.length a) < S.drop (dc3From12 S.length b)))
    (hrk : ∀ r (hr : r < sa12.length), rk sa12[r] = r + 1)
    {p q : ℕ} (hp_mod : p % 3 ≠ 0) (hq_mod : q % 3 ≠ 0) (hpq : p ≠ q)
    (hp_le : p ≤ S.length) (hq_le : q ≤ S.length) :
    (if p < S.length then rk (dc3PosTo12 S.length p) else 0) <
      (if q < S.length then rk (dc3PosTo12 S.length q) else 0) ↔ S.drop p < S.drop q := by
  let n := S.length
  have hlookup : ∀ pos (hpos : pos < n), pos % 3 ≠ 0 →
      ∃ (r : ℕ) (hr : r < sa12.length), sa12[r] = dc3PosTo12 n pos ∧
        rk (dc3PosTo12 n pos) = r + 1 := by
    intro pos hpos hmod
    have hj_lt := dc3PosTo12_lt (mem_dc3SamplePos_iff.mp (mem_dc3SamplePos_of_lt hpos hmod))
    obtain ⟨r, hr, hsar⟩ := List.getElem_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr hj_lt))
    exact ⟨r, hr, hsar, hsar ▸ hrk r hr⟩
  by_cases hp : p < n
  · by_cases hq : q < n
    · dsimp only [n] at hp hq; simp only [hp, hq, ↓reduceIte]
      obtain ⟨rp, hrp, hsap, hvalp⟩ := hlookup p hp hp_mod
      obtain ⟨rq, hrq, hsaq, hvalq⟩ := hlookup q hq hq_mod
      rw [hvalp, hvalq]
      have hfp : dc3From12 n sa12[rp] = p := by
        rw [hsap]
        exact dc3From12_posTo12 (mem_dc3SamplePos_iff.mp (mem_dc3SamplePos_of_lt hp hp_mod))
      have hfq : dc3From12 n sa12[rq] = q := by
        rw [hsaq]
        exact dc3From12_posTo12 (mem_dc3SamplePos_iff.mp (mem_dc3SamplePos_of_lt hq hq_mod))
      constructor
      · intro hlt
        have hdrop := List.pairwise_iff_getElem.mp hsort rp rq hrp hrq (by omega)
        rwa [hfp, hfq] at hdrop
      · intro hdrop
        rcases lt_trichotomy rp rq with h | rfl | h
        · omega
        · exact absurd (hfp.symm.trans hfq) hpq
        · have hrev := List.pairwise_iff_getElem.mp hsort rq rp hrq hrp h
          rw [hfp, hfq] at hrev
          exact absurd (lt_trans hdrop hrev) (lt_irrefl _)
    · have hqn : q = n := by omega
      subst hqn
      dsimp only [n] at *
      simp only [hp, lt_irrefl, ↓reduceIte]
      obtain ⟨rp, _, _, hvalp⟩ := hlookup p hp hp_mod
      rw [hvalp, List.drop_eq_getElem_cons hp, List.drop_of_length_le le_rfl]
      simp
  · have hpn : p = n := by omega
    subst hpn
    have hq : q < n := by omega
    dsimp only [n] at *
    simp only [lt_irrefl, hq, ↓reduceIte]
    obtain ⟨rq, _, _, hvalq⟩ := hlookup q hq hq_mod
    rw [hvalq, List.drop_of_length_le le_rfl, List.drop_eq_getElem_cons hq]
    exact ⟨fun _ => List.Lex.nil, fun _ => by omega⟩

public section

/-! ### 1. 1-based inverse rank array `invRank12Prog` -/

/-- Arguments for `invRank12Prog`. -/
structure InvRank12Args where
  /-- Input `sa12Base[0..len)`. -/
  sa12Base : ℕ
  /-- Output `rkBase[0..len)`. -/
  rkBase : ℕ
  /-- Length `n12 = dc3N12 n`. -/
  len : ℕ

/-- Word encoding for `InvRank12Args`. -/
word_enc_structure encInvRank12Args : InvRank12Args where
  sa12Base : wordWords, rkBase : wordWords, len : wordWords

instance : WordEncoding InvRank12Args := ⟨3, encInvRank12Args⟩

end

private def invRank12Step (x : InvRank12Args × ℕ) : Memory.Prog ℕ := do
  let j ← Memory.read (x.1.sa12Base + x.2)
  Memory.write (x.1.rkBase + j) (x.2 + 1)
  pure (x.2 + 1)

private def InvRank12StepSafe (w : ℕ) (x : InvRank12Args × ℕ) (s : Memory.State) : Prop :=
  let j := s.mem (x.1.sa12Base + x.2)
  Fits w (x.1.sa12Base + x.2) ∧ Fits w (x.1.rkBase + j) ∧ Fits w (x.2 + 1)

private theorem invRank12Step_realizes :
    Realizes .exact invRank12Step (appendWords encInvRank12Args wordWords) wordWords
      InvRank12StepSafe (fun _ _ => 0) := by
  unfold invRank12Step
  realize
  all_goals
    rcases h with ⟨hs, hr, hx1⟩
    first | exact hs | exact hr | exact hx1

public section

/-- Scatter 1-based ranks `rkBase[sa12Base[r]] := r + 1` for `r < len` in `2 * len` ops. -/
def invRank12Prog (d : InvRank12Args) : Memory.Prog ℕ :=
  iterate invRank12Step d d.len 0

/-- Word-width safety predicate for `invRank12Prog`. -/
def InvRank12Safe (w : ℕ) (d : InvRank12Args) (s₀ : Memory.State) : Prop :=
  iterationSafe invRank12Step InvRank12StepSafe w d d.len 0 s₀

/-- `realize` certificate for `invRank12Prog`. -/
theorem invRank12Prog_realizes :
    Realizes .exact invRank12Prog encInvRank12Args wordWords InvRank12Safe (fun _ _ => 0) := by
  unfold invRank12Prog
  realize [invRank12Step_realizes]
  exact h

/-- Exact specification of `invRank12Prog`. -/
theorem invRank12Prog_spec {w : ℕ} (d : InvRank12Args) {s₀ : Memory.State}
    (hdisj : d.sa12Base + d.len ≤ d.rkBase ∨ d.rkBase + d.len ≤ d.sa12Base)
    (hfr_s : d.sa12Base + d.len ≤ s₀.frontier)
    (hfr_r : d.rkBase + d.len ≤ s₀.frontier)
    (hfit_s : Fits w (d.sa12Base + d.len))
    (hfit_r : Fits w (d.rkBase + d.len))
    (hperm : (List.ofFn fun r : Fin d.len => s₀.mem (d.sa12Base + r.val)).Perm (List.range d.len)) :
    let s' := (Memory.spec 0).clientState s₀ (invRank12Prog d)
    InvRank12Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (invRank12Prog d)) ∧
      memoryCost (invRank12Prog d) s₀ ≤ 2 * d.len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.rkBase ≤ a ∧ a < d.rkBase + d.len) → s'.mem a = s₀.mem a) ∧
      (∀ r < d.len, s'.mem (d.rkBase + s₀.mem (d.sa12Base + r)) = r + 1) := by
  have hnod : (List.ofFn fun r : Fin d.len => s₀.mem (d.sa12Base + r.val)).Nodup :=
    hperm.nodup_iff.mpr List.nodup_range
  have hlt : ∀ r < d.len, s₀.mem (d.sa12Base + r) < d.len := fun r hr =>
    List.mem_range.mp (hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨r, hr⟩, rfl⟩))
  have hinj : ∀ r₁ < d.len, ∀ r₂ < d.len,
      s₀.mem (d.sa12Base + r₁) = s₀.mem (d.sa12Base + r₂) → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hnd := List.nodup_iff_injective_getElem.mp hnod
    exact Fin.mk.inj (@hnd ⟨r₁, by rw [List.length_ofFn]; exact hr₁⟩
      ⟨r₂, by rw [List.length_ofFn]; exact hr₂⟩ (by simp [heq]))
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, _, _, _, hout⟩ :=
    iterate_spec invRank12Step InvRank12StepSafe w d 2 d.len
      (fun m idx s => idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.rkBase ≤ a ∧ a < d.rkBase + d.len) → s.mem a = s₀.mem a) ∧
        ∀ r < m, s.mem (d.rkBase + s₀.mem (d.sa12Base + r)) = r + 1)
      (fun a => d.rkBase ≤ a ∧ a < d.rkBase + d.len)
      (fun m hm idx s ⟨hidx, hsfr, hfr0, ho⟩ => by
        subst idx
        have hjm : s.mem (d.sa12Base + m) = s₀.mem (d.sa12Base + m) := hfr0 _ (by omega)
        have hjm_lt : s₀.mem (d.sa12Base + m) < d.len := hlt m hm
        have hst : (Memory.spec 0).clientState s (invRank12Step (d, m)) =
            ⟨Function.update s.mem (d.rkBase + s₀.mem (d.sa12Base + m)) (m + 1), s.frontier⟩ := by
          unfold invRank12Step; dsimp only
          rw [clientState_bind_read, hjm, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (invRank12Step (d, m)) = m + 1 := by
          unfold invRank12Step; dsimp only
          rw [clientResult_bind_read, hjm, clientResult_bind_write, clientResult_pure]
        refine ⟨⟨hfit_s.of_le (by dsimp only; omega),
            by dsimp only; rw [hjm]; exact hfit_r.of_le (by omega),
            hfit_r.of_le (by dsimp only; omega)⟩,
          by unfold invRank12Step; dsimp only
             refine validHistory_read_bind (by omega) ?_
             rw [hjm]
             exact validHistory_write_bind (by omega) (hfit_r.of_le (by omega))
               (validHistory_pure w _ _),
          by unfold invRank12Step; dsimp only
             exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres, by rw [hst]; exact hsfr,
            fun a ha => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
            fun r hr => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt_r | rfl
              · have hne : s₀.mem (d.sa12Base + r) ≠ s₀.mem (d.sa12Base + m) :=
                  fun heq => by have := hinj r (by omega) m hm heq; omega
                rw [Function.update_of_ne (by omega)]; exact ho r hlt_r
              · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsafe, hv, by unfold invRank12Prog; omega, hfr_end, hmod, hout⟩

/-! ### 2. Collect `B₀` in `sa12`-order (`collectB0Prog`) -/

/-- Arguments for `collectB0Prog`. -/
structure CollectB0Args where
  /-- Input `sa12Base[0..n12)`. -/
  sa12Base : ℕ
  /-- Output `outBase[0..n0)`. -/
  outBase : ℕ
  /-- `n0 = dc3N0 n`. -/
  n0 : ℕ
  /-- `n12 = dc3N12 n`. -/
  n12 : ℕ

/-- Word encoding for `CollectB0Args`. -/
word_enc_structure encCollectB0Args : CollectB0Args where
  sa12Base : wordWords, outBase : wordWords, n0 : wordWords, n12 : wordWords

instance : WordEncoding CollectB0Args := ⟨4, encCollectB0Args⟩

end

private structure CursorState where
  idx : ℕ
  cnt : ℕ

private word_enc_structure encCursorState : CursorState where
  idx : wordWords, cnt : wordWords

private instance : WordEncoding CursorState := ⟨2, encCursorState⟩

private def collectB0Step (x : CollectB0Args × CursorState) : Memory.Prog CursorState := do
  let j ← Memory.read (x.1.sa12Base + x.2.idx)
  if j < x.1.n0 then
    Memory.write (x.1.outBase + x.2.cnt) (3 * j)
    pure ⟨x.2.idx + 1, x.2.cnt + 1⟩
  else
    pure ⟨x.2.idx + 1, x.2.cnt⟩

private def CollectB0StepSafe (w : ℕ) (x : CollectB0Args × CursorState)
    (s : Memory.State) : Prop :=
  let j := s.mem (x.1.sa12Base + x.2.idx)
  Fits w (x.1.sa12Base + x.2.idx) ∧ Fits w (x.2.idx + 1) ∧
    (j < x.1.n0 → Fits w 3 ∧ Fits w (3 * j) ∧ Fits w (x.1.outBase + x.2.cnt) ∧ Fits w (x.2.cnt + 1))

private theorem collectB0Step_realizes :
    Realizes .exact collectB0Step (appendWords encCollectB0Args encCursorState) encCursorState
      CollectB0StepSafe (fun _ _ => 0) := by
  unfold collectB0Step
  realize
  all_goals
    rcases h with ⟨hs, hi1, hlt⟩
    first
    | exact hs | exact hi1
    | exact (hlt (by assumption)).1
    | exact (hlt (by assumption)).2.1
    | exact (hlt (by assumption)).2.2.1
    | exact (hlt (by assumption)).2.2.2

private def collectB0LoopProg (d : CollectB0Args) : Memory.Prog CursorState :=
  iterate collectB0Step d d.n12 ⟨0, 0⟩

private def CollectB0LoopSafe (w : ℕ) (d : CollectB0Args) (s₀ : Memory.State) : Prop :=
  iterationSafe collectB0Step CollectB0StepSafe w d d.n12 ⟨0, 0⟩ s₀

private theorem collectB0LoopProg_realizes :
    Realizes .exact collectB0LoopProg encCollectB0Args encCursorState
      CollectB0LoopSafe (fun _ _ => 0) := by
  unfold collectB0LoopProg
  realize [collectB0Step_realizes]
  exact h

public section

/-- Collect `(sa12.filter (· < n0)).map (3 * ·)` into `outBase[0..n0)` in `≤ 2 * n12` ops. -/
def collectB0Prog (d : CollectB0Args) : Memory.Prog ℕ := do
  let st ← collectB0LoopProg d
  pure st.cnt

/-- Word-width safety predicate for `collectB0Prog`. -/
def CollectB0Safe (w : ℕ) (d : CollectB0Args) (s₀ : Memory.State) : Prop :=
  CollectB0LoopSafe w d s₀

/-- `realize` certificate for `collectB0Prog`. -/
theorem collectB0Prog_realizes :
    Realizes .exact collectB0Prog encCollectB0Args wordWords CollectB0Safe (fun _ _ => 0) := by
  unfold collectB0Prog
  realize [collectB0LoopProg_realizes]
  exact h

/-- Exact specification of `collectB0Prog`. -/
theorem collectB0Prog_spec {w : ℕ} (d : CollectB0Args) {s₀ : Memory.State}
    (hn0_le : d.n0 ≤ d.n12)
    (hdisj : d.sa12Base + d.n12 ≤ d.outBase ∨ d.outBase + d.n0 ≤ d.sa12Base)
    (hfr_s : d.sa12Base + d.n12 ≤ s₀.frontier)
    (hfr_o : d.outBase + d.n0 ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_3n0 : Fits w (3 * d.n0))
    (hfit_s : Fits w (d.sa12Base + d.n12))
    (hfit_o : Fits w (d.outBase + d.n0))
    (hperm : (List.ofFn fun r : Fin d.n12 => s₀.mem (d.sa12Base + r.val)).Perm
      (List.range d.n12)) :
    let sa12 := List.ofFn fun r : Fin d.n12 => s₀.mem (d.sa12Base + r.val)
    let s' := (Memory.spec 0).clientState s₀ (collectB0Prog d)
    CollectB0Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (collectB0Prog d)) ∧
      memoryCost (collectB0Prog d) s₀ ≤ 2 * d.n12 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.outBase ≤ a ∧ a < d.outBase + d.n0) → s'.mem a = s₀.mem a) ∧
      (List.ofFn fun i : Fin d.n0 => s'.mem (d.outBase + i.val)) =
        (sa12.filter (fun j => decide (j < d.n0))).map (fun j => 3 * j) := by
  let sa12 := List.ofFn fun r : Fin d.n12 => s₀.mem (d.sa12Base + r.val)
  have hsa12_len : sa12.length = d.n12 := List.length_ofFn
  have hfilt_len : (sa12.filter (fun j => decide (j < d.n0))).length = d.n0 := by
    have hp := hperm.filter (fun j => decide (j < d.n0))
    rw [hp.length_eq]
    have hrg : (List.range d.n12).filter (fun j => decide (j < d.n0)) = List.range d.n0 := by
      have hsp : List.range d.n12 =
          List.range d.n0 ++ (List.range (d.n12 - d.n0)).map (fun t => d.n0 + t) := by
        refine List.ext_getElem (by simp; omega) fun k hk₁ _ => ?_
        simp only [List.getElem_range]
        by_cases hk0 : k < d.n0
        · rw [List.getElem_append_left (by simp [hk0])]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [hsp, List.filter_append,
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (List.mem_range.mp hx)),
        List.filter_eq_nil_iff.mpr (fun x hx => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; simp),
        List.append_nil]
    rw [hrg, List.length_range]
  have htake_le : ∀ m ≤ d.n12,
      ((sa12.take m).filter (fun j => decide (j < d.n0))).length ≤ d.n0 := by
    intro m hm
    have hsp : sa12 = sa12.take m ++ sa12.drop m := (List.take_append_drop m sa12).symm
    have hlen := congrArg (fun l => (l.filter (fun j => decide (j < d.n0))).length) hsp
    rw [List.filter_append, List.length_append, hfilt_len] at hlen
    omega
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, _, _, _, hcnt_end, hlist_end⟩ :=
    iterate_spec collectB0Step CollectB0StepSafe w d 2 d.n12
      (fun m st s => st.idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.outBase ≤ a ∧ a < d.outBase + d.n0) → s.mem a = s₀.mem a) ∧
        st.cnt = ((sa12.take m).filter (fun j => decide (j < d.n0))).length ∧
        (List.ofFn fun i : Fin st.cnt => s.mem (d.outBase + i.val)) =
          ((sa12.take m).filter (fun j => decide (j < d.n0))).map (fun j => 3 * j))
      (fun a => d.outBase ≤ a ∧ a < d.outBase + d.n0)
      (fun m hm st s ⟨hidx, hsfr, hfr0, hcnt, hlist⟩ => by
        have hjm : s.mem (d.sa12Base + m) = s₀.mem (d.sa12Base + m) := hfr0 _ (by omega)
        have htake_succ : sa12.take (m + 1) = sa12.take m ++ [s₀.mem (d.sa12Base + m)] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          simp [sa12]
        have hcnt_le_m1 := htake_le (m + 1) (by omega)
        by_cases hlt : s₀.mem (d.sa12Base + m) < d.n0
        · have hfilt_s : (sa12.take (m + 1)).filter (fun j => decide (j < d.n0)) =
              (sa12.take m).filter (fun j => decide (j < d.n0)) ++ [s₀.mem (d.sa12Base + m)] := by
            rw [htake_succ, List.filter_append, List.filter_cons, decide_eq_true hlt]; rfl
          have hcnt_lt : st.cnt < d.n0 := by
            rw [hfilt_s, List.length_append, List.length_singleton] at hcnt_le_m1; omega
          have hst : (Memory.spec 0).clientState s (collectB0Step (d, st)) =
              ⟨Function.update s.mem (d.outBase + st.cnt) (3 * s₀.mem (d.sa12Base + m)),
                s.frontier⟩ := by
            unfold collectB0Step; dsimp only; rw [hidx, clientState_bind_read, hjm,
              ite_eq_left hlt, clientState_bind_write, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (collectB0Step (d, st)) =
              ⟨m + 1, st.cnt + 1⟩ := by
            unfold collectB0Step; dsimp only; rw [hidx, clientResult_bind_read, hjm,
              ite_eq_left hlt, clientResult_bind_write, clientResult_pure]
          refine ⟨⟨by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              fun _ => ⟨hfit3, by dsimp only; rw [hidx, hjm]; exact hfit_3n0.of_le (by omega),
                hfit_o.of_le (by dsimp only; omega), hfit_o.of_le (by dsimp only; omega)⟩⟩,
            by unfold collectB0Step; dsimp only; rw [hidx]
               refine validHistory_read_bind (by omega) ?_
               rw [hjm, ite_eq_left hlt]
               exact validHistory_write_bind (by omega) (hfit_3n0.of_le (by omega))
                 (validHistory_pure w _ _),
            by unfold collectB0Step; dsimp only; rw [hidx, memoryCost_bind', memoryCost_read,
                 clientResult_read, clientState_read, hjm, ite_eq_left hlt, memoryCost_bind',
                 memoryCost_write, memoryCost_pure],
            by rw [hst],
            fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
            ⟨by rw [hres], by rw [hst]; exact hsfr,
              fun a ha => by
                rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
              by rw [hres, hfilt_s, List.length_append, List.length_singleton]; dsimp only; omega,
              by rw [hst, hfilt_s, List.map_append, List.map_singleton, ← hlist]
                 have hcnt1 : ((Memory.spec 0).clientResult s (collectB0Step (d, st))).cnt =
                     st.cnt + 1 := by rw [hres]
                 refine List.ext_getElem (by rw [List.length_ofFn, hcnt1]; simp) fun i hi₁ _ => ?_
                 rw [List.length_ofFn, hcnt1] at hi₁
                 rw [List.getElem_ofFn]; dsimp only
                 rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with hlt_i | hte
                 · rw [List.getElem_append_left (by simp [hlt_i]), List.getElem_ofFn,
                     Function.update_of_ne (by omega)]
                 · subst hte
                   simp [List.getElem_append_right, Function.update_self]⟩⟩
        · have hfilt_s : (sa12.take (m + 1)).filter (fun j => decide (j < d.n0)) =
              (sa12.take m).filter (fun j => decide (j < d.n0)) := by
            rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hlt]),
              List.filter_nil, List.append_nil]
          have hst : (Memory.spec 0).clientState s (collectB0Step (d, st)) = s := by
            unfold collectB0Step; dsimp only; rw [hidx, clientState_bind_read, hjm,
              ite_eq_right hlt, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (collectB0Step (d, st)) =
              ⟨m + 1, st.cnt⟩ := by
            unfold collectB0Step; dsimp only; rw [hidx, clientResult_bind_read, hjm,
              ite_eq_right hlt, clientResult_pure]
          refine ⟨⟨by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              fun hlt' => by dsimp only at hlt'; rw [hidx, hjm] at hlt'; exact absurd hlt' hlt⟩,
            by unfold collectB0Step; dsimp only; rw [hidx]
               refine validHistory_read_bind (by omega) ?_
               rw [hjm, ite_eq_right hlt]; exact validHistory_pure w _ _,
            by unfold collectB0Step; dsimp only; rw [hidx, memoryCost_bind', memoryCost_read,
                 clientResult_read, clientState_read, hjm, ite_eq_right hlt, memoryCost_pure]
               omega,
            by rw [hst],
            fun _ _ => by rw [hst],
            ⟨by rw [hres], by rw [hst]; exact hsfr,
              fun a ha => by rw [hst]; exact hfr0 a ha,
              by rw [hres, hfilt_s]; exact hcnt,
              by rw [hres, hst, hfilt_s]; exact hlist⟩⟩)
      ⟨0, 0⟩ s₀ ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have hst_all : (Memory.spec 0).clientState s₀ (collectB0Prog d) =
      (Memory.spec 0).clientState s₀ (iterate collectB0Step d d.n12 ⟨0, 0⟩) := by
    unfold collectB0Prog collectB0LoopProg; rw [clientState_bind, clientState_pure]
  have htake_all : sa12.take d.n12 = sa12 := List.take_of_length_le (by omega)
  rw [htake_all] at hcnt_end hlist_end
  have hcnt_eq : ((Memory.spec 0).clientResult s₀ (iterate collectB0Step d d.n12 ⟨0, 0⟩)).cnt =
      d.n0 := hcnt_end.trans hfilt_len
  refine ⟨hsafe,
    by unfold collectB0Prog collectB0LoopProg
       exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold collectB0Prog collectB0LoopProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    by rw [hst_all]; exact hfr_end,
    fun a ha => by rw [hst_all]; exact hmod a ha, ?_⟩
  rw [hst_all, ← hlist_end]
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hcnt_eq]) fun i _ _ => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]

/-! ### 3. Collect `sa12Pos` in `sa12`-order (`collectSa12PosProg`) -/

/-- Arguments for `collectSa12PosProg`. -/
structure CollectSa12Args where
  /-- Input `sa12Base[0..n12)`. -/
  sa12Base : ℕ
  /-- Output `outBase[0..n - n0)`. -/
  outBase : ℕ
  /-- String length `n`. -/
  n : ℕ

/-- Word encoding for `CollectSa12Args`. -/
word_enc_structure encCollectSa12Args : CollectSa12Args where
  sa12Base : wordWords, outBase : wordWords, n : wordWords

instance : WordEncoding CollectSa12Args := ⟨3, encCollectSa12Args⟩

end

private def collectSa12Step (x : CollectSa12Args × CursorState) : Memory.Prog CursorState := do
  let j ← Memory.read (x.1.sa12Base + x.2.idx)
  let n0 := (x.1.n + 2) / 3
  let pos := if j < n0 then 3 * j + 1 else 3 * (j - n0) + 2
  if pos < x.1.n then
    Memory.write (x.1.outBase + x.2.cnt) pos
    pure ⟨x.2.idx + 1, x.2.cnt + 1⟩
  else
    pure ⟨x.2.idx + 1, x.2.cnt⟩

private def CollectSa12StepSafe (w : ℕ) (x : CollectSa12Args × CursorState)
    (s : Memory.State) : Prop :=
  let j := s.mem (x.1.sa12Base + x.2.idx)
  let n0 := (x.1.n + 2) / 3
  let pos := if j < n0 then 3 * j + 1 else 3 * (j - n0) + 2
  Fits w 3 ∧ Fits w (x.1.n + 2) ∧ Fits w (x.1.sa12Base + x.2.idx) ∧ Fits w (x.2.idx + 1) ∧
    (j < n0 → Fits w (3 * j + 1)) ∧ (¬ j < n0 → Fits w (3 * (j - n0) + 2)) ∧
    (pos < x.1.n → Fits w (x.1.outBase + x.2.cnt) ∧ Fits w (x.2.cnt + 1))

private theorem collectSa12Step_realizes :
    Realizes .exact collectSa12Step (appendWords encCollectSa12Args encCursorState) encCursorState
      CollectSa12StepSafe (fun _ _ => 0) := by
  unfold collectSa12Step
  realize
  all_goals
    rcases h with ⟨h3, hn2, hs, hi1, hlt, hge, hpos⟩
    first
    | decide
    | omega
    | exact (hlt (by omega)).of_le (by omega)
    | exact (hge (by omega)).of_le (by omega)
    | exact (hpos (by assumption)).1
    | exact (hpos (by assumption)).2

private def collectSa12LoopProg (d : CollectSa12Args) : Memory.Prog CursorState :=
  iterate collectSa12Step d ((d.n + 2) / 3 + d.n / 3) ⟨0, 0⟩

private def CollectSa12LoopSafe (w : ℕ) (d : CollectSa12Args) (s₀ : Memory.State) : Prop :=
  Fits w 3 ∧ Fits w (d.n + 2) ∧ Fits w ((d.n + 2) / 3 + d.n / 3) ∧
    iterationSafe collectSa12Step CollectSa12StepSafe w d ((d.n + 2) / 3 + d.n / 3) ⟨0, 0⟩ s₀

private theorem collectSa12LoopProg_realizes :
    Realizes .exact collectSa12LoopProg encCollectSa12Args encCursorState
      CollectSa12LoopSafe (fun _ _ => 0) := by
  unfold collectSa12LoopProg
  realize [collectSa12Step_realizes]
  all_goals
    rcases h with ⟨h3, hn2, hn12, his⟩
    first
    | decide
    | exact h3 | exact hn2 | exact hn12 | exact his

public section

/-- Collect `(sa12.map (dc3From12 d.n)).filter (· < d.n)` into `outBase[0..d.n - dc3N0 d.n)`
in `≤ 2 * dc3N12 d.n` ops. -/
def collectSa12PosProg (d : CollectSa12Args) : Memory.Prog ℕ := do
  let st ← collectSa12LoopProg d
  pure st.cnt

/-- Word-width safety predicate for `collectSa12PosProg`. -/
def CollectSa12Safe (w : ℕ) (d : CollectSa12Args) (s₀ : Memory.State) : Prop :=
  CollectSa12LoopSafe w d s₀

/-- `realize` certificate for `collectSa12PosProg`. -/
theorem collectSa12PosProg_realizes :
    Realizes .exact collectSa12PosProg encCollectSa12Args wordWords
      CollectSa12Safe (fun _ _ => 0) := by
  unfold collectSa12PosProg
  realize [collectSa12LoopProg_realizes]
  exact h

/-- Exact specification of `collectSa12PosProg`. -/
theorem collectSa12PosProg_spec {w : ℕ} (d : CollectSa12Args) {s₀ : Memory.State}
    (hdisj : d.sa12Base + dc3N12 d.n ≤ d.outBase ∨ d.outBase + (d.n - dc3N0 d.n) ≤ d.sa12Base)
    (hfr_s : d.sa12Base + dc3N12 d.n ≤ s₀.frontier)
    (hfr_o : d.outBase + (d.n - dc3N0 d.n) ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_n2 : Fits w (d.n + 2))
    (hfit_s : Fits w (d.sa12Base + dc3N12 d.n))
    (hfit_o : Fits w (d.outBase + (d.n - dc3N0 d.n)))
    (hperm : (List.ofFn fun r : Fin (dc3N12 d.n) => s₀.mem (d.sa12Base + r.val)).Perm
      (List.range (dc3N12 d.n))) :
    let sa12 := List.ofFn fun r : Fin (dc3N12 d.n) => s₀.mem (d.sa12Base + r.val)
    let s' := (Memory.spec 0).clientState s₀ (collectSa12PosProg d)
    CollectSa12Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (collectSa12PosProg d)) ∧
      memoryCost (collectSa12PosProg d) s₀ ≤ 2 * dc3N12 d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.outBase ≤ a ∧ a < d.outBase + (d.n - dc3N0 d.n)) → s'.mem a = s₀.mem a) ∧
      (List.ofFn fun i : Fin (d.n - dc3N0 d.n) => s'.mem (d.outBase + i.val)) =
        (sa12.map (dc3From12 d.n)).filter (fun i => decide (i < d.n)) := by
  let n12 := dc3N12 d.n
  let n12r := d.n - dc3N0 d.n
  let sa12 := List.ofFn fun r : Fin n12 => s₀.mem (d.sa12Base + r.val)
  have hfit_n12 : Fits w n12 := hfit_s.of_le (by omega)
  have hfilt_perm : ((sa12.map (dc3From12 d.n)).filter (fun i => decide (i < d.n))).Perm
      ((List.range d.n).filter (fun i => decide (i % 3 ≠ 0))) := by
    have h1 : ((sa12.map (dc3From12 d.n)).filter (fun i => decide (i < d.n))).Perm
        ((dc3SamplePos d.n).filter (fun i => decide (i < d.n))) := by
      have hm : (sa12.map (dc3From12 d.n)).Perm (dc3SamplePos d.n) := by
        rw [← map_dc3From12_range d.n]; exact hperm.map _
      exact hm.filter _
    have hnod1 : ((dc3SamplePos d.n).filter (fun i => decide (i < d.n))).Nodup := by
      have hnod_s : (dc3SamplePos d.n).Nodup := by
        rw [← map_dc3From12_range d.n]
        exact List.nodup_range.map_on fun a ha b hb hab => by
          rw [List.mem_range] at ha hb
          have := congrArg (dc3PosTo12 d.n) hab
          rwa [dc3PosTo12_from12 ha, dc3PosTo12_from12 hb] at this
      exact hnod_s.filter _
    have h2 : ((dc3SamplePos d.n).filter (fun i => decide (i < d.n))).Perm
        ((List.range d.n).filter (fun i => decide (i % 3 ≠ 0))) := by
      rw [List.perm_ext_iff_of_nodup hnod1 (List.nodup_range.filter _)]
      intro x
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, hlt⟩; refine ⟨hlt, ?_⟩
        rcases mem_dc3SamplePos_iff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      · rintro ⟨hlt, hmod⟩; exact ⟨mem_dc3SamplePos_of_lt hlt hmod, hlt⟩
    exact h1.trans h2
  have hfilt_len : ((sa12.map (dc3From12 d.n)).filter (fun i => decide (i < d.n))).length =
      n12r := by
    rw [hfilt_perm.length_eq]
    have hB0 : ((List.range d.n).filter (fun i => decide (i % 3 = 0))).length = dc3N0 d.n := by
      have hpm : ((List.range (dc3N0 d.n)).map (fun j => 3 * j)).Perm
          ((List.range d.n).filter (fun i => decide (i % 3 = 0))) := by
        rw [List.perm_ext_iff_of_nodup (List.nodup_range.map fun a b h => by omega)
          (List.nodup_range.filter _)]
        intro x; simp only [List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, rfl⟩; rw [dc3N0_val] at hj; exact ⟨by omega, by omega⟩
        · rintro ⟨hlt, hmod⟩; rw [dc3N0_val]; exact ⟨x / 3, by omega, by omega⟩
      rw [← hpm.length_eq, List.length_map, List.length_range]
    have hpart : ∀ l : List ℕ, l.length =
        (l.filter (fun i => decide (i % 3 = 0))).length +
        (l.filter (fun i => decide (i % 3 ≠ 0))).length := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        by_cases hx : x % 3 = 0
        · rw [List.filter_cons_of_pos (p := fun i => decide (i % 3 = 0)) (decide_eq_true hx),
            List.filter_cons_of_neg (p := fun i => decide (i % 3 ≠ 0)) (by simp [hx]),
            List.length_cons, List.length_cons]; omega
        · rw [List.filter_cons_of_neg (p := fun i => decide (i % 3 = 0)) (by simp [hx]),
            List.filter_cons_of_pos (p := fun i => decide (i % 3 ≠ 0)) (decide_eq_true hx),
            List.length_cons, List.length_cons]; omega
    have h := hpart (List.range d.n)
    rw [List.length_range, hB0] at h
    dsimp only [n12r]; omega
  have htake_le : ∀ m ≤ n12,
      (((sa12.take m).map (dc3From12 d.n)).filter (fun i => decide (i < d.n))).length ≤ n12r := by
    intro m hm
    have hsp : sa12 = sa12.take m ++ sa12.drop m := (List.take_append_drop m sa12).symm
    have hlen := congrArg (fun l => ((l.map (dc3From12 d.n)).filter
      (fun i => decide (i < d.n))).length) hsp
    rw [List.map_append, List.filter_append, List.length_append, hfilt_len] at hlen
    omega
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, _, _, _, hcnt_end, hlist_end⟩ :=
    iterate_spec collectSa12Step CollectSa12StepSafe w d 2 n12
      (fun m st s => st.idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.outBase ≤ a ∧ a < d.outBase + n12r) → s.mem a = s₀.mem a) ∧
        st.cnt = (((sa12.take m).map (dc3From12 d.n)).filter (fun i => decide (i < d.n))).length ∧
        (List.ofFn fun i : Fin st.cnt => s.mem (d.outBase + i.val)) =
          ((sa12.take m).map (dc3From12 d.n)).filter (fun i => decide (i < d.n)))
      (fun a => d.outBase ≤ a ∧ a < d.outBase + n12r)
      (fun m hm st s ⟨hidx, hsfr, hfr0, hcnt, hlist⟩ => by
        have hjm : s.mem (d.sa12Base + m) = s₀.mem (d.sa12Base + m) := hfr0 _ (by omega)
        have hj_lt : s₀.mem (d.sa12Base + m) < n12 :=
          List.mem_range.mp (hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨m, hm⟩, rfl⟩))
        have hpos_le : dc3From12 d.n (s₀.mem (d.sa12Base + m)) ≤ d.n := dc3From12_le hj_lt
        have htake_succ : sa12.take (m + 1) = sa12.take m ++ [s₀.mem (d.sa12Base + m)] := by
          rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact hm)]
          simp [sa12]
        have hcnt_le_m1 := htake_le (m + 1) (by omega)
        let pos := dc3From12 d.n (s₀.mem (d.sa12Base + m))
        by_cases hlt : pos < d.n
        · have hfilt_s : ((sa12.take (m +
          1)).map (dc3From12 d.n)).filter (fun i => decide (i < d.n)) =
              ((sa12.take m).map (dc3From12 d.n)).filter (fun i => decide (i < d.n)) ++ [pos] := by
            rw [htake_succ, List.map_append, List.map_singleton, List.filter_append,
              List.filter_cons, decide_eq_true hlt]; rfl
          have hcnt_lt : st.cnt < n12r := by
            rw [hfilt_s, List.length_append, List.length_singleton] at hcnt_le_m1; omega
          have hst : (Memory.spec 0).clientState s (collectSa12Step (d, st)) =
              ⟨Function.update s.mem (d.outBase + st.cnt) pos, s.frontier⟩ := by
            unfold collectSa12Step; dsimp only; rw [hidx, clientState_bind_read, hjm]
            change (Memory.spec 0).clientState s (if pos < d.n then _ else _) = _
            rw [ite_eq_left hlt, clientState_bind_write, clientState_pure]; rfl
          have hres : (Memory.spec 0).clientResult s (collectSa12Step (d, st)) =
              ⟨m + 1, st.cnt + 1⟩ := by
            unfold collectSa12Step; dsimp only; rw [hidx, clientResult_bind_read, hjm]
            change (Memory.spec 0).clientResult s (if pos < d.n then _ else _) = _
            rw [ite_eq_left hlt, clientResult_bind_write, clientResult_pure]
          refine ⟨⟨hfit3, hfit_n2, by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              fun h1 => by
                dsimp only at h1 ⊢; rw [hidx, hjm] at h1 ⊢
                rw [dc3From12_val, dc3N0_val] at hpos_le; simp [h1] at hpos_le
                exact hfit_n2.of_le (by omega),
              fun h2 => by
                dsimp only at h2 ⊢; rw [hidx, hjm] at h2 ⊢
                rw [dc3From12_val, dc3N0_val] at hpos_le; simp [h2] at hpos_le
                exact hfit_n2.of_le (by omega),
              fun _ => ⟨hfit_o.of_le (by dsimp only; omega), hfit_o.of_le (by dsimp only; omega)⟩⟩,
            by unfold collectSa12Step; dsimp only; rw [hidx]
               refine validHistory_read_bind (by omega) ?_
               rw [hjm]
               change (Memory.spec w).ValidHistory s
                 ((Memory.spec w).clientHistory s (if pos < d.n then _ else _))
               rw [ite_eq_left hlt]
               exact validHistory_write_bind (by omega)
                 (hfit_n2.of_le (by change pos ≤ d.n + 2; omega))
                 (validHistory_pure w _ _),
            by unfold collectSa12Step; dsimp only; rw [hidx, memoryCost_bind', memoryCost_read,
                 clientResult_read, clientState_read, hjm]
               change 1 + memoryCost (if pos < d.n then _ else _) s ≤ 2
               rw [ite_eq_left hlt, memoryCost_bind', memoryCost_write, memoryCost_pure],
            by rw [hst],
            fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
            ⟨by rw [hres], by rw [hst]; exact hsfr,
              fun a ha => by
                rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
              by rw [hres, hfilt_s, List.length_append, List.length_singleton]; dsimp only; omega,
              by rw [hst, hfilt_s, ← hlist]
                 have hcnt1 : ((Memory.spec 0).clientResult s (collectSa12Step (d, st))).cnt =
                     st.cnt + 1 := by rw [hres]
                 refine List.ext_getElem (by rw [List.length_ofFn, hcnt1]; simp) fun i hi₁ _ => ?_
                 rw [List.length_ofFn, hcnt1] at hi₁
                 rw [List.getElem_ofFn]; dsimp only
                 rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with hlt_i | hte
                 · rw [List.getElem_append_left (by simp [hlt_i]), List.getElem_ofFn,
                     Function.update_of_ne (by omega)]
                 · subst hte
                   simp [List.getElem_append_right, Function.update_self]⟩⟩
        · have hfilt_s : ((sa12.take (m +
          1)).map (dc3From12 d.n)).filter (fun i => decide (i < d.n)) =
              ((sa12.take m).map (dc3From12 d.n)).filter (fun i => decide (i < d.n)) := by
            rw [htake_succ, List.map_append, List.map_singleton, List.filter_append,
              List.filter_cons_of_neg (by simp [pos, hlt]), List.filter_nil, List.append_nil]
          have hst : (Memory.spec 0).clientState s (collectSa12Step (d, st)) = s := by
            unfold collectSa12Step; dsimp only; rw [hidx, clientState_bind_read, hjm]
            change (Memory.spec 0).clientState s (if pos < d.n then _ else _) = _
            rw [ite_eq_right hlt, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (collectSa12Step (d, st)) =
              ⟨m + 1, st.cnt⟩ := by
            unfold collectSa12Step; dsimp only; rw [hidx, clientResult_bind_read, hjm]
            change (Memory.spec 0).clientResult s (if pos < d.n then _ else _) = _
            rw [ite_eq_right hlt, clientResult_pure]
          refine ⟨⟨hfit3, hfit_n2, by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              by dsimp only; rw [hidx]; exact hfit_s.of_le (by omega),
              fun h1 => by
                dsimp only at h1 ⊢; rw [hidx, hjm] at h1 ⊢
                rw [dc3From12_val, dc3N0_val] at hpos_le; simp [h1] at hpos_le
                exact hfit_n2.of_le (by omega),
              fun h2 => by
                dsimp only at h2 ⊢; rw [hidx, hjm] at h2 ⊢
                rw [dc3From12_val, dc3N0_val] at hpos_le; simp [h2] at hpos_le
                exact hfit_n2.of_le (by omega),
              fun hlt' => by
                dsimp only at hlt'; rw [hidx, hjm] at hlt'
                exact absurd hlt' hlt⟩,
            by unfold collectSa12Step; dsimp only; rw [hidx]
               refine validHistory_read_bind (by omega) ?_
               rw [hjm]
               change (Memory.spec w).ValidHistory s
                 ((Memory.spec w).clientHistory s (if pos < d.n then _ else _))
               rw [ite_eq_right hlt]; exact validHistory_pure w _ _,
            by unfold collectSa12Step; dsimp only; rw [hidx, memoryCost_bind', memoryCost_read,
                 clientResult_read, clientState_read, hjm]
               change 1 + memoryCost (if pos < d.n then _ else _) s ≤ 2
               rw [ite_eq_right hlt, memoryCost_pure]; omega,
            by rw [hst],
            fun _ _ => by rw [hst],
            ⟨by rw [hres], by rw [hst]; exact hsfr,
              fun a ha => by rw [hst]; exact hfr0 a ha,
              by rw [hres, hfilt_s]; exact hcnt,
              by rw [hres, hst, hfilt_s]; exact hlist⟩⟩)
      ⟨0, 0⟩ s₀ ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have hn12_eq : (d.n + 2) / 3 + d.n / 3 = n12 := rfl
  have hst_all : (Memory.spec 0).clientState s₀ (collectSa12PosProg d) =
      (Memory.spec 0).clientState s₀ (iterate collectSa12Step d n12 ⟨0, 0⟩) := by
    unfold collectSa12PosProg collectSa12LoopProg; rw [hn12_eq, clientState_bind, clientState_pure]
  have htake_all : sa12.take n12 = sa12 := List.take_of_length_le (by rw [List.length_ofFn])
  rw [htake_all] at hcnt_end hlist_end
  have hcnt_eq : ((Memory.spec 0).clientResult s₀ (iterate collectSa12Step d n12 ⟨0, 0⟩)).cnt =
      n12r := hcnt_end.trans hfilt_len
  refine ⟨⟨hfit3, hfit_n2, hfit_n12, hsafe⟩,
    by unfold collectSa12PosProg collectSa12LoopProg; rw [hn12_eq]
       exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold collectSa12PosProg collectSa12LoopProg; rw [hn12_eq, memoryCost_bind',
       memoryCost_pure]; omega,
    by rw [hst_all]; exact hfr_end,
    fun a ha => by rw [hst_all]; exact hmod a ha, ?_⟩
  rw [hst_all, ← hlist_end]
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hcnt_eq]) fun i _ _ => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]

/-! ### 4. `O(1)` DC3 suffix comparator `dc3CmpProg` -/

/-- Arguments for `dc3CmpProg`. -/
structure DC3CmpArgs where
  /-- Base address of string `s`. -/
  sBase : ℕ
  /-- Base address of 1-based rank array `rk12`. -/
  rkBase : ℕ
  /-- String length `n`. -/
  n : ℕ
  /-- `n0 = dc3N0 n`. -/
  n0 : ℕ
  /-- `n12 = dc3N12 n`. -/
  n12 : ℕ
  /-- Position `i ∈ B₀` (`i < n`, `i % 3 = 0`). -/
  i : ℕ
  /-- Position `j ∈ B₁₂` (`j < n`, `j % 3 ≠ 0`). -/
  j : ℕ

/-- Word encoding for `DC3CmpArgs`. -/
word_enc_structure encDC3CmpArgs : DC3CmpArgs where
  sBase : wordWords, rkBase : wordWords, n : wordWords, n0 : wordWords,
  n12 : wordWords, i : wordWords, j : wordWords

instance : WordEncoding DC3CmpArgs := ⟨7, encDC3CmpArgs⟩

/-- `O(1)` DC3 comparator returning `1` iff `s.drop i < s.drop j` (for `i ∈ B₀, j ∈ B₁₂`). -/
def dc3CmpProg (d : DC3CmpArgs) : Memory.Prog ℕ := do
  let si ← Memory.read (d.sBase + d.i)
  let sj ← Memory.read (d.sBase + d.j)
  if si < sj then pure 1
  else if sj < si then pure 0
  else if d.j % 3 = 1 then
    let ri ← readOrZeroProg ⟨d.rkBase, d.n12, if d.i + 1 < d.n then d.i / 3 else d.n12⟩
    let rj ← readOrZeroProg ⟨d.rkBase, d.n12, if d.j + 1 < d.n then d.n0 + d.j / 3 else d.n12⟩
    pure (if ri < rj then 1 else 0)
  else
    let si1 ← readOrZeroProg ⟨d.sBase, d.n, d.i + 1⟩
    let sj1 ← readOrZeroProg ⟨d.sBase, d.n, d.j + 1⟩
    if si1 < sj1 then pure 1
    else if sj1 < si1 then pure 0
    else
      let ri2 ← readOrZeroProg ⟨d.rkBase, d.n12, if d.i + 2 < d.n then d.n0 + d.i / 3 else d.n12⟩
      let rj2 ← readOrZeroProg ⟨d.rkBase, d.n12, if d.j + 2 < d.n then (d.j + 2) / 3 else d.n12⟩
      pure (if ri2 < rj2 then 1 else 0)

/-- Word-width safety predicate for `dc3CmpProg`. -/
def DC3CmpSafe (w : ℕ) (d : DC3CmpArgs) (s : Memory.State) : Prop :=
  Fits w 3 ∧ Fits w (d.sBase + d.i) ∧ Fits w (d.sBase + d.j) ∧
    Fits w (d.i + 2) ∧ Fits w (d.j + 2) ∧
    Fits w (d.n0 + d.i / 3) ∧ Fits w (d.n0 + d.j / 3) ∧
    ReadOrZeroSafe w ⟨d.rkBase, d.n12, if d.i + 1 < d.n then d.i / 3 else d.n12⟩ s ∧
    ReadOrZeroSafe w ⟨d.rkBase, d.n12, if d.j + 1 < d.n then d.n0 + d.j / 3 else d.n12⟩ s ∧
    ReadOrZeroSafe w ⟨d.sBase, d.n, d.i + 1⟩ s ∧
    ReadOrZeroSafe w ⟨d.sBase, d.n, d.j + 1⟩ s ∧
    ReadOrZeroSafe w ⟨d.rkBase, d.n12, if d.i + 2 < d.n then d.n0 + d.i / 3 else d.n12⟩ s ∧
    ReadOrZeroSafe w ⟨d.rkBase, d.n12, if d.j + 2 < d.n then (d.j + 2) / 3 else d.n12⟩ s

/-- `realize` certificate for `dc3CmpProg`. -/
theorem dc3CmpProg_realizes :
    Realizes .exact dc3CmpProg encDC3CmpArgs wordWords DC3CmpSafe (fun _ _ => 0) := by
  unfold dc3CmpProg
  realize [readOrZeroProg_realizes]
  all_goals
    rcases h with ⟨h3, hsi, hsj, hi2, hj2, hni, hnj, hr1, hr2, hs1, hs2, hr3, hr4⟩
    try (repeat rw [clientState_readOrZeroProg])
    first
    | decide
    | exact h3 | exact hsi | exact hsj | exact hi2 | exact hj2 | exact hni | exact hnj
    | exact hr1 | exact hr2 | exact hs1 | exact hs2 | exact hr3 | exact hr4
    | exact h3.of_le (by omega)
    | exact hi2.of_le (by omega) | exact hj2.of_le (by omega)

/-- Exact specification of `dc3CmpProg`. -/
theorem dc3CmpProg_spec {w : ℕ} (d : DC3CmpArgs) {S sa12 : List ℕ} {s : Memory.State}
    (hS_len : S.length = d.n) (hS_pos : ∀ x ∈ S, 1 ≤ x)
    (hS_mem : Block.HoldsList d.sBase S s.mem)
    (hn0 : d.n0 = dc3N0 d.n) (hn12 : d.n12 = dc3N12 d.n)
    (hsa12_perm : sa12.Perm (List.range d.n12))
    (hsa12_sort : sa12.Pairwise
      (fun a b => S.drop (dc3From12 d.n a) < S.drop (dc3From12 d.n b)))
    (hrk : ∀ r (hr : r < sa12.length), s.mem (d.rkBase + sa12[r]) = r + 1)
    (hi : d.i < d.n) (hj : d.j < d.n) (hi0 : d.i % 3 = 0) (hj0 : d.j % 3 ≠ 0)
    (hfr_s : d.sBase + d.n ≤ s.frontier) (hfr_r : d.rkBase + d.n12 ≤ s.frontier)
    (hfit3 : Fits w 3) (hfit_n2 : Fits w (d.n + 2))
    (hfit_s : Fits w (d.sBase + d.n)) (hfit_r : Fits w (d.rkBase + d.n12)) :
    DC3CmpSafe w d s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dc3CmpProg d)) ∧
      memoryCost (dc3CmpProg d) s ≤ 6 ∧
      (Memory.spec 0).clientState s (dc3CmpProg d) = s ∧
      ((Memory.spec 0).clientResult s (dc3CmpProg d) = 1 ↔ S.drop d.i < S.drop d.j) := by
  let rkList : List ℕ := List.ofFn fun k : Fin d.n12 => s.mem (d.rkBase + k.val)
  have hrk_len : rkList.length = d.n12 := List.length_ofFn
  have hrk_mem : Block.HoldsList d.rkBase rkList s.mem := fun ⟨k, hk⟩ => by
    simp [Block.read, rkList]
  have hrk_getD : ∀ k < d.n12, rkList.getD k 0 = s.mem (d.rkBase + k) := fun k hk => by
    rw [list_getD_eq_getElem (by omega)]; dsimp only [rkList]; rw [List.getElem_ofFn]
  have hrk_oob : rkList.getD d.n12 0 = 0 := list_getD_eq_default (by omega)
  have hsi_m : s.mem (d.sBase + d.i) = S[d.i]'(by omega) := hS_mem.get d.i (by omega)
  have hsj_m : s.mem (d.sBase + d.j) = S[d.j]'(by omega) := hS_mem.get d.j (by omega)
  let dr1 : ReadOrZeroArgs := ⟨d.rkBase, d.n12, if d.i + 1 < d.n then d.i / 3 else d.n12⟩
  let dr2 : ReadOrZeroArgs := ⟨d.rkBase, d.n12, if d.j + 1 < d.n then d.n0 + d.j / 3 else d.n12⟩
  let ds1 : ReadOrZeroArgs := ⟨d.sBase, d.n, d.i + 1⟩
  let ds2 : ReadOrZeroArgs := ⟨d.sBase, d.n, d.j + 1⟩
  let dr3 : ReadOrZeroArgs := ⟨d.rkBase, d.n12, if d.i + 2 < d.n then d.n0 + d.i / 3 else d.n12⟩
  let dr4 : ReadOrZeroArgs := ⟨d.rkBase, d.n12, if d.j + 2 < d.n then (d.j + 2) / 3 else d.n12⟩
  obtain ⟨hr1_sf, hr1_v, hr1_mc, hr1_st, hr1_res⟩ :=
    readOrZeroProg_spec (w := w) dr1 hrk_len hrk_mem hfr_r hfit_r
  obtain ⟨hr2_sf, hr2_v, hr2_mc, hr2_st, hr2_res⟩ :=
    readOrZeroProg_spec (w := w) dr2 hrk_len hrk_mem hfr_r hfit_r
  obtain ⟨hs1_sf, hs1_v, hs1_mc, hs1_st, hs1_res⟩ :=
    readOrZeroProg_spec (w := w) ds1 hS_len hS_mem hfr_s hfit_s
  obtain ⟨hs2_sf, hs2_v, hs2_mc, hs2_st, hs2_res⟩ :=
    readOrZeroProg_spec (w := w) ds2 hS_len hS_mem hfr_s hfit_s
  obtain ⟨hr3_sf, hr3_v, hr3_mc, hr3_st, hr3_res⟩ :=
    readOrZeroProg_spec (w := w) dr3 hrk_len hrk_mem hfr_r hfit_r
  obtain ⟨hr4_sf, hr4_v, hr4_mc, hr4_st, hr4_res⟩ :=
    readOrZeroProg_spec (w := w) dr4 hrk_len hrk_mem hfr_r hfit_r
  dsimp only [dr1] at hr1_sf hr1_v hr1_mc hr1_st hr1_res
  dsimp only [dr2] at hr2_sf hr2_v hr2_mc hr2_st hr2_res
  dsimp only [ds1] at hs1_sf hs1_v hs1_mc hs1_st hs1_res
  dsimp only [ds2] at hs2_sf hs2_v hs2_mc hs2_st hs2_res
  dsimp only [dr3] at hr3_sf hr3_v hr3_mc hr3_st hr3_res
  dsimp only [dr4] at hr4_sf hr4_v hr4_mc hr4_st hr4_res
  have hsafe : DC3CmpSafe w d s :=
    ⟨hfit3, hfit_s.of_le (by omega), hfit_s.of_le (by omega),
      hfit_n2.of_le (by omega), hfit_n2.of_le (by omega),
      hfit_n2.of_le (by rw [hn0]; rw [dc3N0_val]; omega),
      hfit_n2.of_le (by rw [hn0]; rw [dc3N0_val]; omega),
      hr1_sf, hr2_sf, hs1_sf, hs2_sf, hr3_sf, hr4_sf⟩
  have hval : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dc3CmpProg d)) := by
    unfold dc3CmpProg
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    refine validHistory_ite (fun _ => validHistory_pure w _ _) (fun _ =>
      validHistory_ite (fun _ => validHistory_pure w _ _) (fun _ =>
        validHistory_ite (fun _ => validHistory_bind_step hr1_v (by
            rw [hr1_st]; exact validHistory_bind_step hr2_v (by
              rw [hr2_st]; exact validHistory_pure w _ _)))
          (fun _ => validHistory_bind_step hs1_v (by
            rw [hs1_st]; exact validHistory_bind_step hs2_v (by
              rw [hs2_st]
              exact validHistory_ite (fun _ => validHistory_pure w _ _) (fun _ =>
                validHistory_ite (fun _ => validHistory_pure w _ _) (fun _ =>
                  validHistory_bind_step hr3_v (by
                    rw [hr3_st]; exact validHistory_bind_step hr4_v (by
                      rw [hr4_st]; exact validHistory_pure w _ _)))))))))
  have hmc : memoryCost (dc3CmpProg d) s ≤ 6 := by
    unfold dc3CmpProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    by_cases h1 : s.mem (d.sBase + d.i) < s.mem (d.sBase + d.j)
    · rw [ite_eq_left h1, memoryCost_pure]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : s.mem (d.sBase + d.j) < s.mem (d.sBase + d.i)
      · rw [ite_eq_left h2, memoryCost_pure]; omega
      · rw [ite_eq_right h2]
        by_cases h3 : d.j % 3 = 1
        · rw [ite_eq_left h3, memoryCost_bind', hr1_st, memoryCost_bind', hr2_st,
            memoryCost_pure]; omega
        · rw [ite_eq_right h3, memoryCost_bind', hs1_st, memoryCost_bind', hs2_st]
          by_cases h4 : (Memory.spec 0).clientResult s (readOrZeroProg ds1) <
              (Memory.spec 0).clientResult s (readOrZeroProg ds2)
          · rw [ite_eq_left h4, memoryCost_pure]; omega
          · rw [ite_eq_right h4]
            by_cases h5 : (Memory.spec 0).clientResult s (readOrZeroProg ds2) <
                (Memory.spec 0).clientResult s (readOrZeroProg ds1)
            · rw [ite_eq_left h5, memoryCost_pure]; omega
            · rw [ite_eq_right h5, memoryCost_bind', hr3_st, memoryCost_bind', hr4_st,
                memoryCost_pure]; omega
  have hst : (Memory.spec 0).clientState s (dc3CmpProg d) = s := by
    unfold dc3CmpProg
    rw [clientState_bind_read, clientState_bind_read]
    by_cases h1 : s.mem (d.sBase + d.i) < s.mem (d.sBase + d.j)
    · rw [ite_eq_left h1, clientState_pure]
    · rw [ite_eq_right h1]
      by_cases h2 : s.mem (d.sBase + d.j) < s.mem (d.sBase + d.i)
      · rw [ite_eq_left h2, clientState_pure]
      · rw [ite_eq_right h2]
        by_cases h3 : d.j % 3 = 1
        · rw [ite_eq_left h3, clientState_bind, hr1_st, clientState_bind, hr2_st,
            clientState_pure]
        · rw [ite_eq_right h3, clientState_bind, hs1_st, clientState_bind, hs2_st]
          by_cases h4 : (Memory.spec 0).clientResult s (readOrZeroProg ds1) <
              (Memory.spec 0).clientResult s (readOrZeroProg ds2)
          · rw [ite_eq_left h4, clientState_pure]
          · rw [ite_eq_right h4]
            by_cases h5 : (Memory.spec 0).clientResult s (readOrZeroProg ds2) <
                (Memory.spec 0).clientResult s (readOrZeroProg ds1)
            · rw [ite_eq_left h5, clientState_pure]
            · rw [ite_eq_right h5, clientState_bind, hr3_st, clientState_bind, hr4_st,
                clientState_pure]
  have hres : (Memory.spec 0).clientResult s (dc3CmpProg d) = 1 ↔ S.drop d.i < S.drop d.j := by
    unfold dc3CmpProg
    rw [clientResult_bind_read, hsi_m, clientResult_bind_read, hsj_m]
    rw [List.drop_eq_getElem_cons (by omega : d.i < S.length),
      List.drop_eq_getElem_cons (by omega : d.j < S.length), cons_lt_cons_iff]
    by_cases hlt0 : S[d.i]'(by omega) < S[d.j]'(by omega)
    · rw [ite_eq_left hlt0, clientResult_pure]; simp [hlt0]
    · rw [ite_eq_right hlt0]
      by_cases hgt0 : S[d.j]'(by omega) < S[d.i]'(by omega)
      · rw [ite_eq_left hgt0, clientResult_pure]
        have hne : S[d.i]'(by omega) ≠ S[d.j]'(by omega) := by omega
        simp [hlt0, hne]
      · rw [ite_eq_right hgt0]
        have heq0 : S[d.i]'(by omega) = S[d.j]'(by omega) := by omega
        simp only [heq0, lt_irrefl, false_or, true_and]
        have hrk_iff := fun {p q : ℕ} (hpm : p % 3 ≠ 0) (hqm : q % 3 ≠ 0) (hpq : p ≠ q)
            (hpl : p ≤ S.length) (hql : q ≤ S.length) =>
          memRank_lt_iff (S := S) (sa12 := sa12) (rk := fun k => s.mem (d.rkBase + k))
            (by rw [hS_len, ← hn12]; exact hsa12_perm)
            (by rw [hS_len]; exact hsa12_sort) hrk hpm hqm hpq hpl hql
        by_cases hj1 : d.j % 3 = 1
        · rw [ite_eq_left hj1, clientResult_bind, hr1_st, hr1_res, clientResult_bind, hr2_st,
            hr2_res, clientResult_pure]
          have hri : rkList.getD (if d.i + 1 < d.n then d.i / 3 else d.n12) 0 =
              if d.i + 1 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.i + 1))
              else 0 := by
            rw [hS_len]; by_cases h : d.i + 1 < d.n
            · rw [ite_eq_left h, ite_eq_left h]
              have hpos : dc3PosTo12 d.n (d.i + 1) = d.i / 3 := by
                rw [dc3PosTo12_val]; rw [ite_eq_left (by omega)]; omega
              rw [hpos, hrk_getD _ (by rw [hn12]; rw [dc3N12_val, dc3N0_val, dc3N2_val]; omega)]
            · rw [ite_eq_right h, ite_eq_right h, hrk_oob]
          have hrj : rkList.getD (if d.j + 1 < d.n then d.n0 + d.j / 3 else d.n12) 0 =
              if d.j + 1 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.j + 1))
              else 0 := by
            rw [hS_len]; by_cases h : d.j + 1 < d.n
            · rw [ite_eq_left h, ite_eq_left h]
              have hpos : dc3PosTo12 d.n (d.j + 1) = d.n0 + d.j / 3 := by
                rw [dc3PosTo12_val]; rw [ite_eq_right (by omega), hn0]; omega
              rw [hpos, hrk_getD _ (by
                rw [hn12, hn0, dc3N12_val, dc3N0_val, dc3N2_val]; omega)]
            · rw [ite_eq_right h, ite_eq_right h, hrk_oob]
          rw [hri, hrj, ← hrk_iff (by omega) (by omega) (by omega) (by omega) (by omega)]
          by_cases hlt_r :
              (if d.i + 1 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.i + 1)) else 0) <
              (if d.j + 1 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.j + 1)) else 0)
          · rw [ite_eq_left hlt_r]; exact ⟨fun _ => hlt_r, fun _ => rfl⟩
          · rw [ite_eq_right hlt_r]; exact ⟨fun h => by omega, fun h => absurd h hlt_r⟩
        · rw [ite_eq_right hj1, clientResult_bind, hs1_st, hs1_res, clientResult_bind, hs2_st,
            hs2_res]
          by_cases hlt1 : S.getD (d.i + 1) 0 < S.getD (d.j + 1) 0
          · rw [ite_eq_left hlt1, clientResult_pure]
            exact ⟨fun _ => (drop_lt_step).1 hlt1, fun _ => rfl⟩
          · rw [ite_eq_right hlt1]
            by_cases hgt1 : S.getD (d.j + 1) 0 < S.getD (d.i + 1) 0
            · rw [ite_eq_left hgt1, clientResult_pure]
              have hgt_s : S.drop (d.j + 1) < S.drop (d.i + 1) := (drop_lt_step).1 hgt1
              exact ⟨fun h => by omega, fun h => absurd (lt_trans h hgt_s) (lt_irrefl _)⟩
            · rw [ite_eq_right hgt1, clientResult_bind, hr3_st, hr3_res, clientResult_bind,
                hr4_st, hr4_res, clientResult_pure]
              have heq1 : S.getD (d.i + 1) 0 = S.getD (d.j + 1) 0 := by omega
              have hi1_lt : d.i + 1 < S.length := by
                by_contra hge
                have hi0' : S.getD (d.i + 1) 0 = 0 := list_getD_eq_default (not_lt.mp hge)
                have hj1_lt : d.j + 1 < S.length := by omega
                have hj_pos : 1 ≤ S.getD (d.j + 1) 0 := by
                  rw [list_getD_eq_getElem hj1_lt]; exact hS_pos _ (List.getElem_mem hj1_lt)
                omega
              have hj1_lt : d.j + 1 < S.length := by
                by_contra hge
                have hj0' : S.getD (d.j + 1) 0 = 0 := list_getD_eq_default (not_lt.mp hge)
                have hi_pos : 1 ≤ S.getD (d.i + 1) 0 := by
                  rw [list_getD_eq_getElem hi1_lt]; exact hS_pos _ (List.getElem_mem hi1_lt)
                omega
              rw [(drop_lt_step).2 heq1 hi1_lt hj1_lt]
              have hri2 : rkList.getD (if d.i + 2 < d.n then d.n0 + d.i / 3 else d.n12) 0 =
                  if d.i + 2 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.i + 2))
                  else 0 := by
                rw [hS_len]; by_cases h : d.i + 2 < d.n
                · rw [ite_eq_left h, ite_eq_left h]
                  have hpos : dc3PosTo12 d.n (d.i + 2) = d.n0 + d.i / 3 := by
                    rw [dc3PosTo12_val]; rw [ite_eq_right (by omega), hn0]; omega
                  rw [hpos, hrk_getD _ (by
                rw [hn12, hn0, dc3N12_val, dc3N0_val, dc3N2_val]; omega)]
                · rw [ite_eq_right h, ite_eq_right h, hrk_oob]
              have hrj2 : rkList.getD (if d.j + 2 < d.n then (d.j + 2) / 3 else d.n12) 0 =
                  if d.j + 2 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.j + 2))
                  else 0 := by
                rw [hS_len]; by_cases h : d.j + 2 < d.n
                · rw [ite_eq_left h, ite_eq_left h]
                  have hpos : dc3PosTo12 d.n (d.j + 2) = (d.j + 2) / 3 := by
                    rw [dc3PosTo12_val]; rw [ite_eq_left (by omega)]
                  rw [hpos, hrk_getD _ (by rw [hn12]; rw [dc3N12_val, dc3N0_val, dc3N2_val]; omega)]
                · rw [ite_eq_right h, ite_eq_right h, hrk_oob]
              rw [hri2, hrj2, ← hrk_iff (by omega) (by omega) (by omega) (by omega) (by omega)]
              by_cases hlt_r :
                  (if d.i + 2 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.i + 2))
                    else 0) <
                  (if d.j + 2 < S.length then s.mem (d.rkBase + dc3PosTo12 S.length (d.j + 2))
                    else 0)
              · rw [ite_eq_left hlt_r]; exact ⟨fun _ => hlt_r, fun _ => rfl⟩
              · rw [ite_eq_right hlt_r]; exact ⟨fun h => by omega, fun h => absurd h hlt_r⟩
  exact ⟨hsafe, hval, hmc, hst, hres⟩

end

end Papers.arxiv_2307_01967
