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

public import Papers.arxiv_2307_01967.WordRAM.DC3Collect

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Word-RAM DC3 Two-Pointer Merge and Single-Level Upward Combine

Composes `DC3Collect` (`invRank12Prog`, `collectB0Prog`, `collectSa12PosProg`, `dc3CmpProg`) with
linear two-pointer merging (`dc3MergeProg`) to yield `dc3CombineLevelProg`: given sorted `sa12`,
writes `IsSuffixArray S sa` in `≤ 27 * n + 3 * K + 3` memory operations.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-! ### 5. Linear two-pointer merge `dc3MergeProg` -/

/-- Arguments for `dc3MergeProg`. -/
structure DC3MergeArgs where
  /-- Base address of string `s`. -/
  sBase : ℕ
  /-- Base address of 1-based rank array `rk12`. -/
  rkBase : ℕ
  /-- Sorted `B₀` array `sa0Base[0..n0)`. -/
  sa0Base : ℕ
  /-- Sorted `B₁₂` array `sa12PosBase[0..n12r)`. -/
  sa12PosBase : ℕ
  /-- Output suffix array `saOutBase[0..n)`. -/
  saOutBase : ℕ
  /-- String length `n = n0 + n12r`. -/
  n : ℕ
  /-- `n0 = dc3N0 n`. -/
  n0 : ℕ
  /-- `n12 = dc3N12 n`. -/
  n12 : ℕ
  /-- `n12r = n - n0`. -/
  n12r : ℕ

/-- Word encoding for `DC3MergeArgs`. -/
word_enc_structure encDC3MergeArgs : DC3MergeArgs where
  sBase : wordWords, rkBase : wordWords, sa0Base : wordWords, sa12PosBase : wordWords,
  saOutBase : wordWords, n : wordWords, n0 : wordWords, n12 : wordWords, n12r : wordWords

instance : WordEncoding DC3MergeArgs := ⟨9, encDC3MergeArgs⟩

/-- Two-pointer state for `dc3MergeProg`. -/
structure DC3MergeState where
  /-- Cursor in `sa0Base`. -/
  p0 : ℕ
  /-- Cursor in `sa12PosBase`. -/
  p12 : ℕ

/-- Word encoding for `DC3MergeState`. -/
word_enc_structure encDC3MergeState : DC3MergeState where
  p0 : wordWords, p12 : wordWords

instance : WordEncoding DC3MergeState := ⟨2, encDC3MergeState⟩

end

private def dc3MergeStep (x : DC3MergeArgs × DC3MergeState) : Memory.Prog DC3MergeState := do
  let d := x.1
  let st := x.2
  let k := st.p0 + st.p12
  if st.p0 = d.n0 then
    let j ← Memory.read (d.sa12PosBase + st.p12)
    Memory.write (d.saOutBase + k) j
    pure ⟨st.p0, st.p12 + 1⟩
  else if st.p12 = d.n12r then
    let i ← Memory.read (d.sa0Base + st.p0)
    Memory.write (d.saOutBase + k) i
    pure ⟨st.p0 + 1, st.p12⟩
  else
    let i ← Memory.read (d.sa0Base + st.p0)
    let j ← Memory.read (d.sa12PosBase + st.p12)
    let cmp ← dc3CmpProg ⟨d.sBase, d.rkBase, d.n, d.n0, d.n12, i, j⟩
    if cmp = 1 then
      Memory.write (d.saOutBase + k) i
      pure ⟨st.p0 + 1, st.p12⟩
    else
      Memory.write (d.saOutBase + k) j
      pure ⟨st.p0, st.p12 + 1⟩

private def DC3MergeStepSafe (w : ℕ) (x : DC3MergeArgs × DC3MergeState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let k := st.p0 + st.p12
  Fits w k ∧ Fits w (d.saOutBase + k) ∧
    (st.p0 = d.n0 → Fits w (d.sa12PosBase + st.p12) ∧ Fits w (st.p12 + 1)) ∧
    (st.p0 ≠ d.n0 → st.p12 = d.n12r → Fits w (d.sa0Base + st.p0) ∧ Fits w (st.p0 + 1)) ∧
    (st.p0 ≠ d.n0 → st.p12 ≠ d.n12r →
      let i := s.mem (d.sa0Base + st.p0)
      let j := s.mem (d.sa12PosBase + st.p12)
      Fits w (d.sa0Base + st.p0) ∧ Fits w (d.sa12PosBase + st.p12) ∧
      DC3CmpSafe w ⟨d.sBase, d.rkBase, d.n, d.n0, d.n12, i, j⟩ s ∧
      Fits w 1 ∧ Fits w (st.p0 + 1) ∧ Fits w (st.p12 + 1))

private theorem dc3MergeStep_realizes :
    Realizes .exact dc3MergeStep (appendWords encDC3MergeArgs encDC3MergeState) encDC3MergeState
      DC3MergeStepSafe (fun _ _ => 0) := by
  unfold dc3MergeStep
  realize [dc3CmpProg_realizes]
  all_goals
    rcases h with ⟨_, hout, h1, h2, h3⟩
    first
    | exact hout
    | exact (h1 (by assumption)).1
    | exact (h1 (by assumption)).2
    | exact (h2 (by assumption) (by assumption)).1
    | exact (h2 (by assumption) (by assumption)).2
    | exact (h3 (by assumption) (by assumption)).1
    | exact (h3 (by assumption) (by assumption)).2.1
    | exact (h3 (by assumption) (by assumption)).2.2.1
    | exact (h3 (by assumption) (by assumption)).2.2.2.1
    | exact (h3 (by assumption) (by assumption)).2.2.2.2.1
    | exact (h3 (by assumption) (by assumption)).2.2.2.2.2

public section

/-- Disjointness bundle for `dc3MergeProg`. -/
structure DC3MergeDisjoint (d : DC3MergeArgs) : Prop where
  /-- `sBase` disjoint from `saOutBase`. -/
  so : d.sBase + d.n ≤ d.saOutBase ∨ d.saOutBase + d.n ≤ d.sBase
  /-- `rkBase` disjoint from `saOutBase`. -/
  ro : d.rkBase + d.n12 ≤ d.saOutBase ∨ d.saOutBase + d.n ≤ d.rkBase
  /-- `sa0Base` disjoint from `saOutBase`. -/
  a0o : d.sa0Base + d.n0 ≤ d.saOutBase ∨ d.saOutBase + d.n ≤ d.sa0Base
  /-- `sa12PosBase` disjoint from `saOutBase`. -/
  a12o : d.sa12PosBase + d.n12r ≤ d.saOutBase ∨ d.saOutBase + d.n ≤ d.sa12PosBase

/-- Linear two-pointer DC3 merge of `sa0Base` and `sa12PosBase` into `saOutBase[0..d.n)`. -/
def dc3MergeProg (d : DC3MergeArgs) : Memory.Prog DC3MergeState :=
  iterate dc3MergeStep d d.n ⟨0, 0⟩

/-- Word-width safety predicate for `dc3MergeProg`. -/
def DC3MergeSafe (w : ℕ) (d : DC3MergeArgs) (s₀ : Memory.State) : Prop :=
  iterationSafe dc3MergeStep DC3MergeStepSafe w d d.n ⟨0, 0⟩ s₀

/-- `realize` certificate for `dc3MergeProg`. -/
theorem dc3MergeProg_realizes :
    Realizes .exact dc3MergeProg encDC3MergeArgs encDC3MergeState
      DC3MergeSafe (fun _ _ => 0) := by
  have h1 : ∀ x s, 1 ≤ memoryCost (dc3MergeStep x) s := fun x s => by
    unfold dc3MergeStep; dsimp only
    split_ifs <;> rw [memoryCost_bind', memoryCost_read] <;> omega
  have h0 : Realizes .exact dc3MergeProg encDC3MergeArgs encDC3MergeState
      DC3MergeSafe (fun d s => iterationWork dc3MergeStep (fun _ _ => 0) d d.n ⟨0, 0⟩ s) := by
    unfold dc3MergeProg
    realize [dc3MergeStep_realizes]
    exact h
  exact h0.mono_mul 1 fun d s => by
    have := iterationWork_zero_le dc3MergeStep h1 d d.n ⟨0, 0⟩ s
    unfold dc3MergeProg; omega

/-- Exact specification of `dc3MergeProg`: produces `out` with `out.Perm (sa0 ++ sa12Pos)` and
`out.Pairwise (S.drop · < S.drop ·)` in `≤ 9 * d.n` ops. -/
theorem dc3MergeProg_spec {w : ℕ} (d : DC3MergeArgs) {S sa12 : List ℕ} {s₀ : Memory.State}
    (hd : DC3MergeDisjoint d)
    (hS_len : S.length = d.n) (hS_pos : ∀ x ∈ S, 1 ≤ x)
    (hS_mem : Block.HoldsList d.sBase S s₀.mem)
    (hn0 : d.n0 = dc3N0 d.n) (hn12 : d.n12 = dc3N12 d.n) (hn12r : d.n12r = d.n - d.n0)
    (hsa12_perm : sa12.Perm (List.range d.n12))
    (hsa12_sort : sa12.Pairwise
      (fun a b => S.drop (dc3From12 d.n a) < S.drop (dc3From12 d.n b)))
    (hrk : ∀ r (hr : r < sa12.length), s₀.mem (d.rkBase + sa12[r]) = r + 1)
    (hsa0_prop : ∀ p < d.n0, s₀.mem (d.sa0Base + p) < d.n ∧ s₀.mem (d.sa0Base + p) % 3 = 0)
    (hsa12p_prop : ∀ p < d.n12r,
      s₀.mem (d.sa12PosBase + p) < d.n ∧ s₀.mem (d.sa12PosBase + p) % 3 ≠ 0)
    (hsa0_sort : (List.ofFn fun p : Fin d.n0 => s₀.mem (d.sa0Base + p.val)).Pairwise
      (fun a b => S.drop a < S.drop b))
    (hsa12p_sort : (List.ofFn fun p : Fin d.n12r => s₀.mem (d.sa12PosBase + p.val)).Pairwise
      (fun a b => S.drop a < S.drop b))
    (hfr_s : d.sBase + d.n ≤ s₀.frontier) (hfr_r : d.rkBase + d.n12 ≤ s₀.frontier)
    (hfr_0 : d.sa0Base + d.n0 ≤ s₀.frontier) (hfr_12p : d.sa12PosBase + d.n12r ≤ s₀.frontier)
    (hfr_o : d.saOutBase + d.n ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_n2 : Fits w (d.n + 2))
    (hfit_s : Fits w (d.sBase + d.n)) (hfit_r : Fits w (d.rkBase + d.n12))
    (hfit_0 : Fits w (d.sa0Base + d.n0)) (hfit_12p : Fits w (d.sa12PosBase + d.n12r))
    (hfit_o : Fits w (d.saOutBase + d.n)) :
    let sa0 := List.ofFn fun p : Fin d.n0 => s₀.mem (d.sa0Base + p.val)
    let sa12p := List.ofFn fun p : Fin d.n12r => s₀.mem (d.sa12PosBase + p.val)
    let s' := (Memory.spec 0).clientState s₀ (dc3MergeProg d)
    DC3MergeSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dc3MergeProg d)) ∧
      memoryCost (dc3MergeProg d) s₀ ≤ 9 * d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.saOutBase ≤ a ∧ a < d.saOutBase + d.n) → s'.mem a = s₀.mem a) ∧
      (List.ofFn fun i : Fin d.n => s'.mem (d.saOutBase + i.val)).Perm (sa0 ++ sa12p) ∧
      (List.ofFn fun i : Fin d.n => s'.mem (d.saOutBase + i.val)).Pairwise
        (fun a b => S.drop a < S.drop b) := by
  let sa0 := List.ofFn fun p : Fin d.n0 => s₀.mem (d.sa0Base + p.val)
  let sa12p := List.ofFn fun p : Fin d.n12r => s₀.mem (d.sa12PosBase + p.val)
  have hn0_le : d.n0 ≤ d.n := by rw [hn0]; rw [dc3N0_val]; omega
  have hsum_n : d.n0 + d.n12r = d.n := by omega
  have hfit1 : Fits w 1 := hfit3.of_le (by omega)
  let Inv : ℕ → DC3MergeState → Memory.State → Prop := fun m st s =>
    st.p0 ≤ d.n0 ∧ st.p12 ≤ d.n12r ∧ st.p0 + st.p12 = m ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.saOutBase ≤ a ∧ a < d.saOutBase + d.n) → s.mem a = s₀.mem a) ∧
    ((List.ofFn fun t : Fin m => s.mem (d.saOutBase + t.val)) ++
        sa0.drop st.p0 ++ sa12p.drop st.p12).Perm (sa0 ++ sa12p) ∧
    (List.ofFn fun t : Fin m => s.mem (d.saOutBase + t.val)).Pairwise
      (fun a b => S.drop a < S.drop b) ∧
    (∀ t < m, ∀ x ∈ sa0.drop st.p0 ++ sa12p.drop st.p12,
      S.drop (s.mem (d.saOutBase + t)) < S.drop x)
  have hdrop_cons0 : ∀ p (hp : p < d.n0),
      sa0.drop p = s₀.mem (d.sa0Base + p) :: sa0.drop (p + 1) := fun p hp => by
    rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hp)]
    dsimp only [sa0]; rw [List.getElem_ofFn]
  have hdrop_cons12 : ∀ p (hp : p < d.n12r),
      sa12p.drop p = s₀.mem (d.sa12PosBase + p) :: sa12p.drop (p + 1) := fun p hp => by
    rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hp)]
    dsimp only [sa12p]; rw [List.getElem_ofFn]
  have hdrop_lt0 : ∀ p (hp : p < d.n0), ∀ y ∈ sa0.drop (p + 1),
      S.drop (s₀.mem (d.sa0Base + p)) < S.drop y := fun p hp y hy => by
    have hpw : (sa0.drop p).Pairwise (fun a b => S.drop a < S.drop b) := hsa0_sort.drop
    rw [hdrop_cons0 p hp, List.pairwise_cons] at hpw
    exact hpw.1 y hy
  have hdrop_lt12 : ∀ p (hp : p < d.n12r), ∀ y ∈ sa12p.drop (p + 1),
      S.drop (s₀.mem (d.sa12PosBase + p)) < S.drop y := fun p hp y hy => by
    have hpw : (sa12p.drop p).Pairwise (fun a b => S.drop a < S.drop b) := hsa12p_sort.drop
    rw [hdrop_cons12 p hp, List.pairwise_cons] at hpw
    exact hpw.1 y hy
  have hofFn_append : ∀ (m : ℕ) (s : Memory.State) (v : ℕ),
      (List.ofFn fun t : Fin (m + 1) =>
        (Function.update s.mem (d.saOutBase + m) v) (d.saOutBase + t.val)) =
      (List.ofFn fun t : Fin m => s.mem (d.saOutBase + t.val)) ++ [v] := by
    intro m s v
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    rw [List.length_ofFn] at hi₁
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with hlt | hte
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      dsimp only
      exact Function.update_of_ne (by omega) _ _
    · subst hte
      rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
      simp
  obtain ⟨hsafe, hv, hmc, hfr_end, hmod, hp0_e, hp12_e, hsum_e, _, _, hperm_e, hpw_e, _⟩ :=
    iterate_spec dc3MergeStep DC3MergeStepSafe w d 9 d.n Inv
      (fun a => d.saOutBase ≤ a ∧ a < d.saOutBase + d.n)
      (fun m hm st s ⟨hp0, hp12, hsum, hsfr, hfr0, hperm_s, hpw_s, hlt_s⟩ => by
        by_cases h0eq : st.p0 = d.n0
        · have hp12_lt : st.p12 < d.n12r := by omega
          have hjm : s.mem (d.sa12PosBase + st.p12) = s₀.mem (d.sa12PosBase + st.p12) :=
            hfr0 _ (by have := hd.a12o; omega)
          have hval_lt : s₀.mem (d.sa12PosBase + st.p12) < d.n := (hsa12p_prop st.p12 hp12_lt).1
          have hst : (Memory.spec 0).clientState s (dc3MergeStep (d, st)) =
              ⟨Function.update s.mem (d.saOutBase + m) (s₀.mem (d.sa12PosBase + st.p12)),
                s.frontier⟩ := by
            unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_left h0eq, clientState_bind_read,
              hjm, clientState_bind_write, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (dc3MergeStep (d, st)) =
              ⟨st.p0, st.p12 + 1⟩ := by
            unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_left h0eq, clientResult_bind_read,
              hjm, clientResult_bind_write, clientResult_pure]
          have hdrop0_nil : sa0.drop st.p0 = [] :=
            List.drop_of_length_le (by rw [List.length_ofFn]; omega)
          refine ⟨⟨hfit_o.of_le (by dsimp only; omega), hfit_o.of_le (by dsimp only; omega),
              fun _ => ⟨hfit_12p.of_le (by dsimp only; omega),
                hfit_12p.of_le (by dsimp only; omega)⟩,
              fun hne => absurd h0eq hne, fun hne => absurd h0eq hne⟩,
            by unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_left h0eq]
               refine validHistory_read_bind (by omega) ?_
               rw [hjm]
               exact validHistory_write_bind (by omega) (hfit_n2.of_le (by omega))
                 (validHistory_pure w _ _),
            by unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_left h0eq]
               rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                 memoryCost_bind', memoryCost_write, memoryCost_pure]; omega,
            by rw [hst],
            fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
            ⟨by rw [hres]; exact hp0, by rw [hres]; dsimp only; omega,
              by rw [hres]; dsimp only; omega, by rw [hst]; exact hsfr,
              fun a ha => by
                rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
              by rw [hst, hres]; dsimp only; rw [hofFn_append, hdrop0_nil, List.append_nil]
                 rw [hdrop0_nil, List.append_nil, hdrop_cons12 st.p12 hp12_lt] at hperm_s
                 simpa [List.append_assoc] using hperm_s,
              by rw [hst]; dsimp only; rw [hofFn_append, List.pairwise_append]
                 refine ⟨hpw_s, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
                 obtain ⟨⟨t, ht⟩, rfl⟩ := List.mem_ofFn.mp ha
                 rw [List.mem_singleton.mp hb]
                 exact hlt_s t ht _ (List.mem_append_right _
                   (by rw [hdrop_cons12 st.p12 hp12_lt]; exact List.mem_cons_self)),
              fun t ht x hx => by
                rw [hres] at hx; rw [hst]; dsimp only at hx ⊢
                rw [hdrop0_nil, List.nil_append] at hx
                rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt_t | rfl
                · rw [Function.update_of_ne (by omega)]
                  exact hlt_s t hlt_t x (List.mem_append_right _
                    (by rw [hdrop_cons12 st.p12 hp12_lt]; exact List.mem_cons_of_mem _ hx))
                · rw [Function.update_self]; exact hdrop_lt12 st.p12 hp12_lt x hx⟩⟩
        · by_cases h12eq : st.p12 = d.n12r
          · have hp0_lt : st.p0 < d.n0 := by omega
            have him : s.mem (d.sa0Base + st.p0) = s₀.mem (d.sa0Base + st.p0) :=
              hfr0 _ (by have := hd.a0o; omega)
            have hval_lt : s₀.mem (d.sa0Base + st.p0) < d.n := (hsa0_prop st.p0 hp0_lt).1
            have hst : (Memory.spec 0).clientState s (dc3MergeStep (d, st)) =
                ⟨Function.update s.mem (d.saOutBase + m) (s₀.mem (d.sa0Base + st.p0)),
                  s.frontier⟩ := by
              unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_right h0eq, ite_eq_left h12eq,
                clientState_bind_read, him, clientState_bind_write, clientState_pure]
            have hres : (Memory.spec 0).clientResult s (dc3MergeStep (d, st)) =
                ⟨st.p0 + 1, st.p12⟩ := by
              unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_right h0eq, ite_eq_left h12eq,
                clientResult_bind_read, him, clientResult_bind_write, clientResult_pure]
            have hdrop12_nil : sa12p.drop st.p12 = [] :=
              List.drop_of_length_le (by rw [List.length_ofFn]; omega)
            refine ⟨⟨hfit_o.of_le (by dsimp only; omega), hfit_o.of_le (by dsimp only; omega),
                fun h => absurd h h0eq,
                fun _ _ => ⟨hfit_0.of_le (by dsimp only; omega),
                  hfit_0.of_le (by dsimp only; omega)⟩,
                fun _ hne => absurd h12eq hne⟩,
              by unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_right h0eq, ite_eq_left h12eq]
                 refine validHistory_read_bind (by omega) ?_
                 rw [him]
                 exact validHistory_write_bind (by omega) (hfit_n2.of_le (by omega))
                   (validHistory_pure w _ _),
              by unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_right h0eq, ite_eq_left h12eq]
                 rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                   memoryCost_bind', memoryCost_write, memoryCost_pure]; omega,
              by rw [hst],
              fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
              ⟨by rw [hres]; dsimp only; omega, by rw [hres]; exact hp12,
                by rw [hres]; dsimp only; omega, by rw [hst]; exact hsfr,
                fun a ha => by
                  rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
                by rw [hst, hres]; dsimp only; rw [hofFn_append, hdrop12_nil, List.append_nil]
                   rw [hdrop12_nil, List.append_nil, hdrop_cons0 st.p0 hp0_lt] at hperm_s
                   simpa [List.append_assoc] using hperm_s,
                by rw [hst]; dsimp only; rw [hofFn_append, List.pairwise_append]
                   refine ⟨hpw_s, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
                   obtain ⟨⟨t, ht⟩, rfl⟩ := List.mem_ofFn.mp ha
                   rw [List.mem_singleton.mp hb]
                   exact hlt_s t ht _ (List.mem_append_left _
                     (by rw [hdrop_cons0 st.p0 hp0_lt]; exact List.mem_cons_self)),
                fun t ht x hx => by
                  rw [hres] at hx; rw [hst]; dsimp only at hx ⊢
                  rw [hdrop12_nil, List.append_nil] at hx
                  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt_t | rfl
                  · rw [Function.update_of_ne (by omega)]
                    exact hlt_s t hlt_t x (List.mem_append_left _
                      (by rw [hdrop_cons0 st.p0 hp0_lt]; exact List.mem_cons_of_mem _ hx))
                  · rw [Function.update_self]; exact hdrop_lt0 st.p0 hp0_lt x hx⟩⟩
          · -- Both queues nonempty: invoke dc3CmpProg
            have hp0_lt : st.p0 < d.n0 := by omega
            have hp12_lt : st.p12 < d.n12r := by omega
            have him : s.mem (d.sa0Base + st.p0) = s₀.mem (d.sa0Base + st.p0) :=
              hfr0 _ (by have := hd.a0o; omega)
            have hjm : s.mem (d.sa12PosBase + st.p12) = s₀.mem (d.sa12PosBase + st.p12) :=
              hfr0 _ (by have := hd.a12o; omega)
            set i := s₀.mem (d.sa0Base + st.p0)
            set j := s₀.mem (d.sa12PosBase + st.p12)
            obtain ⟨hi_lt, hi_mod⟩ := hsa0_prop st.p0 hp0_lt
            obtain ⟨hj_lt, hj_mod⟩ := hsa12p_prop st.p12 hp12_lt
            have hSm : Block.HoldsList d.sBase S s.mem :=
              hS_mem.frame fun a ha1 ha2 => hfr0 a (by rw [hS_len] at ha2; have := hd.so; omega)
            have hrk_s : ∀ r (hr : r < sa12.length), s.mem (d.rkBase + sa12[r]) = r + 1 := by
              intro r hr
              have hlt_sa : sa12[r] < d.n12 :=
                List.mem_range.mp (hsa12_perm.mem_iff.mp (List.getElem_mem hr))
              rw [hfr0 _ (by have := hd.ro; omega)]
              exact hrk r hr
            let d_cmp : DC3CmpArgs := ⟨d.sBase, d.rkBase, d.n, d.n0, d.n12, i, j⟩
            obtain ⟨hcmp_sf, hcmp_v, hcmp_mc, hcmp_st, hcmp_res⟩ :=
              dc3CmpProg_spec (w := w) d_cmp hS_len hS_pos hSm hn0 hn12 hsa12_perm hsa12_sort
                hrk_s hi_lt hj_lt hi_mod hj_mod (by dsimp only [d_cmp]; omega)
                (by dsimp only [d_cmp]; omega) hfit3 hfit_n2 hfit_s hfit_r
            dsimp only [d_cmp] at hcmp_sf hcmp_v hcmp_mc hcmp_st hcmp_res
            set c := (Memory.spec 0).clientResult s
              (dc3CmpProg ⟨d.sBase, d.rkBase, d.n, d.n0, d.n12, i, j⟩) with hc_def
            have hsafe_s : DC3MergeStepSafe w (d, st) s :=
              ⟨hfit_o.of_le (by dsimp only; omega), hfit_o.of_le (by dsimp only; omega),
                fun h => absurd h h0eq, fun _ h => absurd h h12eq,
                fun _ _ => ⟨hfit_0.of_le (by dsimp only; omega),
                  hfit_12p.of_le (by dsimp only; omega),
                  by dsimp only; rw [him, hjm]; exact hcmp_sf, hfit1,
                  hfit_0.of_le (by dsimp only; omega), hfit_12p.of_le (by dsimp only; omega)⟩⟩
            have hmc_s : memoryCost (dc3MergeStep (d, st)) s ≤ 9 := by
              unfold dc3MergeStep; dsimp only
              rw [hsum, ite_eq_right h0eq, ite_eq_right h12eq, memoryCost_bind', memoryCost_read,
                clientResult_read, clientState_read, him, memoryCost_bind', memoryCost_read,
                clientResult_read, clientState_read, hjm, memoryCost_bind', hcmp_st, ← hc_def,
                memoryCost_ite]
              split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure] <;> omega
            have hv_s : (Memory.spec w).ValidHistory s
                ((Memory.spec w).clientHistory s (dc3MergeStep (d, st))) := by
              unfold dc3MergeStep; dsimp only; rw [hsum, ite_eq_right h0eq, ite_eq_right h12eq]
              refine validHistory_read_bind (by omega) ?_
              rw [him]
              refine validHistory_read_bind (by omega) ?_
              rw [hjm]
              refine validHistory_bind_step hcmp_v ?_
              rw [hcmp_st, ← hc_def]
              exact validHistory_ite
                (fun _ => validHistory_write_bind (by omega) (hfit_n2.of_le (by omega))
                  (validHistory_pure w _ _))
                (fun _ => validHistory_write_bind (by omega) (hfit_n2.of_le (by omega))
                  (validHistory_pure w _ _))
            by_cases hc1 : c = 1
            · have hij : S.drop i < S.drop j := hcmp_res.mp hc1
              have hst : (Memory.spec 0).clientState s (dc3MergeStep (d, st)) =
                  ⟨Function.update s.mem (d.saOutBase + m) i, s.frontier⟩ := by
                unfold dc3MergeStep; dsimp only
                rw [hsum, ite_eq_right h0eq, ite_eq_right h12eq, clientState_bind_read, him,
                  clientState_bind_read, hjm, clientState_bind, hcmp_st, ← hc_def,
                  ite_eq_left hc1, clientState_bind_write, clientState_pure]
              have hres : (Memory.spec 0).clientResult s (dc3MergeStep (d, st)) =
                  ⟨st.p0 + 1, st.p12⟩ := by
                unfold dc3MergeStep; dsimp only
                rw [hsum, ite_eq_right h0eq, ite_eq_right h12eq, clientResult_bind_read, him,
                  clientResult_bind_read, hjm, clientResult_bind, hcmp_st, ← hc_def,
                  ite_eq_left hc1, clientResult_bind_write, clientResult_pure]
              refine ⟨hsafe_s, hv_s, hmc_s, by rw [hst],
                fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
                ⟨by rw [hres]; dsimp only; omega, by rw [hres]; exact hp12,
                  by rw [hres]; dsimp only; omega, by rw [hst]; exact hsfr,
                  fun a ha => by
                    rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
                  by rw [hst, hres]; dsimp only; rw [hofFn_append]
                     rw [hdrop_cons0 st.p0 hp0_lt] at hperm_s
                     simpa [List.append_assoc, i] using hperm_s,
                  by rw [hst]; dsimp only; rw [hofFn_append, List.pairwise_append]
                     refine ⟨hpw_s, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
                     obtain ⟨⟨t, ht⟩, rfl⟩ := List.mem_ofFn.mp ha
                     rw [List.mem_singleton.mp hb]
                     exact hlt_s t ht _ (List.mem_append_left _
                       (by rw [hdrop_cons0 st.p0 hp0_lt]; exact List.mem_cons_self)),
                  fun t ht x hx => by
                    rw [hres] at hx; rw [hst]; dsimp only at hx ⊢
                    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt_t | rfl
                    · rw [Function.update_of_ne (by omega)]
                      refine hlt_s t hlt_t x ?_
                      rcases List.mem_append.mp hx with hx0 | hx12
                      · exact List.mem_append_left _
                          (by rw [hdrop_cons0 st.p0 hp0_lt]; exact List.mem_cons_of_mem _ hx0)
                      · exact List.mem_append_right _ hx12
                    · rw [Function.update_self]
                      rcases List.mem_append.mp hx with hx0 | hx12
                      · exact hdrop_lt0 st.p0 hp0_lt x hx0
                      · rw [hdrop_cons12 st.p12 hp12_lt] at hx12
                        rcases List.mem_cons.mp hx12 with rfl | hx12'
                        · exact hij
                        · exact lt_trans hij (hdrop_lt12 st.p12 hp12_lt x hx12')⟩⟩
            · have hji : S.drop j < S.drop i := by
                have hnot : ¬ S.drop i < S.drop j := fun h => hc1 (hcmp_res.mpr h)
                rcases lt_trichotomy (S.drop i) (S.drop j) with h | heq | h
                · exact absurd h hnot
                · have hlen := congrArg List.length heq
                  simp only [List.length_drop] at hlen; omega
                · exact h
              have hst : (Memory.spec 0).clientState s (dc3MergeStep (d, st)) =
                  ⟨Function.update s.mem (d.saOutBase + m) j, s.frontier⟩ := by
                unfold dc3MergeStep; dsimp only
                rw [hsum, ite_eq_right h0eq, ite_eq_right h12eq, clientState_bind_read, him,
                  clientState_bind_read, hjm, clientState_bind, hcmp_st, ← hc_def,
                  ite_eq_right hc1, clientState_bind_write, clientState_pure]
              have hres : (Memory.spec 0).clientResult s (dc3MergeStep (d, st)) =
                  ⟨st.p0, st.p12 + 1⟩ := by
                unfold dc3MergeStep; dsimp only
                rw [hsum, ite_eq_right h0eq, ite_eq_right h12eq, clientResult_bind_read, him,
                  clientResult_bind_read, hjm, clientResult_bind, hcmp_st, ← hc_def,
                  ite_eq_right hc1, clientResult_bind_write, clientResult_pure]
              refine ⟨hsafe_s, hv_s, hmc_s, by rw [hst],
                fun a ha => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
                ⟨by rw [hres]; exact hp0, by rw [hres]; dsimp only; omega,
                  by rw [hres]; dsimp only; omega, by rw [hst]; exact hsfr,
                  fun a ha => by
                    rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr0 a ha,
                  by rw [hst, hres]; dsimp only; rw [hofFn_append]
                     rw [hdrop_cons12 st.p12 hp12_lt] at hperm_s
                     have hp_swap :
                         ((List.ofFn fun t : Fin m => s.mem (d.saOutBase + t.val)) ++ [j] ++
                           sa0.drop st.p0 ++ sa12p.drop (st.p12 + 1)).Perm
                         ((List.ofFn fun t : Fin m => s.mem (d.saOutBase + t.val)) ++
                           sa0.drop st.p0 ++ (j :: sa12p.drop (st.p12 + 1))) := by
                       have h1 : ([j] ++ sa0.drop st.p0).Perm (sa0.drop st.p0 ++ [j]) :=
                         List.perm_append_comm
                       have h2 := h1.append_left
                         (List.ofFn fun t : Fin m => s.mem (d.saOutBase + t.val))
                       have h3 := h2.append_right (sa12p.drop (st.p12 + 1))
                       simpa [List.append_assoc] using h3
                     exact hp_swap.trans hperm_s,
                  by rw [hst]; dsimp only; rw [hofFn_append, List.pairwise_append]
                     refine ⟨hpw_s, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
                     obtain ⟨⟨t, ht⟩, rfl⟩ := List.mem_ofFn.mp ha
                     rw [List.mem_singleton.mp hb]
                     exact hlt_s t ht _ (List.mem_append_right _
                       (by rw [hdrop_cons12 st.p12 hp12_lt]; exact List.mem_cons_self)),
                  fun t ht x hx => by
                    rw [hres] at hx; rw [hst]; dsimp only at hx ⊢
                    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt_t | rfl
                    · rw [Function.update_of_ne (by omega)]
                      refine hlt_s t hlt_t x ?_
                      rcases List.mem_append.mp hx with hx0 | hx12
                      · exact List.mem_append_left _ hx0
                      · exact List.mem_append_right _
                          (by rw [hdrop_cons12 st.p12 hp12_lt]; exact List.mem_cons_of_mem _ hx12)
                    · rw [Function.update_self]
                      rcases List.mem_append.mp hx with hx0 | hx12
                      · rw [hdrop_cons0 st.p0 hp0_lt] at hx0
                        rcases List.mem_cons.mp hx0 with rfl | hx0'
                        · exact hji
                        · exact lt_trans hji (hdrop_lt0 st.p0 hp0_lt x hx0')
                      · exact hdrop_lt12 st.p12 hp12_lt x hx12⟩⟩)
      ⟨0, 0⟩ s₀
      ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl, fun _ _ => rfl,
        by simp, List.Pairwise.nil, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hdrop0_e : sa0.drop ((Memory.spec 0).clientResult s₀ (iterate dc3MergeStep d d.n ⟨0,
    0⟩)).p0 = [] :=
    List.drop_of_length_le (by rw [List.length_ofFn]; omega)
  have hdrop12_e : sa12p.drop ((Memory.spec 0).clientResult s₀ (iterate dc3MergeStep d d.n ⟨0,
    0⟩)).p12 = [] :=
    List.drop_of_length_le (by rw [List.length_ofFn]; omega)
  rw [hdrop0_e, hdrop12_e, List.append_nil, List.append_nil] at hperm_e
  exact ⟨hsafe, hv, by unfold dc3MergeProg; omega, hfr_end, hmod, hperm_e, hpw_e⟩

/-! ### 6. Complete single-level upward combine (`dc3CombineLevelProg`) -/

/-- Arguments for one complete upward DC3 merge level `dc3CombineLevelProg`. -/
structure DC3CombineArgs where
  /-- Input string `sBase[0..n)`. -/
  sBase : ℕ
  /-- Input `sa12Base[0..dc3N12 n)`. -/
  sa12Base : ℕ
  /-- Output suffix array `saOutBase[0..n)`. -/
  saOutBase : ℕ
  /-- Scratch `rkBuf[0..dc3N12 n)`. -/
  rkBuf : ℕ
  /-- Scratch `sa0Buf[0..dc3N0 n)` (used as `idxA` for `B₀` sort). -/
  sa0Buf : ℕ
  /-- Scratch `idxB[0..dc3N0 n)`. -/
  idxB : ℕ
  /-- Scratch `keyBuf[0..dc3N0 n)`. -/
  keyBuf : ℕ
  /-- Scratch `cntBuf[0..K+1)`. -/
  cntBuf : ℕ
  /-- Scratch `sa12PosBuf[0..n - dc3N0 n)`. -/
  sa12PosBuf : ℕ
  /-- String length `n`. -/
  n : ℕ
  /-- Alphabet upper bound `K`. -/
  K : ℕ

/-- Word encoding for `DC3CombineArgs`. -/
word_enc_structure encDC3CombineArgs : DC3CombineArgs where
  sBase : wordWords, sa12Base : wordWords, saOutBase : wordWords, rkBuf : wordWords,
  sa0Buf : wordWords, idxB : wordWords, keyBuf : wordWords, cntBuf : wordWords,
  sa12PosBuf : wordWords, n : wordWords, K : wordWords

instance : WordEncoding DC3CombineArgs := ⟨11, encDC3CombineArgs⟩

/-- Disjointness bundle for `dc3CombineLevelProg`. -/
structure DC3CombineDisjoint (d : DC3CombineArgs) : Prop where
  /-- Disjointness for `dc3RadixPassProg` sorting `sa0Buf` (`B₀`). -/
  pass : DC3PassDisjoint
    ⟨d.sBase, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf, d.n, dc3N0 d.n, d.K, 0⟩
  /-- Disjointness for `dc3MergeProg`. -/
  merge : DC3MergeDisjoint
    ⟨d.sBase, d.rkBuf, d.sa0Buf, d.sa12PosBuf, d.saOutBase, d.n, dc3N0 d.n, dc3N12 d.n,
      d.n - dc3N0 d.n⟩
  /-- `sBase` disjoint from `rkBuf`. -/
  sr : d.sBase + d.n ≤ d.rkBuf ∨ d.rkBuf + dc3N12 d.n ≤ d.sBase
  /-- `sBase` disjoint from `sa12PosBuf`. -/
  sp : d.sBase + d.n ≤ d.sa12PosBuf ∨ d.sa12PosBuf + (d.n - dc3N0 d.n) ≤ d.sBase
  /-- `sa12Base` disjoint from `rkBuf`. -/
  a12r : d.sa12Base + dc3N12 d.n ≤ d.rkBuf ∨ d.rkBuf + dc3N12 d.n ≤ d.sa12Base
  /-- `sa12Base` disjoint from `sa0Buf`. -/
  a12a0 : d.sa12Base + dc3N12 d.n ≤ d.sa0Buf ∨ d.sa0Buf + dc3N0 d.n ≤ d.sa12Base
  /-- `sa12Base` disjoint from `idxB`. -/
  a12b : d.sa12Base + dc3N12 d.n ≤ d.idxB ∨ d.idxB + dc3N0 d.n ≤ d.sa12Base
  /-- `sa12Base` disjoint from `keyBuf`. -/
  a12k : d.sa12Base + dc3N12 d.n ≤ d.keyBuf ∨ d.keyBuf + dc3N0 d.n ≤ d.sa12Base
  /-- `sa12Base` disjoint from `cntBuf`. -/
  a12c : d.sa12Base + dc3N12 d.n ≤ d.cntBuf ∨ d.cntBuf + (d.K + 1) ≤ d.sa12Base
  /-- `sa12Base` disjoint from `sa12PosBuf`. -/
  a12p : d.sa12Base + dc3N12 d.n ≤ d.sa12PosBuf ∨ d.sa12PosBuf + (d.n - dc3N0 d.n) ≤ d.sa12Base
  /-- `rkBuf` disjoint from `sa0Buf`. -/
  ra0 : d.rkBuf + dc3N12 d.n ≤ d.sa0Buf ∨ d.sa0Buf + dc3N0 d.n ≤ d.rkBuf
  /-- `rkBuf` disjoint from `idxB`. -/
  rb : d.rkBuf + dc3N12 d.n ≤ d.idxB ∨ d.idxB + dc3N0 d.n ≤ d.rkBuf
  /-- `rkBuf` disjoint from `keyBuf`. -/
  rk : d.rkBuf + dc3N12 d.n ≤ d.keyBuf ∨ d.keyBuf + dc3N0 d.n ≤ d.rkBuf
  /-- `rkBuf` disjoint from `cntBuf`. -/
  rc : d.rkBuf + dc3N12 d.n ≤ d.cntBuf ∨ d.cntBuf + (d.K + 1) ≤ d.rkBuf
  /-- `rkBuf` disjoint from `sa12PosBuf`. -/
  rp : d.rkBuf + dc3N12 d.n ≤ d.sa12PosBuf ∨ d.sa12PosBuf + (d.n - dc3N0 d.n) ≤ d.rkBuf
  /-- `sa0Buf` disjoint from `sa12PosBuf`. -/
  a0p : d.sa0Buf + dc3N0 d.n ≤ d.sa12PosBuf ∨ d.sa12PosBuf + (d.n - dc3N0 d.n) ≤ d.sa0Buf

/-- Single-level DC3 upward merge: computes `rk12`, sorts `B₀`, filters `B₁₂`, and merges into
`saOutBase[0..d.n)`. -/
def dc3CombineLevelProg (d : DC3CombineArgs) : Memory.Prog Unit := do
  let n0 := (d.n + 2) / 3
  let n12 := n0 + d.n / 3
  let n12r := d.n - n0
  let _ ← invRank12Prog ⟨d.sa12Base, d.rkBuf, n12⟩
  let _ ← collectB0Prog ⟨d.sa12Base, d.sa0Buf, n0, n12⟩
  let _ ← dc3RadixPassProg ⟨d.sBase, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf, d.n, n0, d.K, 0⟩
  let _ ← collectSa12PosProg ⟨d.sa12Base, d.sa12PosBuf, d.n⟩
  let _ ← dc3MergeProg ⟨d.sBase, d.rkBuf, d.sa0Buf, d.sa12PosBuf, d.saOutBase, d.n, n0, n12, n12r⟩
  pure ()

/-- Word-width safety predicate for `dc3CombineLevelProg`. -/
def DC3CombineSafe (w : ℕ) (d : DC3CombineArgs) (s₀ : Memory.State) : Prop :=
  let n0 := (d.n + 2) / 3
  let n12 := n0 + d.n / 3
  let n12r := d.n - n0
  let s₁ := (Memory.spec 0).clientState s₀ (invRank12Prog ⟨d.sa12Base, d.rkBuf, n12⟩)
  let s₂ := (Memory.spec 0).clientState s₁ (collectB0Prog ⟨d.sa12Base, d.sa0Buf, n0, n12⟩)
  let s₃ := (Memory.spec 0).clientState s₂
    (dc3RadixPassProg ⟨d.sBase, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf, d.n, n0, d.K, 0⟩)
  let s₄ := (Memory.spec 0).clientState s₃ (collectSa12PosProg ⟨d.sa12Base, d.sa12PosBuf, d.n⟩)
  Fits w 3 ∧ Fits w (d.n + 2) ∧ Fits w n12 ∧
    InvRank12Safe w ⟨d.sa12Base, d.rkBuf, n12⟩ s₀ ∧
    CollectB0Safe w ⟨d.sa12Base, d.sa0Buf, n0, n12⟩ s₁ ∧
    DC3RadixPassSafe w ⟨d.sBase, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf, d.n, n0, d.K, 0⟩ s₂ ∧
    CollectSa12Safe w ⟨d.sa12Base, d.sa12PosBuf, d.n⟩ s₃ ∧
    DC3MergeSafe w ⟨d.sBase, d.rkBuf, d.sa0Buf, d.sa12PosBuf, d.saOutBase, d.n, n0, n12, n12r⟩ s₄

/-- `realize` certificate for `dc3CombineLevelProg`. -/
theorem dc3CombineLevelProg_realizes :
    Realizes .exact dc3CombineLevelProg encDC3CombineArgs unitWords
      DC3CombineSafe (fun _ _ => 0) := by
  unfold dc3CombineLevelProg
  realize [invRank12Prog_realizes, collectB0Prog_realizes, dc3RadixPassProg_realizes,
    collectSa12PosProg_realizes, dc3MergeProg_realizes]
  all_goals
    rcases h with ⟨h3, hn2, hn12, h1, h2, h3p, h4, h5⟩
    first
    | decide
    | exact h3 | exact hn2 | exact hn12
    | exact h1 | exact h2 | exact h3p | exact h4 | exact h5
    | omega

/-- Exact specification of `dc3CombineLevelProg`: given sorted `sa12` of the sample positions
of a positive string `S` with entries in `[1, K]`, writes `sa` to `saOutBase[0..n)` satisfying
`IsSuffixArray S sa` in `≤ 27 * d.n + 3 * d.K + 4` memory operations. -/
theorem dc3CombineLevelProg_spec {w : ℕ} (d : DC3CombineArgs) {S : List ℕ} {s₀ : Memory.State}
    (hd : DC3CombineDisjoint d)
    (hS_len : S.length = d.n) (hS_pos : ∀ x ∈ S, 1 ≤ x) (hS_K : ∀ x ∈ S, x ≤ d.K)
    (hS_mem : Block.HoldsList d.sBase S s₀.mem)
    (hsa12_perm : (List.ofFn fun r : Fin (dc3N12 d.n) => s₀.mem (d.sa12Base + r.val)).Perm
      (List.range (dc3N12 d.n)))
    (hsa12_sort : (List.ofFn fun r : Fin (dc3N12 d.n) => s₀.mem (d.sa12Base + r.val)).Pairwise
      (fun a b => S.drop (dc3From12 d.n a) < S.drop (dc3From12 d.n b)))
    (hfr_s : d.sBase + d.n ≤ s₀.frontier)
    (hfr_12 : d.sa12Base + dc3N12 d.n ≤ s₀.frontier)
    (hfr_o : d.saOutBase + d.n ≤ s₀.frontier)
    (hfr_r : d.rkBuf + dc3N12 d.n ≤ s₀.frontier)
    (hfr_a0 : d.sa0Buf + dc3N0 d.n ≤ s₀.frontier)
    (hfr_b : d.idxB + dc3N0 d.n ≤ s₀.frontier)
    (hfr_k : d.keyBuf + dc3N0 d.n ≤ s₀.frontier)
    (hfr_c : d.cntBuf + (d.K + 1) ≤ s₀.frontier)
    (hfr_p : d.sa12PosBuf + (d.n - dc3N0 d.n) ≤ s₀.frontier)
    (hfit3 : Fits w 3) (hfit_3n0 : Fits w (3 * dc3N0 d.n + 2))
    (hfit_s : Fits w (d.sBase + d.n))
    (hfit_12 : Fits w (d.sa12Base + dc3N12 d.n))
    (hfit_o : Fits w (d.saOutBase + d.n))
    (hfit_r : Fits w (d.rkBuf + dc3N12 d.n))
    (hfit_a0 : Fits w (d.sa0Buf + dc3N0 d.n))
    (hfit_b : Fits w (d.idxB + dc3N0 d.n))
    (hfit_k : Fits w (d.keyBuf + dc3N0 d.n))
    (hfit_c : Fits w (d.cntBuf + (d.K + 1)))
    (hfit_p : Fits w (d.sa12PosBuf + (d.n - dc3N0 d.n))) :
    let s' := (Memory.spec 0).clientState s₀ (dc3CombineLevelProg d)
    DC3CombineSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (dc3CombineLevelProg d)) ∧
      memoryCost (dc3CombineLevelProg d) s₀ ≤ 27 * d.n + 3 * d.K + 4 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.saOutBase ≤ a ∧ a < d.saOutBase + d.n) →
        ¬(d.rkBuf ≤ a ∧ a < d.rkBuf + dc3N12 d.n) →
        ¬(d.sa0Buf ≤ a ∧ a < d.sa0Buf + dc3N0 d.n) →
        ¬(d.idxB ≤ a ∧ a < d.idxB + dc3N0 d.n) →
        ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + dc3N0 d.n) →
        ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + (d.K + 1)) →
        ¬(d.sa12PosBuf ≤ a ∧ a < d.sa12PosBuf + (d.n - dc3N0 d.n)) → s'.mem a = s₀.mem a) ∧
      IsSuffixArray S (List.ofFn fun i : Fin d.n => s'.mem (d.saOutBase + i.val)) := by
  let n0 := dc3N0 d.n
  let n12 := dc3N12 d.n
  let n12r := d.n - n0
  have hn0_eq : (d.n + 2) / 3 = n0 := rfl
  have hn12_eq : n0 + d.n / 3 = n12 := rfl
  have hn0_le_n : n0 ≤ d.n := by dsimp only [n0]; rw [dc3N0_val]; omega
  have hn12_le_n : n12 ≤ d.n := by dsimp only [n12]; rw [dc3N12_val, dc3N0_val, dc3N2_val]; omega
  have hfit_n2 : Fits w (d.n + 2) := hfit_3n0.of_le (by rw [dc3N0_val]; omega)
  have hfit_n12 : Fits w n12 := hfit_12.of_le (by omega)
  let sa12 := List.ofFn fun r : Fin n12 => s₀.mem (d.sa12Base + r.val)
  -- Step 1: invRank12Prog
  let d1 : InvRank12Args := ⟨d.sa12Base, d.rkBuf, n12⟩
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hrk1⟩ :=
    invRank12Prog_spec (w := w) d1 hd.a12r hfr_12 hfr_r hfit_12 hfit_r hsa12_perm
  dsimp only [d1] at hsf1 hv1 hmc1 hfr1 hmod1 hrk1
  set s₁ := (Memory.spec 0).clientState s₀ (invRank12Prog ⟨d.sa12Base, d.rkBuf, n12⟩) with hs₁_def
  have hsa12_eq1 : ∀ r < n12, s₁.mem (d.sa12Base + r) = s₀.mem (d.sa12Base + r) :=
    fun r hr => hmod1 _ (by have := hd.a12r; omega)
  have hperm1 : (List.ofFn fun r : Fin n12 => s₁.mem (d.sa12Base +
    r.val)).Perm (List.range n12) := by
    have heq : (List.ofFn fun r : Fin n12 => s₁.mem (d.sa12Base + r.val)) = sa12 := by
      refine List.ext_getElem (by simp [sa12]) fun r hr _ => ?_
      rw [List.length_ofFn] at hr; simp [sa12, hsa12_eq1 r hr]
    rw [heq]; exact hsa12_perm
  -- Step 2: collectB0Prog
  let d2 : CollectB0Args := ⟨d.sa12Base, d.sa0Buf, n0, n12⟩
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hb0_list⟩ :=
    collectB0Prog_spec (w := w) d2 (by dsimp only [d2, n0, n12]; rw [dc3N12_val]; omega) hd.a12a0
      (by dsimp only [d2]; omega) (by dsimp only [d2]; omega)
      hfit3 (hfit_3n0.of_le (by dsimp only [d2, n0]; omega)) hfit_12 hfit_a0 hperm1
  dsimp only [d2] at hsf2 hv2 hmc2 hfr2 hmod2 hb0_list
  set s₂ := (Memory.spec 0).clientState s₁
    (collectB0Prog ⟨d.sa12Base, d.sa0Buf, n0, n12⟩) with hs₂_def
  have hb0_eq_sa12 : (List.ofFn fun i : Fin n0 => s₂.mem (d.sa0Buf + i.val)) =
      (sa12.filter (fun j => decide (j < n0))).map (fun j => 3 * j) := by
    rw [hb0_list]
    congr 2
    refine List.ext_getElem (by simp [sa12]) fun r hr _ => ?_
    rw [List.length_ofFn] at hr; simp [sa12, hsa12_eq1 r hr]
  have hb0_perm : (List.ofFn fun i : Fin n0 => s₂.mem (d.sa0Buf + i.val)).Perm
      ((List.range n0).map (fun j => 3 * j)) := by
    rw [hb0_eq_sa12]
    have hf : (sa12.filter (fun j => decide (j < n0))).Perm (List.range n0) := by
      have h1 := hsa12_perm.filter (fun j => decide (j < n0))
      have h2 : (List.range n12).filter (fun j => decide (j < n0)) = List.range n0 := by
        have hsp : List.range n12 =
            List.range n0 ++ (List.range (n12 - n0)).map (fun t => n0 + t) := by
          refine List.ext_getElem
            (by simp only [List.length_range, List.length_append, List.length_map]
                dsimp only [n0, n12]; rw [dc3N12_val]; omega) fun k hk _ => ?_
          simp only [List.getElem_range]
          by_cases hk0 : k < n0
          · rw [List.getElem_append_left (by simp [hk0])]; simp
          · rw [List.getElem_append_right (by simp; omega)]; simp; omega
        rw [hsp, List.filter_append,
          List.filter_eq_self.mpr (fun x hx => decide_eq_true (List.mem_range.mp hx)),
          List.filter_eq_nil_iff.mpr (fun x hx => by
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; simp),
          List.append_nil]
      exact h2 ▸ h1
    exact hf.map _
  have hb0_pw : (List.ofFn fun i : Fin n0 => s₂.mem (d.sa0Buf + i.val)).Pairwise
      (fun a b => S.drop (a + 1) < S.drop (b + 1)) := by
    rw [hb0_eq_sa12, List.pairwise_map]
    have hf := hsa12_sort.filter (fun j => decide (j < n0))
    rw [List.pairwise_iff_getElem] at hf ⊢
    intro p q hp hq hpq
    have hpa : (sa12.filter (fun j => decide (j < n0)))[p] < n0 :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hp)).2
    have hqb : (sa12.filter (fun j => decide (j < n0)))[q] < n0 :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hq)).2
    have h := hf p q hp hq hpq
    simp only [dc3From12_val] at h
    dsimp only [n0] at hpa hqb
    rw [ite_eq_left hpa, ite_eq_left hqb] at h
    exact h
  -- Step 3: dc3RadixPassProg on B₀ (offset 0)
  have hS2 : Block.HoldsList d.sBase S s₂.mem :=
    hS_mem.frame fun a ha1 ha2 =>
      (hmod2 a (by rw [hS_len] at ha2; have := hd.pass.sa; dsimp only at this; omega)).trans
        (hmod1 a (by rw [hS_len] at ha2; have := hd.sr; omega))
  have hpo2 : ∀ t < n0, Fits w (s₂.mem (d.sa0Buf + t) + 0) := fun t ht => by
    have hm : s₂.mem (d.sa0Buf + t) ∈ (List.range n0).map (fun j => 3 * j) :=
      hb0_perm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨t, ht⟩, rfl⟩)
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hj
    exact hfit_3n0.of_le (by omega)
  let d3 : DC3PassArgs := ⟨d.sBase, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf, d.n, n0, d.K, 0⟩
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, hsa0_perm', hsa0_pw'⟩ :=
    dc3RadixPassProg_spec (w := w) d3 hd.pass hS_len hS2 hS_K
      (by dsimp only [d3]; omega) (by dsimp only [d3]; omega)
      (by dsimp only [d3]; omega) (by dsimp only [d3]; omega)
      (by dsimp only [d3]; omega) hfit_s hfit_a0 hfit_b hfit_k hfit_c hpo2 hb0_pw
  dsimp only [d3] at hsf3 hv3 hmc3 hfr3 hmod3 hsa0_perm' hsa0_pw'
  set s₃ := (Memory.spec 0).clientState s₂
    (dc3RadixPassProg ⟨d.sBase, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf, d.n, n0, d.K, 0⟩) with hs₃_def
  have hsa0_perm : (List.ofFn fun i : Fin n0 => s₃.mem (d.sa0Buf + i.val)).Perm
      ((List.range n0).map (fun j => 3 * j)) := hsa0_perm'.trans hb0_perm
  have hsa0_prop3 : ∀ p < n0, s₃.mem (d.sa0Buf + p) < d.n ∧ s₃.mem (d.sa0Buf + p) % 3 = 0 := by
    intro p hp
    have hm := hsa0_perm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩)
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hj; dsimp only [n0] at hj; rw [dc3N0_val] at hj; rw [← heq]; omega
  have hsa0_sort3 : (List.ofFn fun i : Fin n0 => s₃.mem (d.sa0Buf + i.val)).Pairwise
      (fun a b => S.drop a < S.drop b) := by
    rw [List.pairwise_iff_getElem] at hsa0_pw' ⊢
    intro p q hp hq hpq
    rw [List.length_ofFn] at hp hq
    have h := hsa0_pw' p q (by simp [hp]) (by simp [hq]) hpq
    simp only [List.getElem_ofFn, Nat.add_zero] at h ⊢
    rcases h with hlt | ⟨heq, hnext⟩
    · exact (drop_lt_step).1 hlt
    · exact ((drop_lt_step).2 heq (by rw [hS_len]; exact (hsa0_prop3 p hp).1)
        (by rw [hS_len]; exact (hsa0_prop3 q hq).1)).mpr hnext
  -- Step 4: collectSa12PosProg
  have hsa12_eq3 : ∀ r < n12, s₃.mem (d.sa12Base + r) = s₀.mem (d.sa12Base + r) := fun r hr =>
    (hmod3 _ (by have := hd.a12a0; omega) (by have := hd.a12b; omega)
      (by have := hd.a12k; omega) (by have := hd.a12c; omega)).trans
      ((hmod2 _ (by have := hd.a12a0; omega)).trans (hsa12_eq1 r hr))
  have hperm3 : (List.ofFn fun r : Fin n12 => s₃.mem (d.sa12Base +
    r.val)).Perm (List.range n12) := by
    have heq : (List.ofFn fun r : Fin n12 => s₃.mem (d.sa12Base + r.val)) = sa12 := by
      refine List.ext_getElem (by simp [sa12]) fun r hr _ => ?_
      rw [List.length_ofFn] at hr; simp [sa12, hsa12_eq3 r hr]
    rw [heq]; exact hsa12_perm
  let d4 : CollectSa12Args := ⟨d.sa12Base, d.sa12PosBuf, d.n⟩
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hsa12p_list⟩ :=
    collectSa12PosProg_spec (w := w) d4 hd.a12p
      (by dsimp only [d4]; omega) (by dsimp only [d4]; omega)
      hfit3 hfit_n2 hfit_12 hfit_p hperm3
  dsimp only [d4] at hsf4 hv4 hmc4 hfr4 hmod4 hsa12p_list
  set s₄ := (Memory.spec 0).clientState s₃
    (collectSa12PosProg ⟨d.sa12Base, d.sa12PosBuf, d.n⟩) with hs₄_def
  have hsa12p_eq_sa12 : (List.ofFn fun i : Fin n12r => s₄.mem (d.sa12PosBuf + i.val)) =
      (sa12.map (dc3From12 d.n)).filter (fun i => decide (i < d.n)) := by
    have heq : (List.ofFn fun r : Fin (dc3N12 d.n) => s₃.mem (d.sa12Base + r.val)) = sa12 := by
      refine List.ext_getElem (by simp [sa12]; rfl) fun r hr _ => ?_
      rw [List.length_ofFn] at hr; simp [sa12, hsa12_eq3 r hr]
    rw [hsa12p_list, heq]
  have hsa12p_perm : (List.ofFn fun i : Fin n12r => s₄.mem (d.sa12PosBuf + i.val)).Perm
      ((List.range d.n).filter (fun i => decide (i % 3 ≠ 0))) := by
    rw [hsa12p_eq_sa12]
    have h1 : ((sa12.map (dc3From12 d.n)).filter (fun i => decide (i < d.n))).Perm
        ((dc3SamplePos d.n).filter (fun i => decide (i < d.n))) := by
      have hm : (sa12.map (dc3From12 d.n)).Perm (dc3SamplePos d.n) := by
        rw [← map_dc3From12_range d.n]; exact hsa12_perm.map _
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
      intro x; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, hlt⟩; refine ⟨hlt, ?_⟩
        rcases mem_dc3SamplePos_iff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      · rintro ⟨hlt, hmod⟩; exact ⟨mem_dc3SamplePos_of_lt hlt hmod, hlt⟩
    exact h1.trans h2
  have hsa12p_prop4 : ∀ p < n12r,
      s₄.mem (d.sa12PosBuf + p) < d.n ∧ s₄.mem (d.sa12PosBuf + p) % 3 ≠ 0 := fun p hp => by
    have hm := hsa12p_perm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
    exact hm
  have hsa12p_sort4 : (List.ofFn fun i : Fin n12r => s₄.mem (d.sa12PosBuf + i.val)).Pairwise
      (fun a b => S.drop a < S.drop b) := by
    rw [hsa12p_eq_sa12]
    exact ((List.pairwise_map (R := fun a b => S.drop a < S.drop b)).mpr hsa12_sort).filter _
  -- Step 5: dc3MergeProg
  have hS4 : Block.HoldsList d.sBase S s₄.mem :=
    hS2.frame fun a ha1 ha2 =>
      (hmod4 a (by rw [hS_len] at ha2; have := hd.sp; omega)).trans
        (hmod3 a (by rw [hS_len] at ha2; have := hd.pass.sa; dsimp only at this; omega)
          (by rw [hS_len] at ha2; have := hd.pass.sb; dsimp only at this; omega)
          (by rw [hS_len] at ha2; have := hd.pass.sk; dsimp only at this; omega)
          (by rw [hS_len] at ha2; have := hd.pass.sc; dsimp only at this; omega))
  have hrk4 : ∀ r (hr : r < sa12.length), s₄.mem (d.rkBuf + sa12[r]) = r + 1 := fun r hr => by
    have hr' : r < n12 := by rw [List.length_ofFn] at hr; exact hr
    have hlt_sa : sa12[r] < n12 := List.mem_range.mp (hsa12_perm.mem_iff.mp (List.getElem_mem hr))
    rw [hmod4 _ (by have := hd.rp; omega),
      hmod3 _ (by have := hd.ra0; omega) (by have := hd.rb; omega)
        (by have := hd.rk; omega) (by have := hd.rc; omega),
      hmod2 _ (by have := hd.ra0; omega)]
    have hget : sa12[r] = s₀.mem (d.sa12Base + r) := List.getElem_ofFn _
    rw [hget]; exact hrk1 r hr'
  have hsa0_eq4 : ∀ p < n0, s₄.mem (d.sa0Buf + p) = s₃.mem (d.sa0Buf + p) :=
    fun p hp => hmod4 _ (by have := hd.a0p; omega)
  have hsa0_list4 : (List.ofFn fun i : Fin n0 => s₄.mem (d.sa0Buf + i.val)) =
      (List.ofFn fun i : Fin n0 => s₃.mem (d.sa0Buf + i.val)) := by
    refine List.ext_getElem (by simp) fun p hp _ => ?_
    rw [List.length_ofFn] at hp; simp [hsa0_eq4 p hp]
  let d5 : DC3MergeArgs :=
    ⟨d.sBase, d.rkBuf, d.sa0Buf, d.sa12PosBuf, d.saOutBase, d.n, n0, n12, n12r⟩
  obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, hout_perm, hout_pw⟩ :=
    dc3MergeProg_spec (w := w) d5 hd.merge hS_len hS_pos hS4 rfl rfl rfl hsa12_perm hsa12_sort
      hrk4 (fun p hp => hsa0_eq4 p hp ▸ hsa0_prop3 p hp) hsa12p_prop4
      (hsa0_list4 ▸ hsa0_sort3) hsa12p_sort4
      (by dsimp only [d5]; omega) (by dsimp only [d5]; omega)
      (by dsimp only [d5]; omega) (by dsimp only [d5]; omega) (by dsimp only [d5]; omega)
      hfit3 hfit_n2 hfit_s hfit_r hfit_a0 hfit_p hfit_o
  dsimp only [d5] at hsf5 hv5 hmc5 hfr5 hmod5 hout_perm hout_pw
  set s₅ := (Memory.spec 0).clientState s₄
    (dc3MergeProg ⟨d.sBase, d.rkBuf, d.sa0Buf, d.sa12PosBuf, d.saOutBase, d.n, n0, n12, n12r⟩)
    with hs₅_def
  have hst_all : (Memory.spec 0).clientState s₀ (dc3CombineLevelProg d) = s₅ := by
    unfold dc3CombineLevelProg; dsimp only
    rw [hn0_eq, hn12_eq, clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def,
      clientState_bind, ← hs₃_def, clientState_bind, ← hs₄_def, clientState_bind, ← hs₅_def,
      clientState_pure]
  have hsf_all : DC3CombineSafe w d s₀ := by
    unfold DC3CombineSafe; dsimp only
    rw [hn0_eq, hn12_eq, ← hs₁_def, ← hs₂_def, ← hs₃_def, ← hs₄_def]
    exact ⟨hfit3, hfit_n2, hfit_n12, hsf1, hsf2, hsf3, hsf4, hsf5⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dc3CombineLevelProg d)) := by
    unfold dc3CombineLevelProg; dsimp only; rw [hn0_eq, hn12_eq]
    refine validHistory_bind_step hv1 ?_
    rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_
    rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_
    rw [← hs₃_def]
    refine validHistory_bind_step hv4 ?_
    rw [← hs₄_def]
    refine validHistory_bind_step hv5 ?_
    rw [← hs₅_def]
    exact validHistory_pure w _ _
  have hmc_all : memoryCost (dc3CombineLevelProg d) s₀ ≤ 27 * d.n + 3 * d.K + 4 := by
    unfold dc3CombineLevelProg; dsimp only; rw [hn0_eq, hn12_eq]
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def,
      memoryCost_bind', ← hs₄_def, memoryCost_bind', ← hs₅_def, memoryCost_pure]
    simp only [n0, n12, n12r, dc3N12_val, dc3N0_val, dc3N2_val] at hmc1 hmc2 hmc3 hmc4 hmc5 ⊢
    omega
  clear_value s₁ s₂ s₃ s₄ s₅
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all, hfr5, hfr4, hfr3, hfr2, hfr1], ?_, ?_⟩
  · intro a ho hr ha0 hb hk hc hp
    rw [hst_all]
    exact (hmod5 a ho).trans ((hmod4 a hp).trans
      ((hmod3 a ha0 hb hk hc).trans ((hmod2 a ha0).trans (hmod1 a hr))))
  · rw [hst_all]
    refine ⟨?_, hout_pw⟩
    rw [hS_len]
    have hB0_eq : ((List.range n0).map (fun j => 3 * j)).Perm
        ((List.range d.n).filter (fun i => decide (i % 3 = 0))) := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_range.map fun a b h => by omega)
        (List.nodup_range.filter _)]
      intro x; simp only [List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩; dsimp only [n0] at hj; rw [dc3N0_val] at hj; exact ⟨by omega, by omega⟩
      · rintro ⟨hlt, hmod⟩; dsimp only [n0]; rw [dc3N0_val]; exact ⟨x / 3, by omega, by omega⟩
    have hpart : ((List.range d.n).filter (fun i => decide (i % 3 = 0)) ++
        (List.range d.n).filter (fun i => decide (i % 3 ≠ 0))).Perm (List.range d.n) := by
      have hnod_l : ((List.range d.n).filter (fun i => decide (i % 3 = 0)) ++
          (List.range d.n).filter (fun i => decide (i % 3 ≠ 0))).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_range.filter _, List.nodup_range.filter _, fun a ha b hb hab => ?_⟩
        subst hab; simp only [List.mem_filter, decide_eq_true_eq] at ha hb; exact hb.2 ha.2
      rw [List.perm_ext_iff_of_nodup hnod_l List.nodup_range]
      intro x; simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hm : x % 3 = 0
        · exact Or.inl ⟨h, hm⟩
        · exact Or.inr ⟨h, hm⟩
    exact hout_perm.trans
      ((((hsa0_list4 ▸ hsa0_perm).trans hB0_eq).append hsa12p_perm).trans hpart)

end

end Papers.arxiv_2307_01967
