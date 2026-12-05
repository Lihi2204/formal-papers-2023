module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.DisjointPathGraphPeel
import Mathlib.Tactic.Linarith

/-!
# Augmented `s`–`t` Path Graph Phase B: Single-Path Propagation Invariants (`propagate`)

Proves functional correctness (non-path arc soundness, rightmost shortcut completeness, and
`np - np0 ≤ m`) and exact `3 * (posE - posS) + 11 * m` memory-operation complexity for one path
pass `pgPropPosLoop` of Phase B (`propagate(P_i)`, Lemma 4.10, `main.tex:1022-1036`).

## Main results

* `Papers.arxiv_2303_07290.pgPropPosLoop_spec`: scanning path `P_i` right-to-left emits only
  valid non-path arcs of `augmentedPathGraph G P`, retains a rightmost shortcut `(u, v')` (`kv ≤
  kv'`) for every `(u, v) ∈ (augmentedPathGraph G P).nonPathArcs` with `v = (P i)[kv]`, increments
  `npCount` by at most `m`, and takes at most `3 * (P i).length + 11 * m` memory operations.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Static Phase A Output Snapshot & Helper Bounds -/

/-- Read-only snapshot of Phase A outputs needed throughout Phase B (`propagate`). -/
structure PGPhaseASnap {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (posEnd : ℕ) (memA : ℕ → ℕ) : Prop where
  hcsr : CSRValid G s t memA
  hoff0 : memA (pgPathOffBase c + 0) = 0
  hoff_end : memA (pgPathOffBase c + minCutSize G s t) = posEnd
  hoff_mono : ∀ i < minCutSize G s t,
    memA (pgPathOffBase c + i) + 2 ≤ memA (pgPathOffBase c + (i + 1))
  hpos_le : posEnd ≤ 2 * (arcSet G).card
  hverts_lt : ∀ p < posEnd, memA (pgPathVertsBase c + p) < n
  hpaths : ∀ i : Fin (minCutSize G s t), G.IsDipath s t
    (pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) memA i.1)
  hdisj : Digraph.ArcDisjoint
    (fun i : Fin (minCutSize G s t) =>
      pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) memA i.1)
  hused : hcsr.flowSet (pgUsedBase c) =
    pathArcSet (fun i : Fin (minCutSize G s t) =>
      pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) memA i.1)
  honPath : ∀ v : Fin n, memA (pgOnPathBase c + v.1) ≠ 0 ↔
    v ∈ pathVertSet (fun i : Fin (minCutSize G s t) =>
      pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) memA i.1)

/-- Decoded path family `P` of length `minCutSize G s t` from `memA`. -/
@[expose] def pgPathsOf {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (memA : ℕ → ℕ) : Fin (minCutSize G s t) → List (Fin n) :=
  fun i => pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) memA i.1

theorem pgPathsOf_apply {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (memA : ℕ → ℕ) (i : Fin (minCutSize G s t)) :
    pgPathsOf G s t c memA i = pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) memA i.1 :=
  rfl

theorem pgPhaseASnap_of_outerInv {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} {F : Finset (Fin n × Fin n)} {posEnd visMax : ℕ}
    {memA : ℕ → ℕ}
    (inv : PGPeelOuterInv G s t c F (minCutSize G s t) posEnd visMax memA) :
    PGPhaseASnap G s t c posEnd memA :=
  { hcsr := inv.hcsr
    hoff0 := inv.hoff0
    hoff_end := inv.hoff_end
    hoff_mono := inv.hoff_mono
    hpos_le := inv.hpos_le.trans (Nat.mul_le_mul_left 2
      (Finset.card_le_card (inv.hcsr.flowSet_subset_arcSet (pgUsedBase c))))
    hverts_lt := inv.hverts_lt
    hpaths := inv.hpaths
    hdisj := inv.hdisj
    hused := inv.hused_eq
    honPath := inv.honPath }

theorem PGPhaseASnap.off_mono_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} {posEnd : ℕ} {memA : ℕ → ℕ}
    (snap : PGPhaseASnap G s t c posEnd memA) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ minCutSize G s t) :
    memA (pgPathOffBase c + a) ≤ memA (pgPathOffBase c + b) := by
  induction hab with
  | refl => exact le_rfl
  | @step d _ ih =>
    rw [Nat.succ_eq_add_one]
    exact (ih (by omega)).trans (by have := snap.hoff_mono d (by omega); omega)

private theorem not_mem_pathArcSet_of_not_mem_pathVertSet_snd {n lam : ℕ}
    {P : Fin lam → List (Fin n)} {u x : Fin n} (hx : x ∉ pathVertSet P) :
    (u, x) ∉ pathArcSet P := by
  intro hmem
  rw [mem_pathArcSet] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact hx (mem_pathVertSet.mpr ⟨i, (List.of_mem_zip hi).2 |> List.mem_of_mem_tail⟩)

private theorem not_mem_pathArcSet_of_not_mem_pathVertSet_fst {n lam : ℕ}
    {P : Fin lam → List (Fin n)} {u x : Fin n} (hu : u ∉ pathVertSet P) :
    (u, x) ∉ pathArcSet P := by
  intro hmem
  rw [mem_pathArcSet] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact hu (mem_pathVertSet.mpr ⟨i, (List.of_mem_zip hi).1⟩)

private def pgPropFwdDeg (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u)

private theorem pgPropFwdDeg_pos_of_arcSrc {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {e : ℕ}
    (hem : e < (arcSet G).card) :
    1 ≤ pgPropFwdDeg mem (mem (csrArcSrcBase n (arcSet G).card + e)) := by
  have hu_lt : mem (csrArcSrcBase n (arcSet G).card + e) < n := (hcsr.harc_lt e hem).1
  set u : Fin n := ⟨mem (csrArcSrcBase n (arcSet G).card + e), hu_lt⟩
  have hr := (hcsr.hfwd_range u e hem).mpr rfl
  dsimp only [u] at hr
  unfold pgPropFwdDeg; omega

private theorem card_marked_le_m {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {memA : ℕ → ℕ} (hcsr : CSRValid G s t memA) {M : Finset (Fin n)}
    (hdeg : ∀ w ∈ M, 1 ≤ pgPropFwdDeg memA w.1) :
    M.card ≤ (arcSet G).card := by
  have h1 : M.card = ∑ _w ∈ M, 1 := by simp
  have h2 : ∑ _w ∈ M, 1 ≤ ∑ w ∈ M, pgPropFwdDeg memA w.1 :=
    Finset.sum_le_sum fun w hw => hdeg w hw
  have h3 : ∑ w ∈ M, pgPropFwdDeg memA w.1 ≤ ∑ w : Fin n, pgPropFwdDeg memA w.1 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ M)
  have h4 : ∑ w : Fin n, pgPropFwdDeg memA w.1 ≤ (arcSet G).card :=
    hcsr.sum_fwdDeg_le Finset.univ
  omega

/-- Non-path reachability from `x ∉ VH` to `v` inside `V \ VH` followed by a final arc to `v`. -/
private def NonPathReaches {n : ℕ} (G : Digraph (Fin n)) (VH : Finset (Fin n))
    (x v : Fin n) : Prop :=
  x ∉ VH ∧ ∃ w : Fin n, w ∉ VH ∧
    Relation.ReflTransGen (fun a b => a ∉ VH ∧ b ∉ VH ∧ G.Adj a b) x w ∧ G.Adj w v

/-! ### Part 2: Core Invariant for One `propagate(P_i)` Pass -/

private structure PGPropCore {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (posEnd : ℕ) (memA : ℕ → ℕ)
    (snap : PGPhaseASnap G s t c posEnd memA)
    (i : Fin (minCutSize G s t)) (ts posS posE pos np0 qH_cur qT np : ℕ)
    (mem : ℕ → ℕ) : Prop where
  hts : ts = (arcSet G).card + 2 + i.1
  hposS : posS = memA (pgPathOffBase c + i.1)
  hposE : posE = memA (pgPathOffBase c + (i.1 + 1))
  hpos_range : posS ≤ pos ∧ pos ≤ posE
  hnp0_le : np0 ≤ (arcSet G).card * i.1
  hnp_ge : np0 ≤ np
  hframe : ∀ a,
    (a < pgVisBase c ∨ (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize n (arcSet G).card ≤ a) →
    mem a = memA a
  hvis_le : ∀ v : Fin n, mem (pgVisBase c + v.1) ≤ ts
  hvis_deg : ∀ v : Fin n, mem (pgVisBase c + v.1) = ts → 1 ≤ pgPropFwdDeg memA v.1
  hcount : qT + (np - np0) = (Finset.univ.filter fun v : Fin n =>
    mem (pgVisBase c + v.1) = ts).card
  hq_bounds : qH_cur ≤ qT ∧ qT ≤ n
  hq_lt : ∀ k < qT, mem (pgQBase c + k) < n
  hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT →
    mem (pgQBase c + k₁) = mem (pgQBase c + k₂) → k₁ = k₂
  hq_iff : ∀ x : Fin n,
    (mem (pgVisBase c + x.1) = ts ∧ x ∉ pathVertSet (pgPathsOf G s t c memA)) ↔
      ∃ k < qT, mem (pgQBase c + k) = x.1
  hq_reach : ∀ k (hk : k < qT), qH_cur ≤ k → pos < posE →
    NonPathReaches G (pathVertSet (pgPathsOf G s t c memA))
      ⟨mem (pgQBase c + k), hq_lt k hk⟩
      (pgVertAt s memA (pgPathVertsBase c + pos))
  hnp_lt : ∀ k < np, mem (pgNpSrcBase c + k) < n ∧ mem (pgNpDstBase c + k) < n
  hnp_valid : ∀ k < np,
    (pgVertAt s mem (pgNpSrcBase c + k), pgVertAt s mem (pgNpDstBase c + k)) ∈
      (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs
  hvis_emitted : ∀ w : Fin n,
    w ∈ pathVertSet (pgPathsOf G s t c memA) → mem (pgVisBase c + w.1) = ts →
    ∃ k < np, ∃ p', posS ≤ p' ∧ p' ≤ pos ∧ p' < posE ∧
      pgVertAt s mem (pgNpSrcBase c + k) = w ∧
      pgVertAt s mem (pgNpDstBase c + k) = pgVertAt s memA (pgPathVertsBase c + p')

private theorem PGPropCore.marked_card_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} {posEnd : ℕ} {memA : ℕ → ℕ}
    {snap : PGPhaseASnap G s t c posEnd memA} {i : Fin (minCutSize G s t)}
    {ts posS posE pos np0 qH_cur qT np : ℕ} {mem : ℕ → ℕ}
    (core : PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur qT np mem) :
    (Finset.univ.filter fun v : Fin n => mem (pgVisBase c + v.1) = ts).card ≤
      (arcSet G).card :=
  card_marked_le_m snap.hcsr fun w hw => core.hvis_deg w (Finset.mem_filter.mp hw).2

private theorem PGPropCore.marked_lt_of_unvisited {n : ℕ} {G : Digraph (Fin n)}
    [DecidableRel G.Adj] {s t : Fin n} {c : PGCtx} {posEnd : ℕ} {memA : ℕ → ℕ}
    {snap : PGPhaseASnap G s t c posEnd memA} {i : Fin (minCutSize G s t)}
    {ts posS posE pos np0 qH_cur qT np : ℕ} {mem : ℕ → ℕ}
    (core : PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur qT np mem)
    {w : Fin n} (hvis : mem (pgVisBase c + w.1) ≠ ts) (hdeg : 1 ≤ pgPropFwdDeg memA w.1) :
    (Finset.univ.filter fun v : Fin n => mem (pgVisBase c + v.1) = ts).card + 1 ≤
      (arcSet G).card ∧
    (Finset.univ.filter fun v : Fin n => mem (pgVisBase c + v.1) = ts).card < n := by
  set M := Finset.univ.filter fun v : Fin n => mem (pgVisBase c + v.1) = ts
  have hw_not : w ∉ M := fun h => hvis (Finset.mem_filter.mp h).2
  have hM1 : (insert w M).card ≤ (arcSet G).card :=
    card_marked_le_m snap.hcsr fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huM
      · exact hdeg
      · exact core.hvis_deg u (Finset.mem_filter.mp huM).2
  rw [Finset.card_insert_of_notMem hw_not] at hM1
  have hsub : M ⊂ Finset.univ :=
    Finset.ssubset_iff_of_subset (Finset.subset_univ M) |>.mpr ⟨w, Finset.mem_univ w, hw_not⟩
  have hlt := Finset.card_lt_card hsub
  rw [Finset.card_fin] at hlt
  exact ⟨hM1, hlt⟩

private theorem PGPropCore.mark_onPath {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c) {posEnd : ℕ}
    {memA : ℕ → ℕ} {snap : PGPhaseASnap G s t c posEnd memA} {i : Fin (minCutSize G s t)}
    {ts posS posE pos np0 qH_cur qT np : ℕ} {mem : ℕ → ℕ}
    (core : PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur qT np mem)
    (hpos_lt : pos < posE) {w : Fin n}
    (hvis : mem (pgVisBase c + w.1) ≠ ts) (hdeg : 1 ≤ pgPropFwdDeg memA w.1)
    (hw_VH : w ∈ pathVertSet (pgPathsOf G s t c memA))
    (harc_valid : (w, pgVertAt s memA (pgPathVertsBase c + pos)) ∈
      (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs) :
    let v := pgVertAt s memA (pgPathVertsBase c + pos)
    let mem' :=
      Function.update
        (Function.update
          (Function.update mem (pgVisBase c + w.1) ts)
          (pgNpSrcBase c + np) w.1)
        (pgNpDstBase c + np) v.1
    np < c.m * c.m ∧
    PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur qT (np + 1) mem' ∧
    (∀ k < qT, mem' (pgQBase c + k) = mem (pgQBase c + k)) ∧
    (∀ k < np, mem' (pgNpSrcBase c + k) = mem (pgNpSrcBase c + k) ∧
      mem' (pgNpDstBase c + k) = mem (pgNpDstBase c + k)) ∧
    (∀ u : Fin n, mem' (pgVisBase c + u.1) = if u = w then ts else mem (pgVisBase c + u.1)) := by
  dsimp only
  set m := (arcSet G).card
  set v := pgVertAt s memA (pgPathVertsBase c + pos)
  set mem' :=
    Function.update
      (Function.update
        (Function.update mem (pgVisBase c + w.1) ts)
        (pgNpSrcBase c + np) w.1)
      (pgNpDstBase c + np) v.1
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  have hlam_le_m : minCutSize G s t ≤ m := pgMinCutSize_le_card_arcSet G hst
  obtain ⟨hM_m, _⟩ := core.marked_lt_of_unvisited hvis hdeg
  have hnp_lt_mm : np < m * m := by
    have h1 : np - np0 < m := by have := core.hcount; omega
    have hnp0 : np0 ≤ m * i.1 := core.hnp0_le
    have h2 : np < m * i.1 + m := by have := core.hnp_ge; omega
    have h3 : m * i.1 + m = m * (i.1 + 1) := by ring
    have h4 : m * (i.1 + 1) ≤ m * m := Nat.mul_le_mul_left m (by omega)
    omega
  have hmm : c.m * c.m = m * m := by rw [hm]
  have hframe' : ∀ a,
      (a < pgVisBase c ∨ (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) ∨
        c.scratchBase + pgScratchSize n m ≤ a) →
      mem' a = memA a := fun a ha => by
    dsimp only [mem']; simp only [pgCtx_addrs, pgSize_addrs] at ha ⊢
    have hw := w.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact core.hframe a (by simp only [pgCtx_addrs, pgSize_addrs]; exact ha)
  have hq_old : ∀ k < qT, mem' (pgQBase c + k) = mem (pgQBase c + k) := fun k hk => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hw := w.2; have hqt := core.hq_bounds.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hnp_old : ∀ k < np, mem' (pgNpSrcBase c + k) = mem (pgNpSrcBase c + k) ∧
      mem' (pgNpDstBase c + k) = mem (pgNpDstBase c + k) := fun k hk => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hw := w.2
    constructor
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  have hnp_new_src : mem' (pgNpSrcBase c + np) = w.1 := by
    dsimp only [mem']; simp only [pgCtx_addrs]
    rw [Function.update_of_ne (by omega), Function.update_self]
  have hnp_new_dst : mem' (pgNpDstBase c + np) = v.1 := by
    dsimp only [mem']; rw [Function.update_self]
  have hvis_eq : ∀ u : Fin n,
      mem' (pgVisBase c + u.1) = if u = w then ts else mem (pgVisBase c + u.1) := fun u => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hw := w.2; have hu := u.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases huw : u = w
    · subst huw; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right huw, Function.update_of_ne (by intro h; exact huw (Fin.ext (by omega)))]
  have hM_eq : (Finset.univ.filter fun u : Fin n => mem' (pgVisBase c + u.1) = ts) =
      insert w (Finset.univ.filter fun u : Fin n => mem (pgVisBase c + u.1) = ts) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hvis_eq u]
    by_cases huw : u = w
    · subst huw; simp
    · simp [huw]
  have hw_notM : w ∉ Finset.univ.filter (fun u : Fin n => mem (pgVisBase c + u.1) = ts) :=
    fun h => hvis (Finset.mem_filter.mp h).2
  refine ⟨hm ▸ hnp_lt_mm, ?_, hq_old, hnp_old, hvis_eq⟩
  refine { hts := core.hts
           hposS := core.hposS
           hposE := core.hposE
           hpos_range := core.hpos_range
           hnp0_le := core.hnp0_le
           hnp_ge := by have := core.hnp_ge; omega
           hframe := hframe'
           hvis_le := fun u => by
             rw [hvis_eq u]; split_ifs
             · exact le_rfl
             · exact core.hvis_le u
           hvis_deg := fun u hu => by
             rw [hvis_eq u] at hu
             by_cases huw : u = w
             · subst huw; exact hdeg
             · rw [ite_eq_right huw] at hu; exact core.hvis_deg u hu
           hcount := by
             rw [hM_eq, Finset.card_insert_of_notMem hw_notM]
             have := core.hcount; have := core.hnp_ge; omega
           hq_bounds := core.hq_bounds
           hq_lt := fun k hk => by rw [hq_old k hk]; exact core.hq_lt k hk
           hq_inj := fun k₁ k₂ h₁ h₂ heq => by
             rw [hq_old k₁ h₁, hq_old k₂ h₂] at heq; exact core.hq_inj k₁ k₂ h₁ h₂ heq
           hq_iff := fun x => by
             rw [hvis_eq x]
             by_cases hxw : x = w
             · subst hxw
               simp only [↓reduceIte, hw_VH, not_true_eq_false, and_false, false_iff,
                 not_exists, not_and]
               rintro k hk hqk
               have h1 := (core.hq_iff x).mpr ⟨k, hk, (hq_old k hk).symm.trans hqk⟩
               exact h1.2 hw_VH
             · rw [ite_eq_right hxw, core.hq_iff x]
               constructor
               · rintro ⟨k, hk, hqk⟩; exact ⟨k, hk, (hq_old k hk).trans hqk⟩
               · rintro ⟨k, hk, hqk⟩; exact ⟨k, hk, (hq_old k hk).symm.trans hqk⟩
           hq_reach := fun k hk hge hlt => by
             have hfin : (⟨mem' (pgQBase c + k), by rw [hq_old k hk]; exact core.hq_lt k hk⟩ :
                 Fin n) = ⟨mem (pgQBase c + k), core.hq_lt k hk⟩ := Fin.ext (hq_old k hk)
             rw [hfin]; exact core.hq_reach k hk hge hlt
           hnp_lt := fun k hk => by
             by_cases hkn : k < np
             · rw [(hnp_old k hkn).1, (hnp_old k hkn).2]; exact core.hnp_lt k hkn
             · have hkeq : k = np := by omega
               subst hkeq; rw [hnp_new_src, hnp_new_dst]; exact ⟨w.2, v.2⟩
           hnp_valid := fun k hk => by
             by_cases hkn : k < np
             · rw [pgVertAt_congr s (hnp_old k hkn).1, pgVertAt_congr s (hnp_old k hkn).2]
               exact core.hnp_valid k hkn
             · have hkeq : k = np := by omega
               subst hkeq
               rw [pgVertAt_eq s hnp_new_src, pgVertAt_eq s hnp_new_dst]
               exact harc_valid
           hvis_emitted := fun u hu_VH hu_vis => by
             rw [hvis_eq u] at hu_vis
             by_cases huw : u = w
             · subst huw
               refine ⟨np, Nat.lt_succ_self _, pos, core.hpos_range.1, le_rfl, hpos_lt, ?_, ?_⟩
               · exact pgVertAt_eq s hnp_new_src
               · exact pgVertAt_eq s hnp_new_dst
             · rw [ite_eq_right huw] at hu_vis
               obtain ⟨k, hk, p', hp1, hp2, hp3, hs_k, hd_k⟩ := core.hvis_emitted u hu_VH hu_vis
               refine ⟨k, by omega, p', hp1, hp2, hp3, ?_, ?_⟩
               · rw [pgVertAt_congr s (hnp_old k hk).1]; exact hs_k
               · rw [pgVertAt_congr s (hnp_old k hk).2]; exact hd_k }

private theorem PGPropCore.mark_offPath {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} (hcm : PGCtxMatch G s t c) {posEnd : ℕ}
    {memA : ℕ → ℕ} {snap : PGPhaseASnap G s t c posEnd memA} {i : Fin (minCutSize G s t)}
    {ts posS posE pos np0 qH_cur qT np : ℕ} {mem : ℕ → ℕ}
    (core : PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur qT np mem)
    (_hpos_lt : pos < posE) {w : Fin n}
    (hvis : mem (pgVisBase c + w.1) ≠ ts) (hdeg : 1 ≤ pgPropFwdDeg memA w.1)
    (hw_notVH : w ∉ pathVertSet (pgPathsOf G s t c memA))
    (hreach : NonPathReaches G (pathVertSet (pgPathsOf G s t c memA)) w
      (pgVertAt s memA (pgPathVertsBase c + pos))) :
    let mem' :=
      Function.update (Function.update mem (pgVisBase c + w.1) ts) (pgQBase c + qT) w.1
    qT < c.n ∧
    PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur (qT + 1) np mem' ∧
    (∀ k < qT, mem' (pgQBase c + k) = mem (pgQBase c + k)) ∧
    (∀ k < np, mem' (pgNpSrcBase c + k) = mem (pgNpSrcBase c + k) ∧
      mem' (pgNpDstBase c + k) = mem (pgNpDstBase c + k)) ∧
    (∀ u : Fin n, mem' (pgVisBase c + u.1) = if u = w then ts else mem (pgVisBase c + u.1)) := by
  dsimp only
  set m := (arcSet G).card
  set mem' :=
    Function.update (Function.update mem (pgVisBase c + w.1) ts) (pgQBase c + qT) w.1
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  obtain ⟨_, hM_n⟩ := core.marked_lt_of_unvisited hvis hdeg
  have hqT_lt : qT < n := by have := core.hcount; omega
  have hframe' : ∀ a,
      (a < pgVisBase c ∨ (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) ∨
        c.scratchBase + pgScratchSize n m ≤ a) →
      mem' a = memA a := fun a ha => by
    dsimp only [mem']; simp only [pgCtx_addrs, pgSize_addrs] at ha ⊢
    have hw := w.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact core.hframe a (by simp only [pgCtx_addrs, pgSize_addrs]; exact ha)
  have hq_old : ∀ k < qT, mem' (pgQBase c + k) = mem (pgQBase c + k) := fun k hk => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hw := w.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hq_new : mem' (pgQBase c + qT) = w.1 := Function.update_self _ _ _
  have hnp_old : ∀ k < np, mem' (pgNpSrcBase c + k) = mem (pgNpSrcBase c + k) ∧
      mem' (pgNpDstBase c + k) = mem (pgNpDstBase c + k) := fun k hk => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hw := w.2
    constructor
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hvis_eq : ∀ u : Fin n,
      mem' (pgVisBase c + u.1) = if u = w then ts else mem (pgVisBase c + u.1) := fun u => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hw := w.2; have hu := u.2
    rw [Function.update_of_ne (by omega)]
    by_cases huw : u = w
    · subst huw; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right huw, Function.update_of_ne (by intro h; exact huw (Fin.ext (by omega)))]
  have hM_eq : (Finset.univ.filter fun u : Fin n => mem' (pgVisBase c + u.1) = ts) =
      insert w (Finset.univ.filter fun u : Fin n => mem (pgVisBase c + u.1) = ts) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hvis_eq u]
    by_cases huw : u = w
    · subst huw; simp
    · simp [huw]
  have hw_notM : w ∉ Finset.univ.filter (fun u : Fin n => mem (pgVisBase c + u.1) = ts) :=
    fun h => hvis (Finset.mem_filter.mp h).2
  have hne_old : ∀ k < qT, mem (pgQBase c + k) ≠ w.1 := fun k hk heq =>
    hvis ((core.hq_iff w).mpr ⟨k, hk, heq⟩).1
  refine ⟨hn ▸ hqT_lt, ?_, hq_old, hnp_old, hvis_eq⟩
  refine { hts := core.hts
           hposS := core.hposS
           hposE := core.hposE
           hpos_range := core.hpos_range
           hnp0_le := core.hnp0_le
           hnp_ge := core.hnp_ge
           hframe := hframe'
           hvis_le := fun u => by
             rw [hvis_eq u]; split_ifs
             · exact le_rfl
             · exact core.hvis_le u
           hvis_deg := fun u hu => by
             rw [hvis_eq u] at hu
             by_cases huw : u = w
             · subst huw; exact hdeg
             · rw [ite_eq_right huw] at hu; exact core.hvis_deg u hu
           hcount := by
             rw [hM_eq, Finset.card_insert_of_notMem hw_notM]
             have := core.hcount; omega
           hq_bounds := ⟨by have := core.hq_bounds.1; omega, by omega⟩
           hq_lt := fun k hk => by
             by_cases hkq : k < qT
             · rw [hq_old k hkq]; exact core.hq_lt k hkq
             · have hkeq : k = qT := by omega
               subst hkeq; rw [hq_new]; exact w.2
           hq_inj := fun k₁ k₂ h₁ h₂ heq => by
             by_cases hk₁ : k₁ < qT <;> by_cases hk₂ : k₂ < qT
             · rw [hq_old k₁ hk₁, hq_old k₂ hk₂] at heq; exact core.hq_inj k₁ k₂ hk₁ hk₂ heq
             · have : k₂ = qT := by omega
               subst this; rw [hq_old k₁ hk₁, hq_new] at heq; exact absurd heq (hne_old k₁ hk₁)
             · have : k₁ = qT := by omega
               subst this; rw [hq_new, hq_old k₂ hk₂] at heq
               exact absurd heq.symm (hne_old k₂ hk₂)
             · omega
           hq_iff := fun x => by
             rw [hvis_eq x]
             by_cases hxw : x = w
             · subst hxw
               simp only [↓reduceIte, true_and, hw_notVH, not_false_eq_true, true_iff]
               exact ⟨qT, Nat.lt_succ_self _, hq_new⟩
             · rw [ite_eq_right hxw, core.hq_iff x]
               constructor
               · rintro ⟨k, hk, hqk⟩; exact ⟨k, by omega, (hq_old k hk).trans hqk⟩
               · rintro ⟨k, hk, hqk⟩
                 by_cases hkq : k < qT
                 · rw [hq_old k hkq] at hqk; exact ⟨k, hkq, hqk⟩
                 · have : k = qT := by omega
                   subst this; rw [hq_new] at hqk; exact absurd (Fin.ext hqk.symm) hxw
           hq_reach := fun k hk hge hlt => by
             by_cases hkq : k < qT
             · have hfin : (⟨mem' (pgQBase c + k), by rw [hq_old k hkq]; exact core.hq_lt k hkq⟩ :
                   Fin n) = ⟨mem (pgQBase c + k), core.hq_lt k hkq⟩ := Fin.ext (hq_old k hkq)
               rw [hfin]; exact core.hq_reach k hkq hge hlt
             · have hkeq : k = qT := by omega
               subst k
               have hfin : (⟨mem' (pgQBase c + qT), by rw [hq_new]; exact w.2⟩ : Fin n) = w :=
                 Fin.ext hq_new
               rw [hfin]; exact hreach
           hnp_lt := fun k hk => by
             rw [(hnp_old k hk).1, (hnp_old k hk).2]; exact core.hnp_lt k hk
           hnp_valid := fun k hk => by
             rw [pgVertAt_congr s (hnp_old k hk).1, pgVertAt_congr s (hnp_old k hk).2]
             exact core.hnp_valid k hk
           hvis_emitted := fun u hu_VH hu_vis => by
             rw [hvis_eq u] at hu_vis
             have huw : u ≠ w := fun h => hw_notVH (h ▸ hu_VH)
             rw [ite_eq_right huw] at hu_vis
             obtain ⟨k, hk, p', hp1, hp2, hp3, hs_k, hd_k⟩ := core.hvis_emitted u hu_VH hu_vis
             refine ⟨k, hk, p', hp1, hp2, hp3, ?_, ?_⟩
             · rw [pgVertAt_congr s (hnp_old k hk).1]; exact hs_k
             · rw [pgVertAt_congr s (hnp_old k hk).2]; exact hd_k }

/-! ### Part 3: Reverse-Adjacency Scan & Non-Path BFS Step Specifications -/

private theorem pgPropRevLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c) {posEnd : ℕ}
    {memA : ℕ → ℕ} {snap : PGPhaseASnap G s t c posEnd memA} {i : Fin (minCutSize G s t)}
    {ts posS posE pos np0 qH_cur qT np : ℕ} {x : Fin n} {st : Memory.State}
    (core : PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur qT np st.mem)
    (hpos_lt : pos < posE)
    (hx_ok : x = pgVertAt s memA (pgPathVertsBase c + pos) ∨
      NonPathReaches G (pathVertSet (pgPathsOf G s t c memA)) x
        (pgVertAt s memA (pgPathVertsBase c + pos))) :
    let v := pgVertAt s memA (pgPathVertsBase c + pos)
    let jS := memA (csrRevOffBase n + x.1)
    let jE := memA (csrRevOffBase n + (x.1 + 1))
    let prog := pgPropRevLoop ((c, (ts, (v.1, jE))), (jS, (qT, np)))
    let res := (Memory.spec 0).clientResult st prog
    let st' := (Memory.spec 0).clientState st prog
    qT ≤ res.2.1 ∧ np ≤ res.2.2 ∧
    (∀ k < qT, st'.mem (pgQBase c + k) = st.mem (pgQBase c + k)) ∧
    (∀ k < np, st'.mem (pgNpSrcBase c + k) = st.mem (pgNpSrcBase c + k) ∧
      st'.mem (pgNpDstBase c + k) = st.mem (pgNpDstBase c + k)) ∧
    (∀ u : Fin n, st.mem (pgVisBase c + u.1) = ts → st'.mem (pgVisBase c + u.1) = ts) ∧
    (∀ u : Fin n, G.Adj u x → (u, x) ∉ pathArcSet (pgPathsOf G s t c memA) →
      st'.mem (pgVisBase c + u.1) = ts) ∧
    PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur res.2.1 res.2.2 st'.mem := by
  dsimp only
  set m := (arcSet G).card
  set P := pgPathsOf G s t c memA
  set VH := pathVertSet P
  set EP := pathArcSet P
  set v := pgVertAt s memA (pgPathVertsBase c + pos)
  set jS := memA (csrRevOffBase n + x.1)
  set jE := memA (csrRevOffBase n + (x.1 + 1))
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  have hv_VH : v ∈ VH := by
    have hpos_i : pos - posS < (P i).length := by
      dsimp only [P, pgPathsOf]; rw [pgDecodePath_length, ← core.hposS, ← core.hposE]
      have := core.hpos_range.1; omega
    have hkv : posE - 1 - pos < (P i).length := by
      dsimp only [P, pgPathsOf]; rw [pgDecodePath_length, ← core.hposS, ← core.hposE]
      have := core.hpos_range.1; omega
    have hget := pgDecodePath_getElem s (pgPathOffBase c) (pgPathVertsBase c) memA i.1
      (posE - 1 - pos) hkv
    have hidx : memA (pgPathOffBase c + (i.1 + 1)) - 1 - (posE - 1 - pos) = pos := by
      rw [← core.hposE]; have := core.hpos_range.1; omega
    rw [hidx] at hget
    exact mem_pathVertSet.mpr ⟨i, by dsimp only [v]; rw [← hget]; exact List.getElem_mem hkv⟩
  have hjSE : jS ≤ jE := snap.hcsr.hrev_mono x.1 x.2
  have hjE_le : jE ≤ m := pgRevOff_le_m snap.hcsr (by omega)
  have hcond : jS ≤ jE ∧ jE ≤ c.m := ⟨hjSE, hm ▸ hjE_le⟩
  have hstep : ∀ (j q np_c : ℕ) (s_in : Memory.State),
      jS ≤ j → j < jE →
      PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur q np_c s_in.mem →
      let res := (Memory.spec 0).clientResult s_in (pgPropRevStep ((c, (ts, (v.1, jE))), (j, (q,
        np_c))))
      let s_out := (Memory.spec 0).clientState s_in (pgPropRevStep ((c, (ts, (v.1, jE))), (j, (q,
        np_c))))
      res.1 = j + 1 ∧ q ≤ res.2.1 ∧ np_c ≤ res.2.2 ∧
      (∀ k < q, s_out.mem (pgQBase c + k) = s_in.mem (pgQBase c + k)) ∧
      (∀ k < np_c, s_out.mem (pgNpSrcBase c + k) = s_in.mem (pgNpSrcBase c + k) ∧
        s_out.mem (pgNpDstBase c + k) = s_in.mem (pgNpDstBase c + k)) ∧
      (∀ u : Fin n, s_in.mem (pgVisBase c + u.1) = ts → s_out.mem (pgVisBase c + u.1) = ts) ∧
      (∀ (he : memA (csrRevArcBase n + j) < m),
        snap.hcsr.arcAt ⟨memA (csrRevArcBase n + j), he⟩ ∉ EP →
        s_out.mem (pgVisBase c + (snap.hcsr.arcAt ⟨memA (csrRevArcBase n + j), he⟩).1.1) = ts) ∧
      PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur
        res.2.1 res.2.2 s_out.mem := by
    intro j q np_c s_in hj1 hj2 core_in
    dsimp only
    have hjm : j < m := by omega
    set e := memA (csrRevArcBase n + j)
    have he_lt : e < m := snap.hcsr.hrevArc_lt j hjm
    have hrev_eq : s_in.mem (csrRevArcBase c.n + j) = e := by
      rw [hn]; exact core_in.hframe _ (Or.inl (by simp only [pgCtx_addrs, csrRev_addrs]; omega))
    have hused_eq : s_in.mem (pgUsedBase c + e) = memA (pgUsedBase c + e) :=
      core_in.hframe _ (Or.inl (by simp only [pgCtx_addrs]; omega))
    have hsrc_eq : s_in.mem (csrArcSrcBase c.n c.m + e) = memA (csrArcSrcBase n m + e) := by
      rw [hn, hm]; exact core_in.hframe _ (Or.inl (by simp only [pgCtx_addrs, csrArc_addrs]; omega))
    have hw_lt : memA (csrArcSrcBase n m + e) < n := (snap.hcsr.harc_lt e he_lt).1
    set w : Fin n := ⟨memA (csrArcSrcBase n m + e), hw_lt⟩
    have hdst_x : memA (csrArcDstBase n m + e) = x.1 :=
      (snap.hcsr.hrev_range x j hjm).mp ⟨hj1, hj2⟩
    have harc_wx : snap.hcsr.arcAt ⟨e, he_lt⟩ = (w, x) :=
      Prod.ext rfl (Fin.ext hdst_x)
    have hadj_wx : G.Adj w x := by
      have hdst_fin : (⟨memA (csrArcDstBase n m + e), (snap.hcsr.harc_lt e he_lt).2⟩ : Fin n) = x :=
        Fin.ext hdst_x
      exact hdst_fin ▸ snap.hcsr.harc_adj e he_lt
    have hmem_EP : (w, x) ∈ EP ↔ memA (pgUsedBase c + e) ≠ 0 := by
      have h := snap.hcsr.mem_flowSet_iff (pgUsedBase c) ⟨e, he_lt⟩
      rw [harc_wx, snap.hused] at h
      exact h
    obtain ⟨hev_on, hev_off, hev_vis, hev_used⟩ :=
      pgPropRevStep_eval (c := c) (ts := ts) (v := v.1) (jE := jE) (j := j) (qT := q) (np := np_c)
        (st := s_in) (by rw [hrev_eq, hm]; exact he_lt)
    rw [hrev_eq, hused_eq] at hev_on hev_off hev_vis hev_used
    rw [hsrc_eq, hn] at hev_on hev_off hev_vis
    by_cases hused0 : memA (pgUsedBase c + e) = 0
    · have hnotEP : (w, x) ∉ EP := fun h => hmem_EP.mp h hused0
      by_cases hvis : s_in.mem (pgVisBase c + w.1) ≠ ts
      · have hon_in : s_in.mem (pgOnPathBase c + w.1) = memA (pgOnPathBase c + w.1) :=
          core_in.hframe _ (Or.inl (by simp only [pgCtx_addrs]; have := w.2; omega))
        rw [hon_in] at hev_on hev_off
        have hdeg_w : 1 ≤ pgPropFwdDeg memA w.1 := pgPropFwdDeg_pos_of_arcSrc snap.hcsr he_lt
        by_cases hon : memA (pgOnPathBase c + w.1) ≠ 0
        · have hw_VH : w ∈ VH := (snap.honPath w).mp hon
          have harc_valid : (w, v) ∈ (augmentedPathGraph G P).nonPathArcs := by
            rw [mem_augmentedPathGraph_nonPathArcs]
            refine ⟨hw_VH, hv_VH, ?_⟩
            rcases hx_ok with rfl | ⟨hx_notVH, z, hz_notVH, hxz, hzv⟩
            · exact Or.inl ⟨hadj_wx, hnotEP⟩
            · exact Or.inr ⟨x, z, hx_notVH, hz_notVH, hadj_wx, hxz, hzv⟩
          obtain ⟨hnp_lt, core', hq_old, hnp_old, hvis_eq⟩ :=
            core_in.mark_onPath hst hcm hpos_lt hvis hdeg_w hw_VH harc_valid
          obtain ⟨hres_s, hst_s⟩ := hev_on hused0 hw_lt hvis hon hnp_lt
          rw [hres_s, hst_s]
          dsimp only
          refine ⟨rfl, le_rfl, Nat.le_succ _, hq_old, hnp_old,
            fun u hu => by rw [hvis_eq u]; split_ifs <;> [rfl; exact hu],
            fun _ _ => by rw [harc_wx]; dsimp only; rw [hvis_eq w, ite_eq_left rfl], core'⟩
        · have hw_notVH : w ∉ VH := fun h => hon ((snap.honPath w).mpr h)
          have hreach_w : NonPathReaches G VH w v := by
            refine ⟨hw_notVH, ?_⟩
            rcases hx_ok with rfl | ⟨hx_notVH, z, hz_notVH, hxz, hzv⟩
            · exact ⟨w, hw_notVH, Relation.ReflTransGen.refl, hadj_wx⟩
            · exact ⟨z, hz_notVH, Relation.ReflTransGen.head ⟨hw_notVH, hx_notVH, hadj_wx⟩ hxz, hzv⟩
          obtain ⟨hq_lt, core', hq_old, hnp_old, hvis_eq⟩ :=
            core_in.mark_offPath hcm hpos_lt hvis hdeg_w hw_notVH hreach_w
          obtain ⟨hres_s, hst_s⟩ := hev_off hused0 hw_lt hvis (not_not.mp hon) (hn ▸ hq_lt)
          rw [hres_s, hst_s]
          dsimp only
          refine ⟨rfl, Nat.le_succ _, le_rfl, hq_old, hnp_old,
            fun u hu => by rw [hvis_eq u]; split_ifs <;> [rfl; exact hu],
            fun _ _ => by rw [harc_wx]; dsimp only; rw [hvis_eq w, ite_eq_left rfl], core'⟩
      · have hvis_eq : s_in.mem (pgVisBase c + w.1) = ts := not_ne_iff.mp hvis
        obtain ⟨hres_s, hst_s⟩ := hev_vis hused0 hw_lt hvis_eq
        rw [hres_s, hst_s]
        dsimp only
        refine ⟨rfl, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hu => hu,
          fun _ _ => by rw [harc_wx]; exact hvis_eq, core_in⟩
    · obtain ⟨hres_s, hst_s⟩ := hev_used hused0
      rw [hres_s, hst_s]
      dsimp only
      refine ⟨rfl, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hu => hu,
        fun _ hnot => by rw [harc_wx] at hnot; exact absurd (hmem_EP.mpr hused0) hnot, core_in⟩
  have hloop : ∀ (fuel j q np_c : ℕ) (s_in : Memory.State),
      jS ≤ j → j ≤ jE → jE - j ≤ fuel →
      PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur q np_c s_in.mem →
      let prog := boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep
        (c, (ts, (v.1, jE))) fuel (j, (q, np_c))
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      q ≤ res.2.1 ∧ np_c ≤ res.2.2 ∧
      (∀ k < q, s_out.mem (pgQBase c + k) = s_in.mem (pgQBase c + k)) ∧
      (∀ k < np_c, s_out.mem (pgNpSrcBase c + k) = s_in.mem (pgNpSrcBase c + k) ∧
        s_out.mem (pgNpDstBase c + k) = s_in.mem (pgNpDstBase c + k)) ∧
      (∀ u : Fin n, s_in.mem (pgVisBase c + u.1) = ts → s_out.mem (pgVisBase c + u.1) = ts) ∧
      (∀ jj, j ≤ jj → jj < jE → ∀ (he : memA (csrRevArcBase n + jj) < m),
        snap.hcsr.arcAt ⟨memA (csrRevArcBase n + jj), he⟩ ∉ EP →
        s_out.mem (pgVisBase c + (snap.hcsr.arcAt ⟨memA (csrRevArcBase n + jj), he⟩).1.1) = ts) ∧
      PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qH_cur
        res.2.1 res.2.2 s_out.mem := by
    intro fuel
    induction fuel with
    | zero =>
      intro j q np_c s_in _ hj2 hle core_in
      dsimp only
      have heq : j = jE := by omega
      subst j
      unfold boundedWhile; rw [clientResult_pure, clientState_pure]
      exact ⟨le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hu => hu,
        fun _ h1 h2 => by omega, core_in⟩
    | succ fuel ih =>
      intro j q np_c s_in hj1 hj2 hle core_in
      dsimp only
      by_cases hlt : j < jE
      · set a1 := (Memory.spec 0).clientResult s_in
          (pgPropRevStep ((c, (ts, (v.1, jE))), (j, (q, np_c))))
        set s1 := (Memory.spec 0).clientState s_in
          (pgPropRevStep ((c, (ts, (v.1, jE))), (j, (q, np_c))))
        have hstep_res : (Memory.spec 0).clientResult s_in
            (boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep (c, (ts, (v.1, jE)))
              (fuel + 1) (j, (q, np_c))) =
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep (c, (ts, (v.1, jE)))
                fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientResult_bind]
        have hstep_st : (Memory.spec 0).clientState s_in
            (boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep (c, (ts, (v.1, jE)))
              (fuel + 1) (j, (q, np_c))) =
            (Memory.spec 0).clientState s1
              (boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep (c, (ts, (v.1, jE)))
                fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientState_bind]
        obtain ⟨h1, hq1, hnp1, hqold1, hnpold1, hvis1, hdone1, core1⟩ :=
          hstep j q np_c s_in hj1 hlt core_in
        have hq1' : q ≤ a1.2.1 := hq1
        have hnp1' : np_c ≤ a1.2.2 := hnp1
        have ha1 : a1 = (j + 1, (a1.2.1, a1.2.2)) := Prod.ext h1 (Prod.ext rfl rfl)
        obtain ⟨hq2, hnp2, hqold2, hnpold2, hvis2, hdone2, core2⟩ :=
          ih (j + 1) a1.2.1 a1.2.2 s1 (by omega) (by omega) (by omega) core1
        rw [hstep_res, hstep_st, ha1]
        refine ⟨hq1'.trans hq2, hnp1'.trans hnp2,
          fun k hk => (hqold2 k (by omega)).trans (hqold1 k hk),
          fun k hk => ⟨(hnpold2 k (by omega)).1.trans (hnpold1 k hk).1,
            (hnpold2 k (by omega)).2.trans (hnpold1 k hk).2⟩,
          fun u hu => hvis2 u (hvis1 u hu), ?_, core2⟩
        intro jj hjj1 hjj2 he hnot
        by_cases hjjeq : jj = j
        · subst hjjeq; exact hvis2 _ (hdone1 he hnot)
        · exact hdone2 jj (by omega) hjj2 he hnot
      · have heq : j = jE := by omega
        subst j
        have hdone :
            (Memory.spec 0).clientResult s_in
              (boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep (c, (ts, (v.1, jE)))
                (fuel + 1) (jE, (q, np_c))) = (jE, (q, np_c)) ∧
            (Memory.spec 0).clientState s_in
              (boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep (c, (ts, (v.1, jE)))
                (fuel + 1) (jE, (q, np_c))) = s_in := by
          unfold boundedWhile; rw [ite_eq_right hlt, clientResult_pure, clientState_pure]
          exact ⟨rfl, rfl⟩
        rw [hdone.1, hdone.2]
        exact ⟨le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hu => hu,
          fun _ h1 h2 => by omega, core_in⟩
  obtain ⟨hq_le, hnp_le, hq_old, hnp_old, hvis_pres, hdone_j, core_f⟩ :=
    hloop jE jS qT np st le_rfl hjSE (by omega) core
  rw [pgPropRevLoop_of_bounds hcond]
  refine ⟨hq_le, hnp_le, hq_old, hnp_old, hvis_pres, ?_, core_f⟩
  intro u hadj hnotEP
  obtain ⟨e, he_lt, hsrc, hdst⟩ := snap.hcsr.harc_surj u x hadj
  obtain ⟨jj, hjj_m, hjj_eq⟩ := snap.hcsr.hrevArc_surj e he_lt
  have hrange := (snap.hcsr.hrev_range x jj hjj_m).mpr (by rw [hjj_eq]; exact hdst)
  have harc_jj : snap.hcsr.arcAt ⟨memA (csrRevArcBase n + jj), by rw [hjj_eq]; exact he_lt⟩ =
      (u, x) := by
    apply Prod.ext <;> apply Fin.ext
    · rw [CSRValid.arcAt_fst_val]; dsimp only; rw [hjj_eq]; exact hsrc
    · rw [CSRValid.arcAt_snd_val]; dsimp only; rw [hjj_eq]; exact hdst
  have hres := hdone_j jj hrange.1 hrange.2 (by rw [hjj_eq]; exact he_lt) (harc_jj ▸ hnotEP)
  rw [harc_jj] at hres; exact hres

/-! ### Part 4: Single-Path Propagation Specification (`pgPropPosLoop_spec`) -/

private structure PGPropPosInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (posEnd : ℕ) (memA : ℕ → ℕ)
    (snap : PGPhaseASnap G s t c posEnd memA)
    (i : Fin (minCutSize G s t)) (ts posS posE pos np0 qT np : ℕ)
    (mem : ℕ → ℕ) : Prop where
  core : PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qT qT np mem
  hnonVH_closed : ∀ x u : Fin n,
    x ∉ pathVertSet (pgPathsOf G s t c memA) →
    mem (pgVisBase c + x.1) = ts → G.Adj u x →
    mem (pgVisBase c + u.1) = ts
  hright_done : ∀ p, posS ≤ p → p < pos →
    ∀ u : Fin n,
      (u, pgVertAt s memA (pgPathVertsBase c + p)) ∈
        (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs →
      ∃ k < np, ∃ p', posS ≤ p' ∧ p' ≤ p ∧ p' < posE ∧
        pgVertAt s mem (pgNpSrcBase c + k) = u ∧
        pgVertAt s mem (pgNpDstBase c + k) = pgVertAt s memA (pgPathVertsBase c + p')

private theorem pgPropPosStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c) {posEnd : ℕ}
    {memA : ℕ → ℕ} {snap : PGPhaseASnap G s t c posEnd memA} {i : Fin (minCutSize G s t)}
    {ts posS posE pos np0 qT np : ℕ} {st : Memory.State}
    (inv : PGPropPosInv G s t c posEnd memA snap i ts posS posE pos np0 qT np st.mem)
    (hpos_lt : pos < posE) :
    let d := ((c, (ts, posE)), (pos, (qT, (qT, np))))
    let res := (Memory.spec 0).clientResult st (pgPropPosStep d)
    let st' := (Memory.spec 0).clientState st (pgPropPosStep d)
    res.1 = pos + 1 ∧ res.2.1 = res.2.2.1 ∧ qT ≤ res.2.2.1 ∧ np ≤ res.2.2.2 ∧
    (∀ k < qT, st'.mem (pgQBase c + k) = st.mem (pgQBase c + k)) ∧
    (∀ k < np, st'.mem (pgNpSrcBase c + k) = st.mem (pgNpSrcBase c + k) ∧
      st'.mem (pgNpDstBase c + k) = st.mem (pgNpDstBase c + k)) ∧
    memoryCost (pgPropPosStep d) st ≤
      3 + 8 * pgRevDeg n memA (memA (pgPathVertsBase c + pos)) +
      3 * (res.2.2.1 - qT) +
      8 * ∑ k ∈ Finset.Ico qT res.2.2.1, pgRevDeg n memA (st'.mem (pgQBase c + k)) ∧
    PGPropPosInv G s t c posEnd memA snap i ts posS posE (pos + 1) np0 res.2.2.1 res.2.2.2
      st'.mem := by
  dsimp only
  set m := (arcSet G).card
  set P := pgPathsOf G s t c memA
  set VH := pathVertSet P
  set EP := pathArcSet P
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  have hposE_le : posE ≤ posEnd := by
    rw [inv.core.hposE, ← snap.hoff_end]; exact snap.off_mono_le (by omega) le_rfl
  have hv_lt : memA (pgPathVertsBase c + pos) < n := snap.hverts_lt pos (by omega)
  set v : Fin n := ⟨memA (pgPathVertsBase c + pos), hv_lt⟩
  have hv_eq_at : pgVertAt s memA (pgPathVertsBase c + pos) = v := pgVertAt_eq s rfl
  have hv_read : st.mem (pgPathVertsBase c + pos) = v.1 :=
    inv.core.hframe _ (Or.inr (Or.inl ⟨by simp only [pgCtx_addrs]; omega,
      by simp only [pgCtx_addrs]; have := snap.hpos_le; omega⟩))
  have hjS_read : st.mem (csrRevOffBase c.n + v.1) = memA (csrRevOffBase n + v.1) := by
    rw [hn]
    exact inv.core.hframe _ (Or.inl (by
      simp only [pgCtx_addrs, csrRev_addrs]; have hv2 := v.2; omega))
  have hjE_read : st.mem (csrRevOffBase c.n + (v.1 + 1)) = memA (csrRevOffBase n + (v.1 + 1)) := by
    rw [hn]
    exact inv.core.hframe _ (Or.inl (by
      simp only [pgCtx_addrs, csrRev_addrs]; have hv2 := v.2; omega))
  set jS := memA (csrRevOffBase n + v.1)
  set jE := memA (csrRevOffBase n + (v.1 + 1))
  set dRev := ((c, (ts, (v.1, jE))), (jS, (qT, np)))
  set r1 := (Memory.spec 0).clientResult st (pgPropRevLoop dRev)
  set st1 := (Memory.spec 0).clientState st (pgPropRevLoop dRev)
  obtain ⟨hq1, hnp1, hqold1, hnpold1, hvis1, hclosed_v, core1⟩ :=
    pgPropRevLoop_spec hst hcm inv.core hpos_lt (Or.inl hv_eq_at.symm)
  rw [hv_eq_at] at hq1 hnp1 hqold1 hnpold1 hvis1 hclosed_v core1
  -- Clean BFS induction over `qH ∈ [qT, qT_end)` popping newly queued non-path vertices:
  have hbfs_loop : ∀ (fuel qH q_c np_c : ℕ) (s_in : Memory.State),
      qT ≤ qH → qH ≤ q_c → n - qH ≤ fuel →
      PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qT q_c np_c s_in.mem →
      (∀ x u : Fin n, x ∉ VH → s_in.mem (pgVisBase c + x.1) = ts →
        (∃ k < qH, s_in.mem (pgQBase c + k) = x.1) → G.Adj u x →
        s_in.mem (pgVisBase c + u.1) = ts) →
      let prog := boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) fuel
        (qH, (q_c, np_c))
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      res.1 = res.2.1 ∧ q_c ≤ res.2.1 ∧ np_c ≤ res.2.2 ∧
      (∀ k < q_c, s_out.mem (pgQBase c + k) = s_in.mem (pgQBase c + k)) ∧
      (∀ k < np_c, s_out.mem (pgNpSrcBase c + k) = s_in.mem (pgNpSrcBase c + k) ∧
        s_out.mem (pgNpDstBase c + k) = s_in.mem (pgNpDstBase c + k)) ∧
      (∀ u : Fin n, s_in.mem (pgVisBase c + u.1) = ts → s_out.mem (pgVisBase c + u.1) = ts) ∧
      memoryCost prog s_in ≤
        3 * (res.2.1 - qH) +
        8 * ∑ k ∈ Finset.Ico qH res.2.1, pgRevDeg n memA (s_out.mem (pgQBase c + k)) ∧
      (∀ x u : Fin n, x ∉ VH → s_out.mem (pgVisBase c + x.1) = ts → G.Adj u x →
        s_out.mem (pgVisBase c + u.1) = ts) ∧
      PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qT res.2.1 res.2.2 s_out.mem := by
    intro fuel
    induction fuel with
    | zero =>
      intro qH q_c np_c s_in _ hle hfuel core_in hcl
      dsimp only
      have heq : qH = q_c := by have := core_in.hq_bounds.2; omega
      subst qH
      unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
      refine ⟨rfl, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hu => hu,
        Nat.zero_le _, ?_, core_in⟩
      intro x u hx hvis hadj
      exact hcl x u hx hvis ((core_in.hq_iff x).mp ⟨hvis, hx⟩) hadj
    | succ fuel ih =>
      intro qH q_c np_c s_in hqT_le hle hfuel core_in hcl
      dsimp only
      by_cases hlt : qH < q_c
      · set a1 := (Memory.spec 0).clientResult s_in (pgPropBfsStep ((c, (ts, v.1)), (qH, (q_c,
        np_c))))
        set s1 := (Memory.spec 0).clientState s_in (pgPropBfsStep ((c, (ts, v.1)), (qH, (q_c,
          np_c))))
        have hstep_res : (Memory.spec 0).clientResult s_in
            (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) (fuel + 1)
              (qH, (q_c, np_c))) =
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientResult_bind]
        have hstep_st : (Memory.spec 0).clientState s_in
            (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) (fuel + 1)
              (qH, (q_c, np_c))) =
            (Memory.spec 0).clientState s1
              (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientState_bind]
        have hstep_mc : memoryCost
            (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) (fuel + 1)
              (qH, (q_c, np_c))) s_in =
            memoryCost (pgPropBfsStep ((c, (ts, v.1)), (qH, (q_c, np_c)))) s_in +
            memoryCost (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1))
              fuel a1) s1 := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, memoryCost_bind']
        have hx_lt : s_in.mem (pgQBase c + qH) < n := core_in.hq_lt qH hlt
        set x : Fin n := ⟨s_in.mem (pgQBase c + qH), hx_lt⟩
        have hx_reach : NonPathReaches G VH x (pgVertAt s memA (pgPathVertsBase c + pos)) :=
          core_in.hq_reach qH hlt hqT_le hpos_lt
        have hx_jS : s_in.mem (csrRevOffBase c.n + x.1) = memA (csrRevOffBase n + x.1) := by
          rw [hn]
          exact core_in.hframe _ (Or.inl (by
            simp only [pgCtx_addrs, csrRev_addrs]; have hx2 := x.2; omega))
        have hx_jE : s_in.mem (csrRevOffBase c.n + (x.1 + 1)) =
            memA (csrRevOffBase n + (x.1 + 1)) := by
          rw [hn]
          exact core_in.hframe _ (Or.inl (by
            simp only [pgCtx_addrs, csrRev_addrs]; have hx2 := x.2; omega))
        obtain ⟨hres_b, hst_b, hmc_b⟩ :=
          pgPropBfsStep_of_lt (c := c) (ts := ts) (v := v.1) (qH := qH) (qT := q_c) (np := np_c)
            (st := s_in) (hn ▸ hx_lt)
        rw [hx_jS, hx_jE] at hres_b hst_b hmc_b
        have hmc1 : memoryCost (pgPropBfsStep ((c, (ts, v.1)), (qH, (q_c, np_c)))) s_in ≤
            3 + 8 * pgRevDeg n memA x.1 := by
          rw [hmc_b]
          have h := memoryCost_pgPropRevLoop_le
            ((c, (ts, (v.1, memA (csrRevOffBase n + (x.1 + 1))))),
              (memA (csrRevOffBase n + x.1), (q_c, np_c))) s_in
          dsimp only at h
          rw [pgRevDeg_eq]; omega
        have hstep_eq :
            a1 = (qH + 1, ((Memory.spec 0).clientResult s_in
              (pgPropRevLoop ((c, (ts, (v.1, memA (csrRevOffBase n + (x.1 + 1))))),
                (memA (csrRevOffBase n + x.1), (q_c, np_c))))).2) ∧
            s1 = (Memory.spec 0).clientState s_in
              (pgPropRevLoop ((c, (ts, (v.1, memA (csrRevOffBase n + (x.1 + 1))))),
                (memA (csrRevOffBase n + x.1), (q_c, np_c)))) :=
          ⟨hres_b, hst_b⟩
        obtain ⟨hq_r, hnp_r, hqold_r, hnpold_r, hvis_r, hcl_x, core_r⟩ :=
          pgPropRevLoop_spec hst hcm core_in hpos_lt (Or.inr hx_reach)
        rw [hv_eq_at] at hq_r hnp_r hqold_r hnpold_r hvis_r hcl_x core_r
        have hcl1 : ∀ y u : Fin n, y ∉ VH → s1.mem (pgVisBase c + y.1) = ts →
            (∃ k < qH + 1, s1.mem (pgQBase c + k) = y.1) → G.Adj u y →
            s1.mem (pgVisBase c + u.1) = ts := by
          intro y u hy_not _ ⟨k, hk, hqk⟩ hadj
          rw [hstep_eq.2] at hqk ⊢
          rw [hqold_r k (by omega)] at hqk
          by_cases hklt : k < qH
          · have hy_vis : s_in.mem (pgVisBase c + y.1) = ts :=
              ((core_in.hq_iff y).mpr ⟨k, by omega, hqk⟩).1
            exact hvis_r u (hcl y u hy_not hy_vis ⟨k, hklt, hqk⟩ hadj)
          · have hkeq : k = qH := by omega
            subst hkeq
            have hyx : y = x := Fin.ext hqk.symm
            subst hyx
            exact hcl_x u hadj (not_mem_pathArcSet_of_not_mem_pathVertSet_snd hy_not)
        have ha1_eq : a1 = (qH + 1, (a1.2.1, a1.2.2)) := by
          rw [hstep_eq.1]
        have core_s1 : PGPropCore G s t c posEnd memA snap i ts posS posE pos np0 qT
            a1.2.1 a1.2.2 s1.mem := by
          rw [hstep_eq.1, hstep_eq.2]; exact core_r
        obtain ⟨heq2, hq2, hnp2, hqold2, hnpold2, hvis2, hmc2, hcl2, core2⟩ :=
          ih (qH + 1) a1.2.1 a1.2.2 s1 (by omega)
            (by rw [hstep_eq.1]; dsimp only; omega)
            (by have := core_in.hq_bounds.2; omega) core_s1 hcl1
        rw [hstep_res, hstep_st, hstep_mc, ha1_eq]
        set res2 := (Memory.spec 0).clientResult s1
          (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) fuel
            (qH + 1, (a1.2.1, a1.2.2)))
        set s2 := (Memory.spec 0).clientState s1
          (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) fuel
            (qH + 1, (a1.2.1, a1.2.2)))
        have hq_qH : s2.mem (pgQBase c + qH) = x.1 := by
          have h1 := hqold2 qH (by rw [hstep_eq.1]; dsimp only; omega)
          rw [h1, hstep_eq.2, hqold_r qH hlt]
        have hsum_split :
            ∑ k ∈ Finset.Ico qH res2.2.1, pgRevDeg n memA (s2.mem (pgQBase c + k)) =
            pgRevDeg n memA x.1 +
              ∑ k ∈ Finset.Ico (qH + 1) res2.2.1, pgRevDeg n memA (s2.mem (pgQBase c + k)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by rw [hstep_eq.1] at hq2; dsimp only at hq2; omega :
            qH < res2.2.1), hq_qH]
        have hq1_le : q_c ≤ a1.2.1 := by rw [hstep_eq.1]; exact hq_r
        have hnp1_le : np_c ≤ a1.2.2 := by rw [hstep_eq.1]; exact hnp_r
        refine ⟨heq2, hq1_le.trans hq2, hnp1_le.trans hnp2,
          fun k hk => (hqold2 k (by omega)).trans (by rw [hstep_eq.2]; exact hqold_r k hk),
          fun k hk => ⟨(hnpold2 k (by omega)).1.trans (by rw [hstep_eq.2]; exact (hnpold_r k hk).1),
            (hnpold2 k (by omega)).2.trans (by rw [hstep_eq.2]; exact (hnpold_r k hk).2)⟩,
          fun u hu => hvis2 u (by rw [hstep_eq.2]; exact hvis_r u hu), ?_, hcl2, core2⟩
        rw [hsum_split]; omega
      · have heq : qH = q_c := by omega
        subst q_c
        have hdone :
            (Memory.spec 0).clientResult s_in
              (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) (fuel + 1)
                (qH, (qH, np_c))) = (qH, (qH, np_c)) ∧
            (Memory.spec 0).clientState s_in
              (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) (fuel + 1)
                (qH, (qH, np_c))) = s_in ∧
            memoryCost
              (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) (fuel + 1)
                (qH, (qH, np_c))) s_in = 0 := by
          unfold boundedWhile
          rw [ite_eq_right hlt, clientResult_pure, clientState_pure, memoryCost_pure]
          exact ⟨rfl, rfl, rfl⟩
        rw [hdone.1, hdone.2.1, hdone.2.2]
        refine ⟨rfl, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hu => hu,
          Nat.zero_le _, ?_, core_in⟩
        intro x u hx hvis hadj
        exact hcl x u hx hvis ((core_in.hq_iff x).mp ⟨hvis, hx⟩) hadj
  have hcl_init : ∀ x u : Fin n, x ∉ VH → st1.mem (pgVisBase c + x.1) = ts →
      (∃ k < qT, st1.mem (pgQBase c + k) = x.1) → G.Adj u x →
      st1.mem (pgVisBase c + u.1) = ts := by
    intro x u hx _ ⟨k, hk, hqk⟩ hadj
    rw [hqold1 k hk] at hqk
    have hx_vis0 : st.mem (pgVisBase c + x.1) = ts := ((inv.core.hq_iff x).mpr ⟨k, hk, hqk⟩).1
    exact hvis1 u (inv.hnonVH_closed x u hx hx_vis0 hadj)
  obtain ⟨heq2, hq2, hnp2, hqold2, hnpold2, hvis2, hmc2, hcl2, core2⟩ :=
    hbfs_loop c.n qT r1.2.1 r1.2.2 st1 le_rfl hq1 (by have := inv.core.hq_bounds.2; omega)
      core1 hcl_init
  set r2 := (Memory.spec 0).clientResult st1
    (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) c.n (qT, (r1.2.1, r1.2.2)))
  set st2 := (Memory.spec 0).clientState st1
    (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) c.n (qT, (r1.2.1, r1.2.2)))
  have hq1' : qT ≤ r1.2.1 := hq1
  have hnp1' : np ≤ r1.2.2 := hnp1
  have hnp2' : r1.2.2 ≤ r2.2.2 := hnp2
  obtain ⟨hres_pos, hst_pos, hmc_step⟩ :=
    pgPropPosStep_of_lt (c := c) (ts := ts) (posE := posE) (pos := pos) (qH := qT) (qT := qT)
      (np := np) (st := st) (by rw [hv_read, hn]; exact hv_lt)
  rw [hv_read, hjS_read, hjE_read] at hres_pos hst_pos hmc_step
  change (Memory.spec 0).clientResult st
      (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np))))) = (pos + 1, r2) at hres_pos
  change (Memory.spec 0).clientState st
      (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np))))) = st2 at hst_pos
  change memoryCost (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np))))) st =
      3 + memoryCost (pgPropRevLoop dRev) st +
      memoryCost (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) c.n
        (qT, (r1.2.1, r1.2.2))) st1 at hmc_step
  have hmc1 : memoryCost (pgPropRevLoop dRev) st ≤
      8 * pgRevDeg n memA (memA (pgPathVertsBase c + pos)) := by
    have h := memoryCost_pgPropRevLoop_le dRev st
    dsimp only [dRev, jS, jE, v] at h
    rw [pgRevDeg_eq]
    exact h
  have hmc2' : memoryCost (boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v.1)) c.n
        (qT, (r1.2.1, r1.2.2))) st1 ≤
      3 * (r2.2.1 - qT) +
      8 * ∑ k ∈ Finset.Ico qT r2.2.1, pgRevDeg n memA (st2.mem (pgQBase c + k)) := hmc2
  have hmc_all : memoryCost (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np))))) st ≤
      3 + 8 * pgRevDeg n memA (memA (pgPathVertsBase c + pos)) +
      3 * (r2.2.1 - qT) +
      8 * ∑ k ∈ Finset.Ico qT r2.2.1, pgRevDeg n memA (st2.mem (pgQBase c + k)) := by
    omega
  rw [hres_pos, hst_pos]
  have hqold_all : ∀ k < qT, st2.mem (pgQBase c + k) = st.mem (pgQBase c + k) :=
    fun k hk => (hqold2 k (by omega)).trans (hqold1 k hk)
  have hnpold_all : ∀ k < np, st2.mem (pgNpSrcBase c + k) = st.mem (pgNpSrcBase c + k) ∧
      st2.mem (pgNpDstBase c + k) = st.mem (pgNpDstBase c + k) :=
    fun k hk => ⟨(hnpold2 k (by omega)).1.trans (hnpold1 k hk).1,
      (hnpold2 k (by omega)).2.trans (hnpold1 k hk).2⟩
  refine ⟨rfl, heq2, hq1'.trans hq2, hnp1'.trans hnp2', hqold_all, hnpold_all, hmc_all, ?_⟩
  -- Advance `core2` from `pos` to `pos + 1` and verify `hright_done` at `pos`!
  have core_next : PGPropCore G s t c posEnd memA snap i ts posS posE (pos + 1) np0
      r2.2.1 r2.2.1 r2.2.2 st2.mem :=
    { hts := core2.hts
      hposS := core2.hposS
      hposE := core2.hposE
      hpos_range := ⟨by have := core2.hpos_range.1; omega, by omega⟩
      hnp0_le := core2.hnp0_le
      hnp_ge := core2.hnp_ge
      hframe := core2.hframe
      hvis_le := core2.hvis_le
      hvis_deg := core2.hvis_deg
      hcount := core2.hcount
      hq_bounds := ⟨le_rfl, core2.hq_bounds.2⟩
      hq_lt := core2.hq_lt
      hq_inj := core2.hq_inj
      hq_iff := core2.hq_iff
      hq_reach := fun _ hk hge => by omega
      hnp_lt := core2.hnp_lt
      hnp_valid := core2.hnp_valid
      hvis_emitted := fun w hw_VH hw_vis => by
        obtain ⟨k, hk, p', hp1, hp2, hp3, hsk, hdk⟩ := core2.hvis_emitted w hw_VH hw_vis
        exact ⟨k, hk, p', hp1, by omega, hp3, hsk, hdk⟩ }
  refine ⟨core_next, hcl2, ?_⟩
  intro p hp1 hp2 u hu_arc
  by_cases hplt : p < pos
  · obtain ⟨k, hk, p', h1, h2, h3, hsk, hdk⟩ := inv.hright_done p hp1 hplt u hu_arc
    refine ⟨k, by dsimp only; omega, p', h1, h2, h3, ?_, ?_⟩
    · rw [pgVertAt_congr s (hnpold_all k hk).1]; exact hsk
    · rw [pgVertAt_congr s (hnpold_all k hk).2]; exact hdk
  · have hpeq : p = pos := by omega
    subst hpeq
    rw [hv_eq_at, mem_augmentedPathGraph_nonPathArcs] at hu_arc
    obtain ⟨hu_VH, _, hcase⟩ := hu_arc
    have hu_vis : st2.mem (pgVisBase c + u.1) = ts := by
      rcases hcase with ⟨hadj_uv, hnotEP⟩ | ⟨z, w, hz_not, hw_not, huz, hzw, hwv⟩
      · exact hvis2 u (hclosed_v u hadj_uv hnotEP)
      · have hw_vis : st2.mem (pgVisBase c + w.1) = ts :=
          hvis2 w (hclosed_v w hwv (not_mem_pathArcSet_of_not_mem_pathVertSet_fst hw_not))
        have hback : ∀ a b,
            Relation.ReflTransGen (fun p q => p ∉ VH ∧ q ∉ VH ∧ G.Adj p q) a b →
            st2.mem (pgVisBase c + b.1) = ts → st2.mem (pgVisBase c + a.1) = ts := by
          intro a b hab
          induction hab with
          | refl => exact id
          | @tail c d _ hcd ih =>
            intro hd; exact ih (hcl2 d c hcd.2.1 hd hcd.2.2)
        have hz_vis := hback z w hzw hw_vis
        exact hcl2 z u hz_not hz_vis huz
    exact core2.hvis_emitted u hu_VH hu_vis

/-- Full single-path `propagate(P_i)` specification (`pgPropPosLoop`). -/
theorem pgPropPosLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c) {posEnd : ℕ}
    {memA : ℕ → ℕ} (snap : PGPhaseASnap G s t c posEnd memA)
    (i : Fin (minCutSize G s t)) {np0 : ℕ} {st : Memory.State}
    (hnp0_le : np0 ≤ (arcSet G).card * i.1)
    (hframe : ∀ a,
      (a < pgVisBase c ∨ (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) ∨
        c.scratchBase + pgScratchSize n (arcSet G).card ≤ a) →
      st.mem a = memA a)
    (hvis_lt : ∀ v : Fin n, st.mem (pgVisBase c + v.1) < (arcSet G).card + 2 + i.1)
    (hnp_lt : ∀ k < np0, st.mem (pgNpSrcBase c + k) < n ∧ st.mem (pgNpDstBase c + k) < n)
    (hnp_valid : ∀ k < np0,
      (pgVertAt s st.mem (pgNpSrcBase c + k), pgVertAt s st.mem (pgNpDstBase c + k)) ∈
        (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs) :
    let posS := memA (pgPathOffBase c + i.1)
    let posE := memA (pgPathOffBase c + (i.1 + 1))
    let ts := (arcSet G).card + 2 + i.1
    let prog := pgPropPosLoop ((c, (ts, posE)), (posS, np0))
    let res := (Memory.spec 0).clientResult st prog
    let st' := (Memory.spec 0).clientState st prog
    np0 ≤ res.2.2.2 ∧
    res.2.2.2 ≤ (arcSet G).card * (i.1 + 1) ∧
    memoryCost prog st ≤ 3 * (posE - posS) + 11 * (arcSet G).card ∧
    (∀ a,
      (a < pgVisBase c ∨ (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) ∨
        c.scratchBase + pgScratchSize n (arcSet G).card ≤ a) →
      st'.mem a = memA a) ∧
    (∀ v : Fin n, st'.mem (pgVisBase c + v.1) ≤ ts) ∧
    (∀ k < np0, st'.mem (pgNpSrcBase c + k) = st.mem (pgNpSrcBase c + k) ∧
      st'.mem (pgNpDstBase c + k) = st.mem (pgNpDstBase c + k)) ∧
    (∀ k < res.2.2.2, st'.mem (pgNpSrcBase c + k) < n ∧ st'.mem (pgNpDstBase c + k) < n) ∧
    (∀ k < res.2.2.2,
      (pgVertAt s st'.mem (pgNpSrcBase c + k), pgVertAt s st'.mem (pgNpDstBase c + k)) ∈
        (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs) ∧
    (∀ (u v : Fin n),
      (u, v) ∈ (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs →
      ∀ (kv : ℕ) (hkv : kv < (pgPathsOf G s t c memA i).length),
        (pgPathsOf G s t c memA i)[kv]'hkv = v →
        ∃ (kv' : ℕ) (hkv' : kv' < (pgPathsOf G s t c memA i).length),
          kv ≤ kv' ∧
          ∃ k < res.2.2.2,
            pgVertAt s st'.mem (pgNpSrcBase c + k) = u ∧
            pgVertAt s st'.mem (pgNpDstBase c + k) = (pgPathsOf G s t c memA i)[kv']'hkv') := by
  dsimp only
  set m := (arcSet G).card
  set P := pgPathsOf G s t c memA
  set VH := pathVertSet P
  set posS := memA (pgPathOffBase c + i.1)
  set posE := memA (pgPathOffBase c + (i.1 + 1))
  set ts := m + 2 + i.1
  have hn := hcm.hn; have hm := hcm.hm
  have hposSE : posS ≤ posE := by have := snap.hoff_mono i.1 i.2; omega
  have hposE_end : posE ≤ posEnd := by
    rw [← snap.hoff_end]; exact snap.off_mono_le (by omega) le_rfl
  have hposE_2m : posE ≤ 2 * m := hposE_end.trans snap.hpos_le
  have hcond : posS ≤ posE ∧ posE ≤ 2 * c.m := ⟨hposSE, hm ▸ hposE_2m⟩
  have hM0_empty : (Finset.univ.filter fun v : Fin n => st.mem (pgVisBase c + v.1) = ts) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact Nat.ne_of_lt (hvis_lt v) (Finset.mem_filter.mp hv).2
  have hcore0 : PGPropCore G s t c posEnd memA snap i ts posS posE posS np0 0 0 np0 st.mem :=
    { hts := rfl
      hposS := rfl
      hposE := rfl
      hpos_range := ⟨le_rfl, hposSE⟩
      hnp0_le := hnp0_le
      hnp_ge := le_rfl
      hframe := hframe
      hvis_le := fun v => Nat.le_of_lt (hvis_lt v)
      hvis_deg := fun v hv => absurd hv (Nat.ne_of_lt (hvis_lt v))
      hcount := by rw [hM0_empty, Finset.card_empty]; omega
      hq_bounds := ⟨le_rfl, Nat.zero_le _⟩
      hq_lt := fun _ h => by omega
      hq_inj := fun _ _ h => by omega
      hq_iff := fun x => by
        constructor
        · rintro ⟨h, _⟩; exact absurd h (Nat.ne_of_lt (hvis_lt x))
        · rintro ⟨_, h, _⟩; omega
      hq_reach := fun _ h => by omega
      hnp_lt := hnp_lt
      hnp_valid := hnp_valid
      hvis_emitted := fun w _ h => absurd h (Nat.ne_of_lt (hvis_lt w)) }
  have hinv0 : PGPropPosInv G s t c posEnd memA snap i ts posS posE posS np0 0 np0 st.mem :=
    ⟨hcore0, fun x _ _ h => absurd h (Nat.ne_of_lt (hvis_lt x)), fun _ h1 h2 => by omega⟩
  have hloop : ∀ (fuel pos qT np : ℕ) (s_in : Memory.State),
      posE - pos ≤ fuel →
      PGPropPosInv G s t c posEnd memA snap i ts posS posE pos np0 qT np s_in.mem →
      let prog := boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep
        (c, (ts, posE)) fuel (pos, (qT, (qT, np)))
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      res.2.1 = res.2.2.1 ∧ qT ≤ res.2.2.1 ∧ np ≤ res.2.2.2 ∧
      (∀ k < qT, s_out.mem (pgQBase c + k) = s_in.mem (pgQBase c + k)) ∧
      (∀ k < np, s_out.mem (pgNpSrcBase c + k) = s_in.mem (pgNpSrcBase c + k) ∧
        s_out.mem (pgNpDstBase c + k) = s_in.mem (pgNpDstBase c + k)) ∧
      memoryCost prog s_in ≤
        3 * (posE - pos) +
        8 * ∑ p ∈ Finset.Ico pos posE, pgRevDeg n memA (memA (pgPathVertsBase c + p)) +
        3 * (res.2.2.1 - qT) +
        8 * ∑ k ∈ Finset.Ico qT res.2.2.1, pgRevDeg n memA (s_out.mem (pgQBase c + k)) ∧
      PGPropPosInv G s t c posEnd memA snap i ts posS posE posE np0 res.2.2.1 res.2.2.2
        s_out.mem := by
    intro fuel
    induction fuel with
    | zero =>
      intro pos qT np s_in hle hinv
      dsimp only
      have heq : pos = posE := by have := hinv.core.hpos_range.2; omega
      subst pos
      unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
      exact ⟨rfl, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, Nat.zero_le _, hinv⟩
    | succ fuel ih =>
      intro pos qT np s_in hle hinv
      dsimp only
      by_cases hlt : pos < posE
      · set a1 := (Memory.spec 0).clientResult s_in
          (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np)))))
        set s1 := (Memory.spec 0).clientState s_in
          (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np)))))
        have hstep_res : (Memory.spec 0).clientResult s_in
            (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (fuel + 1)
              (pos, (qT, (qT, np)))) =
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientResult_bind]
        have hstep_st : (Memory.spec 0).clientState s_in
            (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (fuel + 1)
              (pos, (qT, (qT, np)))) =
            (Memory.spec 0).clientState s1
              (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientState_bind]
        have hstep_mc : memoryCost
            (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (fuel + 1)
              (pos, (qT, (qT, np)))) s_in =
            memoryCost (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np))))) s_in +
            memoryCost (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE))
              fuel a1) s1 := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, memoryCost_bind']
        obtain ⟨h1, heq1, hq1, hnp1, hqold1, hnpold1, hmc1, hinv1⟩ :=
          pgPropPosStep_preserves hst hcm hinv hlt
        have hq1' : qT ≤ a1.2.2.1 := hq1
        have hnp1' : np ≤ a1.2.2.2 := hnp1
        have hmc1' : memoryCost (pgPropPosStep ((c, (ts, posE)), (pos, (qT, (qT, np))))) s_in ≤
            3 + 8 * pgRevDeg n memA (memA (pgPathVertsBase c + pos)) +
            3 * (a1.2.2.1 - qT) +
            8 * ∑ k ∈ Finset.Ico qT a1.2.2.1, pgRevDeg n memA (s1.mem (pgQBase c + k)) := hmc1
        have ha1 : a1 = (pos + 1, (a1.2.2.1, (a1.2.2.1, a1.2.2.2))) :=
          Prod.ext h1 (Prod.ext heq1 (Prod.ext rfl rfl))
        obtain ⟨heq2, hq2, hnp2, hqold2, hnpold2, hmc2, hinv2⟩ :=
          ih (pos + 1) a1.2.2.1 a1.2.2.2 s1 (by omega) hinv1
        rw [hstep_res, hstep_st, hstep_mc, ha1]
        set res2 := (Memory.spec 0).clientResult s1
          (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) fuel
            (pos + 1, (a1.2.2.1, (a1.2.2.1, a1.2.2.2))))
        set s2 := (Memory.spec 0).clientState s1
          (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) fuel
            (pos + 1, (a1.2.2.1, (a1.2.2.1, a1.2.2.2))))
        have hq2' : a1.2.2.1 ≤ res2.2.2.1 := hq2
        have hsum_pos :
            ∑ p ∈ Finset.Ico pos posE, pgRevDeg n memA (memA (pgPathVertsBase c + p)) =
            pgRevDeg n memA (memA (pgPathVertsBase c + pos)) +
              ∑ p ∈ Finset.Ico (pos + 1) posE, pgRevDeg n memA (memA (pgPathVertsBase c + p)) :=
          Finset.sum_eq_sum_Ico_succ_bot hlt _
        have hsum_q1 :
            ∑ k ∈ Finset.Ico qT a1.2.2.1, pgRevDeg n memA (s1.mem (pgQBase c + k)) =
            ∑ k ∈ Finset.Ico qT a1.2.2.1, pgRevDeg n memA (s2.mem (pgQBase c + k)) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hqold2 k (Finset.mem_Ico.mp hk).2]
        have hsum_q :
            ∑ k ∈ Finset.Ico qT res2.2.2.1, pgRevDeg n memA (s2.mem (pgQBase c + k)) =
            (∑ k ∈ Finset.Ico qT a1.2.2.1, pgRevDeg n memA (s2.mem (pgQBase c + k))) +
            (∑ k ∈ Finset.Ico a1.2.2.1 res2.2.2.1, pgRevDeg n memA (s2.mem (pgQBase c + k))) :=
          (Finset.sum_Ico_consecutive _ hq1' hq2').symm
        refine ⟨heq2, hq1'.trans hq2', hnp1'.trans hnp2,
          fun k hk => (hqold2 k (by omega)).trans (hqold1 k hk),
          fun k hk => ⟨(hnpold2 k (by omega)).1.trans (hnpold1 k hk).1,
            (hnpold2 k (by omega)).2.trans (hnpold1 k hk).2⟩, ?_, hinv2⟩
        rw [hsum_pos, hsum_q, ← hsum_q1]
        have hmc2' : memoryCost
            (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) fuel
              (pos + 1, (a1.2.2.1, (a1.2.2.1, a1.2.2.2)))) s1 ≤
            3 * (posE - (pos + 1)) +
            8 * ∑ p ∈ Finset.Ico (pos + 1) posE, pgRevDeg n memA (memA (pgPathVertsBase c + p)) +
            3 * (res2.2.2.1 - a1.2.2.1) +
            8 * ∑ k ∈ Finset.Ico a1.2.2.1 res2.2.2.1, pgRevDeg n memA (s2.mem (pgQBase c + k)) :=
          hmc2
        omega
      · have heq : pos = posE := by have := hinv.core.hpos_range.2; omega
        subst pos
        have hdone :
            (Memory.spec 0).clientResult s_in
              (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (fuel + 1)
                (posE, (qT, (qT, np)))) = (posE, (qT, (qT, np))) ∧
            (Memory.spec 0).clientState s_in
              (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (fuel + 1)
                (posE, (qT, (qT, np)))) = s_in ∧
            memoryCost
              (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (fuel + 1)
                (posE, (qT, (qT, np)))) s_in = 0 := by
          unfold boundedWhile
          rw [ite_eq_right hlt, clientResult_pure, clientState_pure, memoryCost_pure]
          exact ⟨rfl, rfl, rfl⟩
        rw [hdone.1, hdone.2.1, hdone.2.2]
        exact ⟨rfl, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, Nat.zero_le _, hinv⟩
  obtain ⟨_, _, hnp_ge, _, hnp_old, hmc_all, hfin⟩ := hloop (2 * c.m) posS 0 np0 st (by omega) hinv0
  set res := (Memory.spec 0).clientResult st
    (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (2 * c.m)
      (posS, (0, (0, np0))))
  set st' := (Memory.spec 0).clientState st
    (boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE)) (2 * c.m)
      (posS, (0, (0, np0))))
  have hM_le_m : (Finset.univ.filter fun v : Fin n => st'.mem (pgVisBase c + v.1) = ts).card ≤ m :=
    hfin.core.marked_card_le
  have hqT_le_m : res.2.2.1 ≤ m := by have := hfin.core.hcount; omega
  have hnp_le_next : res.2.2.2 ≤ m * (i.1 + 1) := by
    have h1 : res.2.2.2 - np0 ≤ m := by have := hfin.core.hcount; omega
    have h2 : np0 ≤ m * i.1 := hnp0_le
    have h3 : m * i.1 + m = m * (i.1 + 1) := by ring
    omega
  -- Bound the disjoint sum of `pgRevDeg` over path vertices `[posS, posE)` and queue `[0, qT)`:
  have hdeg_sum_le :
      (∑ p ∈ Finset.Ico posS posE, pgRevDeg n memA (memA (pgPathVertsBase c + p))) +
      (∑ k ∈ Finset.Ico 0 res.2.2.1, pgRevDeg n memA (st'.mem (pgQBase c + k))) ≤ m := by
    set S_path : Finset (Fin n) := (Finset.Ico posS posE).image fun p =>
      pgVertAt s memA (pgPathVertsBase c + p)
    set S_q : Finset (Fin n) := (Finset.range res.2.2.1).image fun k =>
      pgVertAt s st'.mem (pgQBase c + k)
    have hpath_inj : Set.InjOn (fun p => pgVertAt s memA (pgPathVertsBase c + p))
        (Finset.Ico posS posE : Set ℕ) := by
      intro p₁ h₁ p₂ h₂ heq
      have hp₁ := Finset.mem_Ico.mp h₁; have hp₂ := Finset.mem_Ico.mp h₂
      have hk₁ : posE - 1 - p₁ < (P i).length := by
        dsimp only [P, pgPathsOf]; rw [pgDecodePath_length]; omega
      have hk₂ : posE - 1 - p₂ < (P i).length := by
        dsimp only [P, pgPathsOf]; rw [pgDecodePath_length]; omega
      have hg₁ := pgDecodePath_getElem s (pgPathOffBase c) (pgPathVertsBase c) memA i.1
        (posE - 1 - p₁) hk₁
      have hg₂ := pgDecodePath_getElem s (pgPathOffBase c) (pgPathVertsBase c) memA i.1
        (posE - 1 - p₂) hk₂
      have hi₁ : memA (pgPathOffBase c + (i.1 + 1)) - 1 - (posE - 1 - p₁) = p₁ := by
        dsimp only [posE]; omega
      have hi₂ : memA (pgPathOffBase c + (i.1 + 1)) - 1 - (posE - 1 - p₂) = p₂ := by
        dsimp only [posE]; omega
      rw [hi₁] at hg₁; rw [hi₂] at hg₂
      have hget_eq : (P i)[posE - 1 - p₁]'hk₁ = (P i)[posE - 1 - p₂]'hk₂ :=
        hg₁.trans (heq.trans hg₂.symm)
      have := (List.Nodup.getElem_inj_iff (snap.hpaths i).1).mp hget_eq
      omega
    have hq_inj' : Set.InjOn (fun k => pgVertAt s st'.mem (pgQBase c + k))
        (Finset.range res.2.2.1 : Set ℕ) := by
      intro k₁ h₁ k₂ h₂ heq
      have hk₁ := Finset.mem_range.mp h₁; have hk₂ := Finset.mem_range.mp h₂
      have h1 : (pgVertAt s st'.mem (pgQBase c + k₁)).1 = st'.mem (pgQBase c + k₁) :=
        pgVertAt_val_of_lt s (hfin.core.hq_lt k₁ hk₁)
      have h2 : (pgVertAt s st'.mem (pgQBase c + k₂)).1 = st'.mem (pgQBase c + k₂) :=
        pgVertAt_val_of_lt s (hfin.core.hq_lt k₂ hk₂)
      exact hfin.core.hq_inj k₁ k₂ hk₁ hk₂ (h1.symm.trans ((congrArg Fin.val heq).trans h2))
    have hdisj_S : Disjoint S_path S_q := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨k, hk, hkw⟩ := Finset.mem_image.mp hw2
      have hp' := Finset.mem_Ico.mp hp
      have hk' := Finset.mem_range.mp hk
      have hw_VH : pgVertAt s memA (pgPathVertsBase c + p) ∈ VH := by
        have hkv : posE - 1 - p < (P i).length := by
          dsimp only [P, pgPathsOf]; rw [pgDecodePath_length]; omega
        have hget := pgDecodePath_getElem s (pgPathOffBase c) (pgPathVertsBase c) memA i.1
          (posE - 1 - p) hkv
        have hidx : memA (pgPathOffBase c + (i.1 + 1)) - 1 - (posE - 1 - p) = p := by
          dsimp only [posE]; omega
        rw [hidx] at hget
        exact mem_pathVertSet.mpr ⟨i, by rw [← hget]; exact List.getElem_mem hkv⟩
      have hq_val : st'.mem (pgQBase c + k) = (pgVertAt s memA (pgPathVertsBase c + p)).1 := by
        rw [← hkw]; exact (pgVertAt_val_of_lt s (hfin.core.hq_lt k hk')).symm
      exact ((hfin.core.hq_iff _).mpr ⟨k, hk', hq_val⟩).2 hw_VH
    have hsum1 : ∑ p ∈ Finset.Ico posS posE, pgRevDeg n memA (memA (pgPathVertsBase c + p)) =
        ∑ w ∈ S_path, pgRevDeg n memA w.1 := by
      rw [Finset.sum_image hpath_inj]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_Ico.mp hp
      have hlt := snap.hverts_lt p (by omega)
      congr 1; exact (pgVertAt_val_of_lt s hlt).symm
    have hsum2 : ∑ k ∈ Finset.Ico 0 res.2.2.1, pgRevDeg n memA (st'.mem (pgQBase c + k)) =
        ∑ w ∈ S_q, pgRevDeg n memA w.1 := by
      have hico : Finset.Ico 0 res.2.2.1 = Finset.range res.2.2.1 := by ext x; simp
      rw [hico, Finset.sum_image hq_inj']
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      congr 1; exact (pgVertAt_val_of_lt s (hfin.core.hq_lt k hk')).symm
    rw [hsum1, hsum2, ← Finset.sum_union hdisj_S]
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
    simp_rw [pgRevDeg_eq]
    exact snap.hcsr.sum_revDeg_le Finset.univ
  rw [pgPropPosLoop_of_bounds hcond]
  refine ⟨hnp_ge, hnp_le_next, by omega, hfin.core.hframe, hfin.core.hvis_le, hnp_old,
    hfin.core.hnp_lt, hfin.core.hnp_valid, ?_⟩
  intro u v huv kv hkv hgetv
  have hlen_i : (P i).length = posE - posS := by
    dsimp only [P, pgPathsOf]; exact pgDecodePath_length s _ _ memA i.1
  set p := posE - 1 - kv
  have hp1 : posS ≤ p := by omega
  have hp2 : p < posE := by omega
  have hvp : pgVertAt s memA (pgPathVertsBase c + p) = v := by
    rw [← hgetv]
    have h := pgDecodePath_getElem s (pgPathOffBase c) (pgPathVertsBase c) memA i.1 kv hkv
    dsimp only [P, pgPathsOf] at h ⊢
    exact h.symm
  obtain ⟨k, hk, p', hp'1, hp'2, hp'3, hsk, hdk⟩ :=
    hfin.hright_done p hp1 hp2 u (hvp.symm ▸ huv)
  set kv' := posE - 1 - p'
  have hkv' : kv' < (P i).length := by omega
  have hgetv' : (P i)[kv']'hkv' = pgVertAt s memA (pgPathVertsBase c + p') := by
    have h := pgDecodePath_getElem s (pgPathOffBase c) (pgPathVertsBase c) memA i.1 kv' hkv'
    have hidx : memA (pgPathOffBase c + (i.1 + 1)) - 1 - kv' = p' := by
      dsimp only [kv', posE]; omega
    rw [hidx] at h; exact h
  exact ⟨kv', hkv', by omega, k, hk, hsk, hdk.trans hgetv'.symm⟩

end Papers.arxiv_2303_07290
