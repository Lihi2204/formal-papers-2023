/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

module

public import CslibFrontier.DataStructure.Memory.Spec
public import CslibFrontier.DataStructure.Memory.Triple
public import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Memory
public import CslibFrontier.DataStructure.PriorityQueue.Spec
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_15936.Complexity
public import Papers.arxiv_2308_15936.ComplexityMemory
import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Model
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Imperative Word-RAM Execution and Step-Counting for `Grd` and `Itr`

This module defines and verifies the complete imperative `Memory.Prog` drivers over
`Cslib.DataStructure.Memory.spec w` backed by `BinaryHeap.Memory`:

- `grdMemExecProg`: runs `initMemProg` followed by `k * n` greedy selection/deletion iterations
  (`selectGlobalProg` + `deleteVertexProg`), returning the full trace of executed steps.
- `initSubsetsMemProg` and `itrPassMemExecProg`: initializes grouped binary heaps for arbitrary
  subset sequences `S : Fin k → Finset (Fin n)` and executes one full outer pass of `Itr`
  (`k` snapshot resets and inner peeling loops via `selectInSnapshotProg` + `deleteVertexProg`).
- Step-counting proofs against `(Memory.spec w).totalCost Memory.charge`, proving `ValidHistory`,
  local greedy optimality of every executed step, exact edge-peeling double-counting, non-asymptotic
  and uniform `Asymptotics.IsBigO` bounds for both `Grd` (**Proposition 2**) and `Itr`
  (**Proposition 3**), and a non-degenerate joint execution witness on `ToyExample.toyGraphs`.
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.DataStructure
open Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM
open Filter

private theorem foldl_max_ge_init {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => exact le_trans (le_max_left init (f a)) (ih _)

private theorem foldl_max_ge_mem {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) {x : α}
    (hx : x ∈ l) : f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (le_max_right init (f x)) (foldl_max_ge_init t f _)
    · exact ih _ ht

private theorem foldl_max_le {α : Type*} (l : List α) (f : α → ℕ) (init B : ℕ)
    (hinit : init ≤ B) (hmem : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc y => max acc (f y)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    exact ih (max init (f a)) (max_le hinit (hmem a List.mem_cons_self))
      fun x hx => hmem x (List.mem_cons_of_mem a hx)

private theorem prog_bind_run {w : ℕ} {α β : Type} {s : Memory.State}
    (p : Memory.Prog α) (k : α → Memory.Prog β)
    (hv1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hv2 : (Memory.spec w).ValidHistory ((Memory.spec w).clientState s p)
      ((Memory.spec w).clientHistory ((Memory.spec w).clientState s p)
        (k ((Memory.spec w).clientResult s p)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= k)) ∧
    (Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s (p >>= k)) ≤
      (Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s p) +
      (Memory.spec w).totalCost Memory.charge ((Memory.spec w).clientState s p)
        ((Memory.spec w).clientHistory ((Memory.spec w).clientState s p)
          (k ((Memory.spec w).clientResult s p))) ∧
    (Memory.spec w).clientResult s (p >>= k) =
      (Memory.spec w).clientResult ((Memory.spec w).clientState s p)
        (k ((Memory.spec w).clientResult s p)) ∧
    (Memory.spec w).clientState s (p >>= k) =
      (Memory.spec w).clientState ((Memory.spec w).clientState s p)
        (k ((Memory.spec w).clientResult s p)) := by
  have hp : Memory.Triple w s p
      ((Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s p))
      (fun a s' => a = (Memory.spec w).clientResult s p ∧ s' = (Memory.spec w).clientState s p) :=
    Memory.triple_iff.mpr ⟨hv1, le_rfl, rfl, rfl⟩
  have hpk : Memory.Triple w s (p >>= k)
      ((Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s p) +
        (Memory.spec w).totalCost Memory.charge ((Memory.spec w).clientState s p)
          ((Memory.spec w).clientHistory ((Memory.spec w).clientState s p)
            (k ((Memory.spec w).clientResult s p))))
      (fun r s' =>
        r = (Memory.spec w).clientResult ((Memory.spec w).clientState s p)
              (k ((Memory.spec w).clientResult s p)) ∧
        s' = (Memory.spec w).clientState ((Memory.spec w).clientState s p)
              (k ((Memory.spec w).clientResult s p))) := by
    refine Memory.Triple.bind (hp.mono le_rfl ?_)
    rintro a s' ⟨rfl, rfl⟩
    exact Memory.triple_iff.mpr ⟨hv2, le_rfl, rfl, rfl⟩
  exact Memory.triple_iff.mp hpk

private theorem bind_pure_run {w : ℕ} {α β : Type} {s : Memory.State}
    {p : Memory.Prog α} (f : α → β)
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (p >>= fun a => pure (f a))) ∧
    (Memory.spec w).totalCost Memory.charge s
      ((Memory.spec w).clientHistory s (p >>= fun a => pure (f a))) ≤
      (Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s p) ∧
    (Memory.spec w).clientResult s (p >>= fun a => pure (f a)) =
      f ((Memory.spec w).clientResult s p) ∧
    (Memory.spec w).clientState s (p >>= fun a => pure (f a)) =
      (Memory.spec w).clientState s p := by
  have hp : Memory.Triple w s p
      ((Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s p))
      (fun a s' => a = (Memory.spec w).clientResult s p ∧ s' = (Memory.spec w).clientState s p) :=
    Memory.triple_iff.mpr ⟨hv, le_rfl, rfl, rfl⟩
  have ht : Memory.Triple w s (p >>= fun a => pure (f a))
      ((Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s p) + 0)
      (fun b s' => b = f ((Memory.spec w).clientResult s p) ∧
        s' = (Memory.spec w).clientState s p) := by
    refine Memory.Triple.bind (hp.mono le_rfl ?_)
    rintro a s' ⟨rfl, rfl⟩
    exact Memory.Triple.pure ⟨rfl, rfl⟩
  obtain ⟨hv', hc', hr', hs'⟩ := Memory.triple_iff.mp ht
  exact ⟨hv', by simpa using hc', hr', hs'⟩

/-! ### Imperative `Grd` Execution and Step-Counting (`main.tex:862-930`) -/

/-- Memory-operation cost bound of one imperative greedy step (`selectGlobalProg` +
`deleteVertexProg`) in `Memory.spec w`. -/
def grdMemStepCost {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset (Fin n)) (i : Fin k) (u : Fin n) : ℕ :=
  3 * (∑ j : Fin k, (snapshotGroups S j).card) +
    (2 * BinaryHeap.Memory.opCost n +
      inducedDeg (G i) (S i) u * BinaryHeap.Memory.opCost n +
      ((Finset.univ.erase i).filter fun j => u ∈ S j).card * (3 * BinaryHeap.Memory.opCost n + 2))

/-- Explicit formula for `grdMemStepCost`. -/
theorem grdMemStepCost_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (i : Fin k) (u : Fin n) :
    grdMemStepCost G S i u =
      3 * (∑ j : Fin k, (snapshotGroups S j).card) +
        (2 * BinaryHeap.Memory.opCost n +
          inducedDeg (G i) (S i) u * BinaryHeap.Memory.opCost n +
          ((Finset.univ.erase i).filter fun j => u ∈ S j).card *
            (3 * BinaryHeap.Memory.opCost n + 2)) := by rfl

/-- Imperative `Memory.Prog` executing `s` greedy selection/deletion iterations of `Grd`. -/
def grdMemLoopProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) : ℕ → GroupedPQState k n → LayoutMap k n →
    Memory.Prog (List ((Fin k → Finset (Fin n)) × Fin k × Fin n))
  | 0, _, _ => pure []
  | s + 1, st, layouts => do
    match ← selectGlobalProg st layouts lam with
    | none => pure []
    | some ((i, u), _δ) => do
      let (st', layouts') ← deleteVertexProg G st layouts i u
      let rest ← grdMemLoopProg G lam s st' layouts'
      pure ((st.subsets, i, u) :: rest)

/-- Complete imperative `Memory.Prog` execution of `Grd`: initializes all `k` binary heaps via
`initMemProg` and executes `k * n` greedy deletions via `grdMemLoopProg`. -/
def grdMemExecProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) : Memory.Prog (List ((Fin k → Finset (Fin n)) × Fin k × Fin n)) := do
  let (st0, layouts0) ← initMemProg G
  grdMemLoopProg G lam (k * n) st0 layouts0

/-- Trace of `(S, i, u)` deletion steps produced by running `grdMemExecProg` on `Memory.spec w`. -/
def grdMemTrace {k n : ℕ} (w : ℕ) (smem : Memory.State) (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    List ((Fin k → Finset (Fin n)) × Fin k × Fin n) :=
  (Memory.spec w).clientResult smem (grdMemExecProg G lam)

/-- Explicit definition of `grdMemTrace`. -/
theorem grdMemTrace_eq {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdMemTrace w smem G lam = (Memory.spec w).clientResult smem (grdMemExecProg G lam) := by rfl

/-- Maximum active group count `Δ = max_{r, j} |P_{jr}|` across all executed steps of
`grdMemExecProg`. -/
def grdMemMaxGroupCount {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) : ℕ :=
  (grdMemTrace w smem G lam).foldl
    (fun acc step => max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0

/-- Explicit fold formula for `grdMemMaxGroupCount`. -/
theorem grdMemMaxGroupCount_eq {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdMemMaxGroupCount w smem G lam =
      (grdMemTrace w smem G lam).foldl
        (fun acc step =>
          max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0 := by rfl

/-- `grdMemMaxGroupCount w smem G lam ≤ n`. -/
theorem grdMemMaxGroupCount_le_n {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdMemMaxGroupCount w smem G lam ≤ n := by
  unfold grdMemMaxGroupCount
  refine foldl_max_le _ _ 0 n (Nat.zero_le n) fun step _ => ?_
  exact Finset.sup_le fun j _ => by
    simpa only [Fintype.card_fin] using card_snapshotGroups_le step.1 j

private theorem grdMemLoopProg_run {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ∀ (s : ℕ) (smem : Memory.State) (st : GroupedPQState k n) (layouts : LayoutMap k n),
      MemInv w smem layouts st → st.Inv G → totalActiveSize st.subsets = s →
      Fits w (smem.frontier + s * k * (1 + BinaryHeap.space n)) →
      (Memory.spec w).ValidHistory smem
          ((Memory.spec w).clientHistory smem (grdMemLoopProg G lam s st layouts)) ∧
        let res := (Memory.spec w).clientResult smem (grdMemLoopProg G lam s st layouts)
        (Memory.spec w).totalCost Memory.charge smem
            ((Memory.spec w).clientHistory smem (grdMemLoopProg G lam s st layouts)) ≤
          (res.map fun step => grdMemStepCost G step.1 step.2.1 step.2.2).sum ∧
        res.length = s ∧
        (res.map fun step => inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum =
          (∑ i : Fin k, inducedEdgeCount (G i) (st.subsets i)) ∧
        (∀ step ∈ res, step.2.2 ∈ step.1 step.2.1 ∧
          ∀ j : Fin k, ∀ v ∈ step.1 j,
            jwdsScoreRat G (Function.update step.1 j ((step.1 j).erase v)) lam ≤
              jwdsScoreRat G (Function.update step.1 step.2.1 ((step.1 step.2.1).erase step.2.2))
                lam) := by
  intro s
  induction s with
  | zero =>
    intro smem st layouts _ _ hsz _
    have hempty : ∀ i : Fin k, st.subsets i = ∅ := (totalActiveSize_eq_zero_iff st.subsets).mp hsz
    simp only [grdMemLoopProg, client_simps]
    refine ⟨trivial, Nat.zero_le _, rfl, ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp [hempty]
  | succ s ih =>
    intro smem st layouts hmem hinv hsz hfit
    have hne : ∃ i : Fin k, (st.subsets i).Nonempty := by
      by_contra hall
      push Not at hall
      have h0 : totalActiveSize st.subsets = 0 := (totalActiveSize_eq_zero_iff st.subsets).mpr hall
      omega
    obtain ⟨i, u, δ, hsel, huS, hopt⟩ := st.selectGlobal_optimal hinv lam hne
    let pSel := selectGlobalProg st layouts lam
    let s1 := (Memory.spec w).clientState smem pSel
    obtain ⟨hv_sel, hc_sel, hs1_eq, hres_sel⟩ :=
      Memory.triple_iff.mp (selectGlobalProg_triple hmem lam)
    have hs1' : s1 = smem := hs1_eq
    have hmem1 : MemInv w s1 layouts st := hs1' ▸ hmem
    have hfit_del : Fits w (s1.frontier + k * (1 + BinaryHeap.space n)) := by
      have hle : smem.frontier + k * (1 + BinaryHeap.space n) ≤
          smem.frontier + (s + 1) * k * (1 + BinaryHeap.space n) := by
        nlinarith [Nat.zero_le (s * k * (1 + BinaryHeap.space n))]
      exact hs1'.symm ▸ hfit.of_le hle
    let pDel := deleteVertexProg G st layouts i u
    let delRes := (Memory.spec w).clientResult s1 pDel
    let s2 := (Memory.spec w).clientState s1 pDel
    obtain ⟨hv_del, hc_del, hmem2, hres_del, hinv2, hf2⟩ :=
      Memory.triple_iff.mp (deleteVertexProg_triple G hmem1 hinv huS hfit_del)
    have hsz2 : totalActiveSize delRes.1.subsets = s := by
      rw [show delRes.1 = GroupedPQState.deleteVertex G st i u from hres_del,
        GroupedPQState.deleteVertex_subsets]
      have hsub := totalActiveSize_update_erase st.subsets huS
      omega
    have hfit2 : Fits w (s2.frontier + s * k * (1 + BinaryHeap.space n)) := by
      have hmul : (s + 1) * k * (1 + BinaryHeap.space n) =
          k * (1 + BinaryHeap.space n) + s * k * (1 + BinaryHeap.space n) := by ring
      have hf2' : s2.frontier ≤ smem.frontier + k * (1 + BinaryHeap.space n) := by
        simpa [s2, pDel, hs1'] using hf2
      exact hfit.of_le (by omega)
    obtain ⟨hv_rec, hc_rec, hlen_rec, hdeg_rec, hopt_rec⟩ :=
      ih s2 delRes.1 delRes.2 hmem2 hinv2 hsz2 hfit2
    obtain ⟨hv_p, hc_p, hres_p, _⟩ :=
      bind_pure_run (fun rest => (st.subsets, i, u) :: rest) hv_rec
    obtain ⟨hv_mid, hc_mid, hres_mid, _⟩ := prog_bind_run pDel
      (fun d => do let rest ← grdMemLoopProg G lam s d.1 d.2; pure ((st.subsets, i, u) :: rest))
      hv_del hv_p
    have hv_k : (Memory.spec w).ValidHistory s1
        ((Memory.spec w).clientHistory s1 (match (Memory.spec w).clientResult smem pSel with
          | none => pure []
          | some ((i, u), _δ) => do
            let (st', layouts') ← deleteVertexProg G st layouts i u
            let rest ← grdMemLoopProg G lam s st' layouts'
            pure ((st.subsets, i, u) :: rest))) := by
      rw [show (Memory.spec w).clientResult smem pSel = some ((i, u), δ) from
        hres_sel.trans hsel]
      exact hv_mid
    obtain ⟨hv_all, hc_all, hres_all, _⟩ := prog_bind_run pSel
      (fun x => match x with
        | none => pure []
        | some ((i, u), _δ) => do
          let (st', layouts') ← deleteVertexProg G st layouts i u
          let rest ← grdMemLoopProg G lam s st' layouts'
          pure ((st.subsets, i, u) :: rest))
      hv_sel hv_k
    have hdef : grdMemLoopProg G lam (s + 1) st layouts =
        (pSel >>= fun x => match x with
          | none => pure []
          | some ((i, u), _δ) => do
            let (st', layouts') ← deleteVertexProg G st layouts i u
            let rest ← grdMemLoopProg G lam s st' layouts'
            pure ((st.subsets, i, u) :: rest)) := rfl
    have hv_goal : (Memory.spec w).ValidHistory smem
        ((Memory.spec w).clientHistory smem (grdMemLoopProg G lam (s + 1) st layouts)) := by
      rw [hdef]; exact hv_all
    have hres_eq : (Memory.spec w).clientResult smem (grdMemLoopProg G lam (s + 1) st layouts) =
        (st.subsets, i, u) :: (Memory.spec w).clientResult s2
          (grdMemLoopProg G lam s delRes.1 delRes.2) := by
      rw [hdef, hres_all, show (Memory.spec w).clientResult smem pSel = some ((i, u), δ) from
        hres_sel.trans hsel]
      exact hres_mid.trans hres_p
    have hc_all' : (Memory.spec w).totalCost Memory.charge smem
          ((Memory.spec w).clientHistory smem (grdMemLoopProg G lam (s + 1) st layouts)) ≤
        (3 * ∑ j : Fin k, (snapshotGroups st.subsets j).card) +
          (2 * BinaryHeap.Memory.opCost n +
            inducedDeg (G i) (st.subsets i) u * BinaryHeap.Memory.opCost n +
            ((Finset.univ.erase i).filter fun j => u ∈ st.subsets j).card *
              (3 * BinaryHeap.Memory.opCost n + 2)) +
          (Memory.spec w).totalCost Memory.charge s2
            ((Memory.spec w).clientHistory s2 (grdMemLoopProg G lam s delRes.1 delRes.2)) := by
      have hc_k : (Memory.spec w).totalCost Memory.charge s1
            ((Memory.spec w).clientHistory s1 (match (Memory.spec w).clientResult smem pSel with
              | none => pure []
              | some ((i, u), _δ) => do
                let (st', layouts') ← deleteVertexProg G st layouts i u
                let rest ← grdMemLoopProg G lam s st' layouts'
                pure ((st.subsets, i, u) :: rest))) ≤
          (Memory.spec w).totalCost Memory.charge s1 ((Memory.spec w).clientHistory s1 pDel) +
            (Memory.spec w).totalCost Memory.charge s2
              ((Memory.spec w).clientHistory s2 (grdMemLoopProg G lam s delRes.1 delRes.2)) := by
        rw [show (Memory.spec w).clientResult smem pSel = some ((i, u), δ) from
          hres_sel.trans hsel]
        exact le_trans hc_mid (Nat.add_le_add_left hc_p _)
      have hsub : (Memory.spec w).totalCost Memory.charge smem
            ((Memory.spec w).clientHistory smem (grdMemLoopProg G lam (s + 1) st layouts)) ≤
          (Memory.spec w).totalCost Memory.charge smem ((Memory.spec w).clientHistory smem pSel) +
            ((Memory.spec w).totalCost Memory.charge s1 ((Memory.spec w).clientHistory s1 pDel) +
              (Memory.spec w).totalCost Memory.charge s2
                ((Memory.spec w).clientHistory s2 (grdMemLoopProg G lam s delRes.1 delRes.2))) := by
        rw [hdef]; exact le_trans hc_all (Nat.add_le_add_left hc_k _)
      dsimp only [pSel, pDel] at hsub
      omega
    refine ⟨hv_goal, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq, List.map_cons, List.sum_cons, grdMemStepCost_eq G st.subsets i u]; omega
    · rw [hres_eq, List.length_cons, hlen_rec]
    · rw [hres_eq, List.map_cons, List.sum_cons]; dsimp only
      rw [hdeg_rec, show delRes.1 = GroupedPQState.deleteVertex G st i u from hres_del,
        GroupedPQState.deleteVertex_subsets, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i,
          inducedEdgeCount (G j) (Function.update st.subsets i ((st.subsets i).erase u) j) =
          ∑ j ∈ Finset.univ.erase i, inducedEdgeCount (G j) (st.subsets j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [Function.update_self, hrest]
      have hstep := inducedEdgeCount_erase_add_deg (G i) huS
      omega
    · rw [hres_eq]
      intro step hstep
      rcases List.mem_cons.mp hstep with rfl | hmem_rest
      · exact ⟨huS, hopt⟩
      · exact hopt_rec step hmem_rest

/-- Full execution theorem for `grdMemExecProg` in `Memory.spec w`: proves `ValidHistory`,
exact step count `k * n`, exact edge-peeling identity `∑ deg = totalEdges G`, local greedy
optimality of every executed step, and an explicit `(Memory.spec w).totalCost Memory.charge`
bound. -/
theorem grdMemExecProg_run {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) {s₀ : Memory.State} (hz : Memory.ZeroAbove s₀)
    (hn : Fits w n)
    (hfit : Fits w (s₀.frontier + (k + k ^ 2 * n) * (1 + BinaryHeap.space n))) :
    (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (grdMemExecProg G lam)) ∧
      (grdMemTrace w s₀ G lam).length = k * n ∧
      ((grdMemTrace w s₀ G lam).map fun step =>
        inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum = totalEdges G ∧
      (∀ step ∈ grdMemTrace w s₀ G lam, step.2.2 ∈ step.1 step.2.1 ∧
        ∀ j : Fin k, ∀ v ∈ step.1 j,
          jwdsScoreRat G (Function.update step.1 j ((step.1 j).erase v)) lam ≤
            jwdsScoreRat G (Function.update step.1 step.2.1 ((step.1 step.2.1).erase step.2.2))
              lam) ∧
      (Memory.spec w).totalCost Memory.charge s₀
          ((Memory.spec w).clientHistory s₀ (grdMemExecProg G lam)) ≤
        k * (2 + n * BinaryHeap.Memory.opCost n) +
          ((grdMemTrace w s₀ G lam).map fun step =>
            grdMemStepCost G step.1 step.2.1 step.2.2).sum := by
  have hfit_init : Fits w (s₀.frontier + k * (1 + BinaryHeap.space n)) := by
    have hle : s₀.frontier + k * (1 + BinaryHeap.space n) ≤
        s₀.frontier + (k + k ^ 2 * n) * (1 + BinaryHeap.space n) := by
      nlinarith [Nat.zero_le (k ^ 2 * n * (1 + BinaryHeap.space n))]
    exact hfit.of_le hle
  obtain ⟨hv_init, hc_init, hmem1, hst1, hf1⟩ :=
    Memory.triple_iff.mp (initMemProg_triple G hz hn hfit_init)
  let pInit := initMemProg G
  let initRes := (Memory.spec w).clientResult s₀ pInit
  let s1 := (Memory.spec w).clientState s₀ pInit
  have hinv1 : initRes.1.Inv G := hst1 ▸ GroupedPQState.init_inv G (fun _ => Finset.univ)
  have hsz1 : totalActiveSize initRes.1.subsets = k * n := by
    rw [hst1, GroupedPQState.init_subsets]
    exact totalActiveSize_univ
  have hfit_loop : Fits w (s1.frontier + k * n * k * (1 + BinaryHeap.space n)) := by
    have hsq : k * n * k = k ^ 2 * n := by ring
    have hadd : (k + k ^ 2 * n) * (1 + BinaryHeap.space n) =
        k * (1 + BinaryHeap.space n) + k ^ 2 * n * (1 + BinaryHeap.space n) := by ring
    rw [hf1, hsq]
    exact hfit.of_le (by omega)
  obtain ⟨hv_loop, hc_loop, hlen_loop, hdeg_loop, hopt_loop⟩ :=
    grdMemLoopProg_run G lam (k * n) s1 initRes.1 initRes.2 hmem1 hinv1 hsz1 hfit_loop
  obtain ⟨hv_all, hc_all, hres_all, _⟩ :=
    prog_bind_run pInit (fun (st0, layouts0) => grdMemLoopProg G lam (k * n) st0 layouts0)
      hv_init hv_loop
  have htr : grdMemTrace w s₀ G lam =
      (Memory.spec w).clientResult s1 (grdMemLoopProg G lam (k * n) initRes.1 initRes.2) := by
    rw [grdMemTrace_eq, grdMemExecProg]
    exact hres_all
  have hdeg_tot : ((grdMemTrace w s₀ G lam).map fun step =>
      inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum = totalEdges G := by
    rw [htr, hdeg_loop, hst1, GroupedPQState.init_subsets, totalEdges_eq]
    simp [inducedEdgeCount_univ]
  refine ⟨hv_all, ?_, hdeg_tot, ?_, ?_⟩
  · rw [htr]; exact hlen_loop
  · rw [htr]; exact hopt_loop
  · rw [grdMemExecProg, htr]
    exact le_trans hc_all (Nat.add_le_add hc_init hc_loop)

private theorem grdMemStepCost_le {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (Δ : ℕ) (S : Fin k → Finset (Fin n)) (i : Fin k) (u : Fin n)
    (hΔ : ∀ j : Fin k, (snapshotGroups S j).card ≤ Δ) :
    grdMemStepCost G S i u ≤
      (3 * (k * Δ) + 2 * BinaryHeap.Memory.opCost n + k * (3 * BinaryHeap.Memory.opCost n + 2)) +
        inducedDeg (G i) (S i) u * BinaryHeap.Memory.opCost n := by
  unfold grdMemStepCost
  have h1 : ∑ j : Fin k, (snapshotGroups S j).card ≤ k * Δ := by
    calc ∑ j : Fin k, (snapshotGroups S j).card
        ≤ ∑ _j : Fin k, Δ := Finset.sum_le_sum fun j _ => hΔ j
      _ = k * Δ := by simp
  have h2 : ((Finset.univ.erase i).filter fun j => u ∈ S j).card ≤ k := by
    calc ((Finset.univ.erase i).filter fun j => u ∈ S j).card
        ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ = k := Fintype.card_fin k
  have h3 := Nat.mul_le_mul_right (3 * BinaryHeap.Memory.opCost n + 2) h2
  omega

private theorem runningTime_memCost_le {k n : ℕ} (hk : 1 ≤ k) (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (l : List ((Fin k → Finset (Fin n)) × Fin k × Fin n))
    (hlen : l.length ≤ k * n)
    (hdeg : (l.map fun step => inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤
      totalEdges G) :
    let Δ := l.foldl
      (fun acc step => max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0
    k * (k * n * (2 + BinaryHeap.Memory.opCost n)) +
        (l.map fun step => grdMemStepCost G step.1 step.2.1 step.2.2).sum ≤
      88 * (n * k ^ 2 * Δ + totalEdges G * (Nat.log 2 n + 1) +
        k ^ 2 * n * (k + (Nat.log 2 n + 1))) := by
  intro Δ
  let pq := BinaryHeap.Memory.opCost n
  have hpq : pq ≤ 14 * (Nat.log 2 n + 1) := BinaryHeap.Memory.opCost_le n
  have hstep : ∀ step ∈ l,
      grdMemStepCost G step.1 step.2.1 step.2.2 ≤
        (3 * (k * Δ) + 2 * pq + k * (3 * pq + 2)) +
          inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2 * pq := by
    intro step hs
    have hΔ : ∀ j : Fin k, (snapshotGroups step.1 j).card ≤ Δ := fun j =>
      le_trans (Finset.le_sup (f := fun j' : Fin k => (snapshotGroups step.1 j').card)
          (Finset.mem_univ j))
        (foldl_max_ge_mem l
          (fun s => Finset.univ.sup fun j' : Fin k => (snapshotGroups s.1 j').card) 0 hs)
    exact grdMemStepCost_le G Δ step.1 step.2.1 step.2.2 hΔ
  have hsum : (l.map fun step => grdMemStepCost G step.1 step.2.1 step.2.2).sum ≤
      l.length * (3 * (k * Δ) + 2 * pq + k * (3 * pq + 2)) +
        (l.map fun step => inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum * pq := by
    have haux : ∀ (xs : List ((Fin k → Finset (Fin n)) × Fin k × Fin n)) (C : ℕ),
        (∀ s ∈ xs, grdMemStepCost G s.1 s.2.1 s.2.2 ≤
          C + inducedDeg (G s.2.1) (s.1 s.2.1) s.2.2 * pq) →
        (xs.map fun s => grdMemStepCost G s.1 s.2.1 s.2.2).sum ≤
          xs.length * C + (xs.map fun s => inducedDeg (G s.2.1) (s.1 s.2.1) s.2.2).sum * pq := by
      intro xs C
      induction xs with
      | nil => intro _; simp
      | cons a t ih =>
        intro hm
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ha := hm a List.mem_cons_self
        have ht := ih fun s hs => hm s (List.mem_cons_of_mem a hs)
        omega
    exact haux _ _ hstep
  have hsum' : (l.map fun step => grdMemStepCost G step.1 step.2.1 step.2.2).sum ≤
      (k * n) * (3 * (k * Δ) + 2 * pq + k * (3 * pq + 2)) + totalEdges G * pq := by
    have h1 := Nat.mul_le_mul_right (3 * (k * Δ) + 2 * pq + k * (3 * pq + 2)) hlen
    have h2 := Nat.mul_le_mul_right pq hdeg
    omega
  have hk_le : k ≤ k ^ 2 := by nlinarith
  have hinit : k * (k * n * (2 + pq)) ≤ 16 * (k ^ 2 * n * (Nat.log 2 n + 1)) := by
    have h1 := Nat.mul_le_mul_left (k ^ 2 * n) (show 2 + pq ≤ 16 * (Nat.log 2 n + 1) from by omega)
    nlinarith [show k * (k * n * (2 + pq)) = k ^ 2 * n * (2 + pq) from by ring,
      show 16 * (k ^ 2 * n * (Nat.log 2 n + 1)) = k ^ 2 * n * (16 * (Nat.log 2 n + 1)) from by ring]
  have hm_pq : totalEdges G * pq ≤ 14 * (totalEdges G * (Nat.log 2 n + 1)) := by nlinarith
  have hkn_pq : k * n * (2 * pq) ≤ 28 * (k ^ 2 * n * (Nat.log 2 n + 1)) := by
    have h1 := Nat.mul_le_mul hk_le (Nat.mul_le_mul_left n hpq)
    nlinarith [show k * n * (2 * pq) = 2 * (k * (n * pq)) from by ring,
      show 28 * (k ^ 2 * n * (Nat.log 2 n + 1)) =
        2 * (k ^ 2 * (n * (14 * (Nat.log 2 n + 1)))) from by ring]
  have hkn_k : k * n * (k * (3 * pq + 2)) ≤ 44 * (k ^ 2 * n * (Nat.log 2 n + 1)) := by
    have h1 := Nat.mul_le_mul_left (k ^ 2 * n)
      (show 3 * pq + 2 ≤ 44 * (Nat.log 2 n + 1) from by omega)
    nlinarith [show k * n * (k * (3 * pq + 2)) = k ^ 2 * n * (3 * pq + 2) from by ring,
      show 44 * (k ^ 2 * n * (Nat.log 2 n + 1)) = k ^ 2 * n * (44 * (Nat.log 2 n + 1)) from by ring]
  have hsplit : k * n * (3 * (k * Δ) + 2 * pq + k * (3 * pq + 2)) =
      3 * (n * k ^ 2 * Δ) + k * n * (2 * pq) + k * n * (k * (3 * pq + 2)) := by ring
  have hexpand : k ^ 2 * n * (k + (Nat.log 2 n + 1)) =
      k ^ 2 * n * k + k ^ 2 * n * (Nat.log 2 n + 1) := by ring
  dsimp only [pq] at hsum' hinit hm_pq hkn_pq hkn_k hsplit ⊢
  omega

/-- **Proposition 2 (`prop:soft1`, imperative `Memory.spec w` non-asymptotic bound)**:
the actual `(Memory.spec w).totalCost Memory.charge` of `grdMemExecProg G lam` is bounded by
`88 * (n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))`. -/
theorem grdMem_runningTime_le {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ)
    {s₀ : Memory.State} (hz : Memory.ZeroAbove s₀) (hnf : Fits w n)
    (hfit : Fits w (s₀.frontier + (k + k ^ 2 * n) * (1 + BinaryHeap.space n))) :
    (Memory.spec w).totalCost Memory.charge s₀
        ((Memory.spec w).clientHistory s₀ (grdMemExecProg G lam)) ≤
      88 * (n * k ^ 2 * grdMemMaxGroupCount w s₀ G lam +
        totalEdges G * (Nat.log 2 n + 1) +
        k ^ 2 * n * (k + (Nat.log 2 n + 1))) := by
  obtain ⟨_, hlen, hdeg, _, hcost⟩ := grdMemExecProg_run G lam hz hnf hfit
  have h1 : k * (2 + n * BinaryHeap.Memory.opCost n) ≤
      k * (k * n * (2 + BinaryHeap.Memory.opCost n)) := by
    have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
    exact Nat.mul_le_mul_left k (by
      nlinarith [hk, Nat.zero_le (n * BinaryHeap.Memory.opCost n)])
  have h2 := runningTime_memCost_le hk G (grdMemTrace w s₀ G lam) (by omega) (by omega)
  exact le_trans hcost (le_trans (Nat.add_le_add_right h1 _) h2)

/-- **Proposition 2 (`prop:soft1`, imperative `Memory.spec w` worst-case bound)**:
the actual `(Memory.spec w).totalCost Memory.charge` of `grdMemExecProg G lam` is bounded by
`264 * (n² k² + m (log₂ n + 1) + k³ n)`. -/
theorem grdMem_runningTime_le_worstCase {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ)
    {s₀ : Memory.State} (hz : Memory.ZeroAbove s₀) (hnf : Fits w n)
    (hfit : Fits w (s₀.frontier + (k + k ^ 2 * n) * (1 + BinaryHeap.space n))) :
    (Memory.spec w).totalCost Memory.charge s₀
        ((Memory.spec w).clientHistory s₀ (grdMemExecProg G lam)) ≤
      264 * (n ^ 2 * k ^ 2 + totalEdges G * (Nat.log 2 n + 1) + k ^ 3 * n) := by
  have h1 := grdMem_runningTime_le hk hn G lam hz hnf hfit
  have h2 := runtime_bound_le_worstCase (k := k) (m := totalEdges G) hn
    (grdMemMaxGroupCount_le_n w s₀ G lam)
  omega

/-! ### Imperative `Itr` Execution and Step-Counting (`main.tex:829-850, 931-944`) -/

/-- Insert all active vertices `v ∈ l` of snapshot `i` into their membership-signature heaps,
allocating new `BinaryHeap.Memory` layouts lazily on first encounter. -/
def insertSubsetVerticesProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (i : Fin k) :
    List (Fin n) → LayoutMap k n → Memory.Prog (LayoutMap k n)
  | [], layouts => pure layouts
  | v :: t, layouts => do
    let σ := membershipSig S v
    let (L, layouts1) ← match layouts i σ with
      | some L => pure (L, layouts)
      | none => do
        let L ← BinaryHeap.Memory.allocLayout n
        pure (L, layouts.set i σ L)
    BinaryHeap.Memory.insert L v (1 + inducedDeg (G i) (S i) v)
    insertSubsetVerticesProg G S i t layouts1

private theorem insertSubsetVerticesProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (i : Fin k)
    {s : Memory.State} {layouts : LayoutMap k n} {st : GroupedPQState k n}
    (hmem : MemInv w s layouts st) (l : List (Fin n)) (hl : l.Nodup)
    (hlS : ∀ v ∈ l, v ∈ S i)
    (hq_none : ∀ v ∈ l, st.queues i (membershipSig S v) v = none)
    (hfit : Fits w (s.frontier + l.length * (1 + BinaryHeap.space n))) :
    Memory.Triple w s (insertSubsetVerticesProg G S i l layouts)
      (l.length * (2 + BinaryHeap.Memory.opCost n)) fun layouts' s' =>
        MemInv w s' layouts'
          { st with queues := fun a τ x =>
              if a = i ∧ x ∈ l ∧ τ = membershipSig S x then
                some (inducedDeg (G i) (S i) x)
              else st.queues a τ x } ∧
        s'.frontier ≤ s.frontier + l.length * (1 + BinaryHeap.space n) := by
  induction l generalizing s layouts st with
  | nil =>
    simp only [insertSubsetVerticesProg, List.length_nil, Nat.zero_mul, Nat.add_zero]
    refine Memory.Triple.pure ⟨⟨hmem.zeroAbove, hmem.n_fits, fun a τ => by
      have hact := hmem.active a τ
      dsimp only
      simp only [List.not_mem_nil, false_and, and_false, ↓reduceIte]
      exact hact, hmem.disjoint⟩, le_rfl⟩
  | cons v t ih =>
    simp only [insertSubsetVerticesProg, List.length_cons]
    have hnd : v ∉ t ∧ t.Nodup := List.nodup_cons.mp hl
    have hvS : v ∈ S i := hlS v (by simp)
    have hvq : st.queues i (membershipSig S v) v = none := hq_none v (by simp)
    have hkey_le : 1 + inducedDeg (G i) (S i) v ≤ n := by
      have hlt : inducedDeg (G i) (S i) v < (S i).card := inducedDeg_lt_card (G i) hvS
      have hcard : (S i).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (S i)
      omega
    have hinsCost : 8 * Nat.log 2 n + 9 ≤ BinaryHeap.Memory.opCost n := by
      simp [BinaryHeap.Memory.opCost]
      omega
    have hfit1 : Fits w (s.frontier + 1 + BinaryHeap.space n) := by
      have hle : s.frontier + 1 + BinaryHeap.space n ≤
          s.frontier + (t.length + 1) * (1 + BinaryHeap.space n) := by
        nlinarith [Nat.zero_le (t.length * (1 + BinaryHeap.space n))]
      exact hfit.of_le hle
    have hcont : ∀ (L : BinaryHeap.Memory.Layout n) (layouts1 : LayoutMap k n)
        (s1 : Memory.State),
        MemInv w s1 layouts1 st →
        layouts1 i (membershipSig S v) = some L →
        s1.frontier ≤ s.frontier + (1 + BinaryHeap.space n) →
        Memory.Triple w s1
          (do
            BinaryHeap.Memory.insert L v (1 + inducedDeg (G i) (S i) v)
            insertSubsetVerticesProg G S i t layouts1)
          (BinaryHeap.Memory.opCost n + t.length * (2 + BinaryHeap.Memory.opCost n))
          fun layouts' s' =>
            MemInv w s' layouts'
              { st with queues := fun a τ x =>
                  if a = i ∧ x ∈ v :: t ∧ τ = membershipSig S x then
                    some (inducedDeg (G i) (S i) x)
                  else st.queues a τ x } ∧
            s'.frontier ≤ s.frontier + (t.length + 1) * (1 + BinaryHeap.space n) := by
      intro L layouts1 s1 hmem1 hloc1 hf1
      have hact1 := hmem1.active i (membershipSig S v)
      rw [hloc1] at hact1
      obtain ⟨hL, hinvL, habsL⟩ := hact1
      have hv_abs : BinaryHeap.Memory.abs L s1 v = none := by
        rw [habsL v, hvq]
        rfl
      have hvalid_ins : IndexedMinPQ.valid n (BinaryHeap.Memory.abs L s1)
          (.insert v (1 + inducedDeg (G i) (S i) v)) :=
        ⟨hv_abs, hkey_le⟩
      refine Memory.Triple.bind (c₁ := BinaryHeap.Memory.opCost n)
        (c₂ := t.length * (2 + BinaryHeap.Memory.opCost n)) ?_
      refine (BinaryHeap.Memory.insert_triple hL hinvL hvalid_ins).mono hinsCost ?_
      rintro _ s2 ⟨hstep2, hinv2, hf2, hframe2⟩
      simp only [IndexedMinPQ.step] at hstep2
      have habs2 : BinaryHeap.Memory.abs L s2 =
          Function.update (BinaryHeap.Memory.abs L s1) v (some (1 + inducedDeg (G i) (S i) v)) :=
        (congrArg Prod.fst hstep2).symm
      let st1 : GroupedPQState k n :=
        { st with queues := fun a τ =>
            if a = i ∧ τ = membershipSig S v then
              Function.update (st.queues i (membershipSig S v)) v (some (inducedDeg (G i) (S i) v))
            else st.queues a τ }
      have hmem2 : MemInv w s2 layouts1 st1 := by
        refine memInv_of_heap_update hmem1 hloc1 hinv2 hf2 hframe2 _ fun x => ?_
        rw [habs2]
        by_cases hxv : x = v
        · subst hxv; simp [Nat.add_comm]
        · simp [hxv, habsL x]
      have hfit2 : Fits w (s2.frontier + t.length * (1 + BinaryHeap.space n)) := by
        have hle : s2.frontier + t.length * (1 + BinaryHeap.space n) ≤
            s.frontier + (t.length + 1) * (1 + BinaryHeap.space n) := by
          have hmul : (t.length + 1) * (1 + BinaryHeap.space n) =
              (1 + BinaryHeap.space n) + t.length * (1 + BinaryHeap.space n) := by ring
          omega
        exact hfit.of_le hle
      have hq1 : ∀ x ∈ t, st1.queues i (membershipSig S x) x = none := fun x hx => by
        have hxv : x ≠ v := fun h => hnd.1 (h ▸ hx)
        dsimp only [st1]
        split_ifs with hcond
        · simp [Function.update_of_ne hxv, ← hcond.2, hq_none x (by simp [hx])]
        · exact hq_none x (by simp [hx])
      refine (ih hmem2 hnd.2 (fun x hx => hlS x (by simp [hx])) hq1 hfit2).mono le_rfl ?_
      rintro layouts3 s3 ⟨hmem3, hf3⟩
      let stGoal : GroupedPQState k n :=
        { st with queues := fun a τ x =>
            if a = i ∧ x ∈ v :: t ∧ τ = membershipSig S x then
              some (inducedDeg (G i) (S i) x)
            else st.queues a τ x }
      have hq_eq : (fun a τ x =>
          if a = i ∧ x ∈ t ∧ τ = membershipSig S x then
            some (inducedDeg (G i) (S i) x)
          else st1.queues a τ x) = stGoal.queues := by
        funext a τ x
        dsimp only [stGoal, st1]
        by_cases hai : a = i
        · subst hai
          by_cases hxv : x = v
          · subst hxv
            simp only [List.mem_cons, true_or, true_and, hnd.1, false_and, ↓reduceIte]
            by_cases hτ : τ = membershipSig S x
            · subst hτ; simp
            · simp [hτ]
          · by_cases hxt : x ∈ t
            · by_cases hτ : τ = membershipSig S x
              · subst hτ; simp [hxt, hxv]
              · by_cases hτv : τ = membershipSig S v <;> simp [hxt, hxv, hτ, hτv]
            · by_cases hτ : τ = membershipSig S v <;> simp [hxt, hxv, hτ]
        · simp [hai]
      refine ⟨⟨hmem3.zeroAbove, hmem3.n_fits, fun a τ => by
        have hact := hmem3.active a τ
        change match layouts3 a τ with
          | none => _ = IndexedMinPQ.empty n
          | some L' => L'.Valid w n ∧ BinaryHeap.Memory.Inv L' s3 ∧
              ∀ x : Fin n, BinaryHeap.Memory.abs L' s3 x = Option.map (· + 1) _ at hact
        have hslice := congrFun (congrFun hq_eq a) τ
        rw [← hslice]
        exact hact, hmem3.disjoint⟩, ?_⟩
      have hmul : (t.length + 1) * (1 + BinaryHeap.space n) =
          (1 + BinaryHeap.space n) + t.length * (1 + BinaryHeap.space n) := by ring
      omega
    cases hloc : layouts i (membershipSig S v) with
    | some L =>
      simp only [LawfulMonad.pure_bind]
      refine (hcont L layouts s hmem hloc (by omega)).mono (by ring_nf; omega) (fun _ _ h => h)
    | none =>
      simp only [LawfulMonad.pure_bind]
      refine (BinaryHeap.Memory.allocLayout_bind
        (c := BinaryHeap.Memory.opCost n + t.length * (2 + BinaryHeap.Memory.opCost n))
        hfit1 ?_).mono (by ring_nf; omega) (fun _ _ h => h)
      exact hcont _ _ _ (memInv_alloc hmem hloc) (LayoutMap.set_self layouts i _ _)
        (by dsimp only; omega)

/-- Initialize all `GroupedPQState.init G S` queues in memory for an arbitrary subset sequence
`S : Fin k → Finset (Fin n)`. -/
def initSubsetsMemProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) :
    Memory.Prog (GroupedPQState k n × LayoutMap k n) := do
  let layouts ← (List.finRange k).foldlM (fun acc i =>
    insertSubsetVerticesProg G S i ((List.finRange n).filter (· ∈ S i)) acc) (fun _ _ => none)
  pure (GroupedPQState.init G S, layouts)

private theorem foldlM_initSubsetsMemProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) {s : Memory.State}
    {layouts : LayoutMap k n} {st : GroupedPQState k n} (hmem : MemInv w s layouts st)
    (l : List (Fin k)) (hl : l.Nodup)
    (hq_none : ∀ i ∈ l, ∀ σ v, st.queues i σ v = none)
    (hfit : Fits w (s.frontier + l.length * n * (1 + BinaryHeap.space n))) :
    Memory.Triple w s
      (l.foldlM (fun acc i =>
        insertSubsetVerticesProg G S i ((List.finRange n).filter (· ∈ S i)) acc) layouts)
      (l.length * n * (2 + BinaryHeap.Memory.opCost n)) fun layouts' s' =>
        MemInv w s' layouts'
          { st with queues := fun i σ v =>
              if i ∈ l then
                if v ∈ groupMembers S i σ then some (inducedDeg (G i) (S i) v) else none
              else st.queues i σ v } ∧
        s'.frontier ≤ s.frontier + l.length * n * (1 + BinaryHeap.space n) := by
  induction l generalizing s layouts st with
  | nil =>
    simp only [List.foldlM_nil, List.length_nil, Nat.zero_mul]
    refine Memory.Triple.pure ⟨⟨hmem.zeroAbove, hmem.n_fits, fun i σ => by
      have hact := hmem.active i σ
      dsimp only
      simp only [List.not_mem_nil, ↓reduceIte]
      exact hact, hmem.disjoint⟩, le_rfl⟩
  | cons i t ih =>
    simp only [List.foldlM_cons, List.length_cons]
    have hnd : i ∉ t ∧ t.Nodup := List.nodup_cons.mp hl
    let vi := (List.finRange n).filter (· ∈ S i)
    have hvi_nd : vi.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
    have hvi_len : vi.length ≤ n := by
      calc vi.length ≤ (List.finRange n).length := List.length_filter_le _ _
        _ = n := List.length_finRange
    have hvi_mem : ∀ v, v ∈ vi ↔ v ∈ S i := fun v => by simp [vi]
    have hfit1 : Fits w (s.frontier + vi.length * (1 + BinaryHeap.space n)) := by
      simp only [List.length_cons] at hfit
      have h1 : vi.length * (1 + BinaryHeap.space n) ≤ n * (1 + BinaryHeap.space n) :=
        Nat.mul_le_mul_right _ hvi_len
      have hmul : (t.length + 1) * n * (1 + BinaryHeap.space n) =
          n * (1 + BinaryHeap.space n) + t.length * n * (1 + BinaryHeap.space n) := by ring
      exact hfit.of_le (by omega)
    have hbound : vi.length * (2 + BinaryHeap.Memory.opCost n) +
          t.length * n * (2 + BinaryHeap.Memory.opCost n) ≤
        (t.length + 1) * n * (2 + BinaryHeap.Memory.opCost n) := by
      have hmul : (t.length + 1) * n * (2 + BinaryHeap.Memory.opCost n) =
          n * (2 + BinaryHeap.Memory.opCost n) + t.length * n * (2 + BinaryHeap.Memory.opCost n) :=
        by ring
      have hvi_c : vi.length * (2 + BinaryHeap.Memory.opCost n) ≤
          n * (2 + BinaryHeap.Memory.opCost n) := Nat.mul_le_mul_right _ hvi_len
      omega
    refine (Memory.Triple.bind (c₁ := vi.length * (2 + BinaryHeap.Memory.opCost n))
      (c₂ := t.length * n * (2 + BinaryHeap.Memory.opCost n))
      ((insertSubsetVerticesProg_triple G S i hmem vi hvi_nd (fun v hv => (hvi_mem v).mp hv)
        (fun v _ => hq_none i (by simp) _ _) hfit1).mono le_rfl ?_)).mono
      hbound (fun _ _ h => h)
    rintro layouts1 s1 ⟨hmem1, hf1⟩
    let st1 : GroupedPQState k n :=
      { st with queues := fun a τ x =>
          if a = i ∧ x ∈ vi ∧ τ = membershipSig S x then
            some (inducedDeg (G i) (S i) x)
          else st.queues a τ x }
    have hq1_none : ∀ j ∈ t, ∀ σ v, st1.queues j σ v = none := fun j hj σ v => by
      have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
      dsimp only [st1]
      simp [hji, hq_none j (by simp [hj])]
    have hfit2 : Fits w (s1.frontier + t.length * n * (1 + BinaryHeap.space n)) := by
      have hle : s1.frontier + t.length * n * (1 + BinaryHeap.space n) ≤
          s.frontier + (t.length + 1) * n * (1 + BinaryHeap.space n) := by
        have h1 : vi.length * (1 + BinaryHeap.space n) ≤ n * (1 + BinaryHeap.space n) :=
          Nat.mul_le_mul_right _ hvi_len
        have hmul : (t.length + 1) * n * (1 + BinaryHeap.space n) =
            n * (1 + BinaryHeap.space n) + t.length * n * (1 + BinaryHeap.space n) := by ring
        omega
      exact hfit.of_le hle
    refine (ih hmem1 hnd.2 hq1_none hfit2).mono le_rfl ?_
    rintro layouts2 s2 ⟨hmem2, hf2⟩
    let stGoal : GroupedPQState k n :=
      { st with queues := fun a σ v =>
          if a ∈ i :: t then
            if v ∈ groupMembers S a σ then some (inducedDeg (G a) (S a) v) else none
          else st.queues a σ v }
    have hq_eq : (fun a σ v =>
        if a ∈ t then
          if v ∈ groupMembers S a σ then some (inducedDeg (G a) (S a) v) else none
        else st1.queues a σ v) = stGoal.queues := by
      funext a σ v
      dsimp only [stGoal, st1]
      by_cases hat : a ∈ t
      · simp [hat]
      · by_cases hai : a = i
        · subst hai
          simp only [List.mem_cons, true_or, ↓reduceIte, hat]
          by_cases hgm : v ∈ groupMembers S a σ
          · obtain ⟨hvS, hvsig⟩ := (mem_groupMembers_iff S a σ v).mp hgm
            have hv_vi : v ∈ vi := (hvi_mem v).mpr hvS
            simp [hgm, hv_vi, hvsig]
          · have hnot : ¬ (v ∈ vi ∧ σ = membershipSig S v) := by
              rintro ⟨hv_vi, hvsig⟩
              exact hgm ((mem_groupMembers_iff S a σ v).mpr ⟨(hvi_mem v).mp hv_vi, hvsig.symm⟩)
            simp [hgm, hnot, hq_none a (by simp)]
        · simp [hat, hai]
    refine ⟨⟨hmem2.zeroAbove, hmem2.n_fits, fun a σ => by
      have hact := hmem2.active a σ
      change match layouts2 a σ with
        | none => _ = IndexedMinPQ.empty n
        | some L => L.Valid w n ∧ BinaryHeap.Memory.Inv L s2 ∧
            ∀ x : Fin n, BinaryHeap.Memory.abs L s2 x = Option.map (· + 1) _ at hact
      have hslice := congrFun (congrFun hq_eq a) σ
      rw [← hslice]
      exact hact, hmem2.disjoint⟩, ?_⟩
    have h1 : vi.length * (1 + BinaryHeap.space n) ≤ n * (1 + BinaryHeap.space n) :=
      Nat.mul_le_mul_right _ hvi_len
    have hmul : (t.length + 1) * n * (1 + BinaryHeap.space n) =
        n * (1 + BinaryHeap.space n) + t.length * n * (1 + BinaryHeap.space n) := by ring
    omega

/-- `initSubsetsMemProg` initializes `GroupedPQState.init G S` in at most
`k * n * (2 + opCost n)` memory units and `k * n * (1 + space n)` frontier. -/
theorem initSubsetsMemProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) {s : Memory.State}
    (hz : Memory.ZeroAbove s) (hn : Fits w n)
    (hfit : Fits w (s.frontier + k * n * (1 + BinaryHeap.space n))) :
    Memory.Triple w s (initSubsetsMemProg G S) (k * n * (2 + BinaryHeap.Memory.opCost n))
      fun res s' =>
        MemInv w s' res.2 res.1 ∧
        res.1 = GroupedPQState.init G S ∧
        s'.frontier ≤ s.frontier + k * n * (1 + BinaryHeap.space n) := by
  unfold initSubsetsMemProg
  let st0 : GroupedPQState k n :=
    { GroupedPQState.init G S with queues := fun _ _ => IndexedMinPQ.empty n }
  let layouts0 : LayoutMap k n := fun _ _ => none
  have hmem0 : MemInv w s layouts0 st0 :=
    ⟨hz, hn, fun _ _ => rfl, fun _ _ _ _ _ _ h1 _ _ => by simp [layouts0] at h1⟩
  have hfit' : Fits w (s.frontier + (List.finRange k).length * n * (1 + BinaryHeap.space n)) := by
    simpa [List.length_finRange] using hfit
  refine (Memory.Triple.bind (c₁ := (List.finRange k).length * n * (2 + BinaryHeap.Memory.opCost n))
    (c₂ := 0) ?_).mono (by simp [List.length_finRange]) (fun _ _ h => h)
  refine (foldlM_initSubsetsMemProg_triple G S hmem0 (List.finRange k) (List.nodup_finRange k)
    (fun _ _ _ _ => rfl) hfit').mono le_rfl ?_
  rintro layouts1 s1 ⟨hmem1, hf1⟩
  refine Memory.Triple.pure ?_
  have hq_eq : (fun i σ v =>
      if i ∈ List.finRange k then
        if v ∈ groupMembers S i σ then some (inducedDeg (G i) (S i) v) else none
      else st0.queues i σ v) = (GroupedPQState.init G S).queues := by
    funext i σ v
    rw [GroupedPQState.init_queues]
    simp [List.mem_finRange]
  refine ⟨⟨hmem1.zeroAbove, hmem1.n_fits, fun i σ => by
    have hact := hmem1.active i σ
    change match layouts1 i σ with
      | none => _ = IndexedMinPQ.empty n
      | some L => L.Valid w n ∧ BinaryHeap.Memory.Inv L s1 ∧
          ∀ x : Fin n, BinaryHeap.Memory.abs L s1 x = Option.map (· + 1) _ at hact
    have hslice := congrFun (congrFun hq_eq i) σ
    rw [← hslice]
    exact hact, hmem1.disjoint⟩, rfl, ?_⟩
  simpa [List.length_finRange] using hf1

/-- Imperative inner peeling loop for snapshot `i` in Algorithm 1 (`Itr`). -/
def itrSnapshotMemLoopProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (i : Fin k) :
    ℕ → GroupedPQState k n → LayoutMap k n →
    Memory.Prog (GroupedPQState k n × List ((Fin k → Finset (Fin n)) × Fin k × Fin n))
  | 0, st, _ => pure (st, [])
  | s + 1, st, layouts => do
    match ← selectInSnapshotProg st layouts lam i with
    | none => pure (st, [])
    | some (u, _δ) => do
      let (st', layouts') ← deleteVertexProg G st layouts i u
      let (stFin, rest) ← itrSnapshotMemLoopProg G lam i s st' layouts'
      pure (stFin, (st.subsets, i, u) :: rest)

private theorem itrSnapshotMemLoopProg_run {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (i : Fin k) :
    ∀ (s : ℕ) (smem : Memory.State) (st : GroupedPQState k n) (layouts : LayoutMap k n),
      MemInv w smem layouts st → st.Inv G → s ≤ (st.subsets i).card →
      Fits w (smem.frontier + s * k * (1 + BinaryHeap.space n)) →
      (Memory.spec w).ValidHistory smem
          ((Memory.spec w).clientHistory smem (itrSnapshotMemLoopProg G lam i s st layouts)) ∧
        let res := (Memory.spec w).clientResult smem (itrSnapshotMemLoopProg G lam i s st layouts)
        let sFin := (Memory.spec w).clientState smem (itrSnapshotMemLoopProg G lam i s st layouts)
        let stFin := res.1
        let steps := res.2
        (Memory.spec w).totalCost Memory.charge smem
            ((Memory.spec w).clientHistory smem (itrSnapshotMemLoopProg G lam i s st layouts)) ≤
          (steps.map fun step => grdMemStepCost G step.1 step.2.1 step.2.2).sum ∧
        steps.length = s ∧
        (steps.map fun step => inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤
          inducedEdgeCount (G i) (st.subsets i) ∧
        (∀ step ∈ steps, step.2.1 = i ∧ step.2.2 ∈ step.1 i ∧
          ∀ v ∈ step.1 i,
            jwdsScoreRat G (Function.update step.1 i ((step.1 i).erase v)) lam ≤
              jwdsScoreRat G (Function.update step.1 i ((step.1 i).erase step.2.2)) lam) ∧
        stFin.Inv G ∧
        (∃ layoutsFin, MemInv w sFin layoutsFin stFin) ∧
        sFin.frontier ≤ smem.frontier + s * k * (1 + BinaryHeap.space n) := by
  intro s
  induction s with
  | zero =>
    intro smem st layouts hmem hinv _ _
    simp only [itrSnapshotMemLoopProg, client_simps]
    exact ⟨trivial, Nat.zero_le _, rfl, Nat.zero_le _,
      fun _ h => False.elim (List.not_mem_nil h), hinv, ⟨layouts, hmem⟩, Nat.le_add_right _ _⟩
  | succ s ih =>
    intro smem st layouts hmem hinv hs hfit
    have hne : (st.subsets i).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, δ, hsel, huS, _, hopt⟩ := st.selectInSnapshot_optimal hinv lam i hne
    let pSel := selectInSnapshotProg st layouts lam i
    let s1 := (Memory.spec w).clientState smem pSel
    obtain ⟨hv_sel, hc_sel, hs1_eq, hres_sel⟩ :=
      Memory.triple_iff.mp (selectInSnapshotProg_triple hmem lam i)
    have hs1' : s1 = smem := hs1_eq
    have hmem1 : MemInv w s1 layouts st := hs1' ▸ hmem
    have hfit_del : Fits w (s1.frontier + k * (1 + BinaryHeap.space n)) := by
      have hle : smem.frontier + k * (1 + BinaryHeap.space n) ≤
          smem.frontier + (s + 1) * k * (1 + BinaryHeap.space n) := by
        nlinarith [Nat.zero_le (s * k * (1 + BinaryHeap.space n))]
      exact hs1'.symm ▸ hfit.of_le hle
    let pDel := deleteVertexProg G st layouts i u
    let delRes := (Memory.spec w).clientResult s1 pDel
    let s2 := (Memory.spec w).clientState s1 pDel
    obtain ⟨hv_del, hc_del, hmem2, hres_del, hinv2, hf2⟩ :=
      Memory.triple_iff.mp (deleteVertexProg_triple G hmem1 hinv huS hfit_del)
    have hs2 : s ≤ (delRes.1.subsets i).card := by
      rw [show delRes.1 = GroupedPQState.deleteVertex G st i u from hres_del,
        GroupedPQState.deleteVertex_subsets, Function.update_self, Finset.card_erase_of_mem huS]
      omega
    have hfit2 : Fits w (s2.frontier + s * k * (1 + BinaryHeap.space n)) := by
      have hmul : (s + 1) * k * (1 + BinaryHeap.space n) =
          k * (1 + BinaryHeap.space n) + s * k * (1 + BinaryHeap.space n) := by ring
      have hf2' : s2.frontier ≤ smem.frontier + k * (1 + BinaryHeap.space n) := by
        simpa [s2, pDel, hs1'] using hf2
      exact hfit.of_le (by omega)
    obtain ⟨hv_rec, hc_rec, hlen_rec, hdeg_rec, hopt_rec, hinv_rec, ⟨layoutsFin, hmem_rec⟩,
      hf_rec⟩ := ih s2 delRes.1 delRes.2 hmem2 hinv2 hs2 hfit2
    obtain ⟨hv_p, hc_p, hres_p, hstate_p⟩ :=
      bind_pure_run (fun p => (p.1, (st.subsets, i, u) :: p.2)) hv_rec
    obtain ⟨hv_mid, hc_mid, hres_mid, hstate_mid⟩ := prog_bind_run pDel
      (fun d => do
        let (stFin, rest) ← itrSnapshotMemLoopProg G lam i s d.1 d.2
        pure (stFin, (st.subsets, i, u) :: rest))
      hv_del hv_p
    have hv_k : (Memory.spec w).ValidHistory s1
        ((Memory.spec w).clientHistory s1 (match (Memory.spec w).clientResult smem pSel with
          | none => pure (st, [])
          | some (u, _δ) => do
            let (st', layouts') ← deleteVertexProg G st layouts i u
            let (stFin, rest) ← itrSnapshotMemLoopProg G lam i s st' layouts'
            pure (stFin, (st.subsets, i, u) :: rest))) := by
      rw [show (Memory.spec w).clientResult smem pSel = some (u, δ) from
        hres_sel.trans hsel]
      exact hv_mid
    obtain ⟨hv_all, hc_all, hres_all, hstate_all⟩ := prog_bind_run pSel
      (fun x => match x with
        | none => pure (st, [])
        | some (u, _δ) => do
          let (st', layouts') ← deleteVertexProg G st layouts i u
          let (stFin, rest) ← itrSnapshotMemLoopProg G lam i s st' layouts'
          pure (stFin, (st.subsets, i, u) :: rest))
      hv_sel hv_k
    have hdef : itrSnapshotMemLoopProg G lam i (s + 1) st layouts =
        (pSel >>= fun x => match x with
          | none => pure (st, [])
          | some (u, _δ) => do
            let (st', layouts') ← deleteVertexProg G st layouts i u
            let (stFin, rest) ← itrSnapshotMemLoopProg G lam i s st' layouts'
            pure (stFin, (st.subsets, i, u) :: rest)) := rfl
    have hv_goal : (Memory.spec w).ValidHistory smem
        ((Memory.spec w).clientHistory smem
          (itrSnapshotMemLoopProg G lam i (s + 1) st layouts)) := by
      rw [hdef]; exact hv_all
    let pRec := itrSnapshotMemLoopProg G lam i s delRes.1 delRes.2
    let resRec := (Memory.spec w).clientResult s2 pRec
    let sFinRec := (Memory.spec w).clientState s2 pRec
    have hres_eq : (Memory.spec w).clientResult smem
        (itrSnapshotMemLoopProg G lam i (s + 1) st layouts) =
        (resRec.1, (st.subsets, i, u) :: resRec.2) := by
      rw [hdef, hres_all, show (Memory.spec w).clientResult smem pSel = some (u, δ) from
        hres_sel.trans hsel]
      exact hres_mid.trans hres_p
    have hstate_eq : (Memory.spec w).clientState smem
        (itrSnapshotMemLoopProg G lam i (s + 1) st layouts) = sFinRec := by
      rw [hdef, hstate_all, show (Memory.spec w).clientResult smem pSel = some (u, δ) from
        hres_sel.trans hsel]
      exact hstate_mid.trans hstate_p
    have hc_all' : (Memory.spec w).totalCost Memory.charge smem
          ((Memory.spec w).clientHistory smem
            (itrSnapshotMemLoopProg G lam i (s + 1) st layouts)) ≤
        (3 * (snapshotGroups st.subsets i).card) +
          (2 * BinaryHeap.Memory.opCost n +
            inducedDeg (G i) (st.subsets i) u * BinaryHeap.Memory.opCost n +
            ((Finset.univ.erase i).filter fun j => u ∈ st.subsets j).card *
              (3 * BinaryHeap.Memory.opCost n + 2)) +
          (Memory.spec w).totalCost Memory.charge s2 ((Memory.spec w).clientHistory s2 pRec) := by
      have hc_k : (Memory.spec w).totalCost Memory.charge s1
            ((Memory.spec w).clientHistory s1 (match (Memory.spec w).clientResult smem pSel with
              | none => pure (st, [])
              | some (u, _δ) => do
                let (st', layouts') ← deleteVertexProg G st layouts i u
                let (stFin, rest) ← itrSnapshotMemLoopProg G lam i s st' layouts'
                pure (stFin, (st.subsets, i, u) :: rest))) ≤
          (Memory.spec w).totalCost Memory.charge s1 ((Memory.spec w).clientHistory s1 pDel) +
            (Memory.spec w).totalCost Memory.charge s2 ((Memory.spec w).clientHistory s2 pRec) := by
        rw [show (Memory.spec w).clientResult smem pSel = some (u, δ) from
          hres_sel.trans hsel]
        exact le_trans hc_mid (Nat.add_le_add_left hc_p _)
      have hsub : (Memory.spec w).totalCost Memory.charge smem
            ((Memory.spec w).clientHistory smem
              (itrSnapshotMemLoopProg G lam i (s + 1) st layouts)) ≤
          (Memory.spec w).totalCost Memory.charge smem ((Memory.spec w).clientHistory smem pSel) +
            ((Memory.spec w).totalCost Memory.charge s1 ((Memory.spec w).clientHistory s1 pDel) +
              (Memory.spec w).totalCost Memory.charge s2
                ((Memory.spec w).clientHistory s2 pRec)) := by
        rw [hdef]; exact le_trans hc_all (Nat.add_le_add_left hc_k _)
      dsimp only [pSel, pDel] at hsub
      omega
    have hcard_le : (snapshotGroups st.subsets i).card ≤
        ∑ j : Fin k, (snapshotGroups st.subsets j).card :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (snapshotGroups st.subsets j).card)
        (Finset.mem_univ i)
    refine ⟨hv_goal, ?_, ?_, ?_, ?_, ?_, ⟨layoutsFin, ?_⟩, ?_⟩
    · rw [hres_eq, List.map_cons, List.sum_cons, grdMemStepCost_eq G st.subsets i u]
      dsimp only [resRec, pRec] at hc_all' ⊢
      omega
    · rw [hres_eq]; simpa [List.length_cons] using hlen_rec
    · rw [hres_eq, List.map_cons, List.sum_cons]; dsimp only [resRec, pRec]
      have hsub_eq : inducedEdgeCount (G i) (delRes.1.subsets i) =
          inducedEdgeCount (G i) ((st.subsets i).erase u) := by
        rw [show delRes.1 = GroupedPQState.deleteVertex G st i u from hres_del,
          GroupedPQState.deleteVertex_subsets, Function.update_self]
      have hstep := inducedEdgeCount_erase_add_deg (G i) huS
      omega
    · rw [hres_eq]
      intro step hstep
      rcases List.mem_cons.mp hstep with rfl | hmem_rest
      · exact ⟨rfl, huS, hopt⟩
      · exact hopt_rec step hmem_rest
    · rw [hres_eq]; exact hinv_rec
    · rw [hres_eq, hstate_eq]; exact hmem_rec
    · rw [hstate_eq]
      have hmul : (s + 1) * k * (1 + BinaryHeap.space n) =
          k * (1 + BinaryHeap.space n) + s * k * (1 + BinaryHeap.space n) := by ring
      have hf2' : s2.frontier ≤ smem.frontier + k * (1 + BinaryHeap.space n) := by
        simpa [s2, pDel, hs1'] using hf2
      have hf_rec' : sFinRec.frontier ≤ s2.frontier + s * k * (1 + BinaryHeap.space n) := hf_rec
      omega

/-- Imperative outer loop executing one pass of `Itr` over snapshot list `l`, updating each
snapshot `S_i` to the best tested subset whenever the JWDS score improves (`alg:soft-1`). -/
def itrPassMemAuxProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    List (Fin k) → (Fin k → Finset (Fin n)) →
    Memory.Prog ((Fin k → Finset (Fin n)) × List ((Fin k → Finset (Fin n)) × Fin k × Fin n))
  | [], S => pure (S, [])
  | i :: t, S => do
    let Sreset := Function.update S i Finset.univ
    let (st0, layouts0) ← initSubsetsMemProg G Sreset
    let (stFin, stepsI) ← itrSnapshotMemLoopProg G lam i (n - 1) st0 layouts0
    let bestS := bestInTrace G lam Sreset (stepsI.map Prod.fst ++ [stFin.subsets])
    let Snext := if jwdsScoreRat G S lam < jwdsScoreRat G bestS lam then bestS else S
    let (Sfin, stepsRest) ← itrPassMemAuxProg G lam t Snext
    pure (Sfin, stepsI ++ stepsRest)

/-- Full imperative `Memory.Prog` executing one outer pass of `Itr` (`i = 0, …, k - 1`) from `S₀`.
-/
def itrPassMemExecProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    Memory.Prog ((Fin k → Finset (Fin n)) × List ((Fin k → Finset (Fin n)) × Fin k × Fin n)) :=
  itrPassMemAuxProg G lam (List.finRange k) S₀

/-- Trace of inner deletion steps executed by `itrPassMemExecProg` on `Memory.spec w`. -/
def itrPassMemTrace {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    List ((Fin k → Finset (Fin n)) × Fin k × Fin n) :=
  ((Memory.spec w).clientResult smem (itrPassMemExecProg G lam S₀)).2

/-- Explicit definition of `itrPassMemTrace`. -/
theorem itrPassMemTrace_eq {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    itrPassMemTrace w smem G lam S₀ =
      ((Memory.spec w).clientResult smem (itrPassMemExecProg G lam S₀)).2 := by rfl

/-- Maximum group count `Δ = max_{r, j} |P_{jr}|` across all executed steps of
`itrPassMemExecProg`. -/
def itrPassMemMaxGroupCount {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) : ℕ :=
  (itrPassMemTrace w smem G lam S₀).foldl
    (fun acc step => max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0

/-- Explicit fold formula for `itrPassMemMaxGroupCount`. -/
theorem itrPassMemMaxGroupCount_eq {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    itrPassMemMaxGroupCount w smem G lam S₀ =
      (itrPassMemTrace w smem G lam S₀).foldl
        (fun acc step =>
          max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0 := by rfl

/-- `itrPassMemMaxGroupCount w smem G lam S₀ ≤ n`. -/
theorem itrPassMemMaxGroupCount_le_n {k n : ℕ} (w : ℕ) (smem : Memory.State)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    itrPassMemMaxGroupCount w smem G lam S₀ ≤ n := by
  unfold itrPassMemMaxGroupCount
  refine foldl_max_le _ _ 0 n (Nat.zero_le n) fun step _ => ?_
  exact Finset.sup_le fun j _ => by
    simpa only [Fintype.card_fin] using card_snapshotGroups_le step.1 j

private theorem itrPassMemAuxProg_run {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ∀ (l : List (Fin k)) (smem : Memory.State) (S : Fin k → Finset (Fin n)),
      Memory.ZeroAbove smem → Fits w n →
      Fits w (smem.frontier + l.length * (2 * k * n * (1 + BinaryHeap.space n))) →
      (Memory.spec w).ValidHistory smem
          ((Memory.spec w).clientHistory smem (itrPassMemAuxProg G lam l S)) ∧
        let res := (Memory.spec w).clientResult smem (itrPassMemAuxProg G lam l S)
        (Memory.spec w).totalCost Memory.charge smem
            ((Memory.spec w).clientHistory smem (itrPassMemAuxProg G lam l S)) ≤
          l.length * (k * n * (2 + BinaryHeap.Memory.opCost n)) +
            (res.2.map fun step => grdMemStepCost G step.1 step.2.1 step.2.2).sum ∧
        res.2.length ≤ l.length * n ∧
        (res.2.map fun step => inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤
          (l.map fun i => (G i).edgeFinset.card).sum ∧
        (∀ step ∈ res.2, step.2.2 ∈ step.1 step.2.1 ∧
          ∀ v ∈ step.1 step.2.1,
            jwdsScoreRat G (Function.update step.1 step.2.1 ((step.1 step.2.1).erase v)) lam ≤
              jwdsScoreRat G (Function.update step.1 step.2.1
                ((step.1 step.2.1).erase step.2.2)) lam) ∧
        jwdsScoreRat G S lam ≤ jwdsScoreRat G res.1 lam ∧
        (res.1 ≠ S → jwdsScoreRat G S lam < jwdsScoreRat G res.1 lam) := by
  intro l
  induction l with
  | nil =>
    intro smem S _ _ _
    simp only [itrPassMemAuxProg, client_simps, List.length_nil, Nat.zero_mul, List.map_nil,
      List.sum_nil, Nat.add_zero]
    exact ⟨trivial, le_rfl, le_rfl, le_rfl, fun _ h => False.elim (List.not_mem_nil h),
      le_rfl, fun h => False.elim (h rfl)⟩
  | cons i t ih =>
    intro smem S hz hn hfit
    let Sreset := Function.update S i Finset.univ
    have hfit_ex : Fits w (smem.frontier +
        (k * n * (1 + BinaryHeap.space n) + k * n * (1 + BinaryHeap.space n) +
          t.length * (2 * k * n * (1 + BinaryHeap.space n)))) := by
      have heq : (i :: t).length * (2 * k * n * (1 + BinaryHeap.space n)) =
          k * n * (1 + BinaryHeap.space n) + k * n * (1 + BinaryHeap.space n) +
            t.length * (2 * k * n * (1 + BinaryHeap.space n)) := by
        simp only [List.length_cons]; ring
      exact heq ▸ hfit
    have hfit_init : Fits w (smem.frontier + k * n * (1 + BinaryHeap.space n)) :=
      hfit_ex.of_le (by omega)
    let pInit := initSubsetsMemProg G Sreset
    let initRes := (Memory.spec w).clientResult smem pInit
    let s1 := (Memory.spec w).clientState smem pInit
    obtain ⟨hv_init, hc_init, hmem1, hst1, hf1⟩ :=
      Memory.triple_iff.mp (initSubsetsMemProg_triple G Sreset hz hn hfit_init)
    have hf1' : s1.frontier ≤ smem.frontier + k * n * (1 + BinaryHeap.space n) := hf1
    have hinv1 : initRes.1.Inv G := hst1 ▸ GroupedPQState.init_inv G Sreset
    have hs1_le : n - 1 ≤ (initRes.1.subsets i).card := by
      rw [show initRes.1 = GroupedPQState.init G Sreset from hst1, GroupedPQState.init_subsets]
      simp [Sreset]
    have hn1_kn : (n - 1) * k * (1 + BinaryHeap.space n) ≤ k * n * (1 + BinaryHeap.space n) :=
      Nat.mul_le_mul_right _ (by nlinarith [Nat.sub_le n 1])
    have hfit_loop : Fits w (s1.frontier + (n - 1) * k * (1 + BinaryHeap.space n)) :=
      hfit_ex.of_le (by omega)
    let pI := itrSnapshotMemLoopProg G lam i (n - 1) initRes.1 initRes.2
    let resI := (Memory.spec w).clientResult s1 pI
    let s2 := (Memory.spec w).clientState s1 pI
    obtain ⟨hv_loop, hc_loop, hlen_loop, hdeg_loop, hopt_loop, _, ⟨layouts2, hmem2⟩, hf2⟩ :=
      itrSnapshotMemLoopProg_run G lam i (n - 1) s1 initRes.1 initRes.2 hmem1 hinv1 hs1_le
        hfit_loop
    have hf2' : s2.frontier ≤ s1.frontier + (n - 1) * k * (1 + BinaryHeap.space n) := hf2
    have hdeg_i : (resI.2.map fun step =>
        inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤ (G i).edgeFinset.card := by
      have he : inducedEdgeCount (G i) (initRes.1.subsets i) = (G i).edgeFinset.card := by
        rw [show initRes.1 = GroupedPQState.init G Sreset from hst1, GroupedPQState.init_subsets]
        simp [Sreset, inducedEdgeCount_univ]
      exact he ▸ hdeg_loop
    have hz2 : Memory.ZeroAbove s2 := hmem2.zeroAbove
    have hfit_rest : Fits w (s2.frontier + t.length * (2 * k * n * (1 + BinaryHeap.space n))) :=
      hfit_ex.of_le (by omega)
    let bestS := bestInTrace G lam Sreset (resI.2.map Prod.fst ++ [resI.1.subsets])
    let Snext := if jwdsScoreRat G S lam < jwdsScoreRat G bestS lam then bestS else S
    let pRest := itrPassMemAuxProg G lam t Snext
    let resRest := (Memory.spec w).clientResult s2 pRest
    obtain ⟨hv_rest, hc_rest, hlen_rest, hdeg_rest, hopt_rest, hsc_rest, hlt_rest⟩ :=
      ih s2 Snext hz2 hn hfit_rest
    obtain ⟨hv_p, hc_p, hres_p, _⟩ :=
      bind_pure_run (fun p => (p.1, resI.2 ++ p.2)) hv_rest
    obtain ⟨hv_mid, hc_mid, hres_mid, _⟩ := prog_bind_run pI
      (fun rI => do
        let bestS := bestInTrace G lam Sreset (rI.2.map Prod.fst ++ [rI.1.subsets])
        let Snext := if jwdsScoreRat G S lam < jwdsScoreRat G bestS lam then bestS else S
        let (Sfin, stepsRest) ← itrPassMemAuxProg G lam t Snext
        pure (Sfin, rI.2 ++ stepsRest)) hv_loop hv_p
    obtain ⟨hv_all, hc_all, hres_all, _⟩ := prog_bind_run pInit
      (fun r0 => do
        let (stFin, stepsI) ← itrSnapshotMemLoopProg G lam i (n - 1) r0.1 r0.2
        let bestS := bestInTrace G lam Sreset (stepsI.map Prod.fst ++ [stFin.subsets])
        let Snext := if jwdsScoreRat G S lam < jwdsScoreRat G bestS lam then bestS else S
        let (Sfin, stepsRest) ← itrPassMemAuxProg G lam t Snext
        pure (Sfin, stepsI ++ stepsRest)) hv_init hv_mid
    have hdef : itrPassMemAuxProg G lam (i :: t) S =
        (pInit >>= fun r0 => do
          let (stFin, stepsI) ← itrSnapshotMemLoopProg G lam i (n - 1) r0.1 r0.2
          let bestS := bestInTrace G lam Sreset (stepsI.map Prod.fst ++ [stFin.subsets])
          let Snext := if jwdsScoreRat G S lam < jwdsScoreRat G bestS lam then bestS else S
          let (Sfin, stepsRest) ← itrPassMemAuxProg G lam t Snext
          pure (Sfin, stepsI ++ stepsRest)) := rfl
    have hres_eq : (Memory.spec w).clientResult smem (itrPassMemAuxProg G lam (i :: t) S) =
        (resRest.1, resI.2 ++ resRest.2) := by
      rw [hdef, hres_all]; exact hres_mid.trans hres_p
    have hc_all' : (Memory.spec w).totalCost Memory.charge smem
          ((Memory.spec w).clientHistory smem (itrPassMemAuxProg G lam (i :: t) S)) ≤
        (Memory.spec w).totalCost Memory.charge smem ((Memory.spec w).clientHistory smem pInit) +
          ((Memory.spec w).totalCost Memory.charge s1 ((Memory.spec w).clientHistory s1 pI) +
            (Memory.spec w).totalCost Memory.charge s2
              ((Memory.spec w).clientHistory s2 pRest)) := by
      rw [hdef]
      exact le_trans hc_all (Nat.add_le_add_left (le_trans hc_mid (Nat.add_le_add_left hc_p _)) _)
    have hsc_step : jwdsScoreRat G S lam ≤ jwdsScoreRat G Snext lam := by
      dsimp only [Snext]; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]
    refine ⟨hdef ▸ hv_all, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq, List.map_append, List.sum_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hc_loop' : (Memory.spec w).totalCost Memory.charge s1
          ((Memory.spec w).clientHistory s1 pI) ≤
          (resI.2.map fun step => grdMemStepCost G step.1 step.2.1 step.2.2).sum := hc_loop
      dsimp only [pInit, pRest, resRest] at hc_all' ⊢; omega
    · rw [hres_eq, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hlen_loop' : resI.2.length = n - 1 := hlen_loop
      dsimp only [resRest, pRest]; have hn1 : n - 1 ≤ n := Nat.sub_le n 1; omega
    · rw [hres_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      dsimp only [resRest, pRest]; omega
    · rw [hres_eq]
      intro step hstep
      rcases List.mem_append.mp hstep with hI | hRest
      · obtain ⟨hi_eq, hu_mem, hopt_i⟩ := hopt_loop step hI
        exact hi_eq ▸ ⟨hu_mem, hopt_i⟩
      · exact hopt_rest step hRest
    · rw [hres_eq]; exact hsc_step.trans hsc_rest
    · rw [hres_eq]
      intro hne
      dsimp only [resRest, pRest] at hne
      by_cases hlt : jwdsScoreRat G S lam < jwdsScoreRat G bestS lam
      · have hsn' : Snext = bestS := by simp only [Snext, hlt, ↓reduceIte]
        exact (hsn' ▸ hlt).trans_le hsc_rest
      · have hsn' : Snext = S := by simp only [Snext, hlt, ↓reduceIte]
        exact hsc_step.trans_lt (hlt_rest (hsn' ▸ hne))

/-- Full execution theorem for `itrPassMemExecProg` in `Memory.spec w`: proves `ValidHistory`,
step count `≤ k * n`, edge-peeling bound `∑ deg ≤ totalEdges G`, local optimality in the active
snapshot of every executed step, an explicit `(Memory.spec w).totalCost Memory.charge` bound, and
score monotonicity / strict improvement on change. -/
theorem itrPassMemExecProg_run {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n))
    {s₀ : Memory.State} (hz : Memory.ZeroAbove s₀) (hn : Fits w n)
    (hfit : Fits w (s₀.frontier + 2 * k ^ 2 * n * (1 + BinaryHeap.space n))) :
    (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (itrPassMemExecProg G lam S₀)) ∧
      (itrPassMemTrace w s₀ G lam S₀).length ≤ k * n ∧
      ((itrPassMemTrace w s₀ G lam S₀).map fun step =>
        inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤ totalEdges G ∧
      (∀ step ∈ itrPassMemTrace w s₀ G lam S₀, step.2.2 ∈ step.1 step.2.1 ∧
        ∀ v ∈ step.1 step.2.1,
          jwdsScoreRat G (Function.update step.1 step.2.1 ((step.1 step.2.1).erase v)) lam ≤
            jwdsScoreRat G (Function.update step.1 step.2.1 ((step.1 step.2.1).erase step.2.2))
              lam) ∧
      (Memory.spec w).totalCost Memory.charge s₀
          ((Memory.spec w).clientHistory s₀ (itrPassMemExecProg G lam S₀)) ≤
        k * (k * n * (2 + BinaryHeap.Memory.opCost n)) +
          ((itrPassMemTrace w s₀ G lam S₀).map fun step =>
            grdMemStepCost G step.1 step.2.1 step.2.2).sum ∧
      jwdsScoreRat G S₀ lam ≤
        jwdsScoreRat G ((Memory.spec w).clientResult s₀ (itrPassMemExecProg G lam S₀)).1 lam ∧
      (((Memory.spec w).clientResult s₀ (itrPassMemExecProg G lam S₀)).1 ≠ S₀ →
        jwdsScoreRat G S₀ lam <
          jwdsScoreRat G
            ((Memory.spec w).clientResult s₀ (itrPassMemExecProg G lam S₀)).1 lam) := by
  have hfit' : Fits w (s₀.frontier + (List.finRange k).length *
      (2 * k * n * (1 + BinaryHeap.space n))) := by
    rwa [show (List.finRange k).length * (2 * k * n * (1 + BinaryHeap.space n)) =
      2 * k ^ 2 * n * (1 + BinaryHeap.space n) by simp only [List.length_finRange]; ring]
  obtain ⟨hv, hcost, hlen, hdeg, hopt, hsc, hlt⟩ :=
    itrPassMemAuxProg_run G lam (List.finRange k) s₀ S₀ hz hn hfit'
  have hsum_edges : ((List.finRange k).map fun i => (G i).edgeFinset.card).sum = totalEdges G := by
    rw [← List.sum_toFinset _ (List.nodup_finRange k), totalEdges_eq]
    congr 1; ext x; simp
  exact ⟨hv,
    by simpa [itrPassMemTrace, itrPassMemExecProg, List.length_finRange] using hlen,
    by simpa [itrPassMemTrace, itrPassMemExecProg, hsum_edges] using hdeg,
    hopt,
    by simpa [itrPassMemTrace, itrPassMemExecProg, List.length_finRange] using hcost,
    hsc, hlt⟩

/-- **Proposition 3 (`prop:soft2`, imperative `Memory.spec w` non-asymptotic bound)**:
the actual `(Memory.spec w).totalCost Memory.charge` of `itrPassMemExecProg G lam S₀` is bounded by
`88 * (n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))`. -/
theorem itrPassMem_runningTime_le {k n w : ℕ} (hk : 1 ≤ k)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ)
    (S₀ : Fin k → Finset (Fin n)) {s₀ : Memory.State} (hz : Memory.ZeroAbove s₀)
    (hnf : Fits w n)
    (hfit : Fits w (s₀.frontier + 2 * k ^ 2 * n * (1 + BinaryHeap.space n))) :
    (Memory.spec w).totalCost Memory.charge s₀
        ((Memory.spec w).clientHistory s₀ (itrPassMemExecProg G lam S₀)) ≤
      88 * (n * k ^ 2 * itrPassMemMaxGroupCount w s₀ G lam S₀ +
        totalEdges G * (Nat.log 2 n + 1) +
        k ^ 2 * n * (k + (Nat.log 2 n + 1))) := by
  obtain ⟨_, hlen, hdeg, _, hcost, _, _⟩ := itrPassMemExecProg_run G lam S₀ hz hnf hfit
  exact le_trans hcost (runningTime_memCost_le hk G (itrPassMemTrace w s₀ G lam S₀) hlen hdeg)

/-- **Proposition 3 (`prop:soft2`, imperative `Memory.spec w` worst-case bound)**:
the actual `(Memory.spec w).totalCost Memory.charge` of `itrPassMemExecProg G lam S₀` is bounded by
`264 * (n² k² + m (log₂ n + 1) + k³ n)`. -/
theorem itrPassMem_runningTime_le_worstCase {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ)
    (S₀ : Fin k → Finset (Fin n)) {s₀ : Memory.State} (hz : Memory.ZeroAbove s₀)
    (hnf : Fits w n)
    (hfit : Fits w (s₀.frontier + 2 * k ^ 2 * n * (1 + BinaryHeap.space n))) :
    (Memory.spec w).totalCost Memory.charge s₀
        ((Memory.spec w).clientHistory s₀ (itrPassMemExecProg G lam S₀)) ≤
      264 * (n ^ 2 * k ^ 2 + totalEdges G * (Nat.log 2 n + 1) + k ^ 3 * n) := by
  have h1 := itrPassMem_runningTime_le hk G lam S₀ hz hnf hfit
  have h2 := runtime_bound_le_worstCase (k := k) (m := totalEdges G) hn
    (itrPassMemMaxGroupCount_le_n w s₀ G lam S₀)
  omega

/-! ### Uniform `Asymptotics.IsBigO` Bounds on `(Memory.spec w).totalCost Memory.charge` -/

/-- A valid nonempty JWDS graph sequence input equipped with a word-RAM machine word width `w` and
initial memory state `s₀` satisfying `ZeroAbove`, `Fits w n`, and sufficient heap-space capacity for
both `grdMemExecProg` and `itrPassMemExecProg`. -/
structure JWDSMemInput where
  /-- Number of graph snapshots `k ≥ 1`. -/
  k : ℕ
  /-- Number of vertices `n ≥ 1`. -/
  n : ℕ
  /-- Nonempty snapshot count hypothesis `1 ≤ k`. -/
  hk : 1 ≤ k
  /-- Nonempty vertex count hypothesis `1 ≤ n`. -/
  hn : 1 ≤ n
  /-- Word size `w` in bits. -/
  w : ℕ
  /-- Initial word-RAM memory state. -/
  s₀ : Memory.State
  /-- Memory above `s₀.frontier` is zeroed. -/
  hz : Memory.ZeroAbove s₀
  /-- Vertex count `n` fits in a `w`-bit word. -/
  hnf : Fits w n
  /-- Frontier headroom fits all allocated heaps for `Grd` and `Itr`. -/
  hfit : Fits w (s₀.frontier + (k + 2 * k ^ 2 * n) * (1 + BinaryHeap.space n))
  /-- Snapshot graph sequence `G : Fin k → SimpleGraph (Fin n)`. -/
  graphs : Fin k → SimpleGraph (Fin n)
  /-- Decidable adjacency on every snapshot. -/
  decAdj : ∀ i, DecidableRel (graphs i).Adj
  /-- Rational Jaccard weight `λ`. -/
  lam : ℚ
  /-- Initial subgraph sequence `S₀` for `Itr`. -/
  initSubsets : Fin k → Finset (Fin n)

attribute [local instance] JWDSMemInput.decAdj

private theorem JWDSMemInput.hfit_grd (x : JWDSMemInput) :
    Fits x.w (x.s₀.frontier + (x.k + x.k ^ 2 * x.n) * (1 + BinaryHeap.space x.n)) :=
  x.hfit.of_le (by nlinarith [Nat.zero_le (x.k ^ 2 * x.n * (1 + BinaryHeap.space x.n))])

private theorem JWDSMemInput.hfit_itr (x : JWDSMemInput) :
    Fits x.w (x.s₀.frontier + 2 * x.k ^ 2 * x.n * (1 + BinaryHeap.space x.n)) :=
  x.hfit.of_le (by nlinarith [Nat.zero_le (x.k * (1 + BinaryHeap.space x.n))])

/-- **Proposition 2 (`prop:soft1`, imperative `Memory.spec w` `IsBigO` form)**:
`(Memory.spec w).totalCost Memory.charge` of `grdMemExecProg` is
`O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))` uniformly over all `JWDSMemInput`. -/
theorem grdMem_runningTime_isBigO :
    (fun x : JWDSMemInput =>
      ((Memory.spec x.w).totalCost Memory.charge x.s₀
        ((Memory.spec x.w).clientHistory x.s₀ (grdMemExecProg x.graphs x.lam)) : ℝ)) =O[⊤]
    (fun x : JWDSMemInput =>
      ((x.n * x.k ^ 2 * grdMemMaxGroupCount x.w x.s₀ x.graphs x.lam +
        totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 2 * x.n * (x.k + (Nat.log 2 x.n + 1)) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨88, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast grdMem_runningTime_le x.hk x.hn x.graphs x.lam x.hz x.hnf x.hfit_grd

/-- **Proposition 2 (`prop:soft1`, imperative `Memory.spec w` worst-case `IsBigO` form)**:
`(Memory.spec w).totalCost Memory.charge` of `grdMemExecProg` is
`O(n² k² + m (log₂ n + 1) + k³ n)` uniformly over all `JWDSMemInput`. -/
theorem grdMem_runningTime_isBigO_worstCase :
    (fun x : JWDSMemInput =>
      ((Memory.spec x.w).totalCost Memory.charge x.s₀
        ((Memory.spec x.w).clientHistory x.s₀ (grdMemExecProg x.graphs x.lam)) : ℝ)) =O[⊤]
    (fun x : JWDSMemInput =>
      ((x.n ^ 2 * x.k ^ 2 + totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 3 * x.n : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨264, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast grdMem_runningTime_le_worstCase x.hk x.hn x.graphs x.lam x.hz x.hnf x.hfit_grd

/-- **Proposition 3 (`prop:soft2`, imperative `Memory.spec w` `IsBigO` form)**:
`(Memory.spec w).totalCost Memory.charge` of `itrPassMemExecProg` is
`O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))` uniformly over all `JWDSMemInput`. -/
theorem itrPassMem_runningTime_isBigO :
    (fun x : JWDSMemInput =>
      ((Memory.spec x.w).totalCost Memory.charge x.s₀
        ((Memory.spec x.w).clientHistory x.s₀
          (itrPassMemExecProg x.graphs x.lam x.initSubsets)) : ℝ)) =O[⊤]
    (fun x : JWDSMemInput =>
      ((x.n * x.k ^ 2 * itrPassMemMaxGroupCount x.w x.s₀ x.graphs x.lam x.initSubsets +
        totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 2 * x.n * (x.k + (Nat.log 2 x.n + 1)) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨88, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast itrPassMem_runningTime_le x.hk x.graphs x.lam x.initSubsets x.hz x.hnf x.hfit_itr

/-- **Proposition 3 (`prop:soft2`, imperative `Memory.spec w` worst-case `IsBigO` form)**:
`(Memory.spec w).totalCost Memory.charge` of `itrPassMemExecProg` is
`O(n² k² + m (log₂ n + 1) + k³ n)` uniformly over all `JWDSMemInput`. -/
theorem itrPassMem_runningTime_isBigO_worstCase :
    (fun x : JWDSMemInput =>
      ((Memory.spec x.w).totalCost Memory.charge x.s₀
        ((Memory.spec x.w).clientHistory x.s₀
          (itrPassMemExecProg x.graphs x.lam x.initSubsets)) : ℝ)) =O[⊤]
    (fun x : JWDSMemInput =>
      ((x.n ^ 2 * x.k ^ 2 + totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 3 * x.n : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨264, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast itrPassMem_runningTime_le_worstCase x.hk x.hn x.graphs x.lam x.initSubsets x.hz
    x.hnf x.hfit_itr

/-! ### Unconditional Non-Degenerate Joint Witness on Example 1 (`toyGraphs`) -/

/-- Non-degenerate joint witness on Example 1 (`k = 3`, `n = 6`, `λ = 3/10`, `w = 32`)
inhabiting `JWDSMemInput` and verifying full `ValidHistory`, optimal step traces, edge-peeling
counts, and `(Memory.spec 32).totalCost Memory.charge` bounds for both `grdMemExecProg` and
`itrPassMemExecProg`. -/
theorem toyGraphs_mem_witness :
    ∃ x : JWDSMemInput,
      x.k = 3 ∧ x.n = 6 ∧ x.w = 32 ∧
      (Memory.spec x.w).ValidHistory x.s₀
        ((Memory.spec x.w).clientHistory x.s₀ (grdMemExecProg x.graphs x.lam)) ∧
      (grdMemTrace x.w x.s₀ x.graphs x.lam).length = 18 ∧
      (Memory.spec x.w).ValidHistory x.s₀
        ((Memory.spec x.w).clientHistory x.s₀
          (itrPassMemExecProg x.graphs x.lam x.initSubsets)) ∧
      (itrPassMemTrace x.w x.s₀ x.graphs x.lam x.initSubsets).length ≤ 18 := by
  let s0 : Memory.State := ⟨fun _ => 0, 0⟩
  let x : JWDSMemInput :=
    { k := 3, n := 6, hk := by decide, hn := by decide, w := 32, s₀ := s0,
      hz := fun _ _ => rfl, hnf := by simp [Fits],
      hfit := by simp [s0, Fits, BinaryHeap.space],
      graphs := ToyExample.toyGraphs, decAdj := fun _ => inferInstance,
      lam := 3 / 10, initSubsets := ToyExample.toySubsets }
  have hgrd := grdMemExecProg_run x.graphs x.lam x.hz x.hnf x.hfit_grd
  have hitr := itrPassMemExecProg_run x.graphs x.lam x.initSubsets x.hz x.hnf x.hfit_itr
  exact ⟨x, rfl, rfl, rfl, hgrd.1, hgrd.2.1, hitr.1, hitr.2.1⟩

end Papers.arxiv_2308_15936
