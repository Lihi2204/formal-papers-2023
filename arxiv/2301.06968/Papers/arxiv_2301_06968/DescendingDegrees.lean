module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannick Borowitz, Ernestine Großmann,
   Christian Schulz, "Engineering Fully Dynamic $\Delta$-Orientation Algorithms",
   arXiv:2301.06968, https://arxiv.org/abs/2301.06968. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06968.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descending Degrees Algorithm and Worst-Case $O(\Delta^3)$ Complexity Proof

This module formalizes Algorithm 3 (`algo:DecDegree`, Section 3.2.3, lines 498–536) and its
complete prose running-time proof (line 503) from Borowitz, Großmann, and Schulz,
*Engineering Fully Dynamic $\Delta$-Orientation Algorithms* (`arXiv:2301.06968`).

## Main definitions

- `argminOutNeighbor`: selects a minimum-out-degree out-neighbor `v ∈ Adj[u]` (breaking ties
  canonically via `[LinearOrder V]`).
- `DescResult`, `descendingDegrees`: well-founded recursive implementation of
  `DescendingDegrees(u)` terminating on `outDegree D u` (with zero fuel parameters), returning
  the updated digraph, Boolean change flag, flip count (path length), and neighbor-scan count.
- `DescWhileResult`, `descendingDegreesWhile`, `descendingDegreesInsert`,
  `descendingDegreesDelete`: the `while DescendingDegrees(u)` loop and full dynamic insertion
  and deletion routines from Algorithm 3.

## Main results

- `descendingDegrees_isOrientationOf`: `DescendingDegrees(u)` preserves valid orientations.
- `descendingDegrees_outDegree_self_of_changed`: whenever `DescendingDegrees(u)` returns
  `true`, `outDegree u` decreases by **exactly `1`** (the recursive call from `v` never flips
  an arc back into `u`).
- `descendingDegrees_maxOutDegree_le`: a call to `DescendingDegrees(u)` never increases
  `maxOutDegree`.
- `descendingDegrees_flips_le`, `descendingDegrees_scanSteps_le`: a single call to
  `DescendingDegrees(u)` discovers a path of length at most `outDegree D u ≤ Δ` and performs at
  most `Δ * (Δ + 1) / 2` neighbor scans ($O(\Delta^2)$, Section 3.2.3 line 503).
- `descendingDegreesInsert_correct_and_cubic_bound`: the `while` loop executes at most
  `outDegree D₁ u ≤ Δ` successful iterations (`≤ Δ + 1` total calls), performing at most
  `Δ * (Δ + 1) / 2` flips and at most `(Δ + 1)^2 * Δ / 2` neighbor scans (`≤ 2 * Δ^3` for
  `Δ ≥ 1`), establishing the paper's $O(\Delta^3)$ worst-case insertion bound.
- `descendingDegreesDelete_correct`: deletion preserves orientations and never increases
  `maxOutDegree`.
-/

public section

namespace Papers.arxiv_2301_06968

open Finset

section DescendingDegrees

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Select a minimum-out-degree out-neighbor of `u` in `D`, breaking ties by `[LinearOrder V]`. -/
noncomputable def argminOutNeighbor (D : Digraph V) (u : V) : Option V := by
  classical
  let N := outNeighbors D u
  exact
    if hN : N.Nonempty then
      let m := (N.image (outDegree D)).min' (hN.image _)
      let mins := N.filter (fun v ↦ outDegree D v = m)
      have hmins : mins.Nonempty := by
        have hm : m ∈ N.image (outDegree D) := Finset.min'_mem _ _
        rcases Finset.mem_image.1 hm with ⟨v, hv, hvm⟩
        exact ⟨v, Finset.mem_filter.2 ⟨hv, hvm⟩⟩
      some (mins.min' hmins)
    else
      none

/-- Specification of `argminOutNeighbor`: whenever it returns `some v`, `D.Adj u v` holds and
`v` attains the minimum out-degree among all out-neighbors of `u`. -/
theorem argminOutNeighbor_spec {D : Digraph V} {u v : V}
    (hv : argminOutNeighbor D u = some v) :
    D.Adj u v ∧ ∀ w : V, D.Adj u w → outDegree D v ≤ outDegree D w := by
  classical
  unfold argminOutNeighbor at hv
  dsimp only at hv
  split_ifs at hv with hN
  · simp only [Option.some.injEq] at hv
    subst hv
    have hmem := Finset.min'_mem
      ((outNeighbors D u).filter fun x ↦
        outDegree D x = ((outNeighbors D u).image (outDegree D)).min' (hN.image _))
      (by
        rcases Finset.mem_image.1 (Finset.min'_mem _ (hN.image (outDegree D))) with ⟨x, hx, hxm⟩
        exact ⟨x, Finset.mem_filter.2 ⟨hx, hxm⟩⟩)
    rw [Finset.mem_filter, mem_outNeighbors] at hmem
    refine ⟨hmem.1, fun w hw ↦ ?_⟩
    rw [hmem.2]
    exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨w, mem_outNeighbors.2 hw, rfl⟩)

omit [Fintype V] [LinearOrder V] in
/-- For any digraph `D` and vertices `u, v`, flipping `(u, v)` increases `outDegree v` by at
most `1`. -/
private theorem outDegree_flipEdge_target_le [Finite V] (D : Digraph V) (u v : V) :
    outDegree (flipEdge D u v) v ≤ outDegree D v + 1 := by
  classical
  have := Fintype.ofFinite V
  rw [outDegree_eq_card_outNeighbors, outDegree_eq_card_outNeighbors]
  have hsub : outNeighbors (flipEdge D u v) v ⊆ insert u (outNeighbors D v) := by
    intro w hw
    rw [mem_outNeighbors, flipEdge_adj] at hw
    rcases hw with ⟨hvw, _⟩ | ⟨_, rfl⟩
    · exact Finset.mem_insert_of_mem (mem_outNeighbors.2 hvw)
    · exact Finset.mem_insert_self _ _
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le u _)

/-- Result of a single call to `DescendingDegrees(u)` (Algorithm 3). -/
structure DescResult (V : Type*) where
  /-- Digraph produced after the recursive chain of descending swaps. -/
  digraph : Digraph V
  /-- `true` iff at least one edge swap was performed at `u`. -/
  changed : Bool
  /-- Number of edge flips performed in this recursive call (discovered path length). -/
  flips : ℕ
  /-- Number of out-neighbor entries scanned during this recursive call. -/
  scanSteps : ℕ

/-- **Procedure `DescendingDegrees(u)` (Algorithm 3, lines 519–528)**: finds a minimum-degree
out-neighbor `v` of `u`; if `outDegree D v + 1 < outDegree D u`, flips `(u, v)`, recurses on
`v`, and returns `true`; otherwise returns `false`. Terminates unconditionally by well-founded
recursion on `outDegree D u`. -/
noncomputable def descendingDegrees (D : Digraph V) (u : V) : DescResult V :=
  match argminOutNeighbor D u with
  | none => ⟨D, false, 0, outDegree D u⟩
  | some v =>
    if himpr : outDegree D v + 1 < outDegree D u then
      let D₁ := flipEdge D u v
      have : outDegree D₁ v < outDegree D u :=
        lt_of_le_of_lt (outDegree_flipEdge_target_le D u v) himpr
      let recRes := descendingDegrees D₁ v
      ⟨recRes.digraph, true, recRes.flips + 1, outDegree D u + recRes.scanSteps⟩
    else
      ⟨D, false, 0, outDegree D u⟩
termination_by outDegree D u

/-- Master single-call invariant for `descendingDegrees D u` proved by strong induction on
`outDegree D u` (Section 3.2.3, line 503). -/
private theorem descendingDegrees_master {G : SimpleGraph V} :
    ∀ (d : ℕ) (D : Digraph V) (u : V),
      IsOrientationOf D G → outDegree D u = d →
      let res := descendingDegrees D u
      IsOrientationOf res.digraph G ∧
      (∀ w : V, w ≠ u → outDegree D u ≤ outDegree D w →
        outDegree res.digraph w = outDegree D w) ∧
      (∀ w : V, outDegree res.digraph w ≤ max (outDegree D w) (outDegree D u - 1)) ∧
      (res.changed = true → outDegree res.digraph u = outDegree D u - 1 ∧ 2 ≤ outDegree D u) ∧
      (res.changed = false → res.digraph = D ∧ res.flips = 0 ∧ res.scanSteps = outDegree D u) ∧
      res.flips ≤ outDegree D u ∧
      2 * res.scanSteps ≤ outDegree D u * (outDegree D u + 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro D u hD hdu
    rw [descendingDegrees]
    cases hopt : argminOutNeighbor D u with
    | none =>
      dsimp only
      refine ⟨hD, fun _ _ _ ↦ rfl, fun w ↦ le_max_left _ _,
        fun h ↦ by simp at h, fun _ ↦ ⟨rfl, rfl, rfl⟩, Nat.zero_le _, ?_⟩
      rcases eq_or_ne (outDegree D u) 0 with h0 | hpos
      · simp [h0]
      · have h1 : 1 ≤ outDegree D u := Nat.pos_of_ne_zero hpos
        nlinarith
    | some v =>
      dsimp only
      split_ifs with himpr
      · dsimp only
        have huv : D.Adj u v := (argminOutNeighbor_spec hopt).1
        have hne : u ≠ v := hD.ne_of_adj huv
        let D₁ := flipEdge D u v
        have hD₁ : IsOrientationOf D₁ G := hD.flipEdge huv
        have hdu₁ : outDegree D₁ u = outDegree D u - 1 := outDegree_flipEdge_self hD huv
        have hdv₁ : outDegree D₁ v = outDegree D v + 1 := outDegree_flipEdge_target hD huv
        have hlt : outDegree D₁ v < d := by omega
        have hrec := ih (outDegree D₁ v) hlt D₁ v hD₁ rfl
        dsimp only at hrec
        rcases hrec with ⟨hDrec, hhigh, hbound, _, _, hflips, hscans⟩
        refine ⟨hDrec, ?_, ?_, ?_, fun h ↦ by simp at h, ?_, ?_⟩
        · intro w hwu hdegw
          have hwv : w ≠ v := fun h ↦ by subst h; omega
          have hwD₁ : outDegree D₁ w = outDegree D w := outDegree_flipEdge_of_ne hwu hwv
          have hge : outDegree D₁ v ≤ outDegree D₁ w := by omega
          rw [hhigh w hwv hge, hwD₁]
        · intro w
          have hbw := hbound w
          by_cases hwu : w = u
          · subst w
            have hle1 : outDegree D₁ u ≤ outDegree D u - 1 := by omega
            have hle2 : outDegree D₁ v - 1 ≤ outDegree D u - 1 := by omega
            exact hbw.trans ((max_le hle1 hle2).trans (le_max_right _ _))
          · by_cases hwv : w = v
            · subst w
              have hle1 : outDegree D₁ v ≤ outDegree D u - 1 := by omega
              have hle2 : outDegree D₁ v - 1 ≤ outDegree D u - 1 := by omega
              exact hbw.trans ((max_le hle1 hle2).trans (le_max_right _ _))
            · rw [outDegree_flipEdge_of_ne hwu hwv] at hbw
              have hle2 : outDegree D₁ v - 1 ≤ outDegree D u - 1 := by omega
              exact hbw.trans (max_le_max_left _ hle2)
        · intro _
          have hge_u : outDegree D₁ v ≤ outDegree D₁ u := by omega
          exact ⟨by rw [hhigh u hne hge_u, hdu₁], by omega⟩
        · change (descendingDegrees D₁ v).flips + 1 ≤ outDegree D u
          omega
        · change 2 * (outDegree D u + (descendingDegrees D₁ v).scanSteps) ≤
              outDegree D u * (outDegree D u + 1)
          have hdv_le : outDegree D₁ v ≤ outDegree D u - 1 := by omega
          have hsq : outDegree D₁ v * (outDegree D₁ v + 1) ≤
              (outDegree D u - 1) * outDegree D u := by
            have h1 : outDegree D₁ v + 1 ≤ outDegree D u := by omega
            exact Nat.mul_le_mul hdv_le h1
          have hmul : 2 * outDegree D u + (outDegree D u - 1) * outDegree D u =
              outDegree D u * (outDegree D u + 1) := by
            have hpos : 1 ≤ outDegree D u := by omega
            zify [hpos]
            ring
          omega
      · dsimp only
        refine ⟨hD, fun _ _ _ ↦ rfl, fun w ↦ le_max_left _ _,
          fun h ↦ by simp at h, fun _ ↦ ⟨rfl, rfl, rfl⟩, Nat.zero_le _, ?_⟩
        rcases eq_or_ne (outDegree D u) 0 with h0 | hpos
        · simp [h0]
        · have h1 : 1 ≤ outDegree D u := Nat.pos_of_ne_zero hpos
          nlinarith

/-- A single call `descendingDegrees D u` preserves valid orientations of `G`. -/
theorem descendingDegrees_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u : V) :
    IsOrientationOf (descendingDegrees D u).digraph G :=
  (descendingDegrees_master (outDegree D u) D u hD rfl).1

/-- Whenever `descendingDegrees D u` returns `true`, `outDegree u` decreases by exactly `1`
(Section 3.2.3, line 503). -/
theorem descendingDegrees_outDegree_self_of_changed {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u : V} (hch : (descendingDegrees D u).changed = true) :
    outDegree (descendingDegrees D u).digraph u = outDegree D u - 1 :=
  ((descendingDegrees_master (outDegree D u) D u hD rfl).2.2.2.1 hch).1

/-- Whenever `descendingDegrees D u` returns `false`, the digraph is unchanged and every
out-neighbor of `u` already has out-degree at least `outDegree D u - 1`. -/
theorem descendingDegrees_of_not_changed {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u : V} (hch : (descendingDegrees D u).changed = false) :
    (descendingDegrees D u).digraph = D ∧
      ∀ v : V, D.Adj u v → outDegree D u - 1 ≤ outDegree D v := by
  refine ⟨((descendingDegrees_master (outDegree D u) D u hD rfl).2.2.2.2.1 hch).1, ?_⟩
  intro v huv
  rw [descendingDegrees] at hch
  cases hopt : argminOutNeighbor D u with
  | none =>
    exfalso
    classical
    unfold argminOutNeighbor at hopt
    dsimp only at hopt
    have hne : (outNeighbors D u).Nonempty := ⟨v, mem_outNeighbors.2 huv⟩
    simp [hne] at hopt
  | some w =>
    rw [hopt] at hch
    dsimp only at hch
    split_ifs at hch with himpr
    · have hwle := (argminOutNeighbor_spec hopt).2 v huv
      omega

/-- A single call `descendingDegrees D u` never increases `maxOutDegree`. -/
theorem descendingDegrees_maxOutDegree_le {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u : V) :
    maxOutDegree (descendingDegrees D u).digraph ≤ maxOutDegree D := by
  have hbound := (descendingDegrees_master (outDegree D u) D u hD rfl).2.2.1
  rw [maxOutDegree_le_iff]
  intro w
  refine (hbound w).trans (max_le (outDegree_le_maxOutDegree D w) ?_)
  exact (Nat.sub_le _ _).trans (outDegree_le_maxOutDegree D u)

/-- **Single-call path length bound (Section 3.2.3, line 503)**: a single call to
`descendingDegrees D u` performs at most `outDegree D u ≤ maxOutDegree D` edge flips. -/
theorem descendingDegrees_flips_le {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u : V) :
    (descendingDegrees D u).flips ≤ outDegree D u ∧
      (descendingDegrees D u).flips ≤ maxOutDegree D := by
  have h1 := (descendingDegrees_master (outDegree D u) D u hD rfl).2.2.2.2.2.1
  exact ⟨h1, h1.trans (outDegree_le_maxOutDegree D u)⟩

/-- **Single-call $O(\Delta^2)$ running-time bound (Section 3.2.3, line 503)**: a single call
to `descendingDegrees D u` inspects at most `outDegree D u * (outDegree D u + 1) / 2` neighbor
entries (hence at most `Δ * (Δ + 1) / 2 = O(Δ^2)`). -/
theorem descendingDegrees_scanSteps_le {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u : V) :
    2 * (descendingDegrees D u).scanSteps ≤ outDegree D u * (outDegree D u + 1) ∧
      2 * (descendingDegrees D u).scanSteps ≤ maxOutDegree D * (maxOutDegree D + 1) := by
  have h1 := (descendingDegrees_master (outDegree D u) D u hD rfl).2.2.2.2.2.2
  have hdu := outDegree_le_maxOutDegree D u
  exact ⟨h1, h1.trans (Nat.mul_le_mul hdu (Nat.add_le_add_right hdu 1))⟩

/-- Result of the `while DescendingDegrees(u)` loop in Algorithm 3. -/
structure DescWhileResult (V : Type*) where
  /-- Final digraph after the `while` loop terminates. -/
  digraph : Digraph V
  /-- Number of successful (`true`) iterations of `DescendingDegrees(u)`. -/
  trueIterations : ℕ
  /-- Total number of calls to `DescendingDegrees(u)` (including the terminating `false` call). -/
  totalCalls : ℕ
  /-- Total edge flips performed across all iterations. -/
  totalFlips : ℕ
  /-- Total out-neighbor scans performed across all iterations. -/
  totalScanSteps : ℕ

/-- **`while DescendingDegrees(u)` loop (Algorithm 3, line 515)**: repeatedly calls
`descendingDegrees` on `u` until it returns `false`. On valid orientations, `res.changed = true`
always implies `outDegree res.digraph u < outDegree D u`, ensuring well-founded termination on
`outDegree D u`. -/
noncomputable def descendingDegreesWhile (D : Digraph V) (u : V) : DescWhileResult V :=
  let res := descendingDegrees D u
  if hstep : res.changed = true ∧ outDegree res.digraph u < outDegree D u then
    have : outDegree res.digraph u < outDegree D u := hstep.2
    let next := descendingDegreesWhile res.digraph u
    ⟨next.digraph, next.trueIterations + 1, next.totalCalls + 1,
      res.flips + next.totalFlips, res.scanSteps + next.totalScanSteps⟩
  else
    ⟨res.digraph, 0, 1, res.flips, res.scanSteps⟩
termination_by outDegree D u

/-- Master invariant for `descendingDegreesWhile D u` proved by strong induction on
`outDegree D u` (Section 3.2.3, line 503). -/
private theorem descendingDegreesWhile_master {G : SimpleGraph V} :
    ∀ (d : ℕ) (D : Digraph V) (u : V),
      IsOrientationOf D G → outDegree D u = d →
      let wres := descendingDegreesWhile D u
      IsOrientationOf wres.digraph G ∧
      maxOutDegree wres.digraph ≤ maxOutDegree D ∧
      wres.trueIterations ≤ outDegree D u ∧
      wres.totalCalls = wres.trueIterations + 1 ∧
      2 * wres.totalFlips ≤ outDegree D u * (outDegree D u + 1) ∧
      2 * wres.totalScanSteps ≤
        (outDegree D u + 1) * (outDegree D u * (outDegree D u + 1)) ∧
      (∀ v : V, wres.digraph.Adj u v →
        outDegree wres.digraph u - 1 ≤ outDegree wres.digraph v) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro D u hD hdu
    rw [descendingDegreesWhile]
    dsimp only
    let res := descendingDegrees D u
    have hmaster := descendingDegrees_master (outDegree D u) D u hD rfl
    dsimp only at hmaster
    have hD1 : IsOrientationOf res.digraph G := hmaster.1
    have hmax1 : maxOutDegree res.digraph ≤ maxOutDegree D :=
      descendingDegrees_maxOutDegree_le hD u
    split_ifs with hstep
    · dsimp only
      have hch : res.changed = true := hstep.1
      have hdu1 : outDegree res.digraph u = outDegree D u - 1 := (hmaster.2.2.2.1 hch).1
      have hge2 : 2 ≤ outDegree D u := (hmaster.2.2.2.1 hch).2
      have hlt : outDegree res.digraph u < d := by omega
      have hnext := ih (outDegree res.digraph u) hlt res.digraph u hD1 rfl
      dsimp only at hnext
      rcases hnext with ⟨hD2, hmax2, hiter2, hcalls2, hflips2, hscans2, hterm2⟩
      refine ⟨hD2, hmax2.trans hmax1, ?_, ?_, ?_, ?_, hterm2⟩
      · change (descendingDegreesWhile res.digraph u).trueIterations + 1 ≤ outDegree D u
        omega
      · change (descendingDegreesWhile res.digraph u).totalCalls + 1 =
            (descendingDegreesWhile res.digraph u).trueIterations + 1 + 1
        omega
      · change 2 * (res.flips + (descendingDegreesWhile res.digraph u).totalFlips) ≤
            outDegree D u * (outDegree D u + 1)
        have hflips1 : res.flips ≤ outDegree D u := hmaster.2.2.2.2.2.1
        have hmul : 2 * outDegree D u + (outDegree D u - 1) * outDegree D u =
            outDegree D u * (outDegree D u + 1) := by
          have hpos : 1 ≤ outDegree D u := by omega
          zify [hpos]
          ring
        have hdu1_add : outDegree res.digraph u + 1 = outDegree D u := by omega
        rw [hdu1_add, hdu1] at hflips2
        omega
      · change 2 * (res.scanSteps + (descendingDegreesWhile res.digraph u).totalScanSteps) ≤
            (outDegree D u + 1) * (outDegree D u * (outDegree D u + 1))
        have hscans1 : 2 * res.scanSteps ≤ outDegree D u * (outDegree D u + 1) :=
          hmaster.2.2.2.2.2.2
        have hdu1_le : outDegree res.digraph u ≤ outDegree D u := by omega
        have hdu1_sq : outDegree res.digraph u * (outDegree res.digraph u + 1) ≤
            outDegree D u * (outDegree D u + 1) :=
          Nat.mul_le_mul hdu1_le (Nat.add_le_add_right hdu1_le 1)
        have hscans2' : 2 * (descendingDegreesWhile res.digraph u).totalScanSteps ≤
            outDegree D u * (outDegree D u * (outDegree D u + 1)) :=
          hscans2.trans (Nat.mul_le_mul (by omega) hdu1_sq)
        have hmul : outDegree D u * (outDegree D u + 1) +
            outDegree D u * (outDegree D u * (outDegree D u + 1)) =
            (outDegree D u + 1) * (outDegree D u * (outDegree D u + 1)) := by
          ring
        omega
    · dsimp only
      have hch_false : res.changed = false := by
        cases hres : res.changed with
        | false => rfl
        | true =>
          exfalso
          have hdrop := hmaster.2.2.2.1 hres
          exact hstep ⟨hres, by omega⟩
      have hfalse := descendingDegrees_of_not_changed hD hch_false
      have hflips0 : res.flips = 0 := (hmaster.2.2.2.2.1 hch_false).2.1
      have hscans1 : 2 * res.scanSteps ≤ outDegree D u * (outDegree D u + 1) :=
        hmaster.2.2.2.2.2.2
      refine ⟨hD1, hmax1, Nat.zero_le _, rfl, ?_, ?_, ?_⟩
      · change 2 * res.flips ≤ outDegree D u * (outDegree D u + 1)
        omega
      · change 2 * res.scanSteps ≤ (outDegree D u + 1) * (outDegree D u * (outDegree D u + 1))
        have hle : outDegree D u * (outDegree D u + 1) ≤
            (outDegree D u + 1) * (outDegree D u * (outDegree D u + 1)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      · intro v hv
        rw [hfalse.1] at hv ⊢
        exact hfalse.2 v hv

/-- **Algorithm 3 (`insertion`, lines 512–516)**: insert `(u, v)`, check the Section 3.3
pruning condition `outDegree D₁ u < Δ ∨ Δ = 1`, and otherwise run `descendingDegreesWhile`. -/
noncomputable def descendingDegreesInsert (D : Digraph V) (u v : V) : DescWhileResult V :=
  let D₁ := insertArc D u v
  let Δ := maxOutDegree D₁
  if outDegree D₁ u < Δ ∨ Δ = 1 then
    ⟨D₁, 0, 0, 0, 0⟩
  else
    descendingDegreesWhile D₁ u

/-- **Algorithm 3 (`deletion`, lines 531–534)**: remove `{u, v}` from both adjacency lists. -/
def descendingDegreesDelete (D : Digraph V) (u v : V) : Digraph V :=
  deleteUndirectedArc D u v

/-- **Algorithm 3 correctness and worst-case $O(\Delta^3)$ bound (Section 3.2.3, line 503)**:
on any valid orientation `D` of `G` and non-edge `{u, v}` (`u ≠ v`), letting
`Δ = maxOutDegree (insertArc D u v)`:
1. `descendingDegreesInsert D u v` produces a valid orientation of `addEdge G u v`,
2. `maxOutDegree` never exceeds `Δ`,
3. the `while` loop executes at most `Δ` successful iterations (`≤ Δ + 1` total calls),
4. total edge flips are at most `Δ * (Δ + 1) / 2` (hence `≤ Δ^2` for `Δ ≥ 1`), and
5. total neighbor scans satisfy `2 * totalScanSteps ≤ (Δ + 1) * Δ * (Δ + 1)`
   (hence `totalScanSteps ≤ 2 * Δ^3` whenever `1 ≤ Δ`, proving $O(\Delta^3)$). -/
theorem descendingDegreesInsert_correct_and_cubic_bound {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    let D₁ := insertArc D u v
    let Δ := maxOutDegree D₁
    let res := descendingDegreesInsert D u v
    IsOrientationOf res.digraph (addEdge G u v) ∧
    maxOutDegree res.digraph ≤ Δ ∧
    res.trueIterations ≤ Δ ∧
    res.totalCalls ≤ Δ + 1 ∧
    2 * res.totalFlips ≤ Δ * (Δ + 1) ∧
    2 * res.totalScanSteps ≤ (Δ + 1) * (Δ * (Δ + 1)) ∧
    res.totalScanSteps ≤ 2 * Δ ^ 3 := by
  intro D₁ Δ res
  have hD₁ : IsOrientationOf D₁ (addEdge G u v) := hD.insertArc hne hnadj
  have hΔpos : 1 ≤ Δ :=
    one_le_maxOutDegree_of_adj hD₁ (addEdge_adj.2 (Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩))
  have hdu_le : outDegree D₁ u ≤ Δ := outDegree_le_maxOutDegree D₁ u
  have hcubic : (Δ + 1) * (Δ * (Δ + 1)) ≤ 4 * Δ ^ 3 := by
    nlinarith [sq_nonneg Δ]
  change (let r := if outDegree D₁ u < Δ ∨ Δ = 1 then ⟨D₁, 0, 0, 0, 0⟩
      else descendingDegreesWhile D₁ u
    IsOrientationOf r.digraph (addEdge G u v) ∧ maxOutDegree r.digraph ≤ Δ ∧
    r.trueIterations ≤ Δ ∧ r.totalCalls ≤ Δ + 1 ∧
    2 * r.totalFlips ≤ Δ * (Δ + 1) ∧ 2 * r.totalScanSteps ≤ (Δ + 1) * (Δ * (Δ + 1)) ∧
    r.totalScanSteps ≤ 2 * Δ ^ 3)
  dsimp only
  split_ifs
  · refine ⟨hD₁, le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · have hm := descendingDegreesWhile_master (outDegree D₁ u) D₁ u hD₁ rfl
    dsimp only at hm
    rcases hm with ⟨hDout, hmaxout, hiter, hcalls, hflips, hscans, _⟩
    have hprod1 : outDegree D₁ u * (outDegree D₁ u + 1) ≤ Δ * (Δ + 1) :=
      Nat.mul_le_mul hdu_le (Nat.add_le_add_right hdu_le 1)
    have hprod2 : (outDegree D₁ u + 1) * (outDegree D₁ u * (outDegree D₁ u + 1)) ≤
        (Δ + 1) * (Δ * (Δ + 1)) :=
      Nat.mul_le_mul (Nat.add_le_add_right hdu_le 1) hprod1
    refine ⟨hDout, hmaxout, hiter.trans hdu_le, by omega, hflips.trans hprod1,
      hscans.trans hprod2, by omega⟩

omit [LinearOrder V] in
/-- Algorithm 3 `deletion` preserves orientations and never increases `maxOutDegree`. -/
theorem descendingDegreesDelete_correct {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u v : V) :
    IsOrientationOf (descendingDegreesDelete D u v) (deleteEdge G u v) ∧
      maxOutDegree (descendingDegreesDelete D u v) ≤ maxOutDegree D :=
  ⟨hD.deleteUndirectedArc u v, maxOutDegree_deleteUndirectedArc_le D u v⟩

end DescendingDegrees

end Papers.arxiv_2301_06968
