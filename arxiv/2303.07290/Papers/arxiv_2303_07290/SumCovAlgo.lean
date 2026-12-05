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

public import Papers.arxiv_2303_07290.SumCovNetwork
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec
public import CslibFrontier.Algorithms.WordRAM.Karger.Contract
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Polynomial `O(k^5 n^5)` Word-RAM Algorithms for `Sum-k-DMC` and `Cov-k-DMC`

Unconditional Word-RAM formalization of Theorem 1.1 (`thm:1`) and Theorem 3.13 (`preciseruntime`)
of Mark de Berg, Andrés López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"*
(`arXiv:2303.07290`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2303_07290.encodeDMCInput`, `dmcCutAddr`, `dmcWorkspace`, `dmcWordBound`:
  Word-RAM input encoding, output cut memory addresses, workspace size, and polynomial word bound.

## Main results

* `Papers.arxiv_2303_07290.exists_sumKDMC_program`: uniform `O((k * n + 1) ^ 5)` Word-RAM
  program solving `Sum-k-DMC`.
* `Papers.arxiv_2303_07290.exists_covKDMC_program`: uniform `O((k * n + 1) ^ 5)` Word-RAM
  program solving `Cov-k-DMC`.
* `Papers.arxiv_2303_07290.theorem_1_sum_cov_strongly_poly`: Theorem 1.1 (`thm:1`) and
  Theorem 3.13 (`preciseruntime`), combining both uniform `O(k^5 n^5)` Word-RAM solvers.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.Lean.GomoryHu Cslib.WeightedCut
open Cslib.Algorithms.WordRAM.EdmondsKarp Cslib.Algorithms.WordRAM.Karger
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 2: Uniform Word-RAM Programs for `Sum-k-DMC` and `Cov-k-DMC` -/

/-- `0/1` irreflexive adjacency matrix of `G` used in the Word-RAM input encoding. -/
@[expose] def dmcAdjMat {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : ℕ :=
  if G.Adj u v ∧ u ≠ v then 1 else 0

/-- Word-RAM input encoding `n :: s :: t :: k :: flattenMatrix (dmcAdjMat G)` for `Sum-k-DMC` and
`Cov-k-DMC`: `n` at address `1`, `s` at `2`, `t` at `3`, `k` at `4`, and the `0/1` adjacency matrix
entry `(u, v)` at `5 + u * n + v`. -/
@[expose] def encodeDMCInput {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (k : ℕ) : List ℕ :=
  n :: s.1 :: t.1 :: k :: flattenMatrix (dmcAdjMat G)

/-- Base address of the constructed layered capacity matrix in Word-RAM memory. -/
@[expose] def dmcMatBase (n : ℕ) : ℕ := 5 + n * n

/-- Base address of the Edmonds–Karp scratch region in Word-RAM memory. -/
@[expose] def dmcScratchBase (n k : ℕ) : ℕ := dmcMatBase n + dmcN n k * dmcN n k

/-- Output address storing the final residual distance of vertex `(i, v)` (`< dmcN n k` iff
`v ∈ S_i` in the optimal `i`-th minimum cut). -/
@[expose] def dmcCutAddr (n k i v : ℕ) : ℕ :=
  distAddr ⟨dmcN n k, dmcMatBase n, dmcScratchBase n k, dmcM2 n k⟩ (1 + i * n + v)

/-- Total memory frontier required by the layered Edmonds–Karp Word-RAM solver. -/
@[expose] def dmcWorkspace (n k : ℕ) : ℕ :=
  dmcScratchBase n k + ekScratch (dmcN n k)

/-- Polynomial word-size envelope (`O(k^5 n^6)`, so `w = O(log (k * n + 2))` bits) covering all
addresses, capacities, and intermediate arithmetic of the Word-RAM solver. -/
@[expose] def dmcWordBound (n k : ℕ) : ℕ :=
  dmcWorkspace n k + ekBound (dmcN n k) (dmcM2 n k) + k + n + 10

attribute [local client_simps] runClient_read runClient_write

/-- Write the super-source arc `(0, 1 + i * n + s)` and super-sink arc
`(1 + i * n + t, k * n + 1)` with capacity `M2`. -/
private def dmcTermStep (d : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let (((n, s, t), (k, N, matBase, M2)), i) := d
  Memory.write (matBase + (1 + i * n + s)) M2
  Memory.write (matBase + (1 + i * n + t) * N + (k * n + 1)) M2
  pure (i + 1)

/-- Populate one interior entry `(1 + i * n + u, 1 + j * n + v)` of the layered capacity matrix. -/
private def dmcVStep :
    Bool → ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | true, d => do
    let (((n, matBase, N, M1, M2), (i, u, j)), v) := d
    let e ← Memory.read (5 + u * n + v)
    let addr := matBase + (1 + i * n + u) * N + (1 + j * n + v)
    if j = i + 1 ∧ u = v then
      Memory.write addr M2
      pure (v + 1)
    else if e ≠ 0 ∧ u ≠ v ∧ j = i then
      Memory.write addr M1
      pure (v + 1)
    else if e ≠ 0 ∧ u ≠ v ∧ i < j then
      Memory.write addr 1
      pure (v + 1)
    else
      Memory.write addr 0
      pure (v + 1)
  | false, d => do
    let (((n, matBase, N, M1, M2), (i, u, j)), v) := d
    let e ← Memory.read (5 + u * n + v)
    let addr := matBase + (1 + i * n + u) * N + (1 + j * n + v)
    if j = i + 1 ∧ u = v then
      Memory.write addr M2
      pure (v + 1)
    else if e ≠ 0 ∧ u ≠ v ∧ j = i then
      Memory.write addr M1
      pure (v + 1)
    else if e ≠ 0 ∧ u ≠ v ∧ j = i + 1 then
      Memory.write addr 1
      pure (v + 1)
    else
      Memory.write addr 0
      pure (v + 1)

/-- Loop over `v ∈ [0, n)` for fixed `(i, u, j)`. -/
private def dmcJStep (isSum : Bool) (d : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    Memory.Prog ℕ := do
  let (((n, _k, matBase, N, M1, M2), (i, u)), j) := d
  let _ ← Memory.read 0
  let _ ← iterate (dmcVStep isSum) ((n, matBase, N, M1, M2), (i, u, j)) n 0
  pure (j + 1)

/-- Loop over `j ∈ [0, k)` for fixed `(i, u)`. -/
private def dmcUStep (isSum : Bool) (d : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :
    Memory.Prog ℕ := do
  let (((n, k, matBase, N, M1, M2), i), u) := d
  let _ ← Memory.read 0
  let _ ← iterate (dmcJStep isSum) ((n, k, matBase, N, M1, M2), (i, u)) k 0
  pure (u + 1)

/-- Loop over `u ∈ [0, n)` for fixed `i`. -/
private def dmcIStep (isSum : Bool) (d : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) :
    Memory.Prog ℕ := do
  let ((n, k, matBase, N, M1, M2), i) := d
  let _ ← Memory.read 0
  let _ ← iterate (dmcUStep isSum) ((n, k, matBase, N, M1, M2), i) n 0
  pure (i + 1)

/-- Body of `dmcMain` once `(N, matBase, scratchBase, M1, M2)` are live words: allocates the
layered network and scratch space, populates `layeredCap isSum G s t k`, and runs `ekProg`. -/
private def dmcMainBody (isSum : Bool) (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    Memory.Prog ℕ := do
  let ((n, s, t, k), (N, matBase, scratchBase, M1, M2)) := d
  let _ ← Memory.alloc (N * N + ekScratch N)
  fillRange ((matBase, 0), N * N)
  let _ ← iterate dmcTermStep ((n, s, t), (k, N, matBase, M2)) k 0
  let _ ← iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0
  ekProg (⟨N, matBase, scratchBase, M2⟩, (0, k * n + 1))

/-- Main routine after reading `(n, s, t, k)`: computes layout constants and calls `dmcMainBody`. -/
private def dmcMain (isSum : Bool) (d : ℕ × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (n, s, t, k) := d
  if 0 < k ∧ 0 < n ∧ s < n ∧ t < n then
    let N := k * n + 2
    let matBase := 5 + n * n
    let scratchBase := matBase + N * N
    let M1 := k * k * n * n + 1
    let M2 := k * n * n * M1 + k * k * n * n + 1
    dmcMainBody isSum ((n, s, t, k), (N, matBase, scratchBase, M1, M2))
  else
    pure 0

/-- Complete uniform Word-RAM program for `Sum-k-DMC` (`isSum = true`) or `Cov-k-DMC`
(`isSum = false`). -/
private def dmcFullProg (isSum : Bool) (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let s ← Memory.read 2
  let t ← Memory.read 3
  let k ← Memory.read 4
  dmcMain isSum (n, s, t, k)

/-! #### Realization proofs (`Basis.exact`) -/

private theorem dmcTermStep_realizes :
    Realizes .exact dmcTermStep
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, s, t), (k, N, matBase, _M2)), i) := d
        Fits w (matBase + (1 + i * n + s)) ∧
        Fits w (1 + i * n + t) ∧
        Fits w (matBase + (1 + i * n + t) * N + (k * n + 1)) ∧
        Fits w (i + 1))
      (fun _ _ => 0) := by
  unfold dmcTermStep
  realize
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)
    | exact h3.of_le (by omega)
    | exact h4.of_le (by omega)

private theorem dmcVStep_realizes (isSum : Bool) :
    Realizes .exact (dmcVStep isSum)
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, matBase, N, _M1, _M2), (i, u, j)), v) := d
        Fits w (5 + u * n + v) ∧
        Fits w (1 + i * n + u) ∧
        Fits w (1 + j * n + v) ∧
        Fits w (matBase + (1 + i * n + u) * N + (1 + j * n + v)) ∧
        Fits w (i + 1) ∧ Fits w (v + 1))
      (fun _ _ => 0) := by
  cases isSum <;> (
    unfold dmcVStep
    realize
    all_goals
      obtain ⟨h1, h2, _h3, h4, h5, _h6⟩ := h
      first
      | exact h1.of_le (by omega)
      | exact h2.of_le (by omega)
      | exact h4.of_le (by omega)
      | exact h5.of_le (by omega))

private theorem clientResult_dmcTermStep (d : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (dmcTermStep d) = d.2 + 1 := by
  unfold dmcTermStep; simp only [clientResult_bind, client_simps, clientResult_pure]

private theorem clientResult_dmcVStep (isSum : Bool)
    (d : ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dmcVStep isSum d) = d.2 + 1 := by
  cases isSum <;> unfold dmcVStep <;>
    rw [clientResult_bind_read] <;>
    split_ifs <;> simp only [clientResult_bind, client_simps, clientResult_pure]

private theorem clientResult_dmcJStep (isSum : Bool)
    (d : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dmcJStep isSum d) = d.2 + 1 := by
  unfold dmcJStep
  rw [clientResult_bind_read, clientResult_bind, clientResult_pure]

private theorem clientResult_dmcUStep (isSum : Bool)
    (d : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dmcUStep isSum d) = d.2 + 1 := by
  unfold dmcUStep
  rw [clientResult_bind_read, clientResult_bind, clientResult_pure]

private theorem clientResult_dmcIStep (isSum : Bool)
    (d : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dmcIStep isSum d) = d.2 + 1 := by
  unfold dmcIStep
  rw [clientResult_bind_read, clientResult_bind, clientResult_pure]

/-- Helper bound for interior matrix address `matBase + (1 + i * n + u) * N + (1 + j * n + v)`. -/
private theorem interior_addr_lt {n k matBase i u j v : ℕ}
    (hi : i < k) (hu : u < n) (hj : j < k) (hv : v < n) :
    matBase + (1 + i * n + u) * (k * n + 2) + (1 + j * n + v) <
      matBase + (k * n + 2) * (k * n + 2) := by
  have h1 : 1 + i * n + u < k * n + 2 := by nlinarith
  have h2 : 1 + j * n + v < k * n + 2 := by nlinarith
  have h3 := List.mul_add_lt_sq h1 h2
  omega

private theorem dmcJStep_realizes (isSum : Bool) :
    Realizes .exact (dmcJStep isSum)
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, k, matBase, N, _M1, _M2), (i, u)), j) := d
        N = k * n + 2 ∧ i < k ∧ u < n ∧ j < k ∧
        Fits w (matBase + N * N) ∧ Fits w (5 + n * n) ∧ Fits w (k + n + 2))
      (fun _ _ => 0) := by
  cases isSum
  · unfold dmcJStep
    realize [dmcVStep_realizes false]
    all_goals
      rcases d with ⟨⟨⟨n, k, matBase, N, M1, M2⟩, ⟨i, u⟩⟩, j⟩
      dsimp only at h ⊢
      obtain ⟨hN, hi, hu, hj, hfitM, hfitA, hfitK⟩ := h
    · refine iterationSafe_of_stepInv _ _ w _
        (fun rem (v : ℕ) _ => v + rem = n) ?_ (Nat.zero_add _)
      intro rem v _ hsum
      dsimp only at hsum ⊢
      have hv : v < n := by omega
      refine ⟨?_, by rw [clientResult_dmcVStep]; dsimp only; omega⟩
      have haddr := interior_addr_lt (matBase := matBase) hi hu hj hv
      have h1 : 1 + i * n + u < N := by rw [hN]; nlinarith
      have h2 : 1 + j * n + v < N := by rw [hN]; nlinarith
      have hN_le : N ≤ N * N := Nat.le_mul_self N
      have hin : u * n + v < n * n := List.mul_add_lt_sq hu hv
      refine ⟨hfitA.of_le (by omega), hfitM.of_le (by omega), hfitM.of_le (by omega),
        hfitM.of_le (by rw [hN]; omega), hfitK.of_le (by omega), hfitK.of_le (by omega)⟩
    · exact hfitK.of_le (by omega)
  · unfold dmcJStep
    realize [dmcVStep_realizes true]
    all_goals
      rcases d with ⟨⟨⟨n, k, matBase, N, M1, M2⟩, ⟨i, u⟩⟩, j⟩
      dsimp only at h ⊢
      obtain ⟨hN, hi, hu, hj, hfitM, hfitA, hfitK⟩ := h
    · refine iterationSafe_of_stepInv _ _ w _
        (fun rem (v : ℕ) _ => v + rem = n) ?_ (Nat.zero_add _)
      intro rem v _ hsum
      dsimp only at hsum ⊢
      have hv : v < n := by omega
      refine ⟨?_, by rw [clientResult_dmcVStep]; dsimp only; omega⟩
      have haddr := interior_addr_lt (matBase := matBase) hi hu hj hv
      have h1 : 1 + i * n + u < N := by rw [hN]; nlinarith
      have h2 : 1 + j * n + v < N := by rw [hN]; nlinarith
      have hN_le : N ≤ N * N := Nat.le_mul_self N
      have hin : u * n + v < n * n := List.mul_add_lt_sq hu hv
      refine ⟨hfitA.of_le (by omega), hfitM.of_le (by omega), hfitM.of_le (by omega),
        hfitM.of_le (by rw [hN]; omega), hfitK.of_le (by omega), hfitK.of_le (by omega)⟩
    · exact hfitK.of_le (by omega)

private theorem dmcUStep_realizes (isSum : Bool) :
    Realizes .exact (dmcUStep isSum)
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, k, matBase, N, _M1, _M2), i), u) := d
        N = k * n + 2 ∧ i < k ∧ u < n ∧
        Fits w (matBase + N * N) ∧ Fits w (5 + n * n) ∧ Fits w (k + n + 2))
      (fun _ _ => 0) := by
  unfold dmcUStep
  realize [dmcJStep_realizes isSum]
  all_goals
    rcases d with ⟨⟨⟨n, k, matBase, N, M1, M2⟩, i⟩, u⟩
    dsimp only at h ⊢
    obtain ⟨hN, hi, hu, hfitM, hfitA, hfitK⟩ := h
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (j : ℕ) _ => j + rem = k) ?_ (Nat.zero_add _)
    intro rem j _ hsum
    dsimp only at hsum ⊢
    refine ⟨⟨hN, hi, hu, by omega, hfitM, hfitA, hfitK⟩,
      by rw [clientResult_dmcJStep]; dsimp only; omega⟩
  · exact hfitK.of_le (by omega)

private theorem dmcIStep_realizes (isSum : Bool) :
    Realizes .exact (dmcIStep isSum)
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let ((n, k, matBase, N, _M1, _M2), i) := d
        N = k * n + 2 ∧ i < k ∧
        Fits w (matBase + N * N) ∧ Fits w (5 + n * n) ∧ Fits w (k + n + 2))
      (fun _ _ => 0) := by
  unfold dmcIStep
  realize [dmcUStep_realizes isSum]
  all_goals
    rcases d with ⟨⟨n, k, matBase, N, M1, M2⟩, i⟩
    dsimp only at h ⊢
    obtain ⟨hN, hi, hfitM, hfitA, hfitK⟩ := h
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (u : ℕ) _ => u + rem = n) ?_ (Nat.zero_add _)
    intro rem u _ hsum
    dsimp only at hsum ⊢
    refine ⟨⟨hN, hi, by omega, hfitM, hfitA, hfitK⟩,
      by rw [clientResult_dmcUStep]; dsimp only; omega⟩
  · exact hfitK.of_le (by omega)

private theorem dmcMain_arith_bounds {n k : ℕ} (hk : 0 < k) (hn : 0 < n) :
    k * n + 2 ≤ dmcWordBound n k ∧
    5 + n * n + (k * n + 2) * (k * n + 2) ≤ dmcWordBound n k ∧
    (k * n + 2) * (k * n + 2) + ekScratch (k * n + 2) ≤ dmcWordBound n k ∧
    k * k * n * n + 1 ≤ dmcWordBound n k ∧
    k * n * n * (k * k * n * n + 1) + k * k * n * n + 1 ≤ dmcWordBound n k ∧
    k * n * n ≤ dmcWordBound n k ∧
    k * k * n ≤ dmcWordBound n k ∧
    k * k ≤ dmcWordBound n k ∧
    k + n + 2 ≤ dmcWordBound n k ∧
    dmcWorkspace n k ≤ dmcWordBound n k ∧
    ekBound (dmcN n k) (dmcM2 n k) ≤ dmcWordBound n k := by
  have hws : dmcWorkspace n k ≤ dmcWordBound n k := by unfold dmcWordBound; omega
  have hekb : ekBound (dmcN n k) (dmcM2 n k) ≤ dmcWordBound n k := by
    unfold dmcWordBound; omega
  have hkn : k + n + 2 ≤ dmcWordBound n k := by unfold dmcWordBound; omega
  have hmat : 5 + n * n + (k * n + 2) * (k * n + 2) ≤ dmcWordBound n k := by
    unfold dmcWordBound dmcWorkspace dmcScratchBase dmcMatBase ekScratch
    rw [(dmcParams_eq n k).1]; omega
  have halloc : (k * n + 2) * (k * n + 2) + ekScratch (k * n + 2) ≤ dmcWordBound n k := by
    unfold dmcWordBound dmcWorkspace dmcScratchBase dmcMatBase
    rw [(dmcParams_eq n k).1]; omega
  have hM2 : k * n * n * (k * k * n * n + 1) + k * k * n * n + 1 ≤ dmcWordBound n k := by
    have h1 : dmcM2 n k ≤ ekBound (dmcN n k) (dmcM2 n k) := by unfold ekBound; omega
    have h2 : dmcM2 n k = k * n * n * (k * k * n * n + 1) + k * k * n * n + 1 := rfl
    omega
  have hM1 : k * k * n * n + 1 ≤ dmcWordBound n k := by
    have : 1 ≤ k * n * n := by nlinarith
    nlinarith
  have hN : k * n + 2 ≤ dmcWordBound n k := by
    have : k * n + 2 ≤ (k * n + 2) * (k * n + 2) := Nat.le_mul_self _
    omega
  have hknn : k * n * n ≤ dmcWordBound n k := by
    have : k * n * n ≤ k * n * n * (k * k * n * n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hkkn : k * k * n ≤ dmcWordBound n k := by
    have : k * k * n ≤ k * k * n * n := Nat.le_mul_of_pos_right _ hn
    omega
  have hkk : k * k ≤ dmcWordBound n k := by
    have : k * k ≤ k * k * n := Nat.le_mul_of_pos_right _ hn
    omega
  exact ⟨hN, hmat, halloc, hM1, hM2, hknn, hkkn, hkk, hkn, hws, hekb⟩

private theorem dmcMainBody_realizes (isSum : Bool) :
    Realizes .exact (dmcMainBody isSum)
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _st =>
        let ((n, s, t, k), (N, matBase, scratchBase, M1, M2)) := d
        0 < k ∧ 0 < n ∧ s < n ∧ t < n ∧
        N = dmcN n k ∧ matBase = dmcMatBase n ∧ scratchBase = dmcScratchBase n k ∧
        M1 = dmcM1 n k ∧ M2 = dmcM2 n k ∧ Fits w (dmcWordBound n k))
      (fun _ _ => 0) := by
  unfold dmcMainBody
  realize [fillRange_realizes, dmcTermStep_realizes, dmcIStep_realizes isSum, ekProg_realizes]
  all_goals
    rcases d with ⟨⟨n, s, t, k⟩, ⟨N, matBase, scratchBase, M1, M2⟩⟩
    dsimp only at h ⊢
    obtain ⟨hk, hn, hs, ht, rfl, rfl, rfl, rfl, rfl, hfit⟩ := h
    obtain ⟨hN, hmat, halloc, _hM1, _hM2, _hknn, _hkkn, _hkk, hkn, hws, hekb⟩ :=
      dmcMain_arith_bounds hk hn
    dsimp only [dmcMatBase, dmcScratchBase] at *
    simp only [dmcParams_eq] at *
    first
    | exact hfit.of_le (by omega)
    | omega
    | (refine iterationSafe_of_stepInv _ _ w _ (fun rem (i : ℕ) _ => i + rem = k) ?_
        (Nat.zero_add _)
       intro rem i _ hsum
       dsimp only at hsum ⊢
       have hi : i < k := by omega
       have h1 : 1 + i * n + s < k * n + 2 := by nlinarith
       have h2 : 1 + i * n + t < k * n + 2 := by nlinarith
       have h3 : (1 + i * n + t) * (k * n + 2) + (k * n + 1) < (k * n + 2) * (k * n + 2) :=
         List.mul_add_lt_sq h2 (by omega)
       refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
         hfit.of_le (by omega)⟩, by rw [clientResult_dmcTermStep]; dsimp only; omega⟩)
    | (refine iterationSafe_of_stepInv _ _ w _ (fun rem (i : ℕ) _ => i + rem = k) ?_
        (Nat.zero_add _)
       intro rem i _ hsum
       dsimp only at hsum ⊢
       refine ⟨⟨rfl, by omega, hfit.of_le hmat, hfit.of_le (by omega), hfit.of_le hkn⟩,
         by rw [clientResult_dmcIStep]; dsimp only; omega⟩)
    | exact ⟨le_rfl,
        hfit.of_le (by
          change dmcWorkspace n k ≤ dmcWordBound n k
          exact hws),
        hfit.of_le (by
          change ekBound (dmcN n k) (dmcM2 n k) ≤ dmcWordBound n k
          exact hekb)⟩

private theorem dmcMain_realizes (isSum : Bool) :
    Realizes .exact (dmcMain isSum)
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _st =>
        let (n, _s, _t, k) := d
        Fits w (dmcWordBound n k))
      (fun _ _ => 0) := by
  unfold dmcMain
  realize [dmcMainBody_realizes isSum]
  all_goals
    rcases d with ⟨n, s, t, k⟩
    dsimp only at *
    have hk : 0 < k := by omega
    have hn : 0 < n := by omega
    have hs : s < n := by omega
    have ht : t < n := by omega
    obtain ⟨hN, hmat, halloc, hM1, hM2, hknn, hkkn, hkk, hkn, hws, hekb⟩ :=
      dmcMain_arith_bounds hk hn
    first
    | exact h.of_le (by omega)
    | omega
    | rfl

private theorem dmcFullProg_realizes (isSum : Bool) :
    Realizes .exact (dmcFullProg isSum)
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (dmcWordBound (st.mem 1) (st.mem 4)))
      (fun _ _ => 0) := by
  unfold dmcFullProg
  realize [dmcMain_realizes isSum]
  all_goals
    first
    | exact h
    | exact h.of_le (by unfold dmcWordBound; omega)

/-! #### Memory-operation cost bound (`O((k * n + 1) ^ 5)`) -/

private theorem memoryCost_dmcTermStep_le (d : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × ℕ)
    (s : Memory.State) :
    memoryCost (dmcTermStep d) s ≤ 2 := by
  unfold dmcTermStep
  exact memoryCost_bind_le (memoryCost_write _ _ _).le fun _ _ =>
    memoryCost_bind_le (memoryCost_write _ _ _).le fun _ _ => (memoryCost_pure _ _).le

private theorem memoryCost_dmcVStep_le (isSum : Bool)
    (d : ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (dmcVStep isSum d) s ≤ 2 := by
  have hwr : ∀ (a v r : ℕ) (t : Memory.State),
      memoryCost (do Memory.write a v; pure r) t ≤ 1 := fun a v r t =>
    (memoryCost_bind_le (memoryCost_write a v t).le fun _ _ => (memoryCost_pure r _).le).trans
      (by omega)
  cases isSum
  · unfold dmcVStep
    exact memoryCost_bind_le (memoryCost_read _ s).le fun _ t1 =>
      memoryCost_ite_le (hwr _ _ _ t1)
        (memoryCost_ite_le (hwr _ _ _ t1)
          (memoryCost_ite_le (hwr _ _ _ t1) (hwr _ _ _ t1)))
  · unfold dmcVStep
    exact memoryCost_bind_le (memoryCost_read _ s).le fun _ t1 =>
      memoryCost_ite_le (hwr _ _ _ t1)
        (memoryCost_ite_le (hwr _ _ _ t1)
          (memoryCost_ite_le (hwr _ _ _ t1) (hwr _ _ _ t1)))

private theorem memoryCost_dmcFullProg_le (isSum : Bool) (st : Memory.State) :
    memoryCost (dmcFullProg isSum ()) st ≤ 5000 * (st.mem 4 * st.mem 1 + 1) ^ 5 := by
  unfold dmcFullProg
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  unfold dmcMain dmcMainBody
  dsimp only
  set n := st.mem 1
  set s := st.mem 2
  set t := st.mem 3
  set k := st.mem 4
  have h1 : 1 ≤ (k * n + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  split_ifs with hcond
  · set N := k * n + 2
    set matBase := 5 + n * n
    set scratchBase := matBase + N * N
    set M1 := k * k * n * n + 1
    set M2 := k * n * n * M1 + k * k * n * n + 1
    have hJ : ∀ (p : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) (j : ℕ) (tt : Memory.State),
        memoryCost (dmcJStep isSum (p, j)) tt ≤ 1 + 2 * p.1.1 := fun p j tt => by
      unfold dmcJStep
      refine (memoryCost_read_bind_le fun _ t1 =>
        memoryCost_bind_le (memoryCost_iterate_le_of (dmcVStep isSum) 2 _
          (fun _ _ => memoryCost_dmcVStep_le isSum _ _) p.1.1 0 t1)
          fun _ _ => (memoryCost_pure _ _).le).trans ?_
      omega
    have hU : ∀ (p : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) (u : ℕ) (tt : Memory.State),
        memoryCost (dmcUStep isSum (p, u)) tt ≤ 1 + p.1.2.1 * (1 + 2 * p.1.1) := fun p u tt => by
      unfold dmcUStep
      refine (memoryCost_read_bind_le fun _ t1 =>
        memoryCost_bind_le (memoryCost_iterate_le_of (dmcJStep isSum) (1 + 2 * p.1.1) _
          (fun _ _ => hJ _ _ _) p.1.2.1 0 t1)
          fun _ _ => (memoryCost_pure _ _).le).trans ?_
      rw [Nat.mul_comm]
      omega
    have hI : ∀ (i : ℕ) (tt : Memory.State),
        memoryCost (dmcIStep isSum ((n, k, matBase, N, M1, M2), i)) tt ≤
          1 + n * (1 + k * (1 + 2 * n)) := fun i tt => by
      unfold dmcIStep
      refine (memoryCost_read_bind_le fun _ t1 =>
        memoryCost_bind_le (memoryCost_iterate_le_of (dmcUStep isSum) (1 + k * (1 + 2 * n)) _
          (fun _ _ => hU _ _ _) n 0 t1)
          fun _ _ => (memoryCost_pure _ _).le).trans ?_
      rw [Nat.mul_comm]
      omega
    have hbody : memoryCost (do
        let _ ← Memory.alloc (N * N + ekScratch N)
        fillRange ((matBase, 0), N * N)
        let _ ← iterate dmcTermStep ((n, s, t), (k, N, matBase, M2)) k 0
        let _ ← iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0
        ekProg (⟨N, matBase, scratchBase, M2⟩, (0, k * n + 1))) st ≤
        (N * N + ekScratch N + 1) + (N * N + (2 * k +
          ((1 + n * (1 + k * (1 + 2 * n))) * k + ekCost N))) :=
      memoryCost_bind_le (memoryCost_alloc _ _).le fun _ t1 =>
        memoryCost_bind_le (memoryCost_fillRange_le _ _ _ _) fun _ t2 =>
        memoryCost_bind_le (memoryCost_iterate_le_of dmcTermStep 2 _
          (fun _ _ => memoryCost_dmcTermStep_le _ _) k 0 t2) fun _ t3 =>
        memoryCost_bind_le (memoryCost_iterate_le_of (dmcIStep isSum)
          (1 + n * (1 + k * (1 + 2 * n))) _ hI k 0 t3) fun _ t4 =>
          memoryCost_ekProg_le ⟨N, matBase, scratchBase, M2⟩ 0 (k * n + 1) t4
    have hk_le : k ≤ k * n := Nat.le_mul_of_pos_right k hcond.2.1
    set m := k * n + 1
    have hN1_le : N + 1 ≤ 3 * m := by omega
    have hN5 : (N + 1) ^ 5 ≤ 243 * m ^ 5 := by
      calc (N + 1) ^ 5 ≤ (3 * m) ^ 5 := Nat.pow_le_pow_left hN1_le 5
        _ = 243 * m ^ 5 := by ring
    have hN_le2m : N ≤ 2 * m := by omega
    have hN2 : N * N ≤ 4 * m ^ 5 := by
      have hsq : N * N ≤ 4 * m ^ 2 := by
        calc N * N ≤ (2 * m) * (2 * m) := Nat.mul_le_mul hN_le2m hN_le2m
          _ = 4 * m ^ 2 := by ring
      have hpow : m ^ 2 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hkn2 : k * n * (k * n) ≤ m ^ 5 := by
      have hle : k * n ≤ m := by omega
      have hsq : k * n * (k * n) ≤ m ^ 2 := by
        calc k * n * (k * n) ≤ m * m := Nat.mul_le_mul hle hle
          _ = m ^ 2 := by ring
      have hpow : m ^ 2 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hm_le5 : m ≤ m ^ 5 := by
      have : m ^ 1 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      simpa using this
    have hk_mul : (1 + n * (1 + k * (1 + 2 * n))) * k ≤ 5 * m ^ 5 := by
      have heq : (1 + n * (1 + k * (1 + 2 * n))) * k =
          k + k * n + k * (k * n) + 2 * (k * n) * (k * n) := by ring
      have hkkn : k * (k * n) ≤ (k * n) * (k * n) := Nat.mul_le_mul_right _ hk_le
      nlinarith
    dsimp only [ekScratch, ekCost] at hbody
    have hbody_m : memoryCost (do
        let _ ← Memory.alloc (N * N + ekScratch N)
        fillRange ((matBase, 0), N * N)
        let _ ← iterate dmcTermStep ((n, s, t), (k, N, matBase, M2)) k 0
        let _ ← iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0
        ekProg (⟨N, matBase, scratchBase, M2⟩, (0, m))) st ≤
        (N * N + (N * N + 2 * N) + 1) + (N * N + (2 * k +
          ((1 + n * (1 + k * (1 + 2 * n))) * k + 20 * (N + 1) ^ 5))) := hbody
    omega
  · rw [memoryCost_pure]
    nlinarith

/-! #### Matrix construction specification and ValidHistory -/

private theorem dmcInit_mem_adj {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (k : ℕ) {i : ℕ} (hi : i < n * n) :
    (Memory.State.init (encodeDMCInput G s t k)).mem (5 + i) =
      (flattenMatrix (dmcAdjMat G))[i]'(by rw [length_flattenMatrix]; exact hi) := by
  change (if 5 + i = 0 then (encodeDMCInput G s t k).length
    else (encodeDMCInput G s t k).getD (5 + i - 1) 0) = _
  rw [ite_eq_right (by omega), show 5 + i - 1 = i + 4 by omega]
  change (flattenMatrix (dmcAdjMat G)).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]

private theorem dmcInit_adj_eq {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (k : ℕ) (u v : Fin n) :
    (Memory.State.init (encodeDMCInput G s t k)).mem (5 + u.1 * n + v.1) = dmcAdjMat G u v := by
  have hlt := List.mul_add_lt_sq u.2 v.2
  rw [Nat.add_assoc, dmcInit_mem_adj G s t k hlt, getElem_flattenMatrix]

private theorem inputFits_encodeDMCInput {n w : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (k : ℕ) (hw : Fits w (dmcWordBound n k)) :
    InputFits w (encodeDMCInput G s t k) := by
  refine ⟨hw.of_le ?_, fun x hx => hw.of_le ?_⟩
  · simp only [encodeDMCInput, List.length_cons, length_flattenMatrix, dmcWordBound, dmcWorkspace,
      dmcScratchBase, dmcMatBase]
    omega
  · simp only [encodeDMCInput, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · unfold dmcWordBound; omega
    · have := s.2; unfold dmcWordBound; omega
    · have := t.2; unfold dmcWordBound; omega
    · unfold dmcWordBound; omega
    · obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hx
      have hi : i < n * n := by rwa [length_flattenMatrix] at hi0
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi
      let u : Fin n := ⟨i / n, Nat.div_lt_of_lt_mul hi⟩
      let v : Fin n := ⟨i % n, Nat.mod_lt i hn⟩
      have heq : (flattenMatrix (dmcAdjMat G))[i]'hi0 = dmcAdjMat G u v := by
        have h1 : u.1 * n + v.1 = i := Nat.div_add_mod' i n
        have h2 := getElem_flattenMatrix (dmcAdjMat G) u v
        simpa only [h1] using h2
      rw [heq]
      unfold dmcAdjMat dmcWordBound
      split_ifs <;> omega

private theorem dmcTermStep_spec {n s t k N matBase M2 : ℕ}
    (hs : s < n) (ht : t < n) (hN : N = k * n + 2) (st : Memory.State)
    (hzero : ∀ r < N * N, st.mem (matBase + r) = 0) :
    let st' := (Memory.spec 0).clientState st
      (iterate dmcTermStep ((n, s, t), (k, N, matBase, M2)) k 0)
    (∀ a < matBase, st'.mem a = st.mem a) ∧
    (∀ a, matBase + N * N ≤ a → st'.mem a = st.mem a) ∧
    (∀ (i : Fin k), st'.mem (matBase + (1 + i.1 * n + s)) = M2) ∧
    (∀ (i : Fin k), st'.mem (matBase + (1 + i.1 * n + t) * N + (k * n + 1)) = M2) ∧
    (∀ (a b : Fin N),
      ¬ (a.1 = 0 ∧ ∃ i : Fin k, b.1 = 1 + i.1 * n + s) →
      ¬ (b.1 = k * n + 1 ∧ ∃ i : Fin k, a.1 = 1 + i.1 * n + t) →
      st'.mem (matBase + a.1 * N + b.1) = 0) := by
  have hinv := iterate_invariant_of dmcTermStep ((n, s, t), (k, N, matBase, M2))
    (fun rem (idx : ℕ) tt =>
      idx + rem = k ∧
      (∀ a < matBase, tt.mem a = st.mem a) ∧
      (∀ a, matBase + N * N ≤ a → tt.mem a = st.mem a) ∧
      (∀ i < idx, tt.mem (matBase + (1 + i * n + s)) = M2) ∧
      (∀ i < idx, tt.mem (matBase + (1 + i * n + t) * N + (k * n + 1)) = M2) ∧
      (∀ (a b : Fin N),
        ¬ (a.1 = 0 ∧ ∃ i < idx, b.1 = 1 + i * n + s) →
        ¬ (b.1 = k * n + 1 ∧ ∃ i < idx, a.1 = 1 + i * n + t) →
        tt.mem (matBase + a.1 * N + b.1) = 0))
    (fun rem idx tt ⟨hsum, hlt_m, hge_m, hsrc_i, hsnk_i, hoth⟩ => by
      have hidx : idx < k := by omega
      have h1_lt : 1 + idx * n + s < N := by rw [hN]; nlinarith
      have h2_lt : 1 + idx * n + t < N := by rw [hN]; nlinarith
      have haddr1_lt : matBase + (1 + idx * n + s) < matBase + N * N := by
        have := List.mul_add_lt_sq (a := 0) (b := 1 + idx * n + s) (by omega) h1_lt
        omega
      have haddr2_lt : matBase + (1 + idx * n + t) * N + (k * n + 1) < matBase + N * N := by
        have := List.mul_add_lt_sq h2_lt (by rw [hN]; omega : k * n + 1 < N)
        omega
      have hne12 : matBase + (1 + idx * n + s) ≠
          matBase + (1 + idx * n + t) * N + (k * n + 1) := by
        have hpos : 1 ≤ 1 + idx * n + t := by omega
        have : N ≤ (1 + idx * n + t) * N := Nat.le_mul_of_pos_left N hpos
        omega
      unfold dmcTermStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hlt_m a ha
      · intro a ha
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hge_m a ha
      · intro i hi
        by_cases hieq : i = idx
        · subst hieq
          rw [Function.update_of_ne hne12, Function.update_self]
        · have hi_lt : 1 + i * n + s < N := by rw [hN]; nlinarith
          have hne_a : matBase + (1 + i * n + s) ≠
              matBase + (1 + idx * n + t) * N + (k * n + 1) := by
            have : N ≤ (1 + idx * n + t) * N := Nat.le_mul_of_pos_left N (by omega)
            omega
          have hne_b : matBase + (1 + i * n + s) ≠ matBase + (1 + idx * n + s) := by
            intro h
            have : i * n = idx * n := by omega
            have hn : 0 < n := Nat.zero_lt_of_lt hs
            exact hieq (Nat.eq_of_mul_eq_mul_right hn this)
          rw [Function.update_of_ne hne_a, Function.update_of_ne hne_b]
          exact hsrc_i i (by omega)
      · intro i hi
        by_cases hieq : i = idx
        · subst hieq; rw [Function.update_self]
        · have hne_a : matBase + (1 + i * n + t) * N + (k * n + 1) ≠
              matBase + (1 + idx * n + t) * N + (k * n + 1) := by
            intro h
            have hN_pos : 0 < N := by omega
            have : 1 + i * n + t = 1 + idx * n + t :=
              Nat.eq_of_mul_eq_mul_right hN_pos (by omega)
            have hn : 0 < n := Nat.zero_lt_of_lt ht
            exact hieq (Nat.eq_of_mul_eq_mul_right hn (by omega))
          have hne_b : matBase + (1 + i * n + t) * N + (k * n + 1) ≠
              matBase + (1 + idx * n + s) := by
            have : N ≤ (1 + i * n + t) * N := Nat.le_mul_of_pos_left N (by omega)
            omega
          rw [Function.update_of_ne hne_a, Function.update_of_ne hne_b]
          exact hsnk_i i (by omega)
      · intro a b hna hnb
        have hne_a : matBase + a.1 * N + b.1 ≠
            matBase + (1 + idx * n + t) * N + (k * n + 1) := by
          intro h
          have hab : a.1 * N + b.1 = (1 + idx * n + t) * N + (k * n + 1) := by omega
          have hpair := List.fin_mul_add_inj (x₁ := a) (x₂ := ⟨1 + idx * n + t, h2_lt⟩)
            (y₁ := b) (y₂ := ⟨k * n + 1, by omega⟩) hab
          exact hnb ⟨congrArg Fin.val hpair.2, idx, by omega, congrArg Fin.val hpair.1⟩
        have hne_b : matBase + a.1 * N + b.1 ≠ matBase + (1 + idx * n + s) := by
          intro h
          have hab : a.1 * N + b.1 = 0 * N + (1 + idx * n + s) := by omega
          have hpair := List.fin_mul_add_inj (x₁ := a) (x₂ := ⟨0, by omega⟩)
            (y₁ := b) (y₂ := ⟨1 + idx * n + s, h1_lt⟩) hab
          exact hna ⟨congrArg Fin.val hpair.1, idx, by omega, congrArg Fin.val hpair.2⟩
        rw [Function.update_of_ne hne_a, Function.update_of_ne hne_b]
        exact hoth a b
          (fun ⟨h1, i, hi, h2⟩ => hna ⟨h1, i, by omega, h2⟩)
          (fun ⟨h1, i, hi, h2⟩ => hnb ⟨h1, i, by omega, h2⟩))
    (n := k) (a := 0) (s := st)
    ⟨Nat.zero_add _, fun _ _ => rfl, fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun a b _ _ => by rw [Nat.add_assoc]; exact hzero _ (List.mul_add_lt_sq a.2 b.2)⟩
  have hfin : (Memory.spec 0).clientResult st
      (iterate dmcTermStep ((n, s, t), (k, N, matBase, M2)) k 0) = k := by
    have := hinv.1; omega
  rw [hfin] at hinv
  exact ⟨hinv.2.1, hinv.2.2.1, fun i => hinv.2.2.2.1 i.1 i.2, fun i => hinv.2.2.2.2.1 i.1 i.2,
    fun a b h1 h2 => hinv.2.2.2.2.2 a b
      (fun ⟨ha, i, hi, hb⟩ => h1 ⟨ha, ⟨i, hi⟩, hb⟩)
      (fun ⟨hb, i, hi, ha⟩ => h2 ⟨hb, ⟨i, hi⟩, ha⟩)⟩

/-- Helper value written by `dmcVStep` at `(i, u, j, v)`. -/
private def dmcCellVal (isSum : Bool) (M1 M2 i u j v e : ℕ) : ℕ :=
  if j = i + 1 ∧ u = v then M2
  else if e ≠ 0 ∧ u ≠ v ∧ j = i then M1
  else if e ≠ 0 ∧ u ≠ v ∧ (if isSum then i < j else j = i + 1) then 1
  else 0

private theorem dmcVStep_spec (isSum : Bool) {n matBase N M1 M2 i u j v : ℕ} (tt : Memory.State) :
    (Memory.spec 0).clientState tt (dmcVStep isSum (((n, matBase, N, M1, M2), (i, u, j)), v)) =
      ⟨Function.update tt.mem (matBase + (1 + i * n + u) * N + (1 + j * n + v))
        (dmcCellVal isSum M1 M2 i u j v (tt.mem (5 + u * n + v))), tt.frontier⟩ := by
  cases isSum
  · unfold dmcVStep dmcCellVal
    rw [clientState_bind_read]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;>
      simp only [StateTransitionSpec.clientState, client_simps]
  · unfold dmcVStep dmcCellVal
    rw [clientState_bind_read]
    simp only [↓reduceIte]
    split_ifs <;>
      simp only [StateTransitionSpec.clientState, client_simps]

/-- Specification of the 4-level interior matrix fill loop `iterate (dmcIStep isSum) ... k 0`. -/
private theorem dmcInterior_spec (isSum : Bool) {n k : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] {s t : Fin n} (st : Memory.State)
    (hadj : ∀ u v : Fin n, st.mem (5 + u.1 * n + v.1) = dmcAdjMat G u v) :
    let N := dmcN n k
    let matBase := dmcMatBase n
    let M1 := dmcM1 n k
    let M2 := dmcM2 n k
    let st' := (Memory.spec 0).clientState st
      (iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0)
    (∀ (i j : Fin k) (u v : Fin n),
      st'.mem (matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v).1) =
        layeredCap isSum G s t k (dmcLayerV i u) (dmcLayerV j v)) ∧
    (∀ a, (∀ (i j : Fin k) (u v : Fin n),
        a ≠ matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v).1) →
      st'.mem a = st.mem a) := by
  set N := dmcN n k
  set matBase := dmcMatBase n
  set M1 := dmcM1 n k
  set M2 := dmcM2 n k
  have hdisj_in : ∀ (i j : Fin k) (u v u' v' : Fin n),
      5 + u'.1 * n + v'.1 ≠ matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v).1 := by
    intro i j u v u' v'
    have hlt := List.mul_add_lt_sq u'.2 v'.2
    unfold matBase dmcMatBase; omega
  have hinj_cell : ∀ (i₁ j₁ i₂ j₂ : Fin k) (u₁ v₁ u₂ v₂ : Fin n),
      matBase + (dmcLayerV i₁ u₁).1 * N + (dmcLayerV j₁ v₁).1 =
        matBase + (dmcLayerV i₂ u₂).1 * N + (dmcLayerV j₂ v₂).1 →
      i₁ = i₂ ∧ u₁ = u₂ ∧ j₁ = j₂ ∧ v₁ = v₂ := by
    intro i₁ j₁ i₂ j₂ u₁ v₁ u₂ v₂ h
    have h1 : (dmcLayerV i₁ u₁).1 * N + (dmcLayerV j₁ v₁).1 =
        (dmcLayerV i₂ u₂).1 * N + (dmcLayerV j₂ v₂).1 := by omega
    have hp := List.fin_mul_add_inj h1
    obtain ⟨rfl, rfl⟩ := dmcLayerV_inj hp.1
    obtain ⟨rfl, rfl⟩ := dmcLayerV_inj hp.2
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hcell_eq : ∀ (i j : Fin k) (u v : Fin n),
      dmcCellVal isSum M1 M2 i.1 u.1 j.1 v.1 (dmcAdjMat G u v) =
        layeredCap isSum G s t k (dmcLayerV i u) (dmcLayerV j v) := by
    intro i j u v
    rw [layeredCap_layerV_layerV]
    unfold dmcCellVal dmcAdjMat
    have huv : u.1 = v.1 ↔ u = v := ⟨Fin.ext, congrArg Fin.val⟩
    have hne : u.1 ≠ v.1 ↔ u ≠ v := not_congr huv
    by_cases h1 : j.1 = i.1 + 1 ∧ u = v
    · have h1' : j.1 = i.1 + 1 ∧ u.1 = v.1 := ⟨h1.1, huv.mpr h1.2⟩
      simp only [h1', h1, and_self, ↓reduceIte, M2]
    · have h1' : ¬ (j.1 = i.1 + 1 ∧ u.1 = v.1) := fun h => h1 ⟨h.1, huv.mp h.2⟩
      simp only [h1', h1]
      by_cases ha : G.Adj u v
      · by_cases huv' : u = v <;> simp [ha, huv', hne, M1]
      · simp [ha]
  -- Define a uniform lexicographic specification invariant over `(i, u, j, v)`.
  let WrittenBefore (i₀ u₀ j₀ v₀ : ℕ) (i j : Fin k) (u v : Fin n) : Prop :=
    i.1 < i₀ ∨ (i.1 = i₀ ∧ (u.1 < u₀ ∨ (u.1 = u₀ ∧ (j.1 < j₀ ∨ (j.1 = j₀ ∧ v.1 < v₀)))))
  let MemInv (i₀ u₀ j₀ v₀ : ℕ) (tt : Memory.State) : Prop :=
    (∀ u v : Fin n, tt.mem (5 + u.1 * n + v.1) = dmcAdjMat G u v) ∧
    (∀ (i j : Fin k) (u v : Fin n), WrittenBefore i₀ u₀ j₀ v₀ i j u v →
      tt.mem (matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v).1) =
        layeredCap isSum G s t k (dmcLayerV i u) (dmcLayerV j v)) ∧
    (∀ a, (∀ (i j : Fin k) (u v : Fin n),
        a ≠ matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v).1) →
      tt.mem a = st.mem a)
  have hV : ∀ (i₀ : Fin k) (u₀ : Fin n) (j₀ : Fin k) (tt : Memory.State),
      MemInv i₀.1 u₀.1 j₀.1 0 tt →
      MemInv i₀.1 u₀.1 (j₀.1 + 1) 0
        ((Memory.spec 0).clientState tt
          (iterate (dmcVStep isSum) ((n, matBase, N, M1, M2), (i₀.1, u₀.1, j₀.1)) n 0)) := by
    intro i₀ u₀ j₀ tt htt
    have hloop := iterate_invariant_of (dmcVStep isSum)
      ((n, matBase, N, M1, M2), (i₀.1, u₀.1, j₀.1))
      (fun rem (v : ℕ) t1 => v + rem = n ∧ MemInv i₀.1 u₀.1 j₀.1 v t1)
      (fun rem v t1 ⟨hsum, ha_t1, hw_t1, hfr_t1⟩ => by
        have hv_lt : v < n := by omega
        let vf : Fin n := ⟨v, hv_lt⟩
        have hres : (Memory.spec 0).clientResult t1
            (dmcVStep isSum (((n, matBase, N, M1, M2), (i₀.1, u₀.1, j₀.1)), v)) = v + 1 :=
          clientResult_dmcVStep isSum _ t1
        rw [hres, dmcVStep_spec]
        have hadj_v : t1.mem (5 + u₀.1 * n + v) = dmcAdjMat G u₀ vf := ha_t1 u₀ vf
        rw [hadj_v, hcell_eq i₀ j₀ u₀ vf]
        have haddr_eq : matBase + (1 + i₀.1 * n + u₀.1) * N + (1 + j₀.1 * n + v) =
            matBase + (dmcLayerV i₀ u₀).1 * N + (dmcLayerV j₀ vf).1 := rfl
        rw [haddr_eq]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro u' v'
          dsimp only
          rw [Function.update_of_ne (hdisj_in i₀ j₀ u₀ vf u' v')]
          exact ha_t1 u' v'
        · intro i j u v' hwb
          dsimp only
          by_cases heq : i = i₀ ∧ u = u₀ ∧ j = j₀ ∧ v' = vf
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
            rw [Function.update_self]
          · have hne : matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v').1 ≠
                matBase + (dmcLayerV i₀ u₀).1 * N + (dmcLayerV j₀ vf).1 :=
              fun h => heq (hinj_cell i j i₀ j₀ u v' u₀ vf h)
            rw [Function.update_of_ne hne]
            apply hw_t1 i j u v'
            rcases hwb with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1, Or.inl h2⟩
            · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩
            · refine Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, ?_⟩⟩⟩
              have hne_v : v'.1 ≠ v := fun h => heq ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3, Fin.ext h⟩
              omega
        · intro a ha
          dsimp only
          rw [Function.update_of_ne (ha i₀ j₀ u₀ vf)]
          exact hfr_t1 a ha)
      (n := n) (a := 0) (s := tt) ⟨Nat.zero_add _, htt⟩
    have hfinV : (Memory.spec 0).clientResult tt
        (iterate (dmcVStep isSum) ((n, matBase, N, M1, M2), (i₀.1, u₀.1, j₀.1)) n 0) = n := by
      have := hloop.1; omega
    rw [hfinV] at hloop
    refine ⟨hloop.2.1, fun i j u v hwb => hloop.2.2.1 i j u v ?_, hloop.2.2.2⟩
    rcases hwb with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · by_cases hjeq : j.1 = j₀.1
      · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨hjeq, v.2⟩⟩⟩
      · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl (by omega)⟩⟩
    · omega
  have hJ : ∀ (i₀ : Fin k) (u₀ : Fin n) (tt : Memory.State),
      MemInv i₀.1 u₀.1 0 0 tt →
      MemInv i₀.1 (u₀.1 + 1) 0 0
        ((Memory.spec 0).clientState tt
          (iterate (dmcJStep isSum) ((n, k, matBase, N, M1, M2), (i₀.1, u₀.1)) k 0)) := by
    intro i₀ u₀ tt htt
    have hloop := iterate_invariant_of (dmcJStep isSum) ((n, k, matBase, N, M1, M2), (i₀.1, u₀.1))
      (fun rem (j : ℕ) t1 => j + rem = k ∧ MemInv i₀.1 u₀.1 j 0 t1)
      (fun rem j t1 ⟨hsum, hinv⟩ => by
        rw [clientResult_dmcJStep]
        refine ⟨by omega, ?_⟩
        unfold dmcJStep
        rw [clientState_bind_read, clientState_bind, clientState_pure]
        exact hV i₀ u₀ ⟨j, by omega⟩ t1 hinv)
      (n := k) (a := 0) (s := tt) ⟨Nat.zero_add _, htt⟩
    have hfinJ : (Memory.spec 0).clientResult tt
        (iterate (dmcJStep isSum) ((n, k, matBase, N, M1, M2), (i₀.1, u₀.1)) k 0) = k := by
      have := hloop.1; omega
    rw [hfinJ] at hloop
    refine ⟨hloop.2.1, fun i j u v hwb => hloop.2.2.1 i j u v ?_, hloop.2.2.2⟩
    rcases hwb with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
    · exact Or.inl h1
    · by_cases hueq : u.1 = u₀.1
      · exact Or.inr ⟨h1, Or.inr ⟨hueq, Or.inl j.2⟩⟩
      · exact Or.inr ⟨h1, Or.inl (by omega)⟩
    · omega
    · omega
  have hU : ∀ (i₀ : Fin k) (tt : Memory.State),
      MemInv i₀.1 0 0 0 tt →
      MemInv (i₀.1 + 1) 0 0 0
        ((Memory.spec 0).clientState tt
          (iterate (dmcUStep isSum) ((n, k, matBase, N, M1, M2), i₀.1) n 0)) := by
    intro i₀ tt htt
    have hloop := iterate_invariant_of (dmcUStep isSum) ((n, k, matBase, N, M1, M2), i₀.1)
      (fun rem (u : ℕ) t1 => u + rem = n ∧ MemInv i₀.1 u 0 0 t1)
      (fun rem u t1 ⟨hsum, hinv⟩ => by
        rw [clientResult_dmcUStep]
        refine ⟨by omega, ?_⟩
        unfold dmcUStep
        rw [clientState_bind_read, clientState_bind, clientState_pure]
        exact hJ i₀ ⟨u, by omega⟩ t1 hinv)
      (n := n) (a := 0) (s := tt) ⟨Nat.zero_add _, htt⟩
    have hfinU : (Memory.spec 0).clientResult tt
        (iterate (dmcUStep isSum) ((n, k, matBase, N, M1, M2), i₀.1) n 0) = n := by
      have := hloop.1; omega
    rw [hfinU] at hloop
    refine ⟨hloop.2.1, fun i j u v hwb => hloop.2.2.1 i j u v ?_, hloop.2.2.2⟩
    rcases hwb with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
    · by_cases hieq : i.1 = i₀.1
      · exact Or.inr ⟨hieq, Or.inl u.2⟩
      · exact Or.inl (by omega)
    · omega
    · omega
    · omega
  have hI := iterate_invariant_of (dmcIStep isSum) (n, k, matBase, N, M1, M2)
    (fun rem (i : ℕ) t1 => i + rem = k ∧ MemInv i 0 0 0 t1)
    (fun rem i t1 ⟨hsum, hinv⟩ => by
      rw [clientResult_dmcIStep]
      refine ⟨by omega, ?_⟩
      unfold dmcIStep
      rw [clientState_bind_read, clientState_bind, clientState_pure]
      exact hU ⟨i, by omega⟩ t1 hinv)
    (n := k) (a := 0) (s := st)
    ⟨Nat.zero_add _, hadj, fun _ _ _ _ h => by
      rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> omega, fun _ _ => rfl⟩
  have hfinI : (Memory.spec 0).clientResult st
      (iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0) = k := by
    have := hI.1; omega
  rw [hfinI] at hI
  exact ⟨fun i j u v => hI.2.2.1 i j u v (Or.inl i.2), hI.2.2.2⟩

private theorem frontier_le_clientState {α : Type} (s : Memory.State) (p : Memory.Prog α) :
    s.frontier ≤ ((Memory.spec 0).clientState s p).frontier := by
  induction p generalizing s with
  | pure _ => exact le_rfl
  | liftBind op k ih => exact (Memory.frontier_le_step s op).trans (ih _ _)

private theorem validHistory_dmcFullProg (isSum : Bool) {n w : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] (s t : Fin n) {k : ℕ} (hk : 0 < k) (hw : Fits w (dmcWordBound n k)) :
    (Memory.spec w).ValidHistory (Memory.State.init (encodeDMCInput G s t k))
      ((Memory.spec w).clientHistory (Memory.State.init (encodeDMCInput G s t k))
        (dmcFullProg isSum ())) := by
  set st := Memory.State.init (encodeDMCInput G s t k)
  have hfr : st.frontier = 5 + n * n := by
    simp only [st, Memory.State.init, encodeDMCInput, List.length_cons, length_flattenMatrix]
    omega
  have hwf : Memory.WellFormed w st :=
    Memory.wellFormed_init (inputFits_encodeDMCInput G s t k hw)
      (hw.of_le (by simp only [encodeDMCInput, List.length_cons, length_flattenMatrix,
        dmcWordBound, dmcWorkspace, dmcScratchBase, dmcMatBase]; omega))
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeDMCInput]
  have h2 : st.mem 2 = s.1 := by simp [st, Memory.State.init, encodeDMCInput]
  have h3 : st.mem 3 = t.1 := by simp [st, Memory.State.init, encodeDMCInput]
  have h4 : st.mem 4 = k := by simp [st, Memory.State.init, encodeDMCInput]
  have hn : 0 < n := Nat.zero_lt_of_lt s.2
  unfold dmcFullProg
  iterate 4 refine validHistory_read_bind (by omega) ?_
  rw [h1, h2, h3, h4]
  unfold dmcMain dmcMainBody
  dsimp only
  simp only [hk, hn, s.2, t.2, and_self, ↓reduceIte]
  set N := dmcN n k
  have hN_eq : N = k * n + 2 := (dmcParams_eq n k).1
  set matBase := dmcMatBase n
  set scratchBase := dmcScratchBase n k
  set M1 := dmcM1 n k
  set M2 := dmcM2 n k
  have hM2_fit : Fits w M2 := hw.of_le (by unfold dmcWordBound M2 ekBound; omega)
  have hM1_fit : Fits w M1 := hw.of_le (by
    have hkn : 1 ≤ k * n * n := by nlinarith
    have : M1 ≤ M2 := by unfold M1 M2; rw [(dmcParams_eq n k).2.2]; nlinarith
    unfold dmcWordBound ekBound; omega)
  have h0_fit : Fits w 0 := hw.of_le (Nat.zero_le _)
  have h1_fit : Fits w 1 := hw.of_le (by unfold dmcWordBound; omega)
  have halloc : (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (Memory.alloc (N * N + ekScratch N))) :=
    validHistory_alloc (by
      rw [hfr]
      exact hw.of_le (by unfold dmcWordBound dmcWorkspace dmcScratchBase dmcMatBase N; omega))
  refine validHistory_bind_step halloc ?_
  set st1 := (Memory.spec 0).clientState st (Memory.alloc (N * N + ekScratch N))
  have hwf1 : Memory.WellFormed w st1 := wellFormed_clientState hwf halloc
  have hfr1 : dmcWorkspace n k ≤ st1.frontier := by
    change dmcWorkspace n k ≤ st.frontier + (N * N + ekScratch N)
    rw [hfr]; unfold dmcWorkspace dmcScratchBase dmcMatBase N; omega
  have hfill : (Memory.spec w).ValidHistory st1
      ((Memory.spec w).clientHistory st1 (fillRange ((matBase, 0), N * N))) :=
    validHistory_fillRange hwf1 (by
      unfold dmcWorkspace dmcScratchBase at hfr1
      unfold N matBase
      omega) h0_fit
  refine validHistory_bind_step hfill ?_
  set st2 := (Memory.spec 0).clientState st1 (fillRange ((matBase, 0), N * N))
  have hwf2 : Memory.WellFormed w st2 := wellFormed_clientState hwf1 hfill
  have hfr2 : dmcWorkspace n k ≤ st2.frontier :=
    hfr1.trans (frontier_le_clientState st1 _)
  have hterm : (Memory.spec w).ValidHistory st2
      ((Memory.spec w).clientHistory st2
        (iterate dmcTermStep ((n, s.1, t.1), (k, N, matBase, M2)) k 0)) := by
    refine validHistory_iterate_nat (Inv := fun tt => Memory.WellFormed w tt ∧
        dmcWorkspace n k ≤ tt.frontier) k 0 (fun i hi tt htt => ⟨?_, ?_⟩) ⟨hwf2, hfr2⟩
    · unfold dmcTermStep
      have hi' : i < k := by omega
      have h1_lt : 1 + i * n + s.1 < N := by rw [hN_eq]; nlinarith [s.2]
      have h2_lt : 1 + i * n + t.1 < N := by rw [hN_eq]; nlinarith [t.2]
      have ha1 : matBase + (1 + i * n + s.1) < tt.frontier := by
        have := List.mul_add_lt_sq (a := 0) (b := 1 + i * n + s.1) (by omega) h1_lt
        have hws := htt.2; unfold dmcWorkspace dmcScratchBase at hws; unfold N matBase at *; omega
      have ha2 : matBase + (1 + i * n + t.1) * N + (k * n + 1) < tt.frontier := by
        have := List.mul_add_lt_sq h2_lt (by rw [hN_eq]; omega : k * n + 1 < N)
        have hws := htt.2; unfold dmcWorkspace dmcScratchBase at hws; unfold N matBase at *; omega
      exact validHistory_write_bind ha1 hM2_fit
        (validHistory_write_bind ha2 hM2_fit (validHistory_pure _ _ _))
    · exact clientResult_dmcTermStep _ tt
  refine validHistory_bind_step hterm ?_
  set st3 := (Memory.spec 0).clientState st2
    (iterate dmcTermStep ((n, s.1, t.1), (k, N, matBase, M2)) k 0)
  have hwf3 : Memory.WellFormed w st3 := wellFormed_clientState hwf2 hterm
  have hfr3 : dmcWorkspace n k ≤ st3.frontier :=
    hfr2.trans (frontier_le_clientState st2 _)
  have hint_vh : (Memory.spec w).ValidHistory st3
      ((Memory.spec w).clientHistory st3
        (iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0)) := by
    refine validHistory_iterate_nat (Inv := fun tt => Memory.WellFormed w tt ∧
        dmcWorkspace n k ≤ tt.frontier) k 0 (fun i hi tt htt => ⟨?_, ?_⟩) ⟨hwf3, hfr3⟩
    · unfold dmcIStep
      refine validHistory_read_bind
        (by have := htt.2; unfold dmcWorkspace dmcScratchBase dmcMatBase at this; omega) ?_
      refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
      refine validHistory_iterate_nat (Inv := fun t1 => Memory.WellFormed w t1 ∧
          dmcWorkspace n k ≤ t1.frontier) n 0 (fun u hu t1 ht1 => ⟨?_, ?_⟩) htt
      · unfold dmcUStep
        refine validHistory_read_bind
          (by have := ht1.2; unfold dmcWorkspace dmcScratchBase dmcMatBase at this; omega) ?_
        refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
        refine validHistory_iterate_nat (Inv := fun t2 => Memory.WellFormed w t2 ∧
            dmcWorkspace n k ≤ t2.frontier) k 0 (fun j hj t2 ht2 => ⟨?_, ?_⟩) ht1
        · unfold dmcJStep
          refine validHistory_read_bind
            (by have := ht2.2; unfold dmcWorkspace dmcScratchBase dmcMatBase at this; omega) ?_
          refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
          refine validHistory_iterate_nat (Inv := fun t3 => Memory.WellFormed w t3 ∧
              dmcWorkspace n k ≤ t3.frontier) n 0 (fun v hv t3 ht3 => ⟨?_, ?_⟩) ht2
          · have hi' : i < k := by omega
            have hu' : u < n := by omega
            have hj' : j < k := by omega
            have hv' : v < n := by omega
            have hin_lt : 5 + u * n + v < t3.frontier := by
              have := List.mul_add_lt_sq hu' hv'
              have hws := ht3.2; unfold dmcWorkspace dmcScratchBase dmcMatBase at hws; omega
            have hout_lt : matBase + (1 + i * n + u) * N + (1 + j * n + v) < t3.frontier := by
              have := interior_addr_lt (matBase := matBase) hi' hu' hj' hv'
              have hws := ht3.2
              unfold dmcWorkspace dmcScratchBase at hws
              rw [← hN_eq] at this
              rw [show dmcN n k = N from rfl] at hws
              unfold matBase at *
              omega
            cases isSum <;> (
              unfold dmcVStep
              refine validHistory_read_bind hin_lt ?_
              exact validHistory_ite
                (fun _ => validHistory_write_bind hout_lt hM2_fit (validHistory_pure _ _ _))
                (fun _ => validHistory_ite
                  (fun _ => validHistory_write_bind hout_lt hM1_fit (validHistory_pure _ _ _))
                  (fun _ => validHistory_ite
                    (fun _ => validHistory_write_bind hout_lt h1_fit (validHistory_pure _ _ _))
                    (fun _ => validHistory_write_bind hout_lt h0_fit (validHistory_pure _ _ _)))))
          · exact clientResult_dmcVStep isSum _ t3
        · exact clientResult_dmcJStep isSum _ t2
      · exact clientResult_dmcUStep isSum _ t1
    · exact clientResult_dmcIStep isSum _ tt
  refine validHistory_bind_step hint_vh ?_
  set st4 := (Memory.spec 0).clientState st3
    (iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0)
  have hwf4 : Memory.WellFormed w st4 := wellFormed_clientState hwf3 hint_vh
  have hfr4 : dmcWorkspace n k ≤ st4.frontier :=
    hfr3.trans (frontier_le_clientState st3 _)
  exact validHistory_ekProg
    (c := ⟨N, matBase, scratchBase, M2⟩)
    ⟨le_rfl, hw.of_le (by change dmcWorkspace n k ≤ dmcWordBound n k; unfold dmcWordBound; omega),
      hw.of_le (by
        change ekBound (dmcN n k) (dmcM2 n k) ≤ dmcWordBound n k
        unfold dmcWordBound; omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) hwf4
    (by change dmcWorkspace n k ≤ st4.frontier; exact hfr4)

/-- Shared Word-RAM execution theorem for both `Sum-k-DMC` (`isSum = true`) and `Cov-k-DMC`
(`isSum = false`). -/
private theorem exists_dmc_program (isSum : Bool) :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        s ≠ t → 0 < k → Fits w (dmcWordBound n k) →
        ∃ (y : Data R) (steps res : ℕ),
          let X : Fin k → Finset (Fin n × Fin n) := fun i =>
            G.outArcs (Finset.univ.filter fun v => y.mem (dmcCutAddr n k i.1 v.1) < dmcN n k)
          Runs w prog (State.init (encodeDMCInput G s t k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧ steps + 1 ≤ C * (k * n + 1) ^ 5 ∧
          (∀ i, IsMinSTCut G s t (X i)) ∧ (∀ i j : Fin k, i ≤ j → CutLE G s t (X i) (X j)) ∧
          res = dmcM1 n k * (k * minCutSize G s t) + (if isSum then dSumHat X else dCovHat X) ∧
          (∀ C_cuts : Fin k → MinCut G s t,
            if isSum then
              dSumHat X ≤ dSumHat (fun i => (C_cuts i).edges) ∧
                dSum (fun i => (C_cuts i).edges) ≤ dSum X
            else
              dCovHat X ≤ dCovHat (fun i => (C_cuts i).edges) ∧
                dCov (fun i => (C_cuts i).edges) ≤ dCov X) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    (dmcFullProg_realizes isSum).exists_standard_init_program_state_from_words 0
  refine ⟨R, 5002 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n k G _ s t w hst hk hw
  have hn : 0 < n := Nat.zero_lt_of_lt s.2
  set st := Memory.State.init (encodeDMCInput G s t k)
  have hfr : st.frontier = 5 + n * n := by
    simp only [st, Memory.State.init, encodeDMCInput, List.length_cons, length_flattenMatrix]
    omega
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeDMCInput]
  have h2 : st.mem 2 = s.1 := by simp [st, Memory.State.init, encodeDMCInput]
  have h3 : st.mem 3 = t.1 := by simp [st, Memory.State.init, encodeDMCInput]
  have h4 : st.mem 4 = k := by simp [st, Memory.State.init, encodeDMCInput]
  have hlen : Fits w ((encodeDMCInput G s t k).length + 1) := hw.of_le (by
    simp only [encodeDMCInput, List.length_cons, length_flattenMatrix, dmcWordBound, dmcWorkspace,
      dmcScratchBase, dmcMatBase]
    omega)
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeDMCInput G s t k) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen
      (inputFits_encodeDMCInput G s t k hw)
      (by rw [h1, h4]; exact hw)
      (validHistory_dmcFullProg isSum G s t hk hw)
  rw [clientState_width w (dmcFullProg isSum ())] at hmem
  rw [clientResult_width w (dmcFullProg isSum ())] at hhalt
  set N := dmcN n k
  have hN_eq : N = k * n + 2 := (dmcParams_eq n k).1
  set matBase := dmcMatBase n
  set scratchBase := dmcScratchBase n k
  set M1 := dmcM1 n k
  set M2 := dmcM2 n k
  set st1 := (Memory.spec 0).clientState st (Memory.alloc (N * N + ekScratch N))
  set st2 := (Memory.spec 0).clientState st1 (fillRange ((matBase, 0), N * N))
  set st3 := (Memory.spec 0).clientState st2
    (iterate dmcTermStep ((n, s.1, t.1), (k, N, matBase, M2)) k 0)
  set st4 := (Memory.spec 0).clientState st3
    (iterate (dmcIStep isSum) (n, k, matBase, N, M1, M2) k 0)
  have hadj1 : ∀ u v : Fin n, st1.mem (5 + u.1 * n + v.1) = dmcAdjMat G u v := fun u v => by
    have hlt := List.mul_add_lt_sq u.2 v.2
    exact (Memory.mem_step_of_lt_frontier st (.alloc (N * N + ekScratch N))
      (by rw [hfr]; omega) (by simp)).trans (dmcInit_adj_eq G s t k u v)
  obtain ⟨hzero2, hfr2_eq⟩ := fillRange_spec matBase 0 (N * N) st1
  have hadj2 : ∀ u v : Fin n, st2.mem (5 + u.1 * n + v.1) = dmcAdjMat G u v := fun u v => by
    have hlt := List.mul_add_lt_sq u.2 v.2
    rw [hfr2_eq _ (Or.inl (by unfold matBase dmcMatBase; omega))]
    exact hadj1 u v
  obtain ⟨hpre3, _, hsrc3, hsnk3, hoth3⟩ :=
    dmcTermStep_spec (N := N) (matBase := matBase) (M2 := M2) s.2 t.2 rfl st2 hzero2
  have hadj3 : ∀ u v : Fin n, st3.mem (5 + u.1 * n + v.1) = dmcAdjMat G u v := fun u v => by
    have hlt := List.mul_add_lt_sq u.2 v.2
    rw [hpre3 _ (by unfold matBase dmcMatBase; omega)]
    exact hadj2 u v
  obtain ⟨hint4, hfr4_eq⟩ := dmcInterior_spec isSum G (s := s) (t := t) st3 hadj3
  have hmat4 : ∀ a b : Fin N,
      st4.mem (matBase + a.1 * N + b.1) = layeredCap isSum G s t k a b := by
    intro a b
    by_cases ha0 : a.1 = 0
    · have ha : a = dmcSrc n k := Fin.ext ha0
      subst ha
      have hnot_int : ∀ (i j : Fin k) (u v : Fin n),
          matBase + (dmcSrc n k).1 * N + b.1 ≠
            matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v).1 := by
        intro i j u v h
        have h1 : (dmcSrc n k).1 * N + b.1 = (dmcLayerV i u).1 * N + (dmcLayerV j v).1 := by
          omega
        have hp := List.fin_mul_add_inj h1
        exact dmcLayerV_ne_src i u hp.1.symm
      rw [hfr4_eq _ hnot_int]
      by_cases hb0 : b.1 = 0
      · have hb : b = dmcSrc n k := Fin.ext hb0; subst hb
        rw [hoth3 _ _ (by rintro ⟨_, i, h⟩; rw [dmcSrc_val] at h; omega)
          (by rintro ⟨h, _⟩; rw [dmcSrc_val] at h; omega), layeredCap_src_src]
      · by_cases hbt : b.1 = k * n + 1
        · have hb : b = dmcSnk n k := Fin.ext hbt; subst hb
          rw [hoth3 _ _
            (by
              rintro ⟨_, i, h⟩; rw [dmcSnk_val] at h
              have hi : i.1 + 1 ≤ k := i.2; nlinarith [s.2])
            (by rintro ⟨_, i, h⟩; rw [dmcSrc_val] at h; omega), layeredCap_src_snk]
        · have hblt : b.1 - 1 < k * n := by have := b.2; omega
          let j : Fin k := ⟨(b.1 - 1) / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          let v : Fin n := ⟨(b.1 - 1) % n, Nat.mod_lt _ hn⟩
          have hb : b = dmcLayerV j v := Fin.ext (by
            rw [dmcLayerV_val]; dsimp only [j, v]
            have := Nat.div_add_mod (b.1 - 1) n; rw [mul_comm] at this; omega)
          rw [hb, layeredCap_src_layerV]
          by_cases hvs : v = s
          · subst hvs; simpa [dmcSrc_val, dmcLayerV_val] using hsrc3 j
          · simp only [hvs, ↓reduceIte]
            refine hoth3 _ _ ?_ (by rintro ⟨h, _⟩; exact dmcLayerV_ne_snk j v (Fin.ext h))
            rintro ⟨_, i, hi⟩
            have hinv := dmcLayerV_inj (Fin.ext hi : dmcLayerV j v = dmcLayerV i s)
            exact hvs hinv.2
    · by_cases hat : a.1 = k * n + 1
      · have ha : a = dmcSnk n k := Fin.ext hat
        subst ha
        have hnot_int : ∀ (i j : Fin k) (u v : Fin n),
            matBase + (dmcSnk n k).1 * N + b.1 ≠
              matBase + (dmcLayerV i u).1 * N + (dmcLayerV j v).1 := by
          intro i j u v h
          have h1 : (dmcSnk n k).1 * N + b.1 = (dmcLayerV i u).1 * N + (dmcLayerV j v).1 := by
            omega
          have hp := List.fin_mul_add_inj h1
          exact dmcLayerV_ne_snk i u hp.1.symm
        rw [hfr4_eq _ hnot_int]
        rw [hoth3 _ _ (by rintro ⟨h, _⟩; rw [dmcSnk_val] at h; omega)
          (by
            rintro ⟨_, i, h⟩; rw [dmcSnk_val] at h
            have hi : i.1 + 1 ≤ k := i.2; nlinarith [t.2]),
          layeredCap_snk_any]
      · have halt : a.1 - 1 < k * n := by have := a.2; omega
        let i : Fin k := ⟨(a.1 - 1) / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let u : Fin n := ⟨(a.1 - 1) % n, Nat.mod_lt _ hn⟩
        have ha : a = dmcLayerV i u := Fin.ext (by
          rw [dmcLayerV_val]; dsimp only [i, u]
          have := Nat.div_add_mod (a.1 - 1) n; rw [mul_comm] at this; omega)
        rw [ha]
        by_cases hb0 : b.1 = 0
        · have hb : b = dmcSrc n k := Fin.ext hb0; subst hb
          have hnot_int : ∀ (i' j' : Fin k) (u' v' : Fin n),
              matBase + (dmcLayerV i u).1 * N + (dmcSrc n k).1 ≠
                matBase + (dmcLayerV i' u').1 * N + (dmcLayerV j' v').1 := by
            intro i' j' u' v' h
            have h1 : (dmcLayerV i u).1 * N + (dmcSrc n k).1 =
                (dmcLayerV i' u').1 * N + (dmcLayerV j' v').1 := by omega
            exact dmcLayerV_ne_src j' v' (List.fin_mul_add_inj h1).2.symm
          rw [hfr4_eq _ hnot_int]
          rw [hoth3 _ _ (by rintro ⟨h, _⟩; exact dmcLayerV_ne_src i u (Fin.ext h))
            (by rintro ⟨h, _⟩; rw [dmcSrc_val] at h; omega), layeredCap_layerV_src]
        · by_cases hbt : b.1 = k * n + 1
          · have hb : b = dmcSnk n k := Fin.ext hbt; subst hb
            have hnot_int : ∀ (i' j' : Fin k) (u' v' : Fin n),
                matBase + (dmcLayerV i u).1 * N + (dmcSnk n k).1 ≠
                  matBase + (dmcLayerV i' u').1 * N + (dmcLayerV j' v').1 := by
              intro i' j' u' v' h
              have h1 : (dmcLayerV i u).1 * N + (dmcSnk n k).1 =
                  (dmcLayerV i' u').1 * N + (dmcLayerV j' v').1 := by omega
              exact dmcLayerV_ne_snk j' v' (List.fin_mul_add_inj h1).2.symm
            rw [hfr4_eq _ hnot_int, layeredCap_layerV_snk]
            by_cases hut : u = t
            · subst hut; simpa [dmcLayerV_val, dmcSnk_val] using hsnk3 i
            · simp only [hut, ↓reduceIte]
              refine hoth3 _ _ (by rintro ⟨h, _⟩; exact dmcLayerV_ne_src i u (Fin.ext h)) ?_
              rintro ⟨_, i', hi'⟩
              have hinv := dmcLayerV_inj (Fin.ext hi' : dmcLayerV i u = dmcLayerV i' t)
              exact hut hinv.2
          · have hblt : b.1 - 1 < k * n := by have := b.2; omega
            let j : Fin k := ⟨(b.1 - 1) / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let v : Fin n := ⟨(b.1 - 1) % n, Nat.mod_lt _ hn⟩
            have hb : b = dmcLayerV j v := Fin.ext (by
              rw [dmcLayerV_val]; dsimp only [j, v]
              have := Nat.div_add_mod (b.1 - 1) n; rw [mul_comm] at this; omega)
            rw [hb]
            exact hint4 i j u v
  have hst_ek : (Memory.spec 0).clientState st (dmcFullProg isSum ()) =
      (Memory.spec 0).clientState st4
        (ekProg (⟨N, matBase, scratchBase, M2⟩, ((dmcSrc n k).1, (dmcSnk n k).1))) := by
    unfold dmcFullProg
    rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, h1, h2, h3, h4]
    unfold dmcMain dmcMainBody
    dsimp only
    simp only [hk, hn, s.2, t.2, and_self, ↓reduceIte]
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind]
    rfl
  have hres_ek : (Memory.spec 0).clientResult st (dmcFullProg isSum ()) =
      (Memory.spec 0).clientResult st4
        (ekProg (⟨N, matBase, scratchBase, M2⟩, ((dmcSrc n k).1, (dmcSnk n k).1))) := by
    unfold dmcFullProg
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, h1, h2, h3, h4]
    unfold dmcMain dmcMainBody
    dsimp only
    simp only [hk, hn, s.2, t.2, and_self, ↓reduceIte]
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind]
    rfl
  obtain ⟨_, hminT, hres_wt⟩ := ekProg_spec (W := layeredCap isSum G s t k)
    (s := dmcSrc n k) (t := dmcSnk n k) (dmcSrc_ne_dmcSnk n k)
    (layeredCap_le_dmcM2 isSum G s t k) (le_refl scratchBase) hmat4
  set T : Finset (Fin N) := Finset.univ.filter fun x =>
    ((Memory.spec 0).clientState st4
      (ekProg (⟨N, matBase, scratchBase, M2⟩, ((dmcSrc n k).1, (dmcSnk n k).1)))).mem
      (distAddr ⟨N, matBase, scratchBase, M2⟩ x.1) < N
  have hymem : y.mem =
      ((Memory.spec 0).clientState st4
        (ekProg (⟨N, matBase, scratchBase, M2⟩, ((dmcSrc n k).1, (dmcSnk n k).1)))).mem := by
    rw [← hst_ek]
    exact congrArg Memory.State.mem hmem
  have hS_eq : ∀ i : Fin k,
      (Finset.univ.filter fun v : Fin n => y.mem (dmcCutAddr n k i.1 v.1) < dmcN n k) =
        extractLayerCut T i := fun i => by
    ext v
    rw [Finset.mem_filter, mem_extractLayerCut]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, dmcCutAddr, hymem, N, matBase,
      scratchBase, M2, dmcLayerV_val]
  have hX_eq :
      (fun i : Fin k => G.outArcs (Finset.univ.filter fun v : Fin n =>
        y.mem (dmcCutAddr n k i.1 v.1) < dmcN n k)) =
      (fun i : Fin k => G.outArcs (extractLayerCut T i)) :=
    funext fun i => congrArg G.outArcs (hS_eq i)
  obtain ⟨hX_min, hX_ord, hT_wt, hX_opt⟩ := layeredCap_minCut_optimal isSum G hst hminT
  have hmc : memoryCost (dmcFullProg isSum ()) st ≤ 5000 * (k * n + 1) ^ 5 := by
    have := memoryCost_dmcFullProg_le isSum st
    rwa [h1, h4] at this
  have hp : 1 ≤ (k * n + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨y, steps, (Memory.spec 0).clientResult st (dmcFullProg isSum ()), hruns, hhalt, ?_,
    ?_, ?_, ?_, ?_⟩
  · calc steps + 1
        ≤ C₀ * (memoryCost (dmcFullProg isSum ()) st + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (5000 * (k * n + 1) ^ 5 + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
      _ ≤ (5002 * C₀ + 2) * (k * n + 1) ^ 5 := by nlinarith
  · intro i; dsimp only; rw [hS_eq i]; exact hX_min i
  · intro i j hij; dsimp only; rw [hS_eq i, hS_eq j]; exact hX_ord i j hij
  · rw [hres_ek, hres_wt, hT_wt, hX_eq]
  · intro C_cuts; rw [hX_eq]; exact hX_opt C_cuts

/-! ### Main Theorems: Theorem 1.1 (`thm:1`) and Theorem 3.13 (`preciseruntime`) -/

/-- Uniform strongly polynomial `O((k * n + 1) ^ 5)` Word-RAM algorithm for **`Sum-k-DMC`**:
one flat `Basis.exact` program that, on `encodeDMCInput G s t k` for any digraph `G` on `Fin n`,
`s ≠ t`, and `0 < k`, halts in `≤ C * (k * n + 1) ^ 5` instructions at every word width fitting
`dmcWordBound n k` (`w = O(log(k * n + 2))`), leaving a left-right ordered `k`-tuple of minimum
`s`–`t` cuts encoded at `dmcCutAddr` that globally maximizes `d_sum` and minimizes `d̂_sum` over all
`k`-tuples of minimum `s`–`t` cuts. -/
theorem exists_sumKDMC_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        s ≠ t → 0 < k → Fits w (dmcWordBound n k) →
        ∃ (y : Data R) (steps res : ℕ),
          let S : Fin k → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v => y.mem (dmcCutAddr n k i.1 v.1) < dmcN n k
          let X : Fin k → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
          Runs w prog (State.init (encodeDMCInput G s t k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧ steps + 1 ≤ C * (k * n + 1) ^ 5 ∧
          (∀ i, IsMinSTCut G s t (X i)) ∧ (∀ i j : Fin k, i ≤ j → CutLE G s t (X i) (X j)) ∧
          res = dmcM1 n k * (k * minCutSize G s t) + dSumHat X ∧
          (∀ C_cuts : Fin k → MinCut G s t,
            dSumHat X ≤ dSumHat (fun i => (C_cuts i).edges) ∧
            dSum (fun i => (C_cuts i).edges) ≤ dSum X) := by
  simpa using exists_dmc_program true

/-- Uniform strongly polynomial `O((k * n + 1) ^ 5)` Word-RAM algorithm for **`Cov-k-DMC`**:
one flat `Basis.exact` program that, on `encodeDMCInput G s t k` for any digraph `G` on `Fin n`,
`s ≠ t`, and `0 < k`, halts in `≤ C * (k * n + 1) ^ 5` instructions at every word width fitting
`dmcWordBound n k` (`w = O(log(k * n + 2))`), leaving a left-right ordered `k`-tuple of minimum
`s`–`t` cuts encoded at `dmcCutAddr` that globally maximizes `d_cov` and minimizes `d̂_cov` over all
`k`-tuples of minimum `s`–`t` cuts. -/
theorem exists_covKDMC_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        s ≠ t → 0 < k → Fits w (dmcWordBound n k) →
        ∃ (y : Data R) (steps res : ℕ),
          let S : Fin k → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v => y.mem (dmcCutAddr n k i.1 v.1) < dmcN n k
          let X : Fin k → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
          Runs w prog (State.init (encodeDMCInput G s t k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧ steps + 1 ≤ C * (k * n + 1) ^ 5 ∧
          (∀ i, IsMinSTCut G s t (X i)) ∧ (∀ i j : Fin k, i ≤ j → CutLE G s t (X i) (X j)) ∧
          res = dmcM1 n k * (k * minCutSize G s t) + dCovHat X ∧
          (∀ C_cuts : Fin k → MinCut G s t,
            dCovHat X ≤ dCovHat (fun i => (C_cuts i).edges) ∧
            dCov (fun i => (C_cuts i).edges) ≤ dCov X) := by
  simpa using exists_dmc_program false

/-- **Theorem 1.1 (`thm:1`) & Theorem 3.13 (`preciseruntime`)** (`main.tex:221-223, 565-567`):
`Sum-k-DMC` and `Cov-k-DMC` can both be solved in strongly polynomial `O(k^5 n^5)` time on the
Word-RAM. -/
theorem theorem_1_sum_cov_strongly_poly :
    (∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        s ≠ t → 0 < k → Fits w (dmcWordBound n k) →
        ∃ (y : Data R) (steps res : ℕ),
          let S : Fin k → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v => y.mem (dmcCutAddr n k i.1 v.1) < dmcN n k
          let X : Fin k → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
          Runs w prog (State.init (encodeDMCInput G s t k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (k * n + 1) ^ 5 ∧
          (∀ i, IsMinSTCut G s t (X i)) ∧
          (∀ C_cuts : Fin k → MinCut G s t,
            dSum (fun i => (C_cuts i).edges) ≤ dSum X)) ∧
    (∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        s ≠ t → 0 < k → Fits w (dmcWordBound n k) →
        ∃ (y : Data R) (steps res : ℕ),
          let S : Fin k → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v => y.mem (dmcCutAddr n k i.1 v.1) < dmcN n k
          let X : Fin k → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
          Runs w prog (State.init (encodeDMCInput G s t k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (k * n + 1) ^ 5 ∧
          (∀ i, IsMinSTCut G s t (X i)) ∧
          (∀ C_cuts : Fin k → MinCut G s t,
            dCov (fun i => (C_cuts i).edges) ≤ dCov X)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, C, pc, hC, prog, h⟩ := exists_sumKDMC_program
    refine ⟨R, C, pc, hC, prog, fun G _ s t w hst hk hw => ?_⟩
    obtain ⟨y, steps, res, h1, h2, h3, h4, _, _, h7⟩ := h G s t w hst hk hw
    exact ⟨y, steps, res, h1, h2, h3, h4, fun C_cuts => (h7 C_cuts).2⟩
  · obtain ⟨R, C, pc, hC, prog, h⟩ := exists_covKDMC_program
    refine ⟨R, C, pc, hC, prog, fun G _ s t w hst hk hw => ?_⟩
    obtain ⟨y, steps, res, h1, h2, h3, h4, _, _, h7⟩ := h G s t w hst hk hw
    exact ⟨y, steps, res, h1, h2, h3, h4, fun C_cuts => (h7 C_cuts).2⟩

end Papers.arxiv_2303_07290
