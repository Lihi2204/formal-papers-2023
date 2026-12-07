module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Nokhwal, Manoj Chandrasekharan, Ankit
   Chaudhary, "Secure Information Embedding in Images with Hybrid Firefly Algorithm",
   arXiv:2312.13519, https://arxiv.org/abs/2312.13519. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13519.Firefly
public import Papers.arxiv_2312_13519.DifferentialEvolution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Firefly Algorithm (HFA) State, Transition, and Complexity (§3.3, Algorithm 3)

Formalizes the Hybrid Firefly Algorithm (`alg:HFA_algo`, `main.tex:438-477`) of Sahil Nokhwal,
Manoj Chandrasekharan, and Ankit Chaudhary, *"Secure Information Embedding in Images with Hybrid
Firefly Algorithm"* (`arXiv:2312.13519`), strictly under standard Lean axioms.

## Main definitions

- `HFAState`: partitioned population state `(group1, group2, globalBest)` (`main.tex:461, 470`).
- `combineGroups`, `splitGroup1`, `splitGroup2`, `repartitionGroups`: combining `G1` and `G2` and
  re-partitioning via an arbitrary permutation `σ : Equiv.Perm (Fin (n₁ + n₂))` (`main.tex:471`).
- `bestOfList`, `hfaUpdateBest`: elitist global-optimum update over `{globalBest} ∪ G1' ∪ G2'`
  (`main.tex:470`).
- `hfaStep`, `hfaIterate`: single-iteration and `T`-iteration transitions of Algorithm 3 running
  Algorithm 1 (FA on `G1`) and Algorithm 2 (DE on `G2` with pairwise-distinct triples
  `r₁ ≠ r₂ ≠ r₃ ≠ i`) in parallel (`main.tex:464-473`).
- `HFAWorkTrace`, `hfaStepTraced`, `hfaIterateTraced`, `hfaWorkPerIter`, `hfaTotalWork`:
  instrumented execution of `hfaStep` / `hfaIterate` tracking FA pairwise and `d`-dimensional
  operations, DE updates and `d`-dimensional crossover/mutation work, elitist merge scan, and
  permutation re-partitioning (`main.tex:446`).

## Main results

- `hfaStep_de_pop_ge_four`: any nonempty `G2` admitting valid DE/rand/1 triples satisfies
  `4 ≤ n₂`.
- `hfaStep_globalBest_le`, `hfaStep_globalBest_le_group1`, `hfaStep_globalBest_le_group2`:
  one HFA iteration never worsens `globalBest`, and `globalBest` dominates every individual in
  both re-partitioned groups.
- `hfaIterate_globalBest_le`, `hfaIterate_globalBest_antitone`: monotone non-increasing global
  optimum cost across any number of HFA iterations.
- `repartition_preserves_range`: arbitrary permutation re-partitioning preserves the set of
  candidate positions in the combined population.
- `hfaStepTraced_state`, `hfaIterateTraced_state`, `hfaStepTraced_trace`,
  `hfaIterateTraced_totalScalarOps`, `hfa_balanced_fa_quarter`,
  `hfa_balanced_unitOps_lt_full_fa`, `hfa_balanced_scalarOps_lt_full_fa`: exact linkage
  between `hfaStep` / `hfaIterate` and dimension- and merge/repartition-aware linear-in-`T` work
  counts (`main.tex:446`).
-/

public section

namespace Papers.arxiv_2312_13519

/-- State of the Hybrid Firefly Algorithm (Algorithm 3, `main.tex:461-472`):
sub-populations `G1` (FA), `G2` (DE), and the tracked global best candidate. -/
@[ext]
structure HFAState (n₁ n₂ d : ℕ) where
  /-- Sub-population `G1` updated by the Firefly Algorithm (`main.tex:467`). -/
  group1 : Fin n₁ → EuclideanSpace ℝ (Fin d)
  /-- Sub-population `G2` updated by Differential Evolution (`main.tex:468`). -/
  group2 : Fin n₂ → EuclideanSpace ℝ (Fin d)
  /-- Best candidate found across the population so far (`main.tex:470`). -/
  globalBest : EuclideanSpace ℝ (Fin d)

section Partition

/-- Concatenate sub-populations `G1` (size `n₁`) and `G2` (size `n₂`) into a combined pool
of size `n₁ + n₂` (`main.tex:471`). -/
def combineGroups {n₁ n₂ d : ℕ}
    (g1 : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (g2 : Fin n₂ → EuclideanSpace ℝ (Fin d)) :
    Fin (n₁ + n₂) → EuclideanSpace ℝ (Fin d) :=
  Fin.append g1 g2

/-- Extract the first `n₁` positions from a combined pool as `G1`. -/
def splitGroup1 {n₁ n₂ d : ℕ}
    (pool : Fin (n₁ + n₂) → EuclideanSpace ℝ (Fin d)) :
    Fin n₁ → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ pool (Fin.castAdd n₂ i)

/-- Extract the last `n₂` positions from a combined pool as `G2`. -/
def splitGroup2 {n₁ n₂ d : ℕ}
    (pool : Fin (n₁ + n₂) → EuclideanSpace ℝ (Fin d)) :
    Fin n₂ → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ pool (Fin.natAdd n₁ j)

/-- Combine `G1` and `G2`, apply an arbitrary permutation `σ`, and split back into new
sub-populations of sizes `n₁` and `n₂` (`main.tex:471`). -/
def repartitionGroups {n₁ n₂ d : ℕ}
    (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (g1 : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (g2 : Fin n₂ → EuclideanSpace ℝ (Fin d)) :
    (Fin n₁ → EuclideanSpace ℝ (Fin d)) × (Fin n₂ → EuclideanSpace ℝ (Fin d)) :=
  let shuffled := fun k ↦ combineGroups g1 g2 (σ k)
  (splitGroup1 shuffled, splitGroup2 shuffled)

/-- Recombining the output of `repartitionGroups` recovers `combineGroups g1 g2 ∘ σ`. -/
theorem combineGroups_repartitionGroups {n₁ n₂ d : ℕ}
    (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (g1 : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (g2 : Fin n₂ → EuclideanSpace ℝ (Fin d)) (k : Fin (n₁ + n₂)) :
    combineGroups (repartitionGroups σ g1 g2).1 (repartitionGroups σ g1 g2).2 k =
      combineGroups g1 g2 (σ k) := by
  unfold combineGroups repartitionGroups splitGroup1 splitGroup2
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp [combineGroups]
  · intro j
    simp [combineGroups]

/-- Arbitrary permutation re-partitioning preserves the set of population vectors
(`main.tex:471`). -/
theorem repartition_preserves_range {n₁ n₂ d : ℕ}
    (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (g1 : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (g2 : Fin n₂ → EuclideanSpace ℝ (Fin d)) :
    Set.range (combineGroups (repartitionGroups σ g1 g2).1 (repartitionGroups σ g1 g2).2) =
      Set.range (combineGroups g1 g2) := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨σ k, (combineGroups_repartitionGroups σ g1 g2 k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨σ.symm k, ?_⟩
    rw [combineGroups_repartitionGroups, σ.apply_symm_apply]

end Partition

section ElitistUpdate

/-- Fold-based minimizer selecting a candidate of minimum cost `f` from `init :: xs`. -/
noncomputable def bestOfList {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (init : EuclideanSpace ℝ (Fin d)) (xs : List (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  xs.foldl (fun cur x ↦ if f x < f cur then x else cur) init

/-- `bestOfList` never has higher cost than the initial candidate `init`. -/
theorem bestOfList_le_init {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ (xs : List (EuclideanSpace ℝ (Fin d))) (init : EuclideanSpace ℝ (Fin d)),
      f (bestOfList f init xs) ≤ f init
  | [], _ => le_rfl
  | x :: xs, init => by
    unfold bestOfList
    simp only [List.foldl_cons]
    have hstep : f (if f x < f init then x else init) ≤ f init := by
      split_ifs with h
      · exact h.le
      · exact le_rfl
    exact le_trans (bestOfList_le_init f xs _) hstep

/-- `bestOfList` has cost at most `f y` for every `y ∈ xs`. -/
theorem bestOfList_le_mem {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ (xs : List (EuclideanSpace ℝ (Fin d))) (init y : EuclideanSpace ℝ (Fin d)),
      y ∈ xs → f (bestOfList f init xs) ≤ f y
  | [], _, _, hy => by cases hy
  | x :: xs, init, y, hy => by
    unfold bestOfList
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hmem
    · have h1 : f (if f y < f init then y else init) ≤ f y := by
        split_ifs with h
        · exact le_rfl
        · exact le_of_not_gt h
      exact le_trans (bestOfList_le_init f xs _) h1
    · exact bestOfList_le_mem f xs _ y hmem

/-- Update `globalBest` to the lowest-cost vector among `curBest`, `g1`, and `g2`
(`main.tex:470`). -/
noncomputable def hfaUpdateBest {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (curBest : EuclideanSpace ℝ (Fin d))
    (g1 : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (g2 : Fin n₂ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  bestOfList f curBest (List.ofFn (combineGroups g1 g2))

/-- `hfaUpdateBest` never worsens `curBest`. -/
theorem hfaUpdateBest_le_cur {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (curBest : EuclideanSpace ℝ (Fin d))
    (g1 : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (g2 : Fin n₂ → EuclideanSpace ℝ (Fin d)) :
    f (hfaUpdateBest f curBest g1 g2) ≤ f curBest :=
  bestOfList_le_init f _ curBest

/-- `hfaUpdateBest` has cost at most every element of the combined pool `combineGroups g1 g2`. -/
theorem hfaUpdateBest_le_pool {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (curBest : EuclideanSpace ℝ (Fin d))
    (g1 : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (g2 : Fin n₂ → EuclideanSpace ℝ (Fin d)) (k : Fin (n₁ + n₂)) :
    f (hfaUpdateBest f curBest g1 g2) ≤ f (combineGroups g1 g2 k) := by
  unfold hfaUpdateBest
  exact bestOfList_le_mem f _ curBest _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

end ElitistUpdate

section Algorithm3

/-- Per-iteration stochastic/schedule inputs for one step of Algorithm 3 (`alg:HFA_algo`). -/
@[ext]
structure HFAStepInput (n₁ n₂ d : ℕ) where
  /-- Randomization vectors `εᵢ` for the FA inner/outer sweeps on `G1`. -/
  faNoise : Fin n₁ → Fin n₁ → EuclideanSpace ℝ (Fin d)
  /-- Valid pairwise-distinct DE/rand/1 mutation index triples `(r₁, r₂, r₃)` for `G2`
  (`main.tex:352`). -/
  deTriples : (i : Fin n₂) → DETriple n₂ i
  /-- Uniform crossover draws `r(j)` for DE on `G2`. -/
  deRand : Fin n₂ → Fin d → ℝ
  /-- Forced crossover coordinate indices `random(i)` for DE on `G2`. -/
  deJRand : Fin n₂ → Fin d
  /-- Re-partitioning permutation `σ` splitting the merged population into next `G1, G2`. -/
  repartition : Equiv.Perm (Fin (n₁ + n₂))

/-- Any nonempty DE sub-population `G2` admitting `HFAStepInput` has size at least `4`
(`main.tex:352`). -/
theorem hfaStep_de_pop_ge_four {n₁ n₂ d : ℕ} (hn : 0 < n₂)
    (inp : HFAStepInput n₁ n₂ d) : 4 ≤ n₂ :=
  (inp.deTriples ⟨0, hn⟩).four_le_of_nonempty

/-- One iteration of the Hybrid Firefly Algorithm (`alg:HFA_algo`, `main.tex:464-473`):
runs FA on `G1` (maximizing brightness `-f`) and DE on `G2` (minimizing cost `f`), updates
`globalBest`, and re-partitions the merged population via `inp.repartition`. -/
noncomputable def hfaStep {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) : HFAState n₁ n₂ d :=
  let g1' := fireflyGeneration (fun x ↦ -f x) faParams inp.faNoise s.group1
  let g2' := deGeneration f deParams inp.deTriples inp.deRand inp.deJRand s.group2
  let best' := hfaUpdateBest f s.globalBest g1' g2'
  let split := repartitionGroups inp.repartition g1' g2'
  ⟨split.1, split.2, best'⟩

/-- Multi-iteration execution of Algorithm 3 over `T` generations (`main.tex:464-473`). -/
noncomputable def hfaIterate {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : ℕ → FireflyParams) (deParams : DEParams)
    (inputs : ℕ → HFAStepInput n₁ n₂ d) :
    ℕ → HFAState n₁ n₂ d → HFAState n₁ n₂ d
  | 0, s => s
  | T + 1, s =>
      hfaStep f (faParams T) deParams (inputs T) (hfaIterate f faParams deParams inputs T s)

/-- Elitist global-optimum monotonicity: one HFA step never worsens `globalBest`
(`main.tex:470`). -/
theorem hfaStep_globalBest_le {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    f (hfaStep f faParams deParams inp s).globalBest ≤ f s.globalBest :=
  hfaUpdateBest_le_cur f s.globalBest
    (fireflyGeneration (fun x ↦ -f x) faParams inp.faNoise s.group1)
    (deGeneration f deParams inp.deTriples inp.deRand inp.deJRand s.group2)

/-- After one HFA step, `globalBest` has cost at most every individual in the next `group1`. -/
theorem hfaStep_globalBest_le_group1 {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) (i : Fin n₁) :
    f (hfaStep f faParams deParams inp s).globalBest ≤
      f ((hfaStep f faParams deParams inp s).group1 i) := by
  unfold hfaStep repartitionGroups splitGroup1
  exact hfaUpdateBest_le_pool f s.globalBest _ _ (inp.repartition (Fin.castAdd n₂ i))

/-- After one HFA step, `globalBest` has cost at most every individual in the next `group2`. -/
theorem hfaStep_globalBest_le_group2 {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) (j : Fin n₂) :
    f (hfaStep f faParams deParams inp s).globalBest ≤
      f ((hfaStep f faParams deParams inp s).group2 j) := by
  unfold hfaStep repartitionGroups splitGroup2
  exact hfaUpdateBest_le_pool f s.globalBest _ _ (inp.repartition (Fin.natAdd n₁ j))

/-- Over any `T` iterations of Algorithm 3, `globalBest` never has higher cost than the initial
`globalBest`. -/
theorem hfaIterate_globalBest_le {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : ℕ → FireflyParams) (deParams : DEParams)
    (inputs : ℕ → HFAStepInput n₁ n₂ d) (T : ℕ) (s : HFAState n₁ n₂ d) :
    f (hfaIterate f faParams deParams inputs T s).globalBest ≤ f s.globalBest := by
  induction T with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (hfaStep_globalBest_le f (faParams k) deParams (inputs k) _) ih

/-- The sequence of `globalBest` costs across HFA iterations is antitone in the iteration index. -/
theorem hfaIterate_globalBest_antitone {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : ℕ → FireflyParams) (deParams : DEParams)
    (inputs : ℕ → HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    Antitone (fun T ↦ f (hfaIterate f faParams deParams inputs T s).globalBest) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  exact hfaStep_globalBest_le f (faParams k) deParams (inputs k) _

end Algorithm3

section Complexity

/-- Exact operation trace recorded during an instrumented execution of `hfaStep`
(`main.tex:446, 464-473`), accounting for FA pairwise/coordinate steps, DE updates/coordinate
steps, global-best merge scans, and permutation re-partitioning across dimension `d`. -/
@[ext]
structure HFAWorkTrace where
  /-- Pairwise Firefly comparisons in `fireflyGeneration` on `G1`. -/
  faComparisons : ℕ
  /-- Dimension-`d` coordinate operations in `fireflyGeneration` pairwise steps. -/
  faCoordOps : ℕ
  /-- Individual DE trial updates in `deGeneration` on `G2`. -/
  deUpdates : ℕ
  /-- Dimension-`d` coordinate crossover/mutation steps in `deGeneration`. -/
  deCoordOps : ℕ
  /-- Elitist global-best scan comparisons over `G1' ∪ G2'` in `hfaUpdateBest`. -/
  mergeBestOps : ℕ
  /-- Vector re-assignments during `repartitionGroups` on `G1' ∪ G2'`. -/
  repartitionVecOps : ℕ
  /-- Dimension-`d` coordinate copies during `repartitionGroups`. -/
  repartitionCoordOps : ℕ

/-- Zero operation trace (before any HFA iteration). -/
def HFAWorkTrace.zero : HFAWorkTrace :=
  ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise addition of two HFA operation traces across iterations. -/
def HFAWorkTrace.add (a b : HFAWorkTrace) : HFAWorkTrace :=
  ⟨a.faComparisons + b.faComparisons,
    a.faCoordOps + b.faCoordOps,
    a.deUpdates + b.deUpdates,
    a.deCoordOps + b.deCoordOps,
    a.mergeBestOps + b.mergeBestOps,
    a.repartitionVecOps + b.repartitionVecOps,
    a.repartitionCoordOps + b.repartitionCoordOps⟩

/-- Core FA pairwise + DE individual evaluation count in a trace. -/
def HFAWorkTrace.coreOps (w : HFAWorkTrace) : ℕ :=
  w.faComparisons + w.deUpdates

/-- Total vector/individual-level operations including merge-best and re-partitioning. -/
def HFAWorkTrace.totalUnitOps (w : HFAWorkTrace) : ℕ :=
  w.faComparisons + w.deUpdates + w.mergeBestOps + w.repartitionVecOps

/-- Total scalar/coordinate-level operations across `d` dimensions including merge and
re-partitioning. -/
def HFAWorkTrace.totalScalarOps (w : HFAWorkTrace) : ℕ :=
  w.faCoordOps + w.deCoordOps + w.mergeBestOps + w.repartitionCoordOps

/-- Instrumented inner loop of Algorithm 1 recording `(comparisons, coordOps)` alongside the
exact `fireflyInnerLoop` state update. -/
noncomputable def fireflyInnerLoopTraced {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Fin n → EuclideanSpace ℝ (Fin d)) × ℕ × ℕ :=
  (List.finRange n).foldl
    (fun acc j ↦
      (Function.update acc.1 i (fireflyPairStep g p (acc.1 i) (acc.1 j) (noise j)),
        acc.2.1 + 1, acc.2.2 + d))
    (pop, 0, 0)

private theorem foldl_fireflyInnerLoopTraced_fst {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ∀ (l : List (Fin n)) (pop : Fin n → EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℕ),
      (l.foldl
        (fun acc j ↦
          (Function.update acc.1 i (fireflyPairStep g p (acc.1 i) (acc.1 j) (noise j)),
            acc.2.1 + 1, acc.2.2 + d))
        (pop, c₁, c₂)).1 =
      l.foldl
        (fun cur j ↦ Function.update cur i (fireflyPairStep g p (cur i) (cur j) (noise j)))
        pop
  | [], _, _, _ => rfl
  | j :: js, pop, c₁, c₂ => by
    simp only [List.foldl_cons]
    exact foldl_fireflyInnerLoopTraced_fst g p noise i js _ _ _

private theorem foldl_fireflyInnerLoopTraced_counts {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ∀ (l : List (Fin n)) (pop : Fin n → EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℕ),
      (l.foldl
        (fun acc j ↦
          (Function.update acc.1 i (fireflyPairStep g p (acc.1 i) (acc.1 j) (noise j)),
            acc.2.1 + 1, acc.2.2 + d))
        (pop, c₁, c₂)).2 =
      (c₁ + l.length, c₂ + l.length * d)
  | [], _, _, _ => by simp
  | j :: js, pop, c₁, c₂ => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_fireflyInnerLoopTraced_counts g p noise i js _ (c₁ + 1) (c₂ + d)]
    ext <;> ring

/-- Instrumented outer+inner loop of Algorithm 1 returning `(fireflyGeneration ..., n^2, n^2 * d)`.
-/
noncomputable def fireflyGenerationTraced {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Fin n → EuclideanSpace ℝ (Fin d)) × ℕ × ℕ :=
  (List.finRange n).foldl
    (fun acc i ↦
      let step := fireflyInnerLoopTraced g p (noise i) i acc.1
      (step.1, acc.2.1 + step.2.1, acc.2.2 + step.2.2))
    (pop, 0, 0)

theorem fireflyGenerationTraced_fst {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    (fireflyGenerationTraced g p noise pop).1 = fireflyGeneration g p noise pop := by
  unfold fireflyGenerationTraced
  rw [fireflyGeneration_eq]
  suffices h : ∀ (l : List (Fin n)) (st : Fin n → EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℕ),
      (l.foldl
        (fun acc i ↦
          let step := fireflyInnerLoopTraced g p (noise i) i acc.1
          (step.1, acc.2.1 + step.2.1, acc.2.2 + step.2.2))
        (st, c₁, c₂)).1 =
      l.foldl (fun cur i ↦ fireflyInnerLoop g p (noise i) i cur) st from
    h (List.finRange n) pop 0 0
  intro l
  induction l with
  | nil => intro st c₁ c₂; rfl
  | cons i is ih =>
    intro st c₁ c₂
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    rw [fireflyInnerLoop_eq]
    exact foldl_fireflyInnerLoopTraced_fst g p (noise i) i (List.finRange n) st 0 0

theorem fireflyGenerationTraced_snd {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    (fireflyGenerationTraced g p noise pop).2 = (n ^ 2, n ^ 2 * d) := by
  unfold fireflyGenerationTraced
  suffices h : ∀ (l : List (Fin n)) (st : Fin n → EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℕ),
      (l.foldl
        (fun acc i ↦
          let step := fireflyInnerLoopTraced g p (noise i) i acc.1
          (step.1, acc.2.1 + step.2.1, acc.2.2 + step.2.2))
        (st, c₁, c₂)).2 =
      (c₁ + l.length * n, c₂ + l.length * (n * d)) by
    simpa [List.length_finRange, sq, mul_assoc] using h (List.finRange n) pop 0 0
  intro l
  induction l with
  | nil => intro st c₁ c₂; simp
  | cons i is ih =>
    intro st c₁ c₂
    simp only [List.foldl_cons, List.length_cons]
    have hinner : (fireflyInnerLoopTraced g p (noise i) i st).2 = (n, n * d) := by
      unfold fireflyInnerLoopTraced
      simpa [List.length_finRange] using
        foldl_fireflyInnerLoopTraced_counts g p (noise i) i (List.finRange n) st 0 0
    rw [ih, hinner]
    ext <;> ring

/-- Instrumented execution of one HFA step (`hfaStep`), returning the exact next `HFAState`
together with its recorded `HFAWorkTrace`. -/
noncomputable def hfaStepTraced {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    HFAState n₁ n₂ d × HFAWorkTrace :=
  let faRes := fireflyGenerationTraced (fun x ↦ -f x) faParams inp.faNoise s.group1
  let g1' := faRes.1
  let g2' := deGeneration f deParams inp.deTriples inp.deRand inp.deJRand s.group2
  let deUpdates := (List.finRange n₂).length
  let deCoordOps := deUpdates * (List.finRange d).length
  let poolList := List.ofFn (combineGroups g1' g2')
  let best' := bestOfList f s.globalBest poolList
  let mergeBestOps := poolList.length
  let split := repartitionGroups inp.repartition g1' g2'
  let repartitionVecOps := (List.finRange (n₁ + n₂)).length
  let repartitionCoordOps := repartitionVecOps * (List.finRange d).length
  (⟨split.1, split.2, best'⟩,
    { faComparisons := faRes.2.1
      faCoordOps := faRes.2.2
      deUpdates := deUpdates
      deCoordOps := deCoordOps
      mergeBestOps := mergeBestOps
      repartitionVecOps := repartitionVecOps
      repartitionCoordOps := repartitionCoordOps })

/-- Instrumented `T`-iteration execution of `hfaIterate` accumulating `HFAWorkTrace`. -/
noncomputable def hfaIterateTraced {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : ℕ → FireflyParams) (deParams : DEParams)
    (inputs : ℕ → HFAStepInput n₁ n₂ d) :
    ℕ → HFAState n₁ n₂ d → HFAState n₁ n₂ d × HFAWorkTrace
  | 0, s => (s, HFAWorkTrace.zero)
  | T + 1, s =>
      let prev := hfaIterateTraced f faParams deParams inputs T s
      let step := hfaStepTraced f (faParams T) deParams (inputs T) prev.1
      (step.1, prev.2.add step.2)

/-- `hfaStepTraced` produces the exact same `HFAState` as `hfaStep`. -/
theorem hfaStepTraced_state {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    (hfaStepTraced f faParams deParams inp s).1 = hfaStep f faParams deParams inp s := by
  unfold hfaStepTraced hfaStep hfaUpdateBest
  dsimp only
  refine congrArg (fun g1 ↦
    let g2 := deGeneration f deParams inp.deTriples inp.deRand inp.deJRand s.group2
    let split := repartitionGroups inp.repartition g1 g2
    (⟨split.1, split.2, bestOfList f s.globalBest (List.ofFn (combineGroups g1 g2))⟩ :
      HFAState n₁ n₂ d)) ?_
  exact fireflyGenerationTraced_fst (fun x ↦ -f x) faParams inp.faNoise s.group1

/-- `hfaIterateTraced` produces the exact same `HFAState` as `hfaIterate`. -/
theorem hfaIterateTraced_state {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : ℕ → FireflyParams) (deParams : DEParams)
    (inputs : ℕ → HFAStepInput n₁ n₂ d) (T : ℕ) (s : HFAState n₁ n₂ d) :
    (hfaIterateTraced f faParams deParams inputs T s).1 =
      hfaIterate f faParams deParams inputs T s := by
  induction T with
  | zero => exact (rfl : (s, HFAWorkTrace.zero).1 = s)
  | succ k ih =>
    unfold hfaIterateTraced hfaIterate
    rw [hfaStepTraced_state f (faParams k) deParams (inputs k) _, ih]

/-- Exact operation trace produced by `hfaStepTraced`. -/
theorem hfaStepTraced_trace {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    (hfaStepTraced f faParams deParams inp s).2 =
      { faComparisons := n₁ ^ 2
        faCoordOps := n₁ ^ 2 * d
        deUpdates := n₂
        deCoordOps := n₂ * d
        mergeBestOps := n₁ + n₂
        repartitionVecOps := n₁ + n₂
        repartitionCoordOps := (n₁ + n₂) * d } := by
  unfold hfaStepTraced
  have hfa := fireflyGenerationTraced_snd (fun x ↦ -f x) faParams inp.faNoise s.group1
  have h1 : (fireflyGenerationTraced (fun x ↦ -f x) faParams inp.faNoise s.group1).2.1 = n₁ ^ 2 :=
    congrArg Prod.fst hfa
  have h2 :
      (fireflyGenerationTraced (fun x ↦ -f x) faParams inp.faNoise s.group1).2.2 = n₁ ^ 2 * d :=
    congrArg Prod.snd hfa
  simp [h1, h2, List.length_finRange, List.length_ofFn]

/-- Per-iteration core operation count of HFA: `n₁^2` pairwise FA checks on `G1` plus `n₂` DE
individual updates on `G2` (`main.tex:446, 466-469`). -/
def hfaWorkPerIter (n₁ n₂ : ℕ) : ℕ :=
  n₁ ^ 2 + n₂

/-- Total core operation count of HFA over `T` iterations: `T * (n₁^2 + n₂)`. -/
def hfaTotalWork (n₁ n₂ T : ℕ) : ℕ :=
  T * hfaWorkPerIter n₁ n₂

/-- `hfaWorkPerIter` equals the core FA+DE operation count recorded by `hfaStepTraced`. -/
theorem hfaStepTraced_coreOps {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    (hfaStepTraced f faParams deParams inp s).2.coreOps = hfaWorkPerIter n₁ n₂ := by
  unfold HFAWorkTrace.coreOps hfaWorkPerIter
  rw [hfaStepTraced_trace f faParams deParams inp s]

/-- Total unit operations (including merge-best scan and re-partitioning) per `hfaStepTraced`. -/
theorem hfaStepTraced_totalUnitOps {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    (hfaStepTraced f faParams deParams inp s).2.totalUnitOps =
      n₁ ^ 2 + n₂ + 2 * (n₁ + n₂) := by
  unfold HFAWorkTrace.totalUnitOps
  rw [hfaStepTraced_trace f faParams deParams inp s]
  dsimp only
  ring

/-- Total scalar/coordinate operations (including dimension `d` and merge/re-partitioning) per
`hfaStepTraced`. -/
theorem hfaStepTraced_totalScalarOps {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput n₁ n₂ d) (s : HFAState n₁ n₂ d) :
    (hfaStepTraced f faParams deParams inp s).2.totalScalarOps =
      n₁ ^ 2 * d + n₂ * d + (n₁ + n₂) + (n₁ + n₂) * d := by
  unfold HFAWorkTrace.totalScalarOps
  rw [hfaStepTraced_trace f faParams deParams inp s]

/-- `hfaTotalWork` equals the core FA+DE operation count accumulated by `hfaIterateTraced`. -/
theorem hfaIterateTraced_coreOps {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : ℕ → FireflyParams) (deParams : DEParams)
    (inputs : ℕ → HFAStepInput n₁ n₂ d) (T : ℕ) (s : HFAState n₁ n₂ d) :
    (hfaIterateTraced f faParams deParams inputs T s).2.coreOps = hfaTotalWork n₁ n₂ T := by
  induction T with
  | zero =>
    simp [hfaIterateTraced, HFAWorkTrace.zero, HFAWorkTrace.coreOps, hfaTotalWork]
  | succ k ih =>
    unfold hfaIterateTraced
    have hadd : ∀ a b : HFAWorkTrace, (a.add b).coreOps = a.coreOps + b.coreOps := by
      intro a b
      unfold HFAWorkTrace.add HFAWorkTrace.coreOps
      dsimp only
      ring
    rw [hadd, ih, hfaStepTraced_coreOps f (faParams k) deParams (inputs k)
      (hfaIterateTraced f faParams deParams inputs k s).1]
    unfold hfaTotalWork
    ring

/-- Across `T` iterations, total scalar/coordinate work (including `d` and merge/repartition work)
scales linearly in `T` (`main.tex:446`). -/
theorem hfaIterateTraced_totalScalarOps {n₁ n₂ d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (faParams : ℕ → FireflyParams) (deParams : DEParams)
    (inputs : ℕ → HFAStepInput n₁ n₂ d) (T : ℕ) (s : HFAState n₁ n₂ d) :
    (hfaIterateTraced f faParams deParams inputs T s).2.totalScalarOps =
      T * (n₁ ^ 2 * d + n₂ * d + (n₁ + n₂) + (n₁ + n₂) * d) := by
  induction T with
  | zero =>
    simp [hfaIterateTraced, HFAWorkTrace.zero, HFAWorkTrace.totalScalarOps]
  | succ k ih =>
    unfold hfaIterateTraced
    have hadd : ∀ a b : HFAWorkTrace,
        (a.add b).totalScalarOps = a.totalScalarOps + b.totalScalarOps := by
      intro a b
      unfold HFAWorkTrace.add HFAWorkTrace.totalScalarOps
      dsimp only
      ring
    rw [hadd, ih, hfaStepTraced_totalScalarOps f (faParams k) deParams (inputs k)
      (hfaIterateTraced f faParams deParams inputs k s).1]
    ring

/-- For fixed population sizes `n₁, n₂`, HFA total work is exactly additive (linear) in the
number of iterations `T` (`main.tex:446`). -/
theorem hfaTotalWork_add_iters (n₁ n₂ T₁ T₂ : ℕ) :
    hfaTotalWork n₁ n₂ (T₁ + T₂) = hfaTotalWork n₁ n₂ T₁ + hfaTotalWork n₁ n₂ T₂ := by
  unfold hfaTotalWork
  ring

/-- Splitting an even population `2 * k` equally into `G1` and `G2` reduces the quadratic FA
pairwise comparisons by a factor of `4`. -/
theorem hfa_balanced_fa_quarter (k : ℕ) : 4 * k ^ 2 = (2 * k) ^ 2 := by
  ring

/-- For any positive half-population size `k ≥ 1`, one balanced HFA iteration executes strictly
fewer core operations than one full-population FA generation on `2 * k` fireflies. -/
theorem hfaWorkPerIter_lt_full_fa {k : ℕ} (hk : 1 ≤ k) :
    hfaWorkPerIter k k < fireflyComparisonCount (2 * k) 1 := by
  unfold hfaWorkPerIter
  rw [fireflyComparisonCount_one, List.length_finRange]
  nlinarith

/-- Even including merge-best scan and re-partitioning, one balanced HFA iteration on `(k, k)`
executes strictly fewer unit operations than full-population FA on `2 * k` fireflies for `k ≥ 4`
(matching `hfaStep_de_pop_ge_four` for non-vacuity of `HFAStepInput k k d`). -/
theorem hfa_balanced_unitOps_lt_full_fa {k d : ℕ} (hk : 4 ≤ k)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput k k d) (s : HFAState k k d) :
    (hfaStepTraced f faParams deParams inp s).2.totalUnitOps <
      fireflyComparisonCount (2 * k) 1 := by
  rw [hfaStepTraced_totalUnitOps f faParams deParams inp s,
    fireflyComparisonCount_one, List.length_finRange]
  nlinarith

/-- Including dimension `d` and merge/re-partitioning, one balanced HFA iteration on `(k, k)`
executes strictly fewer scalar operations than `fireflyComparisonCount (2 * k) 1 * d` full-FA
coordinate steps for all `k ≥ 4` and `d ≥ 1` (matching `hfaStep_de_pop_ge_four`). -/
theorem hfa_balanced_scalarOps_lt_full_fa {k d : ℕ} (hk : 4 ≤ k) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (faParams : FireflyParams) (deParams : DEParams)
    (inp : HFAStepInput k k d) (s : HFAState k k d) :
    (hfaStepTraced f faParams deParams inp s).2.totalScalarOps <
      fireflyComparisonCount (2 * k) 1 * d := by
  rw [hfaStepTraced_totalScalarOps f faParams deParams inp s,
    fireflyComparisonCount_one, List.length_finRange]
  have hdk : 2 * k ≤ 2 * k * d := Nat.le_mul_of_pos_right (2 * k) hd
  nlinarith

end Complexity

end Papers.arxiv_2312_13519

end
