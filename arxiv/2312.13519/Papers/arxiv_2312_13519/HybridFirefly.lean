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
  Algorithm 1 (FA on `G1`) and Algorithm 2 (DE on `G2`) in parallel (`main.tex:464-473`).
- `hfaWorkPerIter`, `hfaTotalWork`: exact per-iteration and `T`-iteration operation counts
  (`main.tex:446`).

## Main results

- `hfaStep_globalBest_le`, `hfaStep_globalBest_le_group1`, `hfaStep_globalBest_le_group2`:
  one HFA iteration never worsens `globalBest`, and `globalBest` dominates every individual in
  both re-partitioned groups.
- `hfaIterate_globalBest_le`, `hfaIterate_globalBest_antitone`: monotone non-increasing global
  optimum cost across any number of HFA iterations.
- `repartition_preserves_range`: arbitrary permutation re-partitioning preserves the set of
  candidate positions in the combined population.
- `hfaTotalWork_add_iters`, `hfa_balanced_fa_quarter`, `hfaWorkPerIter_lt_full_fa`: exact
  linearity in `T` for fixed population size and strict work reduction of balanced HFA compared
  to full-population FA (`main.tex:446`).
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
  /-- Mutation index triples `(r₁, r₂, r₃)` for DE on `G2`. -/
  deTriples : Fin n₂ → Fin n₂ × Fin n₂ × Fin n₂
  /-- Uniform crossover draws `r(j)` for DE on `G2`. -/
  deRand : Fin n₂ → Fin d → ℝ
  /-- Forced crossover coordinate indices `random(i)` for DE on `G2`. -/
  deJRand : Fin n₂ → Fin d
  /-- Re-partitioning permutation `σ` splitting the merged population into next `G1, G2`. -/
  repartition : Equiv.Perm (Fin (n₁ + n₂))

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
  hfaUpdateBest_le_cur f s.globalBest _ _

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

/-- Per-iteration core operation count of HFA: `n₁^2` pairwise FA checks on `G1` plus `n₂` DE
individual updates on `G2` (`main.tex:446, 466-469`). -/
def hfaWorkPerIter (n₁ n₂ : ℕ) : ℕ :=
  n₁ ^ 2 + n₂

/-- Total core operation count of HFA over `T` iterations: `T * (n₁^2 + n₂)`. -/
def hfaTotalWork (n₁ n₂ T : ℕ) : ℕ :=
  T * hfaWorkPerIter n₁ n₂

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

end Complexity

end Papers.arxiv_2312_13519

end
