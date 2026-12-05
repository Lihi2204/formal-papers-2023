module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Albshri, Ali Alzubaidi, Ellis
   Solaiman, "A Model-Based Machine Learning Approach for Assessing the Performance of
   Blockchain Applications", arXiv:2309.11205, https://arxiv.org/abs/2309.11205. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2309_11205.KnnRegression
public import Papers.arxiv_2309_11205.RoughSetISO

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ISO Algorithm Invariants and Asymptotic Complexity (`arXiv:2309.11205`, Section 3.3)

Formalizes the execution invariants of Algorithm 2 (`\label{algo:SO}`, `main.tex:323-382`)
and the computational complexity bounds from Section 3.3 (`main.tex:387`) using
`Cslib.CostIsBigO` (`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`) and
`Cslib.Algorithms.Lean.TimeM.mergeSort_time`.

## Main definitions

* `knnDistanceOps`, `knnAvgOps`, `knnTotalOps`: explicit operation-count model for Algorithm 1.
* `isoExplorationCost`, `isoExploitationCost`, `isoTotalCost`: explicit operation-count models
  for the exploration (`O(M N)`), exploitation (`O(R M N²)`), and combined phases of
  Algorithm 2 (`\label{algo:SO}`, `main.tex:387`).

## Main results

* `disjoint_goodSalps_ambiguousSalps`, `goodSalps_union_ambiguousSalps`,
  `card_goodSalps_add_ambiguousSalps`: partition invariants of the fitness threshold `τ`.
* `isoRun_iter`, `isoRun_hfit_spec`: iteration-count termination and argmax `Hfit` invariants
  for Algorithm 2 (`R ≥ 2`).
* `knnSortTimed_time_le_knnTotalOps`: links `Cslib.Algorithms.Lean.TimeM.mergeSort_time` to
  `knnTotalOps`.
* `isoExplorationCost_costIsBigO`: `O(M N)` exploration cost via `Cslib.CostIsBigO`.
* `isoExploitationCost_costIsBigO`: `O(R M N²)` exploitation cost via `Cslib.CostIsBigO`.
* `isoExplorationCost_le_exploitationCost`, `isoTotalCost_costIsBigO`: domination of
  exploration by exploitation and `O(R M N²)` total complexity of Algorithm 2 (`main.tex:387`,
  clarifying the source typography `O(RMN2)`).
* `iso_algorithm_nonvacuity_witness`: non-degenerate intended-domain execution wiring
  Algorithm 1 ($k$-NN) directly into Algorithm 2 (ISO).
-/

public section

namespace Papers.arxiv_2309_11205

/-! ### Good / Ambiguous Salp Partition Invariants -/

/-- Good salps (`f > τ`) and ambiguous salps (`f ≤ τ`) are disjoint (`main.tex:296`). -/
theorem disjoint_goodSalps_ambiguousSalps {P : ℕ} (fitness : Fin P → ℝ) (τ : ℝ) :
    Disjoint (goodSalps fitness τ) (ambiguousSalps fitness τ) := by
  rw [Finset.disjoint_left]
  intro i hg ha
  have h1 : τ < fitness i := (mem_goodSalps_iff fitness τ i).mp hg
  have h2 : fitness i ≤ τ := (mem_ambiguousSalps_iff fitness τ i).mp ha
  linarith

/-- Good salps and ambiguous salps cover all `P` salps (`main.tex:296`). -/
theorem goodSalps_union_ambiguousSalps {P : ℕ} (fitness : Fin P → ℝ) (τ : ℝ) :
    goodSalps fitness τ ∪ ambiguousSalps fitness τ = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_goodSalps_iff, mem_ambiguousSalps_iff, Finset.mem_univ,
    iff_true]
  exact lt_or_ge τ (fitness i)

/-- Exact cardinality conservation `|S⁺| + |S⁻| = P`. -/
theorem card_goodSalps_add_ambiguousSalps {P : ℕ} (fitness : Fin P → ℝ) (τ : ℝ) :
    (goodSalps fitness τ).card + (ambiguousSalps fitness τ).card = P := by
  rw [← Finset.card_union_of_disjoint (disjoint_goodSalps_ambiguousSalps fitness τ),
    goodSalps_union_ambiguousSalps, Finset.card_univ, Fintype.card_fin]

/-! ### Algorithm 2 Execution Invariants -/

private theorem isoStep_iterate_iter {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (t : ℕ) (st₀ : IsoState P d) :
    ((isoStep hP cfg)^[t] st₀).iter = st₀.iter + t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', isoStep_iter, ih]
    omega

/-- Algorithm 2 (`\label{algo:SO}`, `main.tex:337,356-379`): starting from initialization
`st₀.iter = 1` with iteration budget `R ≥ 1` (in particular `R ≥ 2`), `isoRun` executes
`R - 1` exploitation iterations and terminates at `iter = R`. -/
theorem isoRun_iter {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    {R : ℕ} (hR : 1 ≤ R) {st₀ : IsoState P d} (hinit : st₀.iter = 1) :
    (isoRun hP cfg R st₀).iter = R := by
  rw [isoRun_eq_iterate, isoStep_iterate_iter, hinit]
  omega

/-- For any iteration budget `R ≥ 2` (matching Algorithm 2's precondition `main.tex:330`),
the terminal state of `isoRun` satisfies exact fitness consistency, leader selection, and
argmax `Hfit` tracking. -/
theorem isoRun_hfit_spec {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    {R : ℕ} (hR : 2 ≤ R) (st₀ : IsoState P d) :
    let st := isoRun hP cfg R st₀
    (∀ i : Fin P, st.fitness i = cfg.fitnessFn (st.pos i)) ∧
    st.leaders = cfg.selectLeaders st.fitness ∧
    (∀ i : Fin P, st.fitness i ≤ st.hfit) ∧
    st.hfit = cfg.fitnessFn st.bestSalp := by
  have hpos : 0 < R - 1 := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  dsimp only
  rw [isoRun_eq_iterate, hm, Function.iterate_succ_apply']
  have hspec := isoStep_hfit_spec hP cfg ((isoStep hP cfg)^[m] st₀)
  exact ⟨fun i ↦ isoStep_fitness_eq hP cfg _ i, isoStep_leaders_eq hP cfg _, hspec.1, hspec.2⟩

/-! ### Section 3.3 (`main.tex:387`): Operation Counts and `Cslib.CostIsBigO` Bounds -/

/-- Arithmetic operation count for computing `N` Euclidean distances in `ℝ^d`
(Algorithm 1, `main.tex:238-241`). -/
def knnDistanceOps (N d : ℕ) : ℕ :=
  N * (3 * d + 1)

/-- Arithmetic operation count for averaging `k` nearest neighbors across `m` metrics
(Algorithm 1, `main.tex:247-253`). -/
def knnAvgOps (k m : ℕ) : ℕ :=
  m * (k + 1)

/-- Total operation count for one query of Algorithm 1, combining
Euclidean distance computation, `N * ⌈log₂ N⌉` merge-sort comparisons, and metric averaging. -/
def knnTotalOps (N d k m : ℕ) : ℕ :=
  knnDistanceOps N d + N * Nat.clog 2 N + knnAvgOps k m

/-- The actual comparison time of `knnSortTimed` is bounded by `knnTotalOps`. -/
theorem knnSortTimed_time_le_knnTotalOps {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (knnSortTimed D u₀).time ≤ knnTotalOps N d k m := by
  rw [knnTotalOps]
  have hsort := knnSortTimed_time_le D u₀
  omega

/-- Exploration-phase cost model for Algorithm 2 (`main.tex:387`): evaluating `M` parameter
vectors where each fitness evaluation costs `cFit * N`. -/
def isoExplorationCost (cFit M N : ℕ) : ℕ :=
  M * (cFit * N)

/-- Exploitation-phase cost model for Algorithm 2 (`main.tex:387`): `R` iterations across `M`
parameter vectors with `cStep * N²` update and rough-set operations per vector-iteration. -/
def isoExploitationCost (cStep R M N : ℕ) : ℕ :=
  R * M * (cStep * N ^ 2)

/-- Combined computational cost of Algorithm 2 (`main.tex:387`). -/
def isoTotalCost (cFit cStep R M N : ℕ) : ℕ :=
  isoExplorationCost cFit M N + isoExploitationCost cStep R M N

/-- Explicit formula for `isoExplorationCost`. -/
theorem isoExplorationCost_eq (cFit M N : ℕ) :
    isoExplorationCost cFit M N = M * (cFit * N) := by
  rw [isoExplorationCost]

/-- Explicit formula for `isoExploitationCost`. -/
theorem isoExploitationCost_eq (cStep R M N : ℕ) :
    isoExploitationCost cStep R M N = R * M * (cStep * N ^ 2) := by
  rw [isoExploitationCost]

/-- Explicit formula for `isoTotalCost`. -/
theorem isoTotalCost_eq (cFit cStep R M N : ℕ) :
    isoTotalCost cFit cStep R M N =
      isoExplorationCost cFit M N + isoExploitationCost cStep R M N := by
  rw [isoTotalCost]

/-- Exact dominance theorem (`main.tex:387`): for `R ≥ 1`, `N ≥ 1`, and `cFit ≤ cStep`, the
exploration cost is bounded above by the exploitation cost. -/
theorem isoExplorationCost_le_exploitationCost {cFit cStep R M N : ℕ}
    (hR : 1 ≤ R) (hN : 1 ≤ N) (hc : cFit ≤ cStep) :
    isoExplorationCost cFit M N ≤ isoExploitationCost cStep R M N := by
  rw [isoExplorationCost_eq, isoExploitationCost_eq]
  have h1 : cFit * N ≤ cStep * N ^ 2 := by
    calc
      cFit * N ≤ cStep * N := Nat.mul_le_mul_right N hc
      _ = cStep * (N * 1) := by rw [Nat.mul_one]
      _ ≤ cStep * (N * N) := Nat.mul_le_mul_left cStep (Nat.mul_le_mul_left N hN)
      _ = cStep * N ^ 2 := by rw [sq]
  calc
    M * (cFit * N) = 1 * M * (cFit * N) := by rw [Nat.one_mul]
    _ ≤ R * M * (cFit * N) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M hR)
    _ ≤ R * M * (cStep * N ^ 2) := Nat.mul_le_mul_left (R * M) h1

/-- Exploration-phase asymptotic complexity (`main.tex:387`): `isoExplorationCost` is `O(M * N)`
under `Cslib.CostIsBigO`. -/
theorem isoExplorationCost_costIsBigO (cFit : ℕ) :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) id
      (fun p ↦ isoExplorationCost cFit p.1 p.2) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ ↦ isoExplorationCost cFit p.1 p.2)
    ?_ ?_ (fun _ ↦ le_rfl)
  · intro p q hpq
    dsimp only
    rw [isoExplorationCost_eq, isoExplorationCost_eq]
    exact Nat.mul_le_mul hpq.1 (Nat.mul_le_mul_left cFit hpq.2)
  · refine Asymptotics.IsBigO.of_bound (cFit : ℝ) ?_
    filter_upwards with p
    rw [isoExplorationCost_eq]
    push_cast
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)

/-- Exploitation-phase asymptotic complexity (`main.tex:387`): `isoExploitationCost` is
`O(R * M * N²)` under `Cslib.CostIsBigO`. -/
theorem isoExploitationCost_costIsBigO (cStep : ℕ) :
    Cslib.CostIsBigO Filter.atTop
      (fun p : (ℕ × ℕ) × ℕ ↦ (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2) id
      (fun p ↦ isoExploitationCost cStep p.1.1 p.1.2 p.2) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun p : (ℕ × ℕ) × ℕ ↦ isoExploitationCost cStep p.1.1 p.1.2 p.2)
    ?_ ?_ (fun _ ↦ le_rfl)
  · intro p q hpq
    dsimp only
    rw [isoExploitationCost_eq, isoExploitationCost_eq]
    have h1 : p.1.1 * p.1.2 ≤ q.1.1 * q.1.2 := Nat.mul_le_mul hpq.1.1 hpq.1.2
    have h2 : p.2 ^ 2 ≤ q.2 ^ 2 := Nat.pow_le_pow_left hpq.2 2
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul_left cStep h2)
  · refine Asymptotics.IsBigO.of_bound (cStep : ℝ) ?_
    filter_upwards with p
    rw [isoExploitationCost_eq]
    push_cast
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)

/-- Total asymptotic complexity of Algorithm 2 (`main.tex:387`, clarifying typography `O(RMN2)`
as `O(R M N²)`): `isoTotalCost` is `O(R * M * N²)` along `Filter.atTop` on `(R, M, N)`. -/
theorem isoTotalCost_costIsBigO (cFit cStep : ℕ) :
    Cslib.CostIsBigO Filter.atTop
      (fun p : (ℕ × ℕ) × ℕ ↦ (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2) id
      (fun p ↦ isoTotalCost cFit cStep p.1.1 p.1.2 p.2) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun p : (ℕ × ℕ) × ℕ ↦ isoTotalCost cFit cStep p.1.1 p.1.2 p.2)
    ?_ ?_ (fun _ ↦ le_rfl)
  · intro p q hpq
    dsimp only
    rw [isoTotalCost_eq, isoTotalCost_eq, isoExplorationCost_eq, isoExplorationCost_eq,
      isoExploitationCost_eq, isoExploitationCost_eq]
    have hexp : p.1.2 * (cFit * p.2) ≤ q.1.2 * (cFit * q.2) :=
      Nat.mul_le_mul hpq.1.2 (Nat.mul_le_mul_left cFit hpq.2)
    have hexpl : p.1.1 * p.1.2 * (cStep * p.2 ^ 2) ≤ q.1.1 * q.1.2 * (cStep * q.2 ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hpq.1.1 hpq.1.2)
        (Nat.mul_le_mul_left cStep (Nat.pow_le_pow_left hpq.2 2))
    exact Nat.add_le_add hexp hexpl
  · refine Asymptotics.IsBigO.of_bound ((cFit : ℝ) + (cStep : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 0), 1)] with p hp
    have hR : (1 : ℝ) ≤ (p.1.1 : ℝ) := by exact_mod_cast hp.1.1
    have hN : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
    rw [isoTotalCost_eq, isoExplorationCost_eq, isoExploitationCost_eq]
    push_cast
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hterm1 : (p.1.2 : ℝ) * ((cFit : ℝ) * (p.2 : ℝ)) ≤
        (cFit : ℝ) * ((p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2) := by
      have hMN : (p.1.2 : ℝ) * (p.2 : ℝ) ≤ (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2 := by
        have h1 : (p.2 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith
        have h2 : (p.1.2 : ℝ) * (p.2 : ℝ) ≤ (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        have h3 : (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2 ≤ (p.1.1 : ℝ) * ((p.1.2 : ℝ) * (p.2 : ℝ) ^ 2) :=
          le_mul_of_one_le_left (by positivity) hR
        linarith [mul_assoc (p.1.1 : ℝ) (p.1.2 : ℝ) ((p.2 : ℝ) ^ 2)]
      have hscaled := mul_le_mul_of_nonneg_left hMN (Nat.cast_nonneg cFit)
      have hEq : (p.1.2 : ℝ) * ((cFit : ℝ) * (p.2 : ℝ)) =
          (cFit : ℝ) * ((p.1.2 : ℝ) * (p.2 : ℝ)) := by
        rw [← mul_assoc, mul_comm (p.1.2 : ℝ) (cFit : ℝ), mul_assoc]
      rw [hEq]
      exact hscaled
    have hterm2 : (p.1.1 : ℝ) * (p.1.2 : ℝ) * ((cStep : ℝ) * (p.2 : ℝ) ^ 2) =
        (cStep : ℝ) * ((p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2) := by
      rw [← mul_assoc, mul_comm ((p.1.1 : ℝ) * (p.1.2 : ℝ)) (cStep : ℝ), mul_assoc]
    linarith [add_mul (cFit : ℝ) (cStep : ℝ) ((p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2 : ℝ) ^ 2)]

/-! ### Joint Non-Vacuity Witness Connecting Algorithm 1 ($k$-NN) and Algorithm 2 (ISO) -/

/-- Non-degenerate end-to-end execution witness wiring Algorithm 1 (`knnPredict`) as the fitness
oracle of Algorithm 2 (`isoRun`) on a 4-salp, 2-parameter, 3-iteration swarm (`P = 4, d = 2,
R = 3`). -/
theorem iso_algorithm_nonvacuity_witness :
    ∃ (D : Fin 4 → Sample 2 1) (cfg : IsoStepConfig 4 2) (st₀ : IsoState 4 2),
      st₀.iter = 1 ∧
      cfg.fitnessFn = (fun s ↦ knnPredict D s 2 0) ∧
      (isoRun (by decide : 0 < 4) cfg 3 st₀).iter = 3 ∧
      (∀ i : Fin 4,
        (isoRun (by decide : 0 < 4) cfg 3 st₀).fitness i ≤
          (isoRun (by decide : 0 < 4) cfg 3 st₀).hfit) ∧
      (isoRun (by decide : 0 < 4) cfg 3 st₀).hfit =
        knnPredict D (isoRun (by decide : 0 < 4) cfg 3 st₀).bestSalp 2 0 ∧
      (goodSalps (isoRun (by decide : 0 < 4) cfg 3 st₀).fitness 500).card +
        (ambiguousSalps (isoRun (by decide : 0 < 4) cfg 3 st₀).fitness 500).card = 4 := by
  let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦ WithLp.toLp 2 ![a, b]
  let D : Fin 4 → Sample 2 1 := ![
    ⟨pt 3 100, ![250]⟩,
    ⟨pt 6 500, ![520]⟩,
    ⟨pt 9 900, ![780]⟩,
    ⟨pt 15 1500, ![1100]⟩
  ]
  let fitFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun s ↦ knnPredict D s 2 0
  let cfg : IsoStepConfig 4 2 := {
    fitnessFn := fitFn
    r₁ := isoDecay 1 10
    threshold := 500
    regenerate := fun _ pos i ↦ pos i
    selectLeaders := fun _ ↦ {0, 1}
  }
  let pos₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt 4 200, pt 7 600, pt 10 1000, pt 14 1400]
  let st₀ : IsoState 4 2 := {
    iter := 1
    pos := pos₀
    fitness := fun i ↦ fitFn (pos₀ i)
    leaders := {0, 1}
    hfit := fitFn (pos₀ 3)
    bestSalp := pos₀ 3
  }
  have hspec := isoRun_hfit_spec (by decide : 0 < 4) cfg (by decide : 2 ≤ 3) st₀
  refine ⟨D, cfg, st₀, rfl, rfl,
    isoRun_iter (by decide : 0 < 4) cfg (by decide : 1 ≤ 3) rfl, hspec.2.2.1, hspec.2.2.2,
    card_goodSalps_add_ambiguousSalps _ 500⟩

end Papers.arxiv_2309_11205
