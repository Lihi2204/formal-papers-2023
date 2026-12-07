module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v3), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2307_15350.ConstructiveEstimator
public import Papers.arxiv_2307_15350.RootBisection

import Mathlib.Data.List.GetD
import Mathlib.Topology.Instances.Matrix

/-!
# Grid-Bisection Approximation and Algorithm 1 Consistency (Theorem 2)

Formalization of the adaptive grid-bisection estimator (`Algorithm 1`), the repaired bisection step
count bound `≤ (k.choose 2) * (2 * p) * c` (and `≤ 2 * p * c` for `k = 2`), and deterministic,
SLLN, and SEM strong consistency (`Theorem 2`) for `k = 1` (all `τ ≥ -1/2`) and `k = 2, τ = 0` in
Kennerberg and Wit (2023), *Optimal worst-risk minimization in structural equation models with
random coefficients* (`arXiv:2307.15350v3`).

## Main declarations

- **Algorithm 1 grid-bisection candidates**: `adaptiveGridCount`,
  `two_mul_lagrangeBound_add_one_div_adaptiveGridCount_lt`, `bisectionLagrangeRoots`,
  `bisectionLagrangeCandidates`, `bisectionPairIntersectionSet`, `bisectionIntersectionSet`,
  `bisectionCandidateSet`, `bisectionArgmin`, `pairBisectStepCount`, `totalBisectStepCount`.
- **Bisection step bounds (`Theorem 2` step bound)**: `pairBisectStepCount_le`,
  `totalBisectStepCount_le`, `totalBisectStepCount_two_le`, `totalBisectStepCount_adaptive_le`.
- **Consistency (`Theorem 2`, `k = 1` and `k = 2, τ = 0`)**:
  `tendsto_bisectionArgmin_of_tendsto_envParam_of_one`, `ae_tendsto_bisectionEstimator_of_one`,
  `ae_tendsto_semBisectionEstimator_of_one`, `tendsto_bisectionPairIntersectionSet_of_intersecting`,
  `tendsto_bisectionArgmin_of_tendsto_envParam_of_two_zero`,
  `tendsto_adaptiveBisectionArgmin_of_tendsto_envParam_of_two_zero`,
  `ae_tendsto_bisectionEstimator_of_two_zero`, `ae_tendsto_semBisectionEstimator_of_two_zero`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v3`):
- Section 4.2 (`Algorithm 1` and `Theorem 2`, `arXiv_version.tex:564-595`):
  `adaptiveGridCount`, `bisectionLagrangeRoots`, `bisectionPairIntersectionSet`,
  `bisectionCandidateSet`, `bisectionArgmin`, `totalBisectStepCount`,
  `totalBisectStepCount_adaptive_le`, and the bisection consistency theorems.

## Formalization Notes

- Section 4.2 (lines 568–576) states degree `p - 1` instead of `2 * p`, omits `u = 0` in
  `R_n`, omits `|·|` on `D(P̃)` in `Δ`, uses `2 * ⌈R_n / (Δ̂ + ε)⌉` instead of strict mesh `< Δ̂`,
  and writes `(p - 1) * min n_1 n_2` for the total bisection count (which vanishes at `p = 1`).
  Here `adaptiveGridCount` ensures mesh `< realRootSepBound`, `totalBisectStepCount_adaptive_le`
  proves the exact bound `(k.choose 2) * (2 * p) * c` (`≤ 2 * p * c` for `k = 2`), the
  `τ`-shifted adaptive bisection repair for `k = 2` and all `τ ≥ -1/2` is proved in
  `ShiftedEstimator.lean`, and counterexamples for the printed mesh and step formulas appear in
  `Papers.arxiv_2307_15350.BisectionCounterexamples`.
-/

public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology Function

section BisectionAlgorithmDefs

variable {p k : ℕ}

/-- Repaired adaptive grid subinterval count
`⌈2 * (lagrangeBound P + 1) / realRootSepBound P⌉ + 1`, guaranteeing grid mesh strictly below
`realRootSepBound P` whenever `P` is separable. -/
noncomputable def adaptiveGridCount (P : ℝ[X]) : ℕ :=
  Nat.ceil (2 * (lagrangeBound P + 1) / realRootSepBound P) + 1

lemma adaptiveGridCount_def (P : ℝ[X]) :
    adaptiveGridCount P = Nat.ceil (2 * (lagrangeBound P + 1) / realRootSepBound P) + 1 := (rfl)

lemma adaptiveGridCount_pos (P : ℝ[X]) : 0 < adaptiveGridCount P :=
  Nat.succ_pos _

/-- For every separable `P : ℝ[X]`, `adaptiveGridCount P` achieves grid step strictly smaller
than `realRootSepBound P`. -/
theorem two_mul_lagrangeBound_add_one_div_adaptiveGridCount_lt {P : ℝ[X]} (hsep : P.Separable) :
    2 * (lagrangeBound P + 1) / (adaptiveGridCount P : ℝ) < realRootSepBound P := by
  have hΔ : 0 < realRootSepBound P := realRootSepBound_pos hsep.ne_zero hsep
  have hM_pos : (0 : ℝ) < (adaptiveGridCount P : ℝ) :=
    Nat.cast_pos.mpr (adaptiveGridCount_pos P)
  have hlt : 2 * (lagrangeBound P + 1) / realRootSepBound P < (adaptiveGridCount P : ℝ) := by
    rw [adaptiveGridCount_def, Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  refine (div_lt_iff₀ hM_pos).mpr ?_
  calc 2 * (lagrangeBound P + 1)
      = realRootSepBound P * (2 * (lagrangeBound P + 1) / realRootSepBound P) :=
        (mul_div_cancel₀ _ hΔ.ne').symm
    _ < realRootSepBound P * (adaptiveGridCount P : ℝ) := mul_lt_mul_of_pos_left hlt hΔ

/-- Ordered bisected real-root approximations of `lagrangePolyAt φ` on `[-(R + 1), R + 1]` using
`M` grid intervals and `c` bisection steps per sign-change interval. -/
noncomputable def bisectionLagrangeRoots (φ : PairParam p) (M c : ℕ) : List ℝ :=
  let P := lagrangePolyAt φ
  gridRootApprox P (lagrangeBound P + 1) M c

lemma bisectionLagrangeRoots_def (φ : PairParam p) (M c : ℕ) :
    bisectionLagrangeRoots φ M c =
      gridRootApprox (lagrangePolyAt φ) (lagrangeBound (lagrangePolyAt φ) + 1) M c := (rfl)

/-- Nonsingular Lagrange points `M(λ̄)⁻¹ C(λ̄)` evaluated at grid-bisection root approximations. -/
noncomputable def bisectionLagrangeCandidates (φ : PairParam p) (M c : ℕ) : Set (Fin p → ℝ) :=
  {β | ∃ lam ∈ bisectionLagrangeRoots φ M c,
    (affineCovMatrixAt φ lam).det ≠ 0 ∧ β = lagrangePoint φ lam}

lemma bisectionLagrangeCandidates_def (φ : PairParam p) (M c : ℕ) :
    bisectionLagrangeCandidates φ M c =
      {β | ∃ lam ∈ bisectionLagrangeRoots φ M c,
        (affineCovMatrixAt φ lam).det ≠ 0 ∧ β = lagrangePoint φ lam} := (rfl)

lemma bisectionLagrangeCandidates_finite (φ : PairParam p) (M c : ℕ) :
    (bisectionLagrangeCandidates φ M c).Finite := by
  refine ((bisectionLagrangeRoots φ M c).toFinset.finite_toSet.image
    (lagrangePoint φ)).subset fun β hβ ↦ ?_
  rcases hβ with ⟨lam, hlam, _, rfl⟩
  exact ⟨lam, List.mem_toFinset.mpr hlam, rfl⟩

/-- Algorithm 1 pairwise intersection candidate set: if the two risks intersect, minimizes the left
risk over `bisectionLagrangeCandidates φ M c`; otherwise empty. -/
noncomputable def bisectionPairIntersectionSet (φ : PairParam p) (M c : ℕ) : Set (Fin p → ℝ) :=
  {β ∈ bisectionLagrangeCandidates φ M c |
    (∃ β₀ : Fin p → ℝ, quadRiskDiffAt φ β₀ = 0) ∧
    ∀ β' ∈ bisectionLagrangeCandidates φ M c,
      quadFormOfEnvParam (pairLeft φ) β ≤ quadFormOfEnvParam (pairLeft φ) β'}

lemma bisectionPairIntersectionSet_def (φ : PairParam p) (M c : ℕ) :
    bisectionPairIntersectionSet φ M c =
      {β ∈ bisectionLagrangeCandidates φ M c |
        (∃ β₀ : Fin p → ℝ, quadRiskDiffAt φ β₀ = 0) ∧
        ∀ β' ∈ bisectionLagrangeCandidates φ M c,
          quadFormOfEnvParam (pairLeft φ) β ≤ quadFormOfEnvParam (pairLeft φ) β'} := (rfl)

lemma bisectionPairIntersectionSet_finite (φ : PairParam p) (M c : ℕ) :
    (bisectionPairIntersectionSet φ M c).Finite :=
  (bisectionLagrangeCandidates_finite φ M c).subset fun _ h ↦ h.1

/-- Union of Algorithm 1 pairwise bisection candidate sets over `i < j`. -/
noncomputable def bisectionIntersectionSet (θ : Fin k → EnvParam p) (M : Fin k → Fin k → ℕ)
    (c : ℕ) : Set (Fin p → ℝ) :=
  ⋃ (i : Fin k) (j : Fin k) (_ : i < j),
    bisectionPairIntersectionSet (pairParamOf (θ i) (θ j)) (M i j) c

lemma bisectionIntersectionSet_def (θ : Fin k → EnvParam p) (M : Fin k → Fin k → ℕ) (c : ℕ) :
    bisectionIntersectionSet θ M c =
      ⋃ (i : Fin k) (j : Fin k) (_ : i < j),
        bisectionPairIntersectionSet (pairParamOf (θ i) (θ j)) (M i j) c := (rfl)

lemma bisectionIntersectionSet_finite (θ : Fin k → EnvParam p) (M : Fin k → Fin k → ℕ) (c : ℕ) :
    (bisectionIntersectionSet θ M c).Finite :=
  Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
    bisectionPairIntersectionSet_finite _ _ _

/-- Algorithm 1 candidate search set combining environment inflexion points and bisected
pairwise intersection candidates. -/
noncomputable def bisectionCandidateSet (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) : Set (Fin p → ℝ) :=
  (inflexionSet τ θ₀ θ ∪ bisectionIntersectionSet θ M c) ∩
    {β | ∃ i : Fin k, worstRiskSupOfParam τ θ₀ θ hk β =
      quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β}

lemma bisectionCandidateSet_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k)
    (M : Fin k → Fin k → ℕ) (c : ℕ) :
    bisectionCandidateSet τ θ₀ θ hk M c =
      (inflexionSet τ θ₀ θ ∪ bisectionIntersectionSet θ M c) ∩
        {β | ∃ i : Fin k, worstRiskSupOfParam τ θ₀ θ hk β =
          quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β} := (rfl)

lemma bisectionCandidateSet_finite (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) :
    (bisectionCandidateSet τ θ₀ θ hk M c).Finite :=
  ((inflexionSet_finite τ θ₀ θ).union (bisectionIntersectionSet_finite θ M c)).inter_of_left _

lemma bisectionCandidateSet_eq_union {τ : ℝ} (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) :
    bisectionCandidateSet τ θ₀ θ hk M c = inflexionSet τ θ₀ θ ∪ bisectionIntersectionSet θ M c := by
  rw [bisectionCandidateSet_def]
  refine Set.inter_eq_left.mpr fun β _ ↦ ?_
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
    fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β
  exact ⟨i₀, (worstRiskSupOfParam_eq_sup hτ θ₀ θ hk β).trans hi₀⟩

/-- Algorithm 1 grid-bisection estimator argmin set. -/
noncomputable def bisectionArgmin (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) : Set (Fin p → ℝ) :=
  {β ∈ bisectionCandidateSet τ θ₀ θ hk M c |
    ∀ β' ∈ bisectionCandidateSet τ θ₀ θ hk M c,
      worstRiskSupOfParam τ θ₀ θ hk β ≤ worstRiskSupOfParam τ θ₀ θ hk β'}

lemma bisectionArgmin_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k)
    (M : Fin k → Fin k → ℕ) (c : ℕ) :
    bisectionArgmin τ θ₀ θ hk M c =
      {β ∈ bisectionCandidateSet τ θ₀ θ hk M c |
        ∀ β' ∈ bisectionCandidateSet τ θ₀ θ hk M c,
          worstRiskSupOfParam τ θ₀ θ hk β ≤ worstRiskSupOfParam τ θ₀ θ hk β'} := (rfl)

lemma bisectionArgmin_finite (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k)
    (M : Fin k → Fin k → ℕ) (c : ℕ) :
    (bisectionArgmin τ θ₀ θ hk M c).Finite :=
  (bisectionCandidateSet_finite τ θ₀ θ hk M c).subset fun _ h ↦ h.1

/-- Number of bisection steps executed by Algorithm 1 for pair `φ`. -/
@[expose]
noncomputable def pairBisectStepCount (φ : PairParam p) (M c : ℕ) : ℕ := by
  classical
  exact if ∃ β : Fin p → ℝ, quadRiskDiffAt φ β = 0 then
    let P := lagrangePolyAt φ
    gridBisectStepCount P (lagrangeBound P + 1) M c
  else 0

lemma pairBisectStepCount_le_gridBisectStepCount (φ : PairParam p) (M c : ℕ) :
    pairBisectStepCount φ M c ≤
      gridBisectStepCount (lagrangePolyAt φ) (lagrangeBound (lagrangePolyAt φ) + 1) M c := by
  classical
  change (if ∃ β : Fin p → ℝ, quadRiskDiffAt φ β = 0 then
    gridBisectStepCount (lagrangePolyAt φ) (lagrangeBound (lagrangePolyAt φ) + 1) M c
    else 0) ≤ _
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Total number of bisection steps executed across all environment pairs `1 ≤ i < j ≤ k`. -/
noncomputable def totalBisectStepCount (θ : Fin k → EnvParam p) (M : Fin k → Fin k → ℕ)
    (c : ℕ) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k,
    if i < j then pairBisectStepCount (pairParamOf (θ i) (θ j)) (M i j) c else 0

lemma totalBisectStepCount_def (θ : Fin k → EnvParam p) (M : Fin k → Fin k → ℕ) (c : ℕ) :
    totalBisectStepCount θ M c =
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j then pairBisectStepCount (pairParamOf (θ i) (θ j)) (M i j) c else 0 := (rfl)

end BisectionAlgorithmDefs

/-! ### Bisection Step Count Bounds (`Theorem 2`) -/

section BisectionStepBounds

variable {p k : ℕ}

/-- Single-pair Algorithm 1 bisection step bound: at most `2 * p * c` steps. -/
theorem pairBisectStepCount_le {φ : PairParam p} (hsep : (lagrangePolyAt φ).Separable)
    {M : ℕ} (hM : 0 < M)
    (hstep : 2 * (lagrangeBound (lagrangePolyAt φ) + 1) / M <
      realRootSepBound (lagrangePolyAt φ))
    (c : ℕ) :
    pairBisectStepCount φ M c ≤ 2 * p * c := by
  have hspec := (gridRootApprox_lagrange_mahler hsep hM hstep c).2.2
  exact (pairBisectStepCount_le_gridBisectStepCount φ M c).trans
    ((hspec.1.trans hspec.2).trans (Nat.mul_le_mul_right c (natDegree_lagrangePolyAt_le φ)))

private lemma sum_ite_lt_fin (k : ℕ) :
    (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 else 0) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (k + 1), if Fin.last k < j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right (not_lt.mpr (Fin.le_last j))
    have hsplit (i : Fin k) :
        (∑ j : Fin (k + 1), if i.castSucc < j then 1 else 0) =
          (∑ j : Fin k, if i < j then 1 else 0) + 1 := by
      rw [Fin.sum_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last i)]
      congr 1
    simp_rw [hlast, add_zero, hsplit, Finset.sum_add_distrib, ih, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- **Global Algorithm 1 bisection step bound**: across `k` shifted environments in dimension `p`,
at most `(k.choose 2) * (2 * p) * c` bisection steps are executed. -/
theorem totalBisectStepCount_le {θ : Fin k → EnvParam p} {M : Fin k → Fin k → ℕ}
    (hsep : ∀ i j : Fin k, i < j → (lagrangePolyAt (pairParamOf (θ i) (θ j))).Separable)
    (hM : ∀ i j : Fin k, i < j → 0 < M i j)
    (hstep : ∀ i j : Fin k, i < j →
      2 * (lagrangeBound (lagrangePolyAt (pairParamOf (θ i) (θ j))) + 1) / M i j <
        realRootSepBound (lagrangePolyAt (pairParamOf (θ i) (θ j))))
    (c : ℕ) :
    totalBisectStepCount θ M c ≤ k.choose 2 * (2 * p) * c := by
  rw [totalBisectStepCount_def]
  have hterm : (∑ i : Fin k, ∑ j : Fin k,
      if i < j then pairBisectStepCount (pairParamOf (θ i) (θ j)) (M i j) c else 0) ≤
      ∑ i : Fin k, ∑ j : Fin k, if i < j then 2 * p * c else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hij
    · exact pairBisectStepCount_le (hsep i j hij) (hM i j hij) (hstep i j hij) c
    · exact le_rfl
  refine hterm.trans_eq ?_
  calc ∑ i : Fin k, ∑ j : Fin k, (if i < j then 2 * p * c else 0)
      = (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 else 0) * (2 * p * c) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ = k.choose 2 * (2 * p) * c := by rw [sum_ite_lt_fin k]; ring

/-- **Two-environment Algorithm 1 bisection step bound (`Theorem 2`, `k = 2`)**: at most
`2 * p * c` bisection steps in total. -/
theorem totalBisectStepCount_two_le {θ : Fin 2 → EnvParam p} {M : Fin 2 → Fin 2 → ℕ}
    (hsep : (lagrangePolyAt (pairParamOf (θ 0) (θ 1))).Separable) (hM : 0 < M 0 1)
    (hstep : 2 * (lagrangeBound (lagrangePolyAt (pairParamOf (θ 0) (θ 1))) + 1) / M 0 1 <
      realRootSepBound (lagrangePolyAt (pairParamOf (θ 0) (θ 1))))
    (c : ℕ) :
    totalBisectStepCount θ M c ≤ 2 * p * c := by
  have hle := totalBisectStepCount_le (θ := θ) (M := M)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) c
  simpa using hle

/-- **Adaptive-grid Algorithm 1 bisection step bound**: for regular pairs and `adaptiveGridCount`,
the total bisection step count is at most `(k.choose 2) * (2 * p) * c`. -/
theorem totalBisectStepCount_adaptive_le (hp : 0 < p) {θ : Fin k → EnvParam p}
    (hreg : ∀ i j : Fin k, i < j → IsRegularPairParam hp (pairParamOf (θ i) (θ j))) (c : ℕ) :
    totalBisectStepCount θ
        (fun i j ↦ adaptiveGridCount (lagrangePolyAt (pairParamOf (θ i) (θ j)))) c ≤
      k.choose 2 * (2 * p) * c :=
  totalBisectStepCount_le
    (fun i j hij ↦ (hreg i j hij).2.2.2.2.1)
    (fun _ _ _ ↦ adaptiveGridCount_pos _)
    (fun i j hij ↦ two_mul_lagrangeBound_add_one_div_adaptiveGridCount_lt (hreg i j hij).2.2.2.2.1)
    c

end BisectionStepBounds

/-! ### Strong Consistency of Algorithm 1 (`k = 1` and `k = 2, τ = 0`) -/

section BisectionConsistency

variable {Ω : Type*} {p : ℕ}

private lemma bisectionArgmin_eq_constructive_of_one (τ : ℝ) (θ₀ : EnvParam p)
    (θ : Fin 1 → EnvParam p) (M : Fin 1 → Fin 1 → ℕ) (c : ℕ) :
    bisectionArgmin τ θ₀ θ (by omega) M c = constructiveArgmin τ θ₀ θ (by omega) := by
  have hint1 : bisectionIntersectionSet θ M c = ∅ := by
    ext β; simp [bisectionIntersectionSet_def]
  have hint2 : intersectionSet θ = ∅ := by
    ext β; simp [intersectionSet_def]
  simp only [bisectionArgmin_def, constructiveArgmin_def, bisectionCandidateSet_def,
    constructiveCandidateSet_def, hint1, hint2]

/-- **Deterministic bisection consistency (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem tendsto_bisectionArgmin_of_tendsto_envParam_of_one {ι : Type*} {l : Filter ι} {τ : ℝ}
    (hτ : 0 ≤ 1 + τ) {θ₀ : EnvParam p} {θ : Fin 1 → EnvParam p}
    (hpd : (symMatrixOf (shiftedEnvParam τ θ₀ (θ 0))).PosDef)
    {β_star : Fin p → ℝ}
    (huniq : IsMinOn (worstRiskSupOfParam τ θ₀ θ (by omega)) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin 1 → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀)) (htend : Tendsto (fun n ↦ θ_n n 0) l (𝓝 (θ 0)))
    (M : ι → Fin 1 → Fin 1 → ℕ) (c : ι → ℕ) :
    (∀ᶠ n in l, (bisectionArgmin τ (θ₀_n n) (θ_n n) (by omega) (M n) (c n)).Nonempty) ∧
      ∀ ε > 0, ∀ᶠ n in l,
        ∀ β ∈ bisectionArgmin τ (θ₀_n n) (θ_n n) (by omega) (M n) (c n),
          euclidDist β β_star < ε := by
  obtain ⟨-, hne, hconv⟩ :=
    tendsto_constructiveArgmin_of_tendsto_envParam_of_one hτ hpd huniq htend₀ htend
  simp_rw [bisectionArgmin_eq_constructive_of_one]
  exact ⟨hne, hconv⟩

/-- **SLLN strong consistency of Algorithm 1 (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem ae_tendsto_bisectionEstimator_of_one [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℝ} (hτ : 0 ≤ 1 + τ) {Y_samp : Fin 2 → ℕ → Ω → ℝ} {X_samp : Fin 2 → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hpd : (symMatrixOf (shiftedEnvParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (popEnvParam μ (X_samp 1 0) (Y_samp 1 0)))).PosDef)
    (M : (Fin 2 → ℕ) → Ω → Fin 1 → Fin 1 → ℕ) (c : (Fin 2 → ℕ) → ℕ) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 1 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 2 → ℕ in atTop,
          (bisectionArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) (M n ω) (c n)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 2 → ℕ in atTop,
          ∀ β ∈ bisectionArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) (M n ω) (c n),
            euclidDist β β_star < ε := by
  let θ₀ := popEnvParam μ (X_samp 0 0) (Y_samp 0 0)
  let θ : Fin 1 → EnvParam p := fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)
  have hpd_all : ∀ i : Fin 1, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef := fun i ↦ by
    fin_cases i; exact hpd
  obtain ⟨β_star, hβ_min, hβ_uniq⟩ :=
    existsUnique_argmin_worstRiskSupOfParam hτ θ₀ θ (by omega) hpd_all
  refine ⟨β_star, ⟨hβ_min, ?_⟩, fun β' ⟨hβ', _⟩ ↦ hβ_uniq β' hβ'⟩
  filter_upwards [ae_tendsto_multiEnvParam hY hX hindep hident] with ω hω
  have ht₀ : Tendsto (fun n : Fin 2 → ℕ ↦ empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
      atTop (𝓝 θ₀) := (tendsto_pi_nhds.mp hω) 0
  have ht : Tendsto (fun n : Fin 2 → ℕ ↦ empEnvParam (X_samp 1) (Y_samp 1) (n 1) ω)
      atTop (𝓝 (θ 0)) := (tendsto_pi_nhds.mp hω) 1
  exact tendsto_bisectionArgmin_of_tendsto_envParam_of_one hτ hpd hβ_min ht₀ ht (M · ω) c

/-- **SEM specialization of Algorithm 1 consistency (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem ae_tendsto_semBisectionEstimator_of_one [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin 1 → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY_env : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX_env : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hdet :
      (covSecondMoment μ (semCovariate (semSolution B (ε_env 0) (A_env 0))) -
        covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).det ≠ 0)
    {Y_samp : Fin 2 → ℕ → Ω → ℝ} {X_samp : Fin 2 → ℕ → Ω → Fin p → ℝ}
    (hdist₀ : Y_samp 0 0 = semTarget (semSolution B ε₀ 0) ∧
      X_samp 0 0 = semCovariate (semSolution B ε₀ 0))
    (hdist_i : ∀ i : Fin 1, Y_samp i.succ 0 = semTarget (semSolution B (ε_env i) (A_env i)) ∧
      X_samp i.succ 0 = semCovariate (semSolution B (ε_env i) (A_env i)))
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (M : (Fin 2 → ℕ) → Ω → Fin 1 → Fin 1 → ℕ) (c : (Fin 2 → ℕ) → ℕ) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSup τ
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i : Fin 1 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 2 → ℕ in atTop,
          (bisectionArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) (M n ω) (c n)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 2 → ℕ in atTop,
          ∀ β ∈ bisectionArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) (M n ω) (c n),
            euclidDist β β_star < ε := by
  obtain ⟨β_star, ⟨hmin, hae⟩, huniq⟩ :=
    ae_tendsto_semConstructiveEstimator_of_one hτ hB hε_comp hA_comp hlaw hce hY₀ hX₀ hY_env
      hX_env hdet hdist₀ hdist_i hindep hident
  refine ⟨β_star, ⟨hmin, hae.mono fun ω hω ↦ ?_⟩, fun β' ⟨hβ', _⟩ ↦ ?_⟩
  · simp_rw [bisectionArgmin_eq_constructive_of_one]
    exact ⟨hω.2.1, hω.2.2⟩
  · have hpd : (symMatrixOf (shiftedEnvParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (popEnvParam μ (X_samp 1 0) (Y_samp 1 0)))).PosDef := by
      have hX1 : X_samp 1 0 = semCovariate (semSolution B (ε_env 0) (A_env 0)) := (hdist_i 0).2
      simp only [symMatrixOf_shiftedEnvParam, symMatrixOf_popEnvParam, hdist₀.2, hX1]
      exact sem_one_add_smul_sub_posDef μ _ _ hX₀
        (posDef_of_posSemidef_det_ne_zero (sem_gramDelta_posSemidef hB (hε_comp 0) (hA_comp 0)
          hX₀ (hX_env 0) (hlaw 0) (hce 0)) hdet) hτ
    have hpd_all : ∀ i : Fin 1, (symMatrixOf (shiftedEnvParam τ
        (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)))).PosDef := fun i ↦ by
      fin_cases i; exact hpd
    obtain ⟨β_u, -, h_u⟩ := existsUnique_argmin_worstRiskSupOfParam (by linarith)
      (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (fun i : Fin 1 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega) hpd_all
    have hobj (β : Fin p → ℝ) :
        worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
          (fun i : Fin 1 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega) β =
        worstRiskSup τ
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i : Fin 1 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega) β := by
      have h0 : quadFormOfEnvParam (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)) β =
          predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)) β := by
        rw [hdist₀.1, hdist₀.2, predRisk_eq_quadFormOfEnvParam hY₀ hX₀]
      have hi (i : Fin 1) :
          quadFormOfEnvParam (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) β =
            predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
              (semCovariate (semSolution B (ε_env i) (A_env i))) β := by
        rw [(hdist_i i).1, (hdist_i i).2, predRisk_eq_quadFormOfEnvParam (hY_env i) (hX_env i)]
      simp only [worstRiskSupOfParam_def, worstRiskSup_def, h0, hi]
    have h1 : IsMinOn (worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 1 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β_star := fun β hβ ↦ by
      change worstRiskSupOfParam _ _ _ _ β_star ≤ worstRiskSupOfParam _ _ _ _ β
      rw [hobj β_star, hobj β]; exact hmin hβ
    have h2 : IsMinOn (worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 1 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β' := fun β hβ ↦ by
      change worstRiskSupOfParam _ _ _ _ β' ≤ worstRiskSupOfParam _ _ _ _ β
      rw [hobj β', hobj β]; exact hβ' hβ
    exact (h_u β' h2).trans (h_u β_star h1).symm

private lemma tendsto_quadForm_pairLeft' {ι : Type*} {l : Filter ι}
    {φ : PairParam p} {φ_n : ι → PairParam p} {x : Fin p → ℝ} {x_n : ι → Fin p → ℝ}
    (hφ : Tendsto φ_n l (𝓝 φ)) (hx : Tendsto x_n l (𝓝 x)) :
    Tendsto (fun n ↦ quadFormOfEnvParam (pairLeft (φ_n n)) (x_n n)) l
      (𝓝 (quadFormOfEnvParam (pairLeft φ) x)) := by
  have hq : Continuous fun q : PairParam p × (Fin p → ℝ) ↦
      quadFormOfEnvParam (pairLeft q.1) q.2 := by
    simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec, symMatrixOf_apply,
      crossVecOf_apply, targetSqOf_def, pairLeft_def, Function.comp_apply]
    fun_prop
  exact hq.continuousAt.tendsto.comp (hφ.prodMk_nhds hx)

private lemma continuous_det_affineCovMatrixAt :
    Continuous fun q : PairParam p × ℝ ↦ (affineCovMatrixAt q.1 q.2).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [affineCovMatrixAt_def, affineCovMatrix_apply, symMatrixOf_apply, pairLeft_def,
    pairRight_def, Function.comp_apply]
  exact ((continuous_apply _).comp continuous_fst).sub
    (continuous_snd.mul (((continuous_apply _).comp continuous_fst).sub
      ((continuous_apply _).comp continuous_fst)))

private lemma tendsto_lagrangePoly_coeff {ι : Type*} {l : Filter ι} {φ : PairParam p}
    {φ_n : ι → PairParam p} (htend : Tendsto φ_n l (𝓝 φ)) (u : ℕ) :
    Tendsto (fun n ↦ (lagrangePolyAt (φ_n n)).coeff u) l (𝓝 ((lagrangePolyAt φ).coeff u)) := by
  simp only [lagrangePolyAt_def, Polynomial.coeff_map]
  have hcont : Continuous (fun θ : PairParam p ↦
      MvPolynomial.eval θ ((lagrangePoly p).coeff u)) := by
    induction (lagrangePoly p).coeff u using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | mul_X a i ha => simp only [map_mul, MvPolynomial.eval_X]; exact ha.mul (continuous_apply i)
  exact hcont.continuousAt.tendsto.comp htend

private lemma exists_isMinOn_quadForm_closed' {θ : EnvParam p} (hθ : (symMatrixOf θ).PosDef)
    {S : Set (Fin p → ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    ∃ β ∈ S, IsMinOn (quadFormOfEnvParam θ) S β := by
  obtain ⟨lam, hlam, M, δ, hδ, hcoerc⟩ := quadFormOfEnvParam_posDef_coercive_nbhd hθ
  have hcoerc0 (β : Fin p → ℝ) : lam * (∑ r : Fin p, β r ^ 2) - M ≤ quadFormOfEnvParam θ β :=
    hcoerc θ (fun idx ↦ by simpa only [sub_self, abs_zero] using hδ) β
  obtain ⟨β_init, hβ_init⟩ := hS_ne
  let Bnd : ℝ := quadFormOfEnvParam θ β_init
  let Rsq : ℝ := max 1 ((Bnd + M + 1) / lam)
  let B_K : Set (Fin p → ℝ) := {β | ∀ r : Fin p, |β r| ≤ √Rsq}
  have hBK_eq : B_K = Set.pi Set.univ fun _ : Fin p ↦ Set.Icc (-√Rsq) √Rsq := by
    ext β; simp only [B_K, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, abs_le]
  have hBK_comp : IsCompact B_K := hBK_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hout_ge (β : Fin p → ℝ) (hout : ∃ r : Fin p, √Rsq < |β r|) :
      Bnd + 1 ≤ quadFormOfEnvParam θ β := by
    obtain ⟨r₀, hr₀⟩ := hout
    have hRsq_pos : 0 < Rsq := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 : Rsq < β r₀ ^ 2 := by
      nlinarith [Real.sq_sqrt hRsq_pos.le, Real.sqrt_nonneg Rsq, sq_abs (β r₀)]
    have hsum_gt : Rsq ≤ ∑ r : Fin p, β r ^ 2 :=
      h1.le.trans (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
    have hle1 : Bnd + 1 ≤ lam * Rsq - M := by
      have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ((Bnd + M + 1) / lam)) hlam.le
      rw [mul_div_cancel₀ _ hlam.ne'] at this
      linarith
    have hle2 : lam * Rsq - M ≤ lam * (∑ r : Fin p, β r ^ 2) - M := by
      linarith [mul_le_mul_of_nonneg_left hsum_gt hlam.le]
    linarith [hcoerc0 β]
  have hinit_in : β_init ∈ B_K := by
    by_contra hnot
    have hout : ∃ r : Fin p, √Rsq < |β_init r| := by
      simpa only [B_K, Set.mem_ofPred_eq, not_forall, not_le] using hnot
    linarith [hout_ge β_init hout]
  let K : Set (Fin p → ℝ) := S ∩ B_K
  have hK_comp : IsCompact K := hBK_comp.inter_left hS_closed
  have hcont : Continuous (quadFormOfEnvParam θ) := by
    change Continuous fun β ↦ quadFormOfEnvParam θ β
    simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec]; fun_prop
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ := hK_comp.exists_isMinOn ⟨β_init, hβ_init, hinit_in⟩
    hcont.continuousOn
  refine ⟨β₀, hβ₀_mem.1, fun β hβ ↦ ?_⟩
  by_cases hβK : β ∈ K
  · exact hβ₀_min hβK
  · have hout : ∃ r : Fin p, √Rsq < |β r| := by
      have hnot : β ∉ B_K := fun hB ↦ hβK ⟨hβ, hB⟩
      simpa only [B_K, Set.mem_ofPred_eq, not_forall, not_le] using hnot
    have hge_init := hout_ge β hout
    have hle_b0 : quadFormOfEnvParam θ β₀ ≤ Bnd := hβ₀_min ⟨hβ_init, hinit_in⟩
    change quadFormOfEnvParam θ β₀ ≤ quadFormOfEnvParam θ β
    linarith

/-- **Algorithm 1 intersecting-pair bisection candidate convergence**: for a regular pair `φ`
whose risks intersect (`∃ β, quadRiskDiffAt φ β = 0`), with `(symMatrixOf (pairLeft φ)).PosDef`,
when `φ_n → φ`, `M_n` eventually satisfies the adaptive Lagrange–Mahler step condition, and
`c n → ∞`, `bisectionPairIntersectionSet (φ_n n) (M_n n) (c n)` is eventually nonempty and every
selection converges to `pairIntersectionSet φ` (uniformly within `ε`). -/
theorem tendsto_bisectionPairIntersectionSet_of_intersecting {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {φ : PairParam p} (hφ : IsRegularPairParam hp φ)
    (hpd : (symMatrixOf (pairLeft φ)).PosDef) {φ_n : ι → PairParam p}
    (htend : Tendsto φ_n l (𝓝 φ))
    (hex_eq : ∃ β : Fin p → ℝ, quadRiskDiffAt φ β = 0)
    {M_n : ι → ℕ} {c : ι → ℕ}
    (hM_ev : ∀ᶠ n in l, 0 < M_n n ∧
      2 * (lagrangeBound (lagrangePolyAt (φ_n n)) + 1) / M_n n <
        realRootSepBound (lagrangePolyAt (φ_n n)))
    (hc : Tendsto c l atTop) :
    (∀ᶠ n in l, (bisectionPairIntersectionSet (φ_n n) (M_n n) (c n)).Nonempty) ∧
      ∀ ε > 0, ∀ᶠ n in l,
        ∀ β ∈ bisectionPairIntersectionSet (φ_n n) (M_n n) (c n),
          ∃ β₀ ∈ pairIntersectionSet φ, euclidDist β β₀ < ε := by
  have hreg_ev := eventually_isRegularPairParam hp hφ htend
  have hlag_deg : (lagrangePolyAt φ).natDegree = 2 * p := hφ.2.2.2.1
  have hlag_sep : (lagrangePolyAt φ).Separable := hφ.2.2.2.2.1
  have hlag_ne : lagrangePolyAt φ ≠ 0 := hlag_sep.ne_zero
  have hcoeff : ∀ u ≤ 2 * p, Tendsto (fun n ↦ (lagrangePolyAt (φ_n n)).coeff u) l
      (𝓝 ((lagrangePolyAt φ).coeff u)) := fun u _ ↦ tendsto_lagrangePoly_coeff htend u
  have hsep_ten := tendsto_realRootSepBound hlag_deg hlag_ne
    (fun n ↦ natDegree_lagrangePolyAt_le (φ_n n)) hcoeff
  have hpow_ten : Tendsto (fun n ↦ (2⁻¹ : ℝ) ^ c n) l (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hc
  have herr_ten : Tendsto (fun n ↦ realRootSepBound (lagrangePolyAt (φ_n n)) * (2⁻¹ : ℝ) ^ c n)
      l (𝓝 0) := by
    simpa only [mul_zero] using hsep_ten.mul hpow_ten
  have hroot_ten_all := tendsto_lagrangeCandidates_of_isRegularPairParam hp hφ htend
  let m := (sortedRealRoots (lagrangePolyAt φ)).length
  let r : Fin m → ℝ := fun u ↦ (sortedRealRoots (lagrangePolyAt φ))[u.val]'u.isLt
  let pt : Fin m → Fin p → ℝ := fun u ↦ lagrangePoint φ (r u)
  let lam_n : ι → Fin m → ℝ := fun n u ↦
    (bisectionLagrangeRoots (φ_n n) (M_n n) (c n)).getD u.val 0
  let pt_n : ι → Fin m → Fin p → ℝ := fun n u ↦ lagrangePoint (φ_n n) (lam_n n u)
  have hgrid_len : ∀ᶠ n in l,
      (bisectionLagrangeRoots (φ_n n) (M_n n) (c n)).length = m := by
    filter_upwards [hreg_ev, hM_ev, hroot_ten_all.1] with n hreg_n ⟨hMn_pos, hstep_n⟩ hlen_n
    rw [bisectionLagrangeRoots_def,
      (gridRootApprox_lagrange_mahler hreg_n.2.2.2.2.1 hMn_pos hstep_n (c n)).1, hlen_n]
  have hlam_ten (u : Fin m) : Tendsto (fun n ↦ lam_n n u) l (𝓝 (r u)) := by
    have hexact_ten := (hroot_ten_all.2.1 u.val u.isLt).1
    have hdiff_ev : ∀ᶠ n in l,
        |lam_n n u - (sortedRealRoots (lagrangePolyAt (φ_n n))).getD u.val 0| ≤
          realRootSepBound (lagrangePolyAt (φ_n n)) * (2⁻¹ : ℝ) ^ c n := by
      filter_upwards [hreg_ev, hM_ev, hroot_ten_all.1] with n hreg_n ⟨hMn_pos, hstep_n⟩ hlen_n
      have hu_s : u.val < (sortedRealRoots (lagrangePolyAt (φ_n n))).length := by
        have := u.isLt; dsimp [m] at this; omega
      have hspec := gridRootApprox_lagrange_mahler hreg_n.2.2.2.2.1 hMn_pos hstep_n (c n)
      have hu_g : u.val < (bisectionLagrangeRoots (φ_n n) (M_n n) (c n)).length := by
        rw [bisectionLagrangeRoots_def, hspec.1]; exact hu_s
      dsimp only [lam_n]
      rw [bisectionLagrangeRoots_def] at hu_g ⊢
      rw [List.getD_eq_getElem _ _ hu_g, List.getD_eq_getElem _ _ hu_s]
      refine (hspec.2.1 u.val hu_s hu_g).trans ?_
      rw [div_eq_mul_inv, inv_pow, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hstep_n.le (by positivity)
    exact Metric.tendsto_nhds.mpr fun δ hδ ↦ by
      filter_upwards [Metric.tendsto_nhds.mp herr_ten (δ / 2) (half_pos hδ),
        Metric.tendsto_nhds.mp hexact_ten (δ / 2) (half_pos hδ), hdiff_ev] with n hd1 hd2 hd3
      rw [Real.dist_eq, sub_zero] at hd1
      rw [Real.dist_eq] at hd2 ⊢
      have htri : |lam_n n u - r u| ≤
          |lam_n n u - (sortedRealRoots (lagrangePolyAt (φ_n n))).getD u.val 0| +
            |(sortedRealRoots (lagrangePolyAt (φ_n n))).getD u.val 0 - r u| :=
        abs_sub_le _ _ _
      linarith [(abs_lt.mp hd1).2]
  have hdet_r (u : Fin m) : (affineCovMatrixAt φ (r u)).det ≠ 0 := by
    rw [← eval_detPencilAt]
    exact hφ.2.2.2.2.2.1 _ ((mem_sortedRealRoots hlag_ne).mp
      (List.getElem_mem u.isLt)).eq_zero
  have hpt_ten (u : Fin m) : Tendsto (fun n ↦ pt_n n u) l (𝓝 (pt u)) :=
    tendsto_lagrangePoint (hdet_r u) htend (hlam_ten u)
  have hdet_ev (u : Fin m) : ∀ᶠ n in l, (affineCovMatrixAt (φ_n n) (lam_n n u)).det ≠ 0 :=
    (continuous_det_affineCovMatrixAt.continuousAt.tendsto.comp
      (htend.prodMk_nhds (hlam_ten u))).eventually_ne (hdet_r u)
  have hclosed : IsClosed {x : Fin p → ℝ | quadRiskDiffAt φ x = 0} := by
    have hcont : Continuous (quadRiskDiffAt φ) := by
      change Continuous fun x ↦ quadRiskDiffAt φ x
      simp only [quadRiskDiffAt_def, quadRiskDiff_def, dotProduct, Matrix.mulVec]; fun_prop
    exact isClosed_eq hcont continuous_const
  obtain ⟨β_opt, hβ_opt_feas, hβ_opt_min⟩ :=
    exists_isMinOn_quadForm_closed' hpd hclosed hex_eq
  obtain ⟨u_opt, hu_opt_mem, _, hu_opt_eq⟩ :=
    lagrange_pair_candidate_mem_sortedRealRoots hp hφ hβ_opt_feas hβ_opt_min
  obtain ⟨u₀_nat, hu₀_lt, hu₀_val⟩ := List.mem_iff_getElem.mp hu_opt_mem
  let u₀ : Fin m := ⟨u₀_nat, hu₀_lt⟩
  have hpt₀_eq : pt u₀ = β_opt := by dsimp [pt, r, u₀]; rw [hu₀_val]; exact hu_opt_eq.symm
  have hex_n_ev : ∀ᶠ n in l, ∃ β : Fin p → ℝ, quadRiskDiffAt (φ_n n) β = 0 := by
    filter_upwards [hroot_ten_all.1, hreg_ev] with n hlen_n hreg_n
    have hu₀_s : u₀.val < (sortedRealRoots (lagrangePolyAt (φ_n n))).length := by
      have := u₀.isLt; dsimp [m] at this; omega
    let lam_ex := (sortedRealRoots (lagrangePolyAt (φ_n n)))[u₀.val]'hu₀_s
    have hlag_ne_n : lagrangePolyAt (φ_n n) ≠ 0 := hreg_n.2.2.2.2.1.ne_zero
    have hdet_ex : (affineCovMatrixAt (φ_n n) lam_ex).det ≠ 0 := by
      rw [← eval_detPencilAt]
      exact hreg_n.2.2.2.2.2.1 _ ((mem_sortedRealRoots hlag_ne_n).mp
        (List.getElem_mem hu₀_s)).eq_zero
    have hev0 : (lagrangePolyAt (φ_n n)).eval lam_ex = 0 :=
      ((mem_sortedRealRoots hlag_ne_n).mp (List.getElem_mem hu₀_s)).eq_zero
    rw [eval_lagrangePolyAt_eq_det_sq_mul_quadRiskDiff (φ_n n) hdet_ex] at hev0
    exact ⟨_, (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero 2 hdet_ex)⟩
  have hu₀_cand_ev : ∀ᶠ n in l, pt_n n u₀ ∈ bisectionLagrangeCandidates (φ_n n) (M_n n) (c n) := by
    filter_upwards [hgrid_len, hdet_ev u₀] with n hglen hdet_u₀
    have hu₀_g : u₀.val < (bisectionLagrangeRoots (φ_n n) (M_n n) (c n)).length := by
      have := u₀.isLt; dsimp [m] at this; omega
    refine ⟨lam_n n u₀, ?_, hdet_u₀, rfl⟩
    dsimp only [lam_n]
    rw [List.getD_eq_getElem _ _ hu₀_g]
    exact List.getElem_mem hu₀_g
  have hnonempty : ∀ᶠ n in l, (bisectionPairIntersectionSet (φ_n n) (M_n n) (c n)).Nonempty := by
    filter_upwards [hex_n_ev, hu₀_cand_ev] with n hex_n hu₀_cand
    have hfin := bisectionLagrangeCandidates_finite (φ_n n) (M_n n) (c n)
    obtain ⟨β_m, hβ_m_mem, hβ_m_min⟩ :=
      hfin.toFinset.exists_min_image (quadFormOfEnvParam (pairLeft (φ_n n)))
        ⟨pt_n n u₀, hfin.mem_toFinset.mpr hu₀_cand⟩
    refine ⟨β_m, hfin.mem_toFinset.mp hβ_m_mem, hex_n, fun β' hβ' ↦ ?_⟩
    exact hβ_m_min β' (hfin.mem_toFinset.mpr hβ')
  refine ⟨hnonempty, fun ε hε ↦ ?_⟩
  let minVal : ℝ := quadFormOfEnvParam (pairLeft φ) β_opt
  let bad : Finset (Fin m) := Finset.univ.filter fun u ↦
    minVal < quadFormOfEnvParam (pairLeft φ) (pt u)
  let η : ℝ := if h : bad.Nonempty then
    bad.inf' h (fun u ↦ quadFormOfEnvParam (pairLeft φ) (pt u) - minVal) else 1
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun u hu ↦ sub_pos.mpr (Finset.mem_filter.mp hu).2
    · exact zero_lt_one
  have hη_le : ∀ u ∈ bad, η ≤ quadFormOfEnvParam (pairLeft φ) (pt u) - minVal := fun u hu ↦ by
    have hne : bad.Nonempty := ⟨u, hu⟩
    dsimp [η]; rw [dite_eq_left hne]
    exact Finset.inf'_le (fun w ↦ quadFormOfEnvParam (pairLeft φ) (pt w) - minVal) hu
  have hval_ev (u : Fin m) : ∀ᶠ n in l,
      |quadFormOfEnvParam (pairLeft (φ_n n)) (pt_n n u) -
        quadFormOfEnvParam (pairLeft φ) (pt u)| < η / 3 := by
    have hcont_at := tendsto_quadForm_pairLeft' htend (hpt_ten u)
    exact (Metric.tendsto_nhds.mp hcont_at (η / 3) (by positivity)).mono fun _ h ↦ by
      dsimp only [pt_n, pt, r]
      simpa [Real.dist_eq] using h
  have hdist_ev (u : Fin m) : ∀ᶠ n in l, euclidDist (pt_n n u) (pt u) < ε :=
    (tendsto_iff_euclidDist_tendsto_zero.mp (hpt_ten u)).eventually (Iio_mem_nhds hε)
  have hall_val := ((eventually_all_finset (Finset.univ : Finset (Fin m))).mpr
    fun u _ ↦ hval_ev u).mono fun _ hn u ↦ hn u (Finset.mem_univ u)
  have hall_dist := ((eventually_all_finset (Finset.univ : Finset (Fin m))).mpr
    fun u _ ↦ hdist_ev u).mono fun _ hn u ↦ hn u (Finset.mem_univ u)
  filter_upwards [hgrid_len, hu₀_cand_ev, hall_val, hall_dist] with
    n hglen hu₀_cand hn_val hn_dist β hβ_int
  rcases hβ_int with ⟨⟨lam, hlam_mem, _, rfl⟩, -, hmin_n⟩
  obtain ⟨u_nat, hu_lt, hu_val⟩ := List.mem_iff_getElem.mp hlam_mem
  have hu_m : u_nat < m := by dsimp [m]; omega
  let u : Fin m := ⟨u_nat, hu_m⟩
  have hgetD_u : lam_n n u = lam := by
    dsimp only [lam_n]; rw [List.getD_eq_getElem _ _ hu_lt, hu_val]
  have hnot_bad : u ∉ bad := by
    intro hubad
    have hle_n : quadFormOfEnvParam (pairLeft (φ_n n)) (pt_n n u) ≤
        quadFormOfEnvParam (pairLeft (φ_n n)) (pt_n n u₀) := by
      have h := hmin_n (pt_n n u₀) hu₀_cand
      dsimp only [pt_n]; rwa [hgetD_u]
    have hv1 := abs_lt.mp (hn_val u)
    have hv2 := abs_lt.mp (hn_val u₀)
    have hgap := hη_le u hubad
    have hpt₀_val : quadFormOfEnvParam (pairLeft φ) (pt u₀) = minVal := by rw [hpt₀_eq]
    linarith
  have hmin_u : pt u ∈ pairIntersectionSet φ := by
    rw [pairIntersectionSet_eq_argmin_of_regular hp hφ hpd]
    have hfeas_u : quadRiskDiffAt φ (pt u) = 0 :=
      quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates
        ⟨r u, List.getElem_mem u.isLt, hdet_r u, rfl⟩
    have hval_le : quadFormOfEnvParam (pairLeft φ) (pt u) ≤ minVal := by
      have h := (Finset.mem_filter.not.mp hnot_bad)
      exact not_lt.mp (fun hgt ↦ h ⟨Finset.mem_univ u, hgt⟩)
    exact ⟨hfeas_u, fun β' hβ' ↦ hval_le.trans (hβ_opt_min hβ')⟩
  refine ⟨pt u, hmin_u, ?_⟩
  have hd := hn_dist u
  dsimp only [pt_n] at hd; rwa [hgetD_u] at hd

private lemma pairParam_tendsto {ι : Type*} {l : Filter ι} {θ : Fin 2 → EnvParam p}
    {θ_n : ι → Fin 2 → EnvParam p}
    (htend : ∀ i : Fin 2, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i))) :
    Tendsto (fun n ↦ pairParamOf (θ_n n 0) (θ_n n 1)) l (𝓝 (pairParamOf (θ 0) (θ 1))) := by
  have h_inl (a b : EnvParam p) (idx : EnvParamIdx p) : pairParamOf a b (Sum.inl idx) = a idx := by
    change (pairParamOf a b ∘ Sum.inl) idx = a idx
    rw [← pairLeft_def, pairLeft_pairParamOf]
  have h_inr (a b : EnvParam p) (idx : EnvParamIdx p) : pairParamOf a b (Sum.inr idx) = b idx := by
    change (pairParamOf a b ∘ Sum.inr) idx = b idx
    rw [← pairRight_def, pairRight_pairParamOf]
  rw [tendsto_pi_nhds]; rintro (idx | idx)
  · simpa only [h_inl] using (tendsto_pi_nhds.mp (htend 0)) idx
  · simpa only [h_inr] using (tendsto_pi_nhds.mp (htend 1)) idx

/-- **Deterministic Algorithm 1 consistency (`k = 2`, `τ = 0`)**: under positive definiteness of
`G₁, G₂` and regularity of `(θ 0, θ 1)`, for any grid schedule `M_n` satisfying the
Lagrange–Mahler step bound and `c n → ∞`, `bisectionArgmin` is always finite and nonempty and
every selection converges to the unique population minimizer `β*`. -/
theorem tendsto_bisectionArgmin_of_tendsto_envParam_of_two_zero {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {θ₀ : EnvParam p} {θ : Fin 2 → EnvParam p}
    (hpd : ∀ i : Fin 2, (symMatrixOf (θ i)).PosDef)
    (hreg : IsRegularPairParam hp (pairParamOf (θ 0) (θ 1)))
    {β_star : Fin p → ℝ}
    (huniq : IsMinOn (worstRiskSupOfParam 0 θ₀ θ (by omega)) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin 2 → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀))
    (htend : ∀ i : Fin 2, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i)))
    {M_n : ι → Fin 2 → Fin 2 → ℕ} {c : ι → ℕ}
    (hM_ev : ∀ᶠ n in l, 0 < M_n n 0 1 ∧
      2 * (lagrangeBound (lagrangePolyAt (pairParamOf (θ_n n 0) (θ_n n 1))) + 1) / M_n n 0 1 <
        realRootSepBound (lagrangePolyAt (pairParamOf (θ_n n 0) (θ_n n 1))))
    (hc : Tendsto c l atTop) :
    (∀ n, (bisectionArgmin 0 (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n)).Nonempty) ∧
      ∀ ε > 0, ∀ᶠ n in l,
        ∀ β ∈ bisectionArgmin 0 (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n),
          euclidDist β β_star < ε := by
  have hnonempty (n : ι) :
      (bisectionArgmin 0 (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n)).Nonempty := by
    have hfin := bisectionCandidateSet_finite 0 (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n)
    have hcand_ne :
        (bisectionCandidateSet 0 (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n)).Nonempty := by
      refine ⟨inflexionPoint 0 (θ₀_n n) (θ_n n 0), ?_⟩
      rw [bisectionCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)]
      exact Or.inl ⟨0, rfl⟩
    obtain ⟨β_init, hβ_init⟩ := hcand_ne
    obtain ⟨β_m, hβ_m_mem, hβ_m_min⟩ :=
      hfin.toFinset.exists_min_image (worstRiskSupOfParam 0 (θ₀_n n) (θ_n n) (by omega))
        ⟨β_init, hfin.mem_toFinset.mpr hβ_init⟩
    exact ⟨β_m, hfin.mem_toFinset.mp hβ_m_mem, fun β' hβ' ↦
      hβ_m_min β' (hfin.mem_toFinset.mpr hβ')⟩
  have hpd_sh : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 0 θ₀ (θ i))).PosDef := fun i ↦ by
    simpa only [shiftedEnvParam_zero] using hpd i
  refine ⟨hnonempty, tendsto_of_worstRiskSupOfParam_le (by norm_num : (0 : ℝ) ≤ 1 + 0)
    (by omega : 0 < 2) hpd_sh huniq htend₀ htend fun δ hδ ↦ ?_⟩
  let f := worstRiskSupOfParam 0 θ₀ θ (by omega)
  let f_n := fun n ↦ worstRiskSupOfParam 0 (θ₀_n n) (θ_n n) (by omega)
  have hcont_f : Continuous f := by
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hq (i : Fin 2) : Continuous (quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ i))) := by
      change Continuous fun β ↦ quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ i)) β
      simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec]; fun_prop
    have hf_eq : f = fun x ↦ Finset.univ.sup' hne
        fun i ↦ quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ i)) x :=
      funext fun x ↦ worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0) θ₀ θ (by omega) x
    rw [hf_eq]
    have hmax_eq : (fun x ↦ Finset.univ.sup' hne
        fun i ↦ quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ i)) x) =
        fun x ↦ max (quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ 0)) x)
          (quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ 1)) x) := by
      funext x; apply le_antisymm
      · refine Finset.sup'_le hne _ fun i _ ↦ ?_
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le
          (Finset.le_sup' (fun i ↦ quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ i)) x)
            (Finset.mem_univ (0 : Fin 2)))
          (Finset.le_sup' (fun i ↦ quadFormOfEnvParam (shiftedEnvParam 0 θ₀ (θ i)) x)
            (Finset.mem_univ (1 : Fin 2)))
    rw [hmax_eq]; exact (hq 0).max (hq 1)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    Metric.continuousAt_iff.mp (hcont_f.continuousAt (x := β_star)) (δ / 2) (half_pos hδ)
  have heuc_le_dist (β : Fin p → ℝ) (h : euclidDist β β_star < ε₁) : dist β β_star < ε₁ := by
    rw [dist_pi_lt_iff hε₁_pos]; intro i
    have hi : |β i - β_star i| ≤ euclidDist β β_star := by
      rw [euclidDist_eq_sqrt, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (β j - β_star j)) (Finset.mem_univ i))
    rw [Real.dist_eq]; exact hi.trans_lt h
  let R : ℝ := max 1 (euclidDist β_star 0 + ε₁ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbox_of_ball (β : Fin p → ℝ) (h : euclidDist β β_star < ε₁) (r : Fin p) : |β r| ≤ R := by
    have hdiff : |β r - β_star r| ≤ euclidDist β β_star := by
      rw [euclidDist_eq_sqrt, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (β j - β_star j)) (Finset.mem_univ r))
    have hstar : |β_star r| ≤ euclidDist β_star 0 := by
      rw [euclidDist_eq_sqrt, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      simpa only [Pi.zero_apply, sub_zero] using Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (β_star j)) (Finset.mem_univ r))
    have habs : |β r| ≤ |β r - β_star r| + |β_star r| := by
      simpa [sub_add_cancel] using abs_add_le (β r - β_star r) (β_star r)
    exact habs.trans (le_trans (by linarith) (le_max_right _ _))
  have hunif_i (i : Fin 2) : ∀ᶠ n in l, ∀ β : Fin p → ℝ, (∀ r : Fin p, |β r| ≤ R) →
      |quadFormOfEnvParam (θ_n n i) β - quadFormOfEnvParam (θ i) β| < δ / 2 :=
    eventually_unif_abs_sub_quadFormOfEnvParam_lt (htend i) hR_pos (half_pos hδ)
  have hunif_f : ∀ᶠ n in l, ∀ β : Fin p → ℝ, euclidDist β β_star < ε₁ →
      |f_n n β - f β| < δ / 2 := by
    refine ((eventually_all_finset (Finset.univ : Finset (Fin 2))).mpr fun i _ ↦
      hunif_i i).mono fun n hn β hball ↦ ?_
    have hbox := hbox_of_ball β hball
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [abs_lt]
    rw [show f β = Finset.univ.sup' hne fun i ↦ quadFormOfEnvParam (θ i) β by
        simp only [f, worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0),
          shiftedEnvParam_zero],
      show f_n n β = Finset.univ.sup' hne fun i ↦ quadFormOfEnvParam (θ_n n i) β by
        simp only [f_n, worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0),
          shiftedEnvParam_zero]]
    constructor
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ quadFormOfEnvParam (θ j) β
      rw [hi]
      have hle' := Finset.le_sup' (fun j ↦ quadFormOfEnvParam (θ_n n j) β) (Finset.mem_univ i)
      linarith [(abs_lt.mp (hn i (Finset.mem_univ i) β hbox)).1]
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ quadFormOfEnvParam (θ_n n j) β
      rw [hi]
      have hle' := Finset.le_sup' (fun j ↦ quadFormOfEnvParam (θ j) β) (Finset.mem_univ i)
      linarith [(abs_lt.mp (hn i (Finset.mem_univ i) β hbox)).2]
  have hgood_ev : ∀ᶠ n in l, ∃ β_g ∈ bisectionCandidateSet 0 (θ₀_n n) (θ_n n) (by omega)
      (M_n n) (c n), euclidDist β_g β_star < ε₁ := by
    have hstar_mem : β_star ∈ worstRiskMinimizersOfParam 0 θ₀ θ (by omega) := huniq
    have hsub := worstRiskMinimizersOfParam_subset_constructiveCandidateSet_of_two_zero hp θ₀ θ hpd
      hreg hstar_mem
    rw [constructiveCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)] at hsub
    rcases hsub with ⟨i_st, hi_st⟩ | h_int
    · have hten := tendsto_inflexionPoint (hpd_sh i_st) htend₀ (htend i_st)
      dsimp only at hi_st
      rw [hi_st] at hten
      exact ((tendsto_iff_euclidDist_tendsto_zero.mp hten).eventually
        (Iio_mem_nhds hε₁_pos)).mono fun n hn ↦ ⟨inflexionPoint 0 (θ₀_n n) (θ_n n i_st), by
          rw [bisectionCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)]
          exact Or.inl ⟨i_st, rfl⟩, hn⟩
    · simp only [intersectionSet_def, Set.mem_iUnion] at h_int
      obtain ⟨i, j, hij, hij_mem⟩ := h_int
      have hij01 : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
      rcases hij01 with ⟨rfl, rfl⟩
      have hex_eq : ∃ β : Fin p → ℝ, quadRiskDiffAt (pairParamOf (θ 0) (θ 1)) β = 0 :=
        ⟨β_star, quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates hij_mem.1⟩
      obtain ⟨hbis_ne, hbis_conv⟩ := tendsto_bisectionPairIntersectionSet_of_intersecting hp hreg
        (by simpa using hpd 0) (pairParam_tendsto htend) hex_eq hM_ev hc
      filter_upwards [hbis_ne, hbis_conv ε₁ hε₁_pos] with n ⟨β_g, hβ_g⟩ hclose
      obtain ⟨β₀, hβ₀_mem, hdist_g⟩ := hclose β_g hβ_g
      have hβ₀_eq : β₀ = β_star := by
        have hfeas0 := quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates hβ₀_mem.1
        have hmin0 : f β₀ ≤ f β_star := by
          have h01_eq : quadFormOfEnvParam (θ 0) β₀ = quadFormOfEnvParam (θ 1) β₀ := by
            rw [quadRiskDiffAt_def, quadRiskDiff_def, pairLeft_pairParamOf,
              pairRight_pairParamOf] at hfeas0
            simp only [quadFormOfEnvParam_def] at *
            simp only [sub_mulVec, dotProduct_sub, sub_dotProduct] at hfeas0; linarith
          have hle_left : quadFormOfEnvParam (θ 0) β₀ ≤ quadFormOfEnvParam (θ 0) β_star := by
            simpa only [pairLeft_pairParamOf] using hβ₀_mem.2 β_star hij_mem.1
          have h01_st : quadFormOfEnvParam (θ 0) β_star = quadFormOfEnvParam (θ 1) β_star := by
            have hf_st := quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates hij_mem.1
            rw [quadRiskDiffAt_def, quadRiskDiff_def, pairLeft_pairParamOf,
              pairRight_pairParamOf] at hf_st
            simp only [quadFormOfEnvParam_def] at *
            simp only [sub_mulVec, dotProduct_sub, sub_dotProduct] at hf_st; linarith
          have hsup_eq (x : Fin p → ℝ)
              (hx : quadFormOfEnvParam (θ 0) x = quadFormOfEnvParam (θ 1) x) :
              f x = quadFormOfEnvParam (θ 0) x := by
            have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
            rw [show f x = Finset.univ.sup' hne fun r ↦ quadFormOfEnvParam (θ r) x by
              simp only [f, worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0),
                shiftedEnvParam_zero]]
            apply le_antisymm
            · refine Finset.sup'_le _ _ fun r _ ↦ ?_
              fin_cases r
              · exact le_rfl
              · exact hx.ge
            · exact Finset.le_sup' (fun r ↦ quadFormOfEnvParam (θ r) x) (Finset.mem_univ 0)
          rw [hsup_eq β₀ h01_eq, hsup_eq β_star h01_st]
          exact hle_left
        obtain ⟨β_u, -, hβ_u_uniq⟩ := existsUnique_argmin_worstRiskSupOfParam
          (by norm_num : (0 : ℝ) ≤ 1 + 0) θ₀ θ (by omega) hpd_sh
        have hβ₀_min : IsMinOn f Set.univ β₀ := fun y hy ↦ hmin0.trans (huniq hy)
        exact (hβ_u_uniq β₀ hβ₀_min).trans (hβ_u_uniq β_star huniq).symm
      refine ⟨β_g, ?_, hβ₀_eq ▸ hdist_g⟩
      rw [bisectionCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)]
      exact Or.inr (Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨1,
        Set.mem_iUnion.mpr ⟨Fin.zero_lt_one, hβ_g⟩⟩⟩)
  filter_upwards [hunif_f, hgood_ev] with n hn_unif ⟨β_g, hβ_g_cand, hβ_g_ball⟩ β hβ_min
  have hmin_le : f_n n β ≤ f_n n β_g := hβ_min.2 β_g hβ_g_cand
  have hf_diff : |f β_g - f β_star| < δ / 2 := by
    simpa [Real.dist_eq] using hε₁ (heuc_le_dist β_g hβ_g_ball)
  have hfn_diff := hn_unif β_g hβ_g_ball
  linarith [(abs_lt.mp hf_diff).2, (abs_lt.mp hfn_diff).2]

/-- **Deterministic adaptive-grid Algorithm 1 consistency (`k = 2`, `τ = 0`)**. -/
theorem tendsto_adaptiveBisectionArgmin_of_tendsto_envParam_of_two_zero {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {θ₀ : EnvParam p} {θ : Fin 2 → EnvParam p}
    (hpd : ∀ i : Fin 2, (symMatrixOf (θ i)).PosDef)
    (hreg : IsRegularPairParam hp (pairParamOf (θ 0) (θ 1)))
    {β_star : Fin p → ℝ}
    (huniq : IsMinOn (worstRiskSupOfParam 0 θ₀ θ (by omega)) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin 2 → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀))
    (htend : ∀ i : Fin 2, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i)))
    {c : ι → ℕ} (hc : Tendsto c l atTop) :
    let M_n : ι → Fin 2 → Fin 2 → ℕ := fun n i j ↦
      adaptiveGridCount (lagrangePolyAt (pairParamOf (θ_n n i) (θ_n n j)))
    (∀ n, (bisectionArgmin 0 (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n)).Nonempty) ∧
      (∀ᶠ n in l, totalBisectStepCount (θ_n n) (M_n n) (c n) ≤ 2 * p * c n) ∧
      ∀ ε > 0, ∀ᶠ n in l,
        ∀ β ∈ bisectionArgmin 0 (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n),
          euclidDist β β_star < ε := by
  intro M_n
  have hreg_ev := eventually_isRegularPairParam hp hreg (pairParam_tendsto htend)
  have hM_ev : ∀ᶠ n in l, 0 < M_n n 0 1 ∧
      2 * (lagrangeBound (lagrangePolyAt (pairParamOf (θ_n n 0) (θ_n n 1))) + 1) / M_n n 0 1 <
        realRootSepBound (lagrangePolyAt (pairParamOf (θ_n n 0) (θ_n n 1))) :=
    hreg_ev.mono fun n hn ↦ ⟨adaptiveGridCount_pos _,
      two_mul_lagrangeBound_add_one_div_adaptiveGridCount_lt hn.2.2.2.2.1⟩
  have hsteps : ∀ᶠ n in l, totalBisectStepCount (θ_n n) (M_n n) (c n) ≤ 2 * p * c n :=
    (hreg_ev.and hM_ev).mono fun n ⟨hn_reg, hn_M⟩ ↦
      totalBisectStepCount_two_le hn_reg.2.2.2.2.1 hn_M.1 hn_M.2 (c n)
  obtain ⟨hne, hconv⟩ := tendsto_bisectionArgmin_of_tendsto_envParam_of_two_zero hp hpd hreg huniq
    htend₀ htend hM_ev hc
  exact ⟨hne, hsteps, hconv⟩

/-- **SLLN strong consistency of Algorithm 1 (`k = 2`, `τ = 0`, adaptive grid)**: outside
`pairFullNullSet p hp` and under positive definiteness of `G_1, G_2`, for any `c n → ∞`,
`bisectionArgmin` is finite and nonempty, uses at most `2 * p * c n` bisection steps eventually
a.s., and converges almost surely to `β*`. -/
theorem ae_tendsto_bisectionEstimator_of_two_zero [MeasurableSpace Ω] {μ : Measure Ω}
    (hp : 0 < p) {Y_samp : Fin 3 → ℕ → Ω → ℝ} {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hpd : ∀ i : Fin 2, (symMatrixOf (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0))).PosDef)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉ pairFullNullSet p hp)
    {c : (Fin 3 → ℕ) → ℕ} (hc : Tendsto c atTop atTop) :
    let empθ := fun n ω (i : Fin 2) ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω
    let M_n := fun n ω (i j : Fin 2) ↦
      adaptiveGridCount (lagrangePolyAt (pairParamOf (empθ n ω i) (empθ n ω j)))
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSupOfParam 0 (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 2 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ n : Fin 3 → ℕ,
          (bisectionArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (empθ n ω) (by omega) (M_n n ω) (c n)).Nonempty) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          totalBisectStepCount (empθ n ω) (M_n n ω) (c n) ≤ 2 * p * c n) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ bisectionArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (empθ n ω) (by omega) (M_n n ω) (c n),
            euclidDist β β_star < ε := by
  intro empθ M_n
  let θ₀ := popEnvParam μ (X_samp 0 0) (Y_samp 0 0)
  let θ : Fin 2 → EnvParam p := fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)
  have hpd_sh : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 0 θ₀ (θ i))).PosDef := fun i ↦ by
    simpa only [shiftedEnvParam_zero] using hpd i
  obtain ⟨β_star, hβ_min, hβ_uniq⟩ := existsUnique_argmin_worstRiskSupOfParam
    (by norm_num : (0 : ℝ) ≤ 1 + 0) θ₀ θ (by omega) hpd_sh
  refine ⟨β_star, ⟨hβ_min, ?_⟩, fun β' ⟨hβ', _⟩ ↦ hβ_uniq β' hβ'⟩
  have hreg' : IsRegularPairParam hp (pairParamOf (θ 0) (θ 1)) :=
    isRegularPairParam_of_notMem_pairFullNullSet hp hreg
  filter_upwards [ae_tendsto_multiEnvParam hY hX hindep hident] with ω hω
  have ht₀ : Tendsto (fun n : Fin 3 → ℕ ↦ empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
      atTop (𝓝 θ₀) := (tendsto_pi_nhds.mp hω) 0
  have ht (i : Fin 2) : Tendsto (fun n : Fin 3 → ℕ ↦ empθ n ω i) atTop (𝓝 (θ i)) :=
    (tendsto_pi_nhds.mp hω) i.succ
  exact tendsto_adaptiveBisectionArgmin_of_tendsto_envParam_of_two_zero hp hpd hreg' hβ_min ht₀ ht
    hc

/-- **SEM specialization of Algorithm 1 strong consistency (`Theorem 2`, `k = 2`, `τ = 0`)**:
when population environments arise from the SEM `(B, ε, A_i)` with `det(G^i - G^O) ≠ 0` and
`pairParamOf θ₁ θ₂ ∉ pairFullNullSet p hp`, for any `c n → ∞`, `bisectionArgmin` with adaptive
grid mesh is finite and nonempty, uses at most `2 * p * c n` bisection steps eventually a.s., and
converges almost surely to the unique population worst-risk minimizer `β*`. -/
theorem ae_tendsto_semBisectionEstimator_of_two_zero [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hp : 0 < p)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin 2 → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY_env : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX_env : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hdet : ∀ i : Fin 2,
      (covSecondMoment μ (semCovariate (semSolution B (ε_env i) (A_env i))) -
        covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).det ≠ 0)
    {Y_samp : Fin 3 → ℕ → Ω → ℝ} {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hdist₀ : Y_samp 0 0 = semTarget (semSolution B ε₀ 0) ∧
      X_samp 0 0 = semCovariate (semSolution B ε₀ 0))
    (hdist_i : ∀ i : Fin 2, Y_samp i.succ 0 = semTarget (semSolution B (ε_env i) (A_env i)) ∧
      X_samp i.succ 0 = semCovariate (semSolution B (ε_env i) (A_env i)))
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉ pairFullNullSet p hp)
    {c : (Fin 3 → ℕ) → ℕ} (hc : Tendsto c atTop atTop) :
    let empθ := fun n ω (i : Fin 2) ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω
    let M_n := fun n ω (i j : Fin 2) ↦
      adaptiveGridCount (lagrangePolyAt (pairParamOf (empθ n ω i) (empθ n ω j)))
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSup 0
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i : Fin 2 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ n : Fin 3 → ℕ,
          (bisectionArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (empθ n ω) (by omega) (M_n n ω) (c n)).Nonempty) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          totalBisectStepCount (empθ n ω) (M_n n ω) (c n) ≤ 2 * p * c n) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ bisectionArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (empθ n ω) (by omega) (M_n n ω) (c n),
            euclidDist β β_star < ε := by
  intro empθ M_n
  have hY : ∀ e, MemLp (Y_samp e 0) 2 μ := fun e ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.1]; exact hY₀
    · rw [(hdist_i i).1]; exact hY_env i
  have hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ := fun e j ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.2]; exact hX₀ j
    · rw [(hdist_i i).2]; exact hX_env i j
  have hpd : ∀ i : Fin 2,
      (symMatrixOf (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0))).PosDef := fun i ↦ by
    simp only [symMatrixOf_popEnvParam, (hdist_i i).2]
    have hpsd := sem_gramDelta_posSemidef hB (hε_comp i) (hA_comp i) hX₀ (hX_env i) (hlaw i)
      (hce i)
    have hpd0 := sem_one_add_smul_sub_posDef μ _ _ hX₀
      (posDef_of_posSemidef_det_ne_zero hpsd (hdet i)) (τ := 0) (by norm_num)
    simpa only [add_zero, one_smul, zero_smul, sub_zero] using hpd0
  obtain ⟨β_star, ⟨hmin, hae⟩, huniq⟩ :=
    ae_tendsto_bisectionEstimator_of_two_zero hp hY hX hindep hident hpd hreg hc
  have hobj_eq (β : Fin p → ℝ) :
      worstRiskSupOfParam 0 (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 2 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega) β =
      worstRiskSup 0
        (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
        (fun i : Fin 2 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
          (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega) β := by
    have h0 : quadFormOfEnvParam (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)) β =
        predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)) β := by
      rw [hdist₀.1, hdist₀.2, predRisk_eq_quadFormOfEnvParam hY₀ hX₀]
    have hi (i : Fin 2) :
        quadFormOfEnvParam (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) β =
          predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i))) β := by
      rw [(hdist_i i).1, (hdist_i i).2, predRisk_eq_quadFormOfEnvParam (hY_env i) (hX_env i)]
    simp only [worstRiskSupOfParam_def, worstRiskSup_def, h0, hi]
  refine ⟨β_star, ⟨fun β hβ ↦ ?_, hae⟩, fun β' ⟨hβ', hae'⟩ ↦ huniq β' ⟨fun β hβ ↦ ?_, hae'⟩⟩
  · change worstRiskSup _ _ _ _ β_star ≤ worstRiskSup _ _ _ _ β
    rw [← hobj_eq β_star, ← hobj_eq β]; exact hmin hβ
  · change worstRiskSupOfParam _ _ _ _ β' ≤ worstRiskSupOfParam _ _ _ _ β
    rw [hobj_eq β', hobj_eq β]; exact hβ' hβ

end BisectionConsistency

end Papers.arxiv_2307_15350
