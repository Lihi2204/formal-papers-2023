module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, "State
   Aggregation for Distributed Value Iteration in Dynamic Programming", arXiv:2303.10675 (v3),
   https://arxiv.org/abs/2303.10675v3, DOI: https://doi.org/10.1109/LCSYS.2023.3285655. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10675.Convergence

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Error Bounds Between Aggregated Limit Values and Optimal Bellman Values

Proof of Theorem 2 of Vertovec and Margellos (`arXiv:2303.10675v3`),
bounding the approximation error $|V_\ell^*(i) - J^*(i)| \le \frac{\alpha \delta}{1 - \alpha}$ under
all-to-all communication ($B = 0$) as well as arbitrary finite connectivity period $B \in
\mathbb{N}$ and for the repaired threshold-gated Algorithm 1 (`thresholdDistVIRun`), where
$\delta = \max_{\ell} \max_{i, j \in I_\ell} |J^*(i) - J^*(j)|$ is the maximum intra-cluster
oscillation of the global optimal value function $J^*$. Includes a concrete non-degenerate
4-state, 2-agent, 2-action multi-agent MDP instantiating the joint hypotheses of Theorem 1,
Theorem 2, and the repaired threshold-gated Algorithm 1.

## Main declarations

- `Papers.arxiv_2303_10675.clusterOscillation`: intra-cluster oscillation $\delta = \max_{\ell}
  \max_{i, j \in I_\ell} |J^*(i) - J^*(j)|$ of the global optimal value function $J^*$.
- `Papers.arxiv_2303_10675.upperBarrier`, `Papers.arxiv_2303_10675.lowerBarrier`:
  superharmonic and subharmonic barrier functions $J^*(i) \pm \frac{\alpha \delta}{1 - \alpha}$
  invariant under the aggregated Bellman operator $\widehat{T}$.
- `Papers.arxiv_2303_10675.abs_aggFixedValue_sub_optGlobalValue_le`,
  `Papers.arxiv_2303_10675.error_bound_full_connectivity`,
  `Papers.arxiv_2303_10675.error_bound_periodic_connectivity`,
  `Papers.arxiv_2303_10675.threshold_error_bound_periodic_connectivity`,
  `threshold_error_bound_full_connectivity`: Theorem 2 and its extensions to arbitrary period
  $B$ and threshold-gated
  Algorithm 1, proving $|V_\ell^*(i) - J^*(i)| \le \alpha \frac{\delta}{1 - \alpha}$ for every
  agent $\ell$ and state $i \in I_\ell$.
- `Papers.arxiv_2303_10675.twoAgentFourStateMDP`,
  `Papers.arxiv_2303_10675.alternatingTwoAgentGraph`,
  `Papers.arxiv_2303_10675.fullTwoAgentGraph`,
  `Papers.arxiv_2303_10675.clusterOscillation_twoAgentFourStateMDP_pos`,
  `Papers.arxiv_2303_10675.twoAgentFourState_theorems_nonvacuous`: concrete 4-state, 2-agent,
  2-action multi-agent MDP with nontrivial stochastic transitions, disaggregation weights,
  strictly positive intra-cluster optimal value oscillation ($\delta > 0$), and loopless periodic
  graphs instantiating Theorem 1 ($B = 1$), threshold-gated Algorithm 1 ($B = 1$), and Theorem 2
  ($B = 0$).

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2 (`\label{thm:errorBounds}`, `main.tex:291-298`, proof `main.tex:299-338`):
  `clusterOscillation`, `upperBarrier`, `sum_disagg_upperBarrier_le`,
  `sum_disagg_upperBarrier_le_inf`, `aggBellmanOp_upperBarrier_le`, `lowerBarrier`,
  `lowerBarrier_le_aggBellmanOp`, `abs_aggFixedValue_sub_optGlobalValue_le`,
  `error_bound_full_connectivity`, `error_bound_periodic_connectivity`,
  `threshold_error_bound_periodic_connectivity`, `threshold_error_bound_full_connectivity`.

## Formalization notes

None in this module; see `Papers/arxiv_2303_10675/README.md` (`## Formalization Notes`) for
formalization notes on the compiled source.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_10675

open scoped BigOperators ENNReal NNReal Topology
open Filter

/-! ### Intra-Cluster Oscillation of the Optimal Value Function -/

section ClusterOscillation
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Maximum intra-cluster oscillation
$\delta = \max_{\ell \in L} \max_{i, j \in I_\ell} |J^*(i) - J^*(j)|$ of the optimal global
value function $J^* = \mathrm{optGlobalValue}(M)$. -/
def clusterOscillation [Nonempty L] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ℓ : L ↦
    (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun i ↦
      (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun j ↦
        |optGlobalValue M i - optGlobalValue M j|

/-- Definitional unfolding of `clusterOscillation`. -/
lemma clusterOscillation_def [Nonempty L] :
    clusterOscillation M =
      Finset.univ.sup' Finset.univ_nonempty fun ℓ : L ↦
        (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun i ↦
          (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun j ↦
            |optGlobalValue M i - optGlobalValue M j| := (rfl)

/-- `clusterOscillation M` is nonnegative. -/
lemma clusterOscillation_nonneg [Nonempty L] : 0 ≤ clusterOscillation M := by
  obtain ⟨ℓ₀⟩ := ‹Nonempty L›
  obtain ⟨i₀, hi₀⟩ := clusterStates_nonempty M.hcluster ℓ₀
  have h0 : |optGlobalValue M i₀ - optGlobalValue M i₀| = 0 := by simp
  calc
    (0 : ℝ) = |optGlobalValue M i₀ - optGlobalValue M i₀| := h0.symm
    _ ≤ (clusterStates M.cluster ℓ₀).sup' (clusterStates_nonempty M.hcluster ℓ₀) fun j ↦
          |optGlobalValue M i₀ - optGlobalValue M j| :=
        Finset.le_sup' (fun j ↦ |optGlobalValue M i₀ - optGlobalValue M j|) hi₀
    _ ≤ (clusterStates M.cluster ℓ₀).sup' (clusterStates_nonempty M.hcluster ℓ₀) fun i ↦
          (clusterStates M.cluster ℓ₀).sup' (clusterStates_nonempty M.hcluster ℓ₀) fun j ↦
            |optGlobalValue M i - optGlobalValue M j| :=
        Finset.le_sup' (fun i ↦ (clusterStates M.cluster ℓ₀).sup'
          (clusterStates_nonempty M.hcluster ℓ₀) fun j ↦
            |optGlobalValue M i - optGlobalValue M j|) hi₀
    _ ≤ clusterOscillation M :=
        Finset.le_sup' (fun ℓ : L ↦ (clusterStates M.cluster ℓ).sup'
          (clusterStates_nonempty M.hcluster ℓ) fun i ↦
            (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun j ↦
              |optGlobalValue M i - optGlobalValue M j|) (Finset.mem_univ ℓ₀)

/-- Any two states $i, j$ belonging to the same cluster satisfy
$|J^*(i) - J^*(j)| \le \delta$. -/
lemma abs_optGlobalValue_sub_le_clusterOscillation [Nonempty L] {i j : X}
    (hcl : M.cluster i = M.cluster j) :
    |optGlobalValue M i - optGlobalValue M j| ≤ clusterOscillation M := by
  set ℓ := M.cluster j
  have hi : i ∈ clusterStates M.cluster ℓ := mem_clusterStates_iff.mpr hcl
  have hj : j ∈ clusterStates M.cluster ℓ := mem_clusterStates_iff.mpr rfl
  calc
    |optGlobalValue M i - optGlobalValue M j|
      ≤ (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun j' ↦
          |optGlobalValue M i - optGlobalValue M j'| :=
        Finset.le_sup' (fun j' ↦ |optGlobalValue M i - optGlobalValue M j'|) hj
    _ ≤ (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun i' ↦
          (clusterStates M.cluster ℓ).sup' (clusterStates_nonempty M.hcluster ℓ) fun j' ↦
            |optGlobalValue M i' - optGlobalValue M j'| :=
        Finset.le_sup' (fun i' ↦ (clusterStates M.cluster ℓ).sup'
          (clusterStates_nonempty M.hcluster ℓ) fun j' ↦
            |optGlobalValue M i' - optGlobalValue M j'|) hi
    _ ≤ clusterOscillation M :=
        Finset.le_sup' (fun ℓ' : L ↦ (clusterStates M.cluster ℓ').sup'
          (clusterStates_nonempty M.hcluster ℓ') fun i' ↦
            (clusterStates M.cluster ℓ').sup' (clusterStates_nonempty M.hcluster ℓ') fun j' ↦
              |optGlobalValue M i' - optGlobalValue M j'|) (Finset.mem_univ ℓ)

end ClusterOscillation

/-! ### Superharmonic and Subharmonic Barriers for $\widehat{T}$ -/

section BarrierBounds
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Superharmonic upper barrier $\overline{V}(i) = J^*(i) + \alpha \frac{\delta}{1 - \alpha}$.
-/
def upperBarrier [Nonempty L] (i : X) : ℝ :=
  optGlobalValue M i + M.α * (clusterOscillation M / (1 - M.α))

/-- Subharmonic lower barrier $\underline{V}(i) = J^*(i) - \alpha \frac{\delta}{1 - \alpha}$.
-/
def lowerBarrier [Nonempty L] (i : X) : ℝ :=
  optGlobalValue M i - M.α * (clusterOscillation M / (1 - M.α))

omit [DecidableEq L] in
private lemma one_sub_discount_pos : 0 < 1 - M.α := sub_pos.mpr M.hα₁

omit [DecidableEq L] in
private lemma one_sub_discount_ne_zero : 1 - M.α ≠ 0 := (one_sub_discount_pos M).ne'

/-- Aggregate upper bound: for every cluster $m \in L$ and state $s \in I_m$,
$\sum_{j \in \mathcal{X}} d_{mj} \overline{V}(j) \le J^*(s) + \frac{\delta}{1 - \alpha}$. -/
lemma sum_disagg_upperBarrier_le [Nonempty L] {m : L} {s : X} (hs : M.cluster s = m) :
    ∑ j : X, M.d m j * upperBarrier M j ≤
      optGlobalValue M s + clusterOscillation M / (1 - M.α) := by
  have h1α : 1 - M.α ≠ 0 := one_sub_discount_ne_zero M
  have hstep : ∑ j : X, M.d m j * upperBarrier M j ≤
      ∑ j : X, M.d m j * (optGlobalValue M s + clusterOscillation M / (1 - M.α)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : M.cluster j = m
    · refine mul_le_mul_of_nonneg_left ?_ (M.hd_nonneg m j)
      have hosc := (abs_le.mp (abs_optGlobalValue_sub_le_clusterOscillation M (hj.trans hs.symm))).2
      have halg : clusterOscillation M + M.α * (clusterOscillation M / (1 - M.α)) =
          clusterOscillation M / (1 - M.α) := by
        field_simp
        ring
      simp only [upperBarrier]
      linarith
    · rw [M.hd_support m j hj, zero_mul, zero_mul]
  exact hstep.trans_eq (sum_disagg_mul_const M m _)

/-- Aggregate infimum upper bound (`\label{eq:r_bar}`, `main.tex:310`): for every cluster $m \in L$,
$\sum_{j \in \mathcal{X}} d_{mj} \overline{V}(j) \le \min_{s \in I_m} J^*(s) + \frac{\delta}{1 -
\alpha}$. -/
lemma sum_disagg_upperBarrier_le_inf [Nonempty L] (m : L) :
    ∑ j : X, M.d m j * upperBarrier M j ≤
      (clusterStates M.cluster m).inf' (clusterStates_nonempty M.hcluster m)
        (fun s ↦ optGlobalValue M s) + clusterOscillation M / (1 - M.α) := by
  rw [← sub_le_iff_le_add]
  exact Finset.le_inf' _ _ fun s hs ↦
    sub_le_iff_le_add.mpr (sum_disagg_upperBarrier_le M (mem_clusterStates_iff.mp hs))

/-- Aggregate lower bound: for every cluster $m \in L$ and state $s \in I_m$,
$J^*(s) - \frac{\delta}{1 - \alpha} \le \sum_{j \in \mathcal{X}} d_{mj} \underline{V}(j)$. -/
lemma le_sum_disagg_lowerBarrier [Nonempty L] {m : L} {s : X} (hs : M.cluster s = m) :
    optGlobalValue M s - clusterOscillation M / (1 - M.α) ≤
      ∑ j : X, M.d m j * lowerBarrier M j := by
  have h1α : 1 - M.α ≠ 0 := one_sub_discount_ne_zero M
  have hstep : ∑ j : X, M.d m j * (optGlobalValue M s - clusterOscillation M / (1 - M.α)) ≤
      ∑ j : X, M.d m j * lowerBarrier M j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : M.cluster j = m
    · refine mul_le_mul_of_nonneg_left ?_ (M.hd_nonneg m j)
      have hosc := (abs_le.mp (abs_optGlobalValue_sub_le_clusterOscillation M (hs.trans hj.symm))).2
      have halg : clusterOscillation M + M.α * (clusterOscillation M / (1 - M.α)) =
          clusterOscillation M / (1 - M.α) := by
        field_simp
        ring
      simp only [lowerBarrier]
      linarith
    · rw [M.hd_support m j hj, zero_mul, zero_mul]
  exact (sum_disagg_mul_const M m _).symm.trans_le hstep

/-- Superharmonic invariance: $\widehat{T} \overline{V} \le \overline{V}$.
-/
theorem aggBellmanOp_upperBarrier_le [Nonempty L] :
    aggBellmanOp M (upperBarrier M) ≤ upperBarrier M := by
  intro i
  have hδ_div : 0 ≤ clusterOscillation M / (1 - M.α) :=
    div_nonneg (clusterOscillation_nonneg M) (one_sub_discount_pos M).le
  have hα_le : M.α * (clusterOscillation M / (1 - M.α)) ≤ clusterOscillation M / (1 - M.α) :=
    mul_le_of_le_one_left hδ_div M.hα₁.le
  have hinner : ∀ j : X,
      (if M.cluster j = M.cluster i then upperBarrier M j
       else ∑ s : X, M.d (M.cluster j) s * upperBarrier M s) ≤
      optGlobalValue M j + clusterOscillation M / (1 - M.α) := by
    intro j
    split_ifs
    · simp only [upperBarrier]
      linarith
    · exact sum_disagg_upperBarrier_le M rfl
  have hfp := congr_fun (globalBellmanOp_optGlobalValue M) i
  rw [aggBellmanOp_apply, upperBarrier, ← hfp, globalBellmanOp_apply]
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u : U i ↦ globalBellmanActionVal M (optGlobalValue M) i u)
  rw [hu]
  calc
    (Finset.univ.inf' Finset.univ_nonempty fun u' ↦ ∑ j : X, (M.P i u' j).toReal *
        (M.g i u' j + M.α * if M.cluster j = M.cluster i then upperBarrier M j
          else ∑ s : X, M.d (M.cluster j) s * upperBarrier M s))
      ≤ ∑ j : X, (M.P i u j).toReal *
          (M.g i u j + M.α * if M.cluster j = M.cluster i then upperBarrier M j
            else ∑ s : X, M.d (M.cluster j) s * upperBarrier M s) :=
        Finset.inf'_le _ (Finset.mem_univ u)
    _ ≤ ∑ j : X, (M.P i u j).toReal *
          (M.g i u j + M.α * (optGlobalValue M j + clusterOscillation M / (1 - M.α))) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hα := M.hα₀
        gcongr
        exact hinner j
    _ = globalBellmanActionVal M (optGlobalValue M) i u +
          M.α * (clusterOscillation M / (1 - M.α)) := by
        simp only [globalBellmanActionVal_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, one_mul]
        ring

/-- Subharmonic invariance: $\underline{V} \le \widehat{T} \underline{V}$. -/
theorem lowerBarrier_le_aggBellmanOp [Nonempty L] :
    lowerBarrier M ≤ aggBellmanOp M (lowerBarrier M) := by
  intro i
  have hδ_div : 0 ≤ clusterOscillation M / (1 - M.α) :=
    div_nonneg (clusterOscillation_nonneg M) (one_sub_discount_pos M).le
  have hα_le : M.α * (clusterOscillation M / (1 - M.α)) ≤ clusterOscillation M / (1 - M.α) :=
    mul_le_of_le_one_left hδ_div M.hα₁.le
  have hinner : ∀ j : X,
      optGlobalValue M j - clusterOscillation M / (1 - M.α) ≤
      (if M.cluster j = M.cluster i then lowerBarrier M j
       else ∑ s : X, M.d (M.cluster j) s * lowerBarrier M s) := by
    intro j
    split_ifs
    · simp only [lowerBarrier]
      linarith
    · exact le_sum_disagg_lowerBarrier M rfl
  have hfp := congr_fun (globalBellmanOp_optGlobalValue M) i
  rw [aggBellmanOp_apply, lowerBarrier, ← hfp, globalBellmanOp_apply]
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u : U i ↦ ∑ j : X, (M.P i u j).toReal *
      (M.g i u j + M.α * if M.cluster j = M.cluster i then lowerBarrier M j
        else ∑ s : X, M.d (M.cluster j) s * lowerBarrier M s))
  rw [hu]
  calc
    (Finset.univ.inf' Finset.univ_nonempty
        fun u' ↦ globalBellmanActionVal M (optGlobalValue M) i u') -
        M.α * (clusterOscillation M / (1 - M.α))
      ≤ globalBellmanActionVal M (optGlobalValue M) i u -
          M.α * (clusterOscillation M / (1 - M.α)) :=
        sub_le_sub_right (Finset.inf'_le _ (Finset.mem_univ u)) _
    _ = ∑ j : X, (M.P i u j).toReal *
          (M.g i u j + M.α * (optGlobalValue M j - clusterOscillation M / (1 - M.α))) := by
        simp only [globalBellmanActionVal_def, mul_sub, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        ring
    _ ≤ ∑ j : X, (M.P i u j).toReal *
          (M.g i u j + M.α * if M.cluster j = M.cluster i then lowerBarrier M j
            else ∑ s : X, M.d (M.cluster j) s * lowerBarrier M s) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hα := M.hα₀
        gcongr
        exact hinner j

/-- Upper bound $V^*(i) \le J^*(i) + \alpha \frac{\delta}{1 - \alpha}$ for the aggregated fixed
point `aggFixedValue M`. -/
theorem aggFixedValue_le_upperBarrier [Nonempty L] :
    aggFixedValue M ≤ upperBarrier M := by
  have hiter : ∀ k : ℕ, (aggBellmanOp M)^[k] (upperBarrier M) ≤ upperBarrier M := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (aggBellmanOp_mono M ih).trans (aggBellmanOp_upperBarrier_le M)
  intro i
  rw [aggFixedValue_def]
  exact le_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp
      ((contractingWith_aggBellmanOp M).tendsto_iterate_fixedPoint (upperBarrier M)))
    fun k ↦ hiter k i

/-- Lower bound $J^*(i) - \alpha \frac{\delta}{1 - \alpha} \le V^*(i)$ for the aggregated fixed
point `aggFixedValue M`. -/
theorem lowerBarrier_le_aggFixedValue [Nonempty L] :
    lowerBarrier M ≤ aggFixedValue M := by
  have hiter : ∀ k : ℕ, lowerBarrier M ≤ (aggBellmanOp M)^[k] (lowerBarrier M) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (lowerBarrier_le_aggBellmanOp M).trans (aggBellmanOp_mono M ih)
  intro i
  rw [aggFixedValue_def]
  exact ge_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp
      ((contractingWith_aggBellmanOp M).tendsto_iterate_fixedPoint (lowerBarrier M)))
    fun k ↦ hiter k i

end BarrierBounds

/-! ### Main Theorem 2: Approximation Error Bounds ($B = 0$, General $B$, and Threshold-Gated) -/

section ErrorBoundsTheorem
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Pointwise approximation bound $|V^*(i) - J^*(i)| \le \alpha \frac{\delta}{1 - \alpha}$ for
the aggregated Bellman fixed point $V^* = \mathrm{aggFixedValue}(M)$. -/
theorem abs_aggFixedValue_sub_optGlobalValue_le [Nonempty L] (i : X) :
    |aggFixedValue M i - optGlobalValue M i| ≤
      M.α * (clusterOscillation M / (1 - M.α)) := by
  rw [abs_le]
  have hlo := lowerBarrier_le_aggFixedValue M i
  have hhi := aggFixedValue_le_upperBarrier M i
  simp only [lowerBarrier, upperBarrier] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Generalization of **Theorem 2** to arbitrary finite connectivity
period $B \in \mathbb{N}$ (`PeriodicConnectivity B E`): for every agent $\ell \in L$ and every
state $i \in I_\ell$, any limit point $V_\ell^*(i)$ of $\{V_\ell^k(i)\}_{k \ge 0}$ satisfies
$|V_\ell^*(i) - J^*(i)| \le \alpha \frac{\delta}{1 - \alpha}$. -/
theorem error_bound_periodic_connectivity [DecidableEq X] [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (ℓ : L) {i : X} (hi : i ∈ clusterStates M.cluster ℓ)
    {vLim : ℝ}
    (hlim : Tendsto (fun k ↦ (distVIRun M orders E s₀ k).V ℓ i) atTop (𝓝 vLim)) :
    |vLim - optGlobalValue M i| ≤ M.α * (clusterOscillation M / (1 - M.α)) := by
  have hconv := localValue_convergence M hnodup hcover hconn s₀ ℓ hi
  have heq : vLim = aggFixedValue M i := tendsto_nhds_unique hlim hconv
  rw [heq]
  exact abs_aggFixedValue_sub_optGlobalValue_le M i

/-- **Theorem 2**:
Consider Assumption 1 with $B = 0$ (`PeriodicConnectivity 0 E`, i.e., all-to-all communication at
every iteration) and Algorithm 1 (`distVIRun`). For every agent $\ell \in L$ and every state
$i \in I_\ell$, the limit point $V_\ell^*(i)$ of $\{V_\ell^k(i)\}_{k \ge 0}$ satisfies
$$|V_\ell^*(i) - J^*(i)| \le \alpha \frac{\delta}{1 - \alpha}.$$ -/
theorem error_bound_full_connectivity [DecidableEq X] [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity 0 E)
    (s₀ : DistVIState X L) (ℓ : L) {i : X} (hi : i ∈ clusterStates M.cluster ℓ)
    {vLim : ℝ}
    (hlim : Tendsto (fun k ↦ (distVIRun M orders E s₀ k).V ℓ i) atTop (𝓝 vLim)) :
    |vLim - optGlobalValue M i| ≤ M.α * (clusterOscillation M / (1 - M.α)) :=
  error_bound_periodic_connectivity M hnodup hcover hconn s₀ ℓ hi hlim

/-- Approximation error bound under arbitrary connectivity period $B \in \mathbb{N}$
(`PeriodicConnectivity B E`) for the repaired threshold-gated Algorithm 1
(`thresholdDistVIRun`): for every agent $\ell \in L$, state $i \in I_\ell$, and threshold
$c \in \mathbb{R}$, any limit point $V_\ell^*(i)$ satisfies
$|V_\ell^*(i) - J^*(i)| \le \alpha \frac{\delta}{1 - \alpha}$. -/
theorem threshold_error_bound_periodic_connectivity [DecidableEq X] [Nonempty L]
    {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (ℓ : L) {i : X}
    (hi : i ∈ clusterStates M.cluster ℓ) {vLim : ℝ}
    (hlim : Tendsto (fun k ↦ (thresholdDistVIRun M orders E B cThresh s₀ k).core.V ℓ i)
      atTop (𝓝 vLim)) :
    |vLim - optGlobalValue M i| ≤ M.α * (clusterOscillation M / (1 - M.α)) := by
  have hconv := threshold_localValue_convergence M hnodup hcover hconn cThresh s₀ ℓ hi
  have heq : vLim = aggFixedValue M i := tendsto_nhds_unique hlim hconv
  rw [heq]
  exact abs_aggFixedValue_sub_optGlobalValue_le M i

/-- Theorem 2 approximation error bound under all-to-all connectivity ($B = 0$,
`PeriodicConnectivity 0 E`) for the repaired threshold-gated Algorithm 1
(`thresholdDistVIRun`). -/
theorem threshold_error_bound_full_connectivity [DecidableEq X] [Nonempty L]
    {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity 0 E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (ℓ : L) {i : X}
    (hi : i ∈ clusterStates M.cluster ℓ) {vLim : ℝ}
    (hlim : Tendsto (fun k ↦ (thresholdDistVIRun M orders E 0 cThresh s₀ k).core.V ℓ i)
      atTop (𝓝 vLim)) :
    |vLim - optGlobalValue M i| ≤ M.α * (clusterOscillation M / (1 - M.α)) :=
  threshold_error_bound_periodic_connectivity M hnodup hcover hconn cThresh s₀ ℓ hi hlim

end ErrorBoundsTheorem

/-! ### Non-Vacuity: Concrete 4-State, 2-Agent, 2-Action Multi-Agent MDP Witness -/

section ConcreteWitness

private def witnessCluster : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

private lemma witnessCluster_surjective : Function.Surjective witnessCluster := by
  intro ℓ
  fin_cases ℓ
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private def witnessDisagg : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 1 / 3
  | 0, 1 => 2 / 3
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 1 / 4
  | 1, 3 => 3 / 4

/-- Concrete 4-state, 2-agent, 2-action discounted multi-agent MDP with nontrivial stochastic
transitions (`PMF.ofFintype`), distinct stage costs, and asymmetric cluster disaggregation
weights (`1/3, 2/3` on agent `0` and `1/4, 3/4` on agent `1`). -/
def twoAgentFourStateMDP : MultiAgentMDP (Fin 4) (Fin 2) (fun _ ↦ Fin 2) where
  P i u :=
    if u = 0 then
      PMF.ofFintype (fun j : Fin 4 ↦ if j = i ∨ j = i + 1 then (1 / 2 : ℝ≥0) else 0)
        (by fin_cases i <;> simp [Fin.sum_univ_four, ENNReal.inv_two_add_inv_two])
    else PMF.pure (i + 2)
  g i u j := (i.val : ℝ) + 2 * (u.val : ℝ) + (j.val : ℝ)
  α := 1 / 2
  hα₀ := by norm_num
  hα₁ := by norm_num
  cluster := witnessCluster
  hcluster := witnessCluster_surjective
  d := witnessDisagg
  hd_nonneg ℓ i := by fin_cases ℓ <;> fin_cases i <;> simp [witnessDisagg] <;> norm_num
  hd_support ℓ i hne := by
    fin_cases ℓ <;> fin_cases i <;> simp [witnessCluster, witnessDisagg] at hne ⊢
  hd_sum ℓ := by
    fin_cases ℓ <;> simp [Fin.sum_univ_four, witnessDisagg] <;> norm_num

/-- Loopless time-varying periodic communication graph on 2 agents with window $B = 1$: even
steps transmit $(0, 1)$ and odd steps transmit $(1, 0)$. -/
def alternatingTwoAgentGraph (k : ℕ) : Set (Fin 2 × Fin 2) :=
  if Even k then {(0, 1)} else {(1, 0)}

/-- Loopless all-to-all off-diagonal communication graph on 2 agents ($B = 0$). -/
def fullTwoAgentGraph (_ : ℕ) : Set (Fin 2 × Fin 2) :=
  {p | p.1 ≠ p.2}

/-- `alternatingTwoAgentGraph` satisfies Assumption 1 (`PeriodicConnectivity 1`). -/
theorem periodicConnectivity_alternatingTwoAgentGraph :
    PeriodicConnectivity 1 alternatingTwoAgentGraph := by
  rw [periodicConnectivity_iff]
  intro k m ℓ hmℓ
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact hk.add_one
    fin_cases m <;> fin_cases ℓ
    · exact absurd rfl hmℓ
    · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right k 1⟩, by
        simp [alternatingTwoAgentGraph, hk]⟩
    · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.le_succ k, le_rfl⟩, by
        simp [alternatingTwoAgentGraph, hk1]⟩
    · exact absurd rfl hmℓ
  · have hk1 : Even (k + 1) := by
      rw [Nat.not_even_iff_odd] at hk
      exact hk.add_one
    fin_cases m <;> fin_cases ℓ
    · exact absurd rfl hmℓ
    · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.le_succ k, le_rfl⟩, by
        simp [alternatingTwoAgentGraph, hk1]⟩
    · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right k 1⟩, by
        simp [alternatingTwoAgentGraph, hk]⟩
    · exact absurd rfl hmℓ

/-- `alternatingTwoAgentGraph` does not satisfy `PeriodicConnectivity 0` (at $k = 0$, the edge
$(1, 0)$ is absent), confirming $B = 1$ is tight. -/
theorem not_periodicConnectivity_zero_alternatingTwoAgentGraph :
    ¬ PeriodicConnectivity 0 alternatingTwoAgentGraph := by
  rw [periodicConnectivity_zero_iff]
  intro h
  have h10 := h 0 1 0 (by decide)
  simp [alternatingTwoAgentGraph] at h10

/-- `fullTwoAgentGraph` satisfies Assumption 1 with $B = 0$ (`PeriodicConnectivity 0`). -/
theorem periodicConnectivity_fullTwoAgentGraph :
    PeriodicConnectivity 0 fullTwoAgentGraph := by
  rw [periodicConnectivity_zero_iff]
  intro _ _ _ hmℓ
  exact hmℓ

/-- Joint non-vacuity witness on `twoAgentFourStateMDP`:
(1) Theorem 1 (`consensus_convergence`) holds under `alternatingTwoAgentGraph` ($B = 1$),
(2) repaired threshold-gated Algorithm 1 (`threshold_consensus_and_value_convergence`) converges
    under `alternatingTwoAgentGraph` ($B = 1$, $c = 1/10$), and
(3) Theorem 2 (`error_bound_full_connectivity` and `threshold_error_bound_full_connectivity`)
    holds under `fullTwoAgentGraph` ($B = 0$). -/
theorem twoAgentFourState_theorems_nonvacuous :
    (∀ ℓ : Fin 2, Tendsto
      (fun k ↦ (distVIRun twoAgentFourStateMDP (defaultClusterOrder twoAgentFourStateMDP)
        alternatingTwoAgentGraph zeroDistVIState k).r ℓ)
      atTop (𝓝 (aggFixedConsensus twoAgentFourStateMDP))) ∧
    ((∀ ℓ : Fin 2, Tendsto
        (fun k ↦ (thresholdDistVIRun twoAgentFourStateMDP
          (defaultClusterOrder twoAgentFourStateMDP) alternatingTwoAgentGraph 1 (1 / 10)
          zeroDistVIThresholdState k).core.r ℓ)
        atTop (𝓝 (aggFixedConsensus twoAgentFourStateMDP))) ∧
      (∀ (ℓ : Fin 2) (i : Fin 4), i ∈ clusterStates twoAgentFourStateMDP.cluster ℓ →
        Tendsto
          (fun k ↦ (thresholdDistVIRun twoAgentFourStateMDP
            (defaultClusterOrder twoAgentFourStateMDP) alternatingTwoAgentGraph 1 (1 / 10)
            zeroDistVIThresholdState k).core.V ℓ i)
          atTop (𝓝 (aggFixedValue twoAgentFourStateMDP i)))) ∧
    (∀ (ℓ : Fin 2) (i : Fin 4), i ∈ clusterStates twoAgentFourStateMDP.cluster ℓ →
      ∃ vLim : ℝ,
        Tendsto (fun k ↦ (distVIRun twoAgentFourStateMDP
          (defaultClusterOrder twoAgentFourStateMDP) fullTwoAgentGraph zeroDistVIState k).V ℓ i)
          atTop (𝓝 vLim) ∧
        |vLim - optGlobalValue twoAgentFourStateMDP i| ≤
          twoAgentFourStateMDP.α *
            (clusterOscillation twoAgentFourStateMDP / (1 - twoAgentFourStateMDP.α))) ∧
    (∀ (ℓ : Fin 2) (i : Fin 4), i ∈ clusterStates twoAgentFourStateMDP.cluster ℓ →
      ∃ vLim : ℝ,
        Tendsto (fun k ↦ (thresholdDistVIRun twoAgentFourStateMDP
          (defaultClusterOrder twoAgentFourStateMDP) fullTwoAgentGraph 0 (1 / 10)
          zeroDistVIThresholdState k).core.V ℓ i)
          atTop (𝓝 vLim) ∧
        |vLim - optGlobalValue twoAgentFourStateMDP i| ≤
          twoAgentFourStateMDP.α *
            (clusterOscillation twoAgentFourStateMDP / (1 - twoAgentFourStateMDP.α))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun ℓ ↦ consensus_convergence twoAgentFourStateMDP
      (nodup_defaultClusterOrder twoAgentFourStateMDP)
      (fun ℓ' _ ↦ (mem_defaultClusterOrder_iff twoAgentFourStateMDP ℓ' _).mpr)
      periodicConnectivity_alternatingTwoAgentGraph zeroDistVIState ℓ
  · exact threshold_consensus_and_value_convergence twoAgentFourStateMDP
      (nodup_defaultClusterOrder twoAgentFourStateMDP)
      (fun ℓ' _ ↦ (mem_defaultClusterOrder_iff twoAgentFourStateMDP ℓ' _).mpr)
      periodicConnectivity_alternatingTwoAgentGraph (1 / 10) zeroDistVIThresholdState
  · intro ℓ i hi
    have hlim := localValue_convergence twoAgentFourStateMDP
      (nodup_defaultClusterOrder twoAgentFourStateMDP)
      (fun ℓ' s ↦ (mem_defaultClusterOrder_iff twoAgentFourStateMDP ℓ' s).mpr)
      periodicConnectivity_fullTwoAgentGraph zeroDistVIState ℓ hi
    exact ⟨aggFixedValue twoAgentFourStateMDP i, hlim,
      error_bound_full_connectivity twoAgentFourStateMDP
        (nodup_defaultClusterOrder twoAgentFourStateMDP)
        (fun ℓ' s ↦ (mem_defaultClusterOrder_iff twoAgentFourStateMDP ℓ' s).mpr)
        periodicConnectivity_fullTwoAgentGraph zeroDistVIState ℓ hi hlim⟩
  · intro ℓ i hi
    have hlim := threshold_localValue_convergence twoAgentFourStateMDP
      (nodup_defaultClusterOrder twoAgentFourStateMDP)
      (fun ℓ' s ↦ (mem_defaultClusterOrder_iff twoAgentFourStateMDP ℓ' s).mpr)
      periodicConnectivity_fullTwoAgentGraph (1 / 10) zeroDistVIThresholdState ℓ hi
    exact ⟨aggFixedValue twoAgentFourStateMDP i, hlim,
      threshold_error_bound_full_connectivity twoAgentFourStateMDP
        (nodup_defaultClusterOrder twoAgentFourStateMDP)
        (fun ℓ' s ↦ (mem_defaultClusterOrder_iff twoAgentFourStateMDP ℓ' s).mpr)
        periodicConnectivity_fullTwoAgentGraph (1 / 10) zeroDistVIThresholdState ℓ hi hlim⟩

private lemma optGlobalValue_le_of_globalBellmanOp_le {X L : Type*} {U : X → Type*}
    [Fintype X] [Fintype L] [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    (M : MultiAgentMDP X L U) {v : X → ℝ} (hv : globalBellmanOp M v ≤ v) :
    optGlobalValue M ≤ v := by
  have hiter : ∀ k : ℕ, (globalBellmanOp M)^[k] v ≤ v := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (globalBellmanOp_mono M ih).trans hv
  intro i
  rw [optGlobalValue_def]
  exact le_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp
      ((contractingWith_globalBellmanOp M).tendsto_iterate_fixedPoint v))
    fun k ↦ hiter k i

private lemma le_optGlobalValue_of_le_globalBellmanOp {X L : Type*} {U : X → Type*}
    [Fintype X] [Fintype L] [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    (M : MultiAgentMDP X L U) {v : X → ℝ} (hv : v ≤ globalBellmanOp M v) :
    v ≤ optGlobalValue M := by
  have hiter : ∀ k : ℕ, v ≤ (globalBellmanOp M)^[k] v := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hv.trans (globalBellmanOp_mono M ih)
  intro i
  rw [optGlobalValue_def]
  exact ge_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp
      ((contractingWith_globalBellmanOp M).tendsto_iterate_fixedPoint v))
    fun k ↦ hiter k i

/-- The intra-cluster optimal value oscillation $\delta$ of `twoAgentFourStateMDP` is strictly
positive (`optGlobalValue twoAgentFourStateMDP 0 ≤ 4` while
`9 / 2 ≤ optGlobalValue twoAgentFourStateMDP 1`), confirming that the Theorem 2 approximation bound
on `twoAgentFourStateMDP` is non-degenerate. -/
theorem clusterOscillation_twoAgentFourStateMDP_pos :
    0 < clusterOscillation twoAgentFourStateMDP := by
  let vHi : Fin 4 → ℝ := ![4, 7, 9, 8]
  let vLo : Fin 4 → ℝ := ![0, 9 / 2, 4, 0]
  have hvHi_le : globalBellmanOp twoAgentFourStateMDP vHi ≤ vHi := by
    intro i
    rw [globalBellmanOp_apply]
    refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans ?_
    fin_cases i <;>
      simp [vHi, globalBellmanActionVal_def, twoAgentFourStateMDP, Fin.sum_univ_four] <;>
      norm_num
  have hvLo_le : vLo ≤ globalBellmanOp twoAgentFourStateMDP vLo := by
    intro i
    rw [globalBellmanOp_apply]
    refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    fin_cases i <;> fin_cases u <;>
      simp [vLo, globalBellmanActionVal_def, twoAgentFourStateMDP, Fin.sum_univ_four] <;>
      norm_num
  have h0 : optGlobalValue twoAgentFourStateMDP 0 ≤ 4 :=
    optGlobalValue_le_of_globalBellmanOp_le twoAgentFourStateMDP hvHi_le 0
  have h1 : (9 / 2 : ℝ) ≤ optGlobalValue twoAgentFourStateMDP 1 :=
    le_optGlobalValue_of_le_globalBellmanOp twoAgentFourStateMDP hvLo_le 1
  have hcl : twoAgentFourStateMDP.cluster 0 = twoAgentFourStateMDP.cluster 1 := rfl
  have hosc := abs_optGlobalValue_sub_le_clusterOscillation twoAgentFourStateMDP hcl
  have habs : (1 / 2 : ℝ) ≤
      |optGlobalValue twoAgentFourStateMDP 0 - optGlobalValue twoAgentFourStateMDP 1| := by
    rw [abs_sub_comm]
    linarith [le_abs_self
      (optGlobalValue twoAgentFourStateMDP 1 - optGlobalValue twoAgentFourStateMDP 0)]
  linarith

end ConcreteWitness

end Papers.arxiv_2303_10675
