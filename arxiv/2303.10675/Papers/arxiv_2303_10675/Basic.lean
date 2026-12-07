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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.MetricSpace.Contracting

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Agent Discounted MDPs, State Aggregation, and Bellman Operators

Foundational definitions and operator-theoretic properties for discounted infinite-horizon
multi-agent Markov decision processes (MDPs) with hard state aggregation and state-dependent
disaggregation probabilities, following Section II of Vertovec and Margellos
(`arXiv:2303.10675v3`).

## Main declarations

- `Papers.arxiv_2303_10675.MultiAgentMDP`: finite-state discounted MDP partitioned across a finite
  set of agents via a surjective cluster assignment `cluster : X → L`, equipped with
  cluster-supported disaggregation probabilities `d : L → X → ℝ`.
- `Papers.arxiv_2303_10675.clusterStates`, `Papers.arxiv_2303_10675.aggIndicator`: state
  partition subsets $I_\ell \subseteq \mathcal{X}$ and hard aggregation indicators $\phi_{j\ell}$.
- `Papers.arxiv_2303_10675.globalBellmanActionVal`,
  `Papers.arxiv_2303_10675.globalBellmanOp`, `Papers.arxiv_2303_10675.optGlobalValue`:
  min-cost discounted Bellman operator $T$ on $\mathcal{X} \to \mathbb{R}$, its supremum-norm
  contraction property, unique fixed point $J^*$, and bridge to
  `ProbabilityTheory.optBellmanOp` / `ProbabilityTheory.optValue`.
- `Papers.arxiv_2303_10675.localBellmanActionVal`,
  `Papers.arxiv_2303_10675.syncLocalBellmanOp`: agent-level Bellman evaluation combining local
  state values on $I_\ell$ with remote aggregate estimates $r_{\ell,m}$ on $I_m$ ($m \neq \ell$).

## Source correspondence

Corresponds to `main.tex`:
- Section II-A (Multi-agent Markov Decision Processes, `main.tex:94-99`):
  `MultiAgentMDP`, `globalBellmanActionVal`, `globalBellmanOp`, `optGlobalValue`,
  `globalBellmanOp_optGlobalValue`, `optGlobalValue_unique`, `optGlobalValue_eq_neg_optValue`.
- Section II-B (Distributed Value Iteration setup, `main.tex:100-120`):
  `clusterStates`, `aggIndicator`, `sum_aggIndicator_eq_one`, `sum_clusterStates_disagg`,
  `sum_clusterStates_disagg_mul`, `abs_sum_disagg_mul_le`, `localBellmanActionVal`,
  `syncLocalBellmanOp`.

## Formalization notes

None in this module; see `Papers/arxiv_2303_10675/README.md` (`## Formalization Notes`) for
formalization notes on the compiled source.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_10675

open scoped BigOperators ENNReal NNReal Topology

/-! ### Multi-Agent Discounted MDP Structure -/

/-- A finite-state discounted infinite-horizon multi-agent Markov decision process with hard state
aggregation across agents `L` and state-dependent finite nonempty action sets `U i`. Each agent
`ℓ : L` owns the cluster $I_\ell = \{i \in \mathcal{X} \mid \mathrm{cluster}(i) = \ell\}$ and
maintains disaggregation probabilities `d ℓ i` supported on $I_\ell$. -/
structure MultiAgentMDP (X L : Type*) (U : X → Type*) [Fintype X] [Fintype L]
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] where
  /-- State transition probabilities $p(i, u, \cdot) \in \mathrm{PMF}(\mathcal{X})$. -/
  P : ∀ i : X, U i → PMF X
  /-- Stage transition costs $g(i, u, j) \in \mathbb{R}$. -/
  g : ∀ i : X, U i → X → ℝ
  /-- Discount factor $\alpha \in [0, 1)$. -/
  α : ℝ
  /-- Nonnegativity of the discount factor: $0 \le \alpha$. -/
  hα₀ : 0 ≤ α
  /-- Strict sub-unity of the discount factor: $\alpha < 1$. -/
  hα₁ : α < 1
  /-- Surjective partition assignment mapping each state $i \in \mathcal{X}$ to its owning agent. -/
  cluster : X → L
  /-- Every agent owns a nonempty cluster of states. -/
  hcluster : Function.Surjective cluster
  /-- Disaggregation probabilities $d_{\ell i}$ weighting states $i \in I_\ell$. -/
  d : L → X → ℝ
  /-- Disaggregation probabilities are nonnegative. -/
  hd_nonneg : ∀ ℓ i, 0 ≤ d ℓ i
  /-- Disaggregation probabilities vanish outside agent $\ell$'s cluster ($d_{\ell i} = 0$ for
  $i \notin I_\ell$). -/
  hd_support : ∀ ℓ i, cluster i ≠ ℓ → d ℓ i = 0
  /-- Disaggregation probabilities sum to $1$ over each agent's cluster. -/
  hd_sum : ∀ ℓ, ∑ i : X, d ℓ i = 1

/-! ### State Clusters, Hard Aggregation, and Disaggregation API -/

section ClusterStatesAPI
variable {X L : Type*} [Fintype X] [DecidableEq L]

/-- The cluster $I_\ell = \{i \in \mathcal{X} \mid \mathrm{cluster}(i) = \ell\}$ owned by agent
`ℓ`. -/
def clusterStates (cluster : X → L) (ℓ : L) : Finset X :=
  Finset.univ.filter fun i ↦ cluster i = ℓ

/-- Definitional unfolding of `clusterStates`. -/
lemma clusterStates_def (cluster : X → L) (ℓ : L) :
    clusterStates cluster ℓ = Finset.univ.filter fun i ↦ cluster i = ℓ := (rfl)

/-- Membership characterization for `clusterStates`. -/
@[simp, grind =] lemma mem_clusterStates_iff {cluster : X → L} {ℓ : L} {i : X} :
    i ∈ clusterStates cluster ℓ ↔ cluster i = ℓ := by
  simp [clusterStates]

/-- Each cluster $I_\ell$ is nonempty whenever `cluster` is surjective. -/
lemma clusterStates_nonempty {cluster : X → L} (hsurj : Function.Surjective cluster) (ℓ : L) :
    (clusterStates cluster ℓ).Nonempty := by
  obtain ⟨i, hi⟩ := hsurj ℓ
  exact ⟨i, mem_clusterStates_iff.mpr hi⟩

/-- Distinct agents own disjoint state clusters ($I_\ell \cap I_m = \emptyset$ for
$\ell \neq m$). -/
lemma disjoint_clusterStates (cluster : X → L) {ℓ m : L}
    (hℓm : ℓ ≠ m) : Disjoint (clusterStates cluster ℓ) (clusterStates cluster m) := by
  rw [Finset.disjoint_left]
  intro i hiℓ him
  rw [mem_clusterStates_iff] at hiℓ him
  exact hℓm (hiℓ.symm.trans him)

end ClusterStatesAPI

section AggIndicatorAPI
variable {X L : Type*}

/-- Hard aggregation indicator $\phi_{j\ell} \in \{0, 1\}$, equal to $1$ if $j \in I_\ell$ and $0$
otherwise. -/
def aggIndicator (cluster : X → L) (j : X) (ℓ : L) : ℝ := by
  classical exact if cluster j = ℓ then 1 else 0

/-- Definitional unfolding of `aggIndicator`. -/
lemma aggIndicator_def (cluster : X → L) (j : X) (ℓ : L) :
    aggIndicator cluster j ℓ = by classical exact if cluster j = ℓ then 1 else 0 := (rfl)

/-- Simplified evaluation of `aggIndicator` via `cluster j = ℓ`. -/
@[simp, grind =] lemma aggIndicator_apply [DecidableEq L] (cluster : X → L) (j : X) (ℓ : L) :
    aggIndicator cluster j ℓ = if cluster j = ℓ then 1 else 0 := by
  classical
  simp only [aggIndicator]
  split_ifs <;> rfl

/-- `aggIndicator cluster j ℓ` equals `1` if and only if $j \in I_\ell$. -/
lemma aggIndicator_eq_one_iff [Fintype X] [DecidableEq L] (cluster : X → L) (j : X) (ℓ : L) :
    aggIndicator cluster j ℓ = 1 ↔ j ∈ clusterStates cluster ℓ := by
  simp [aggIndicator_apply]

/-- `aggIndicator cluster j ℓ` equals `0` if and only if $j \notin I_\ell$. -/
lemma aggIndicator_eq_zero_iff [Fintype X] [DecidableEq L] (cluster : X → L) (j : X) (ℓ : L) :
    aggIndicator cluster j ℓ = 0 ↔ j ∉ clusterStates cluster ℓ := by
  simp [aggIndicator_apply]

/-- Hard aggregation indicator is nonnegative. -/
lemma aggIndicator_nonneg (cluster : X → L) (j : X) (ℓ : L) : 0 ≤ aggIndicator cluster j ℓ := by
  classical
  rw [aggIndicator_apply]; split_ifs <;> norm_num

/-- Hard aggregation indicator is bounded above by $1$. -/
lemma aggIndicator_le_one (cluster : X → L) (j : X) (ℓ : L) : aggIndicator cluster j ℓ ≤ 1 := by
  classical
  rw [aggIndicator_apply]; split_ifs <;> norm_num

/-- Hard aggregation indicators form a partition of unity across agents:
$\sum_{m \in L} \phi_{jm} = 1$. -/
@[simp] lemma sum_aggIndicator_eq_one [Fintype L] (cluster : X → L) (j : X) :
    ∑ m : L, aggIndicator cluster j m = 1 := by
  classical
  simp [aggIndicator_apply]

/-- Sum of `aggIndicator cluster j m * f m` over `m ≠ ℓ` equals `if cluster j = ℓ then 0 else
f (cluster j)`. -/
lemma sum_erase_aggIndicator_mul [Fintype L] [DecidableEq L] (cluster : X → L) (j : X) (ℓ : L)
    (f : L → ℝ) :
    ∑ m ∈ Finset.univ.erase ℓ, aggIndicator cluster j m * f m =
      if cluster j = ℓ then 0 else f (cluster j) := by
  by_cases hj : cluster j = ℓ
  · subst hj
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm' : cluster j ≠ m := Ne.symm (Finset.ne_of_mem_erase hm)
    simp [aggIndicator_apply, hm']
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single (cluster j)]
    · simp [aggIndicator_apply]
    · intro m _ hm
      simp [aggIndicator_apply, Ne.symm hm]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

end AggIndicatorAPI

section DisaggregationAPI
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Sum of disaggregation probabilities over agent `ℓ`'s cluster equals $1$. -/
lemma sum_clusterStates_disagg [DecidableEq L] (ℓ : L) :
    ∑ i ∈ clusterStates M.cluster ℓ, M.d ℓ i = 1 := by
  rw [← M.hd_sum ℓ]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_clusterStates_iff] at hi
  exact M.hd_support ℓ i hi

/-- Disaggregation-weighted sum of any function `f : X → ℝ` over `clusterStates M.cluster ℓ`
equals the full sum over `X`. -/
lemma sum_clusterStates_disagg_mul [DecidableEq L] (ℓ : L) (f : X → ℝ) :
    ∑ i ∈ clusterStates M.cluster ℓ, M.d ℓ i * f i = ∑ i : X, M.d ℓ i * f i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_clusterStates_iff] at hi
  rw [M.hd_support ℓ i hi, zero_mul]

/-- Weighted sum of a constant $c$ against disaggregation probabilities equals $c$. -/
lemma sum_disagg_mul_const (ℓ : L) (c : ℝ) : ∑ i : X, M.d ℓ i * c = c := by
  rw [← Finset.sum_mul, M.hd_sum ℓ, one_mul]

/-- Disaggregation-weighted average of any real function `f : X → ℝ` is bounded in absolute value by
its maximum on `clusterStates M.cluster ℓ`. -/
lemma abs_sum_disagg_mul_le [DecidableEq L] (ℓ : L) (f : X → ℝ) {B : ℝ}
    (hB : ∀ i ∈ clusterStates M.cluster ℓ, |f i| ≤ B) :
    |∑ i : X, M.d ℓ i * f i| ≤ B := by
  calc
    |∑ i : X, M.d ℓ i * f i|
      ≤ ∑ i : X, |M.d ℓ i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : X, M.d ℓ i * |f i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (M.hd_nonneg ℓ i)]
    _ ≤ ∑ i : X, M.d ℓ i * B := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : M.cluster i = ℓ
        · exact mul_le_mul_of_nonneg_left (hB i (mem_clusterStates_iff.mpr hi)) (M.hd_nonneg ℓ i)
        · rw [M.hd_support ℓ i hi, zero_mul, zero_mul]
    _ = B := sum_disagg_mul_const M ℓ B

end DisaggregationAPI

/-! ### Global Bellman Operator and Optimal Value Function -/

section GlobalBellman
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- State-action expected discounted cost-to-go
$\sum_{j \in \mathcal{X}} p(i, u, j)\,[g(i, u, j) + \alpha v(j)]$. -/
def globalBellmanActionVal (v : X → ℝ) (i : X) (u : U i) : ℝ :=
  ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α * v j)

/-- Definitional unfolding of `globalBellmanActionVal`. -/
lemma globalBellmanActionVal_def (v : X → ℝ) (i : X) (u : U i) :
    globalBellmanActionVal M v i u =
      ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α * v j) := (rfl)

/-- Shifting `v` by a constant `c` shifts `globalBellmanActionVal` by `M.α * c`. -/
lemma globalBellmanActionVal_add_const (v : X → ℝ) (c : ℝ) (i : X) (u : U i) :
    globalBellmanActionVal M (v + Function.const X c) i u =
      globalBellmanActionVal M v i u + M.α * c := by
  simp only [globalBellmanActionVal, Pi.add_apply, Function.const_apply, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  ring

/-- For `M.α ≥ 0`, `globalBellmanActionVal` is monotone in `v`. -/
lemma globalBellmanActionVal_mono {v w : X → ℝ} (hvw : v ≤ w) (i : X) (u : U i) :
    globalBellmanActionVal M v i u ≤ globalBellmanActionVal M w i u := by
  rw [globalBellmanActionVal_def, globalBellmanActionVal_def]
  have hα := M.hα₀
  gcongr with j
  exact hvw j

/-- Global min-cost discounted Bellman operator
$(T v)(i) = \min_{u \in \mathcal{U}(i)} \sum_{j} p(i, u, j)[g(i, u, j) + \alpha v(j)]$. -/
def globalBellmanOp (v : X → ℝ) : X → ℝ :=
  fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun u ↦ globalBellmanActionVal M v i u

/-- Definitional unfolding of `globalBellmanOp`. -/
lemma globalBellmanOp_def (v : X → ℝ) :
    globalBellmanOp M v =
      fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun u ↦ globalBellmanActionVal M v i u :=
  (rfl)

/-- Pointwise evaluation formula for `globalBellmanOp`. -/
@[simp, grind =] lemma globalBellmanOp_apply (v : X → ℝ) (i : X) :
    globalBellmanOp M v i =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦ globalBellmanActionVal M v i u := (rfl)

/-- `globalBellmanOp` is monotone on `X → ℝ`. -/
theorem globalBellmanOp_mono : Monotone (globalBellmanOp M) :=
  fun _ _ hvw i ↦ Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦
    (Finset.inf'_le _ (Finset.mem_univ u)).trans (globalBellmanActionVal_mono M hvw i u)

/-- Constant-shift equivariance $T(v + c\,\mathbf{1}) = T v + \alpha c\,\mathbf{1}$. -/
theorem globalBellmanOp_add_const (v : X → ℝ) (c : ℝ) :
    globalBellmanOp M (v + Function.const X c) =
      globalBellmanOp M v + Function.const X (M.α * c) := by
  ext i
  apply le_antisymm
  · obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ globalBellmanActionVal M v i u)
    rw [Pi.add_apply, Function.const_apply, globalBellmanOp_apply M v i, hu,
      ← globalBellmanActionVal_add_const]
    exact Finset.inf'_le (fun u ↦ globalBellmanActionVal M (v + Function.const X c) i u)
      (Finset.mem_univ u)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    rw [globalBellmanActionVal_add_const, Pi.add_apply, Function.const_apply,
      globalBellmanOp_apply M v i]
    linarith [Finset.inf'_le (fun u ↦ globalBellmanActionVal M v i u) (Finset.mem_univ u)]

/-- Supremum-norm Lipschitz bound $\|T v - T w\|_\infty \le \alpha \|v - w\|_\infty$. -/
theorem norm_globalBellmanOp_sub_le (v w : X → ℝ) :
    ‖globalBellmanOp M v - globalBellmanOp M w‖ ≤ M.α * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg M.hα₀ (norm_nonneg (v - w)))).mpr fun i ↦ ?_
  have hvw : v ≤ w + Function.const X ‖v - w‖ := fun j ↦ by
    have hn : ‖(v - w) j‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) j
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (v j - w j)]
  have hwv : w ≤ v + Function.const X ‖v - w‖ := fun j ↦ by
    have hn : ‖(v - w) j‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (w j - v j)]
  have hup := globalBellmanOp_mono M hvw i
  have hlo := globalBellmanOp_mono M hwv i
  rw [globalBellmanOp_add_const, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `globalBellmanOp M` is an `M.α`-contraction on `X → ℝ`. -/
theorem contractingWith_globalBellmanOp :
    ContractingWith (⟨M.α, M.hα₀⟩ : ℝ≥0) (globalBellmanOp M) := by
  refine ⟨Subtype.mk_lt_mk.mpr M.hα₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (globalBellmanOp M v) (globalBellmanOp M w) ≤ M.α * dist v w
  simpa only [dist_eq_norm] using norm_globalBellmanOp_sub_le M v w

/-- The unique optimal global value function $J^* : \mathcal{X} \to \mathbb{R}$ solving the Bellman
equation $T J^* = J^*$. -/
def optGlobalValue : X → ℝ :=
  (contractingWith_globalBellmanOp M).fixedPoint (globalBellmanOp M)

/-- Definitional unfolding of `optGlobalValue`. -/
lemma optGlobalValue_def :
    optGlobalValue M = (contractingWith_globalBellmanOp M).fixedPoint (globalBellmanOp M) := (rfl)

/-- Global Bellman optimality identity $T J^* = J^*$. -/
@[simp, grind =] theorem globalBellmanOp_optGlobalValue :
    globalBellmanOp M (optGlobalValue M) = optGlobalValue M :=
  (contractingWith_globalBellmanOp M).fixedPoint_isFixedPt

/-- Uniqueness of `optGlobalValue`: any fixed point of `globalBellmanOp M` equals
`optGlobalValue M`. -/
theorem optGlobalValue_unique {v : X → ℝ} (hv : globalBellmanOp M v = v) :
    v = optGlobalValue M :=
  (contractingWith_globalBellmanOp M).fixedPoint_unique hv

/-- When all states share a common finite nonempty action space `A`, `optGlobalValue` equals the
negation of `ProbabilityTheory.optValue` for expected stage reward
$r(i, a) = -\sum_{j} p(i, a, j)\,g(i, a, j)$. -/
theorem optGlobalValue_eq_neg_optValue {A : Type*} [Fintype A] [Nonempty A]
    (M : MultiAgentMDP X L (fun _ ↦ A)) :
    optGlobalValue M =
      -ProbabilityTheory.optValue M.P (fun i a ↦ -∑ j : X, (M.P i a j).toReal * M.g i a j)
        M.hα₀ M.hα₁ := by
  symm
  refine optGlobalValue_unique M ?_
  ext i
  have hfp := congr_fun (ProbabilityTheory.optBellmanOp_optValue M.P
    (fun i a ↦ -∑ j : X, (M.P i a j).toReal * M.g i a j) M.hα₀ M.hα₁) i
  rw [Pi.neg_apply, ← hfp, ProbabilityTheory.optBellmanOp_apply, globalBellmanOp_apply]
  have hact : ∀ a : A, globalBellmanActionVal M (-ProbabilityTheory.optValue M.P
      (fun i a ↦ -∑ j : X, (M.P i a j).toReal * M.g i a j) M.hα₀ M.hα₁) i a =
      -ProbabilityTheory.bellmanActionVal M.P
        (fun i a ↦ -∑ j : X, (M.P i a j).toReal * M.g i a j) M.α
        (ProbabilityTheory.optValue M.P (fun i a ↦ -∑ j : X, (M.P i a j).toReal * M.g i a j)
          M.hα₀ M.hα₁) i a := by
    intro a
    simp only [ProbabilityTheory.bellmanActionVal_def, Pi.neg_apply, globalBellmanActionVal_def,
      mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp_rw [mul_left_comm _ M.α]
    ring
  apply le_antisymm
  · refine le_neg.mpr (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
    rw [← neg_le_neg_iff, neg_neg, ← hact a]
    exact Finset.inf'_le (fun b ↦ globalBellmanActionVal M (-ProbabilityTheory.optValue M.P
      (fun i a ↦ -∑ j : X, (M.P i a j).toReal * M.g i a j) M.hα₀ M.hα₁) i b)
      (Finset.mem_univ a)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [hact a, neg_le_neg_iff]
    exact Finset.le_sup' _ (Finset.mem_univ a)

end GlobalBellman

/-! ### Agent-Level Bellman Evaluation -/

section LocalBellman
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Agent `ℓ`'s local state-action Bellman evaluation using `v : X → ℝ` on $I_\ell$ and
`r_ℓ : L → ℝ` on remote clusters $I_m$ ($m \neq \ell$). -/
def localBellmanActionVal (ℓ : L) (v : X → ℝ) (r_ℓ : L → ℝ) (i : X) (u : U i) : ℝ :=
  ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
    (aggIndicator M.cluster j ℓ * v j +
      ∑ m ∈ Finset.univ.erase ℓ, aggIndicator M.cluster j m * r_ℓ m))

/-- Definitional unfolding of `localBellmanActionVal`. -/
lemma localBellmanActionVal_def (ℓ : L) (v : X → ℝ) (r_ℓ : L → ℝ) (i : X) (u : U i) :
    localBellmanActionVal M ℓ v r_ℓ i u =
      ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
        (aggIndicator M.cluster j ℓ * v j +
          ∑ m ∈ Finset.univ.erase ℓ, aggIndicator M.cluster j m * r_ℓ m)) := (rfl)

/-- Simplified cluster-branch formula for `localBellmanActionVal`. -/
@[simp, grind =] lemma localBellmanActionVal_eq_ite (ℓ : L) (v : X → ℝ) (r_ℓ : L → ℝ) (i : X)
    (u : U i) :
    localBellmanActionVal M ℓ v r_ℓ i u =
      ∑ j : X, (M.P i u j).toReal *
        (M.g i u j + M.α * if M.cluster j = ℓ then v j else r_ℓ (M.cluster j)) := by
  rw [localBellmanActionVal_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_erase_aggIndicator_mul, aggIndicator_apply]
  by_cases hj : M.cluster j = ℓ <;> simp [hj]

/-- Synchronous agent-`ℓ` Bellman operator at state `i`, minimizing `localBellmanActionVal` over
$u \in \mathcal{U}(i)$. -/
def syncLocalBellmanOp (ℓ : L) (v : X → ℝ) (r_ℓ : L → ℝ) (i : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun u ↦ localBellmanActionVal M ℓ v r_ℓ i u

/-- Definitional unfolding of `syncLocalBellmanOp`. -/
lemma syncLocalBellmanOp_def (ℓ : L) (v : X → ℝ) (r_ℓ : L → ℝ) (i : X) :
    syncLocalBellmanOp M ℓ v r_ℓ i =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦ localBellmanActionVal M ℓ v r_ℓ i u := (rfl)

/-- Pointwise evaluation formula for `syncLocalBellmanOp`. -/
@[simp, grind =] lemma syncLocalBellmanOp_apply (ℓ : L) (v : X → ℝ) (r_ℓ : L → ℝ) (i : X) :
    syncLocalBellmanOp M ℓ v r_ℓ i =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦ localBellmanActionVal M ℓ v r_ℓ i u := (rfl)

end LocalBellman

end Papers.arxiv_2303_10675
