module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, "State
   Aggregation for Distributed Value Iteration in Dynamic Programming", arXiv:2303.10675 (v1),
   https://arxiv.org/abs/2303.10675v1, DOI: https://doi.org/10.1109/LCSYS.2023.3285655. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10675.Algorithm

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Consensus and Value Convergence of Distributed Value Iteration

Proof of Theorem 1 and linear convergence rate for the distributed
value iteration algorithm of Vertovec and Margellos (`arXiv:2303.10675v1`), together with full
asymptotic convergence and geometric rate bounds for the repaired threshold-gated Algorithm 1
(`thresholdDistVIRun`). Under periodic network connectivity (`PeriodicConnectivity B E`), the joint
supremum-norm deviation from the aggregated fixed point $(V^*, \bar{r})$ is nonexpansive at every
step and contracts by at least $\alpha \in [0, 1)$ over every window of $B + 1$ iterations, yielding
geometric convergence to consensus $\bar{r}$ and local limiting values $V_\ell^*(i) = V^*(i)$ on
$I_\ell$.

## Main declarations

- `Papers.arxiv_2303_10675.WithinRadius`, `Papers.arxiv_2303_10675.jointError`: joint
  $\ell^\infty$ deviation of $(V, r)$ from $(V^*, \bar{r})$ across all agent clusters and
  inter-agent aggregate tables.
- `Papers.arxiv_2303_10675.abs_gaussSeidelUpdate_sub_aggFixedValue_le`: single-step contraction
  of the in-place Gauss-Seidel sweep `gaussSeidelUpdate` around $V^*$.
- `Papers.arxiv_2303_10675.jointError_add_window_le`,
  `Papers.arxiv_2303_10675.jointError_distVIRun_le`: $(B + 1)$-step contraction by factor
  $\alpha$ and explicit geometric rate $\alpha^{\lfloor k / (B + 1) \rfloor}$ under
  `PeriodicConnectivity B E`.
- `Papers.arxiv_2303_10675.consensus_and_value_convergence`,
  `Papers.arxiv_2303_10675.consensus_convergence`,
  `Papers.arxiv_2303_10675.consensus_norm_convergence`,
  `Papers.arxiv_2303_10675.localValue_convergence`: Theorem 1,
  establishing asymptotic consensus $\lim_{k \to \infty} r_\ell^k = \bar{r}$, norm convergence
  $\lim_{k \to \infty} \|r_\ell^k - \bar{r}\| = 0$, and value convergence
  $\lim_{k \to \infty} V_\ell^k(i) = V^*(i)$ for all $\ell \in L$ and $i \in I_\ell$.
- `Papers.arxiv_2303_10675.threshold_broadcast_subseq_converges`: convergence of any
  threshold-filtered broadcast subsequence $\{r_{\ell,\ell}^{\varphi(n)}\}_{n \ge 0}$ to
  $\bar{r}_\ell$.
- `Papers.arxiv_2303_10675.localValue_convergence_all`,
  `Papers.arxiv_2303_10675.distVIRun_stopping_criterion`: convergence of $V_\ell^k(i)$ across
  all $i \in \mathcal{X}$ when sweep orders are supported on $I_\ell$, and finite-time attainment
  of Algorithm 1's stopping criterion $\|r_\ell^{k+1} - r_\ell^k\| \le \mathrm{tolerance}$.
- `Papers.arxiv_2303_10675.threshold_jointError_distVIRun_le`,
  `Papers.arxiv_2303_10675.threshold_consensus_and_value_convergence`,
  `Papers.arxiv_2303_10675.threshold_consensus_convergence`,
  `Papers.arxiv_2303_10675.threshold_consensus_norm_convergence`,
  `Papers.arxiv_2303_10675.threshold_localValue_convergence`,
  `Papers.arxiv_2303_10675.threshold_localValue_convergence_all`,
  `Papers.arxiv_2303_10675.thresholdDistVIRun_stopping_criterion`: geometric error rate
  $\alpha^{\lfloor k / (2B + 1) \rfloor}$, full consensus/value convergence, and finite-time
  stopping criterion attainment for the repaired threshold-gated Algorithm 1 (`thresholdDistVIRun`).

## Source correspondence

Corresponds to `main.tex`:
- Algorithm 1 stopping criterion (`main.tex:172`):
  `distVIRun_stopping_criterion`, `thresholdDistVIRun_stopping_criterion`.
- Theorem 1 (`\label{thm:consensus}`, `main.tex:196-201`):
  `consensus_and_value_convergence`, `consensus_convergence`, `consensus_norm_convergence`,
  `localValue_convergence`, `localValue_convergence_all`.
- Subsequence threshold observation (`main.tex:206-207`):
  `threshold_broadcast_subseq_converges`.
- Linear convergence rate remark (`main.tex:283`):
  `jointError_add_window_le`, `jointError_distVIRun_le`.
- Repaired threshold-gated Algorithm 1 convergence (`main.tex:136`, `main.tex:196-201`):
  `threshold_jointError_distVIRun_le`, `threshold_consensus_and_value_convergence`,
  `threshold_consensus_convergence`, `threshold_consensus_norm_convergence`,
  `threshold_localValue_convergence`, `threshold_localValue_convergence_all`.

## Formalization notes

None in this module; see `Papers/arxiv_2303_10675/README.md` (`## Formalization Notes`) for
formalization notes and the threshold-rule repair on the compiled source.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_10675

open scoped BigOperators ENNReal NNReal Topology
open Filter

/-! ### Single-Step Local Bellman and Gauss-Seidel Contraction -/

section SyncContraction
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Single-state synchronous local Bellman update contracts the deviation from `aggFixedValue M` by
at most `M.α * R` whenever local values on $I_\ell$ and remote estimates $r_{\ell,m}$ ($m \neq
\ell$) lie within radius $R \ge 0$ of $(V^*, \bar{r})$. -/
lemma abs_syncLocalBellmanOp_sub_aggFixedValue_le {ℓ : L} {v : X → ℝ} {r_ℓ : L → ℝ} {R : ℝ}
    (hv : ∀ j ∈ clusterStates M.cluster ℓ, |v j - aggFixedValue M j| ≤ R)
    (hr : ∀ m : L, m ≠ ℓ → |r_ℓ m - aggFixedConsensus M m| ≤ R)
    {i : X} (hi : i ∈ clusterStates M.cluster ℓ) :
    |syncLocalBellmanOp M ℓ v r_ℓ i - aggFixedValue M i| ≤ M.α * R := by
  rw [← syncLocalBellmanOp_aggFixedValue M hi, syncLocalBellmanOp_apply, syncLocalBellmanOp_apply]
  have hact : ∀ u : U i,
      |localBellmanActionVal M ℓ v r_ℓ i u -
        localBellmanActionVal M ℓ (aggFixedValue M) (aggFixedConsensus M) i u| ≤ M.α * R := by
    intro u
    simp only [localBellmanActionVal_eq_ite]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ j : X, ((M.P i u j).toReal *
            (M.g i u j + M.α * if M.cluster j = ℓ then v j else r_ℓ (M.cluster j)) -
          (M.P i u j).toReal *
            (M.g i u j + M.α * if M.cluster j = ℓ then aggFixedValue M j
              else aggFixedConsensus M (M.cluster j)))|
        ≤ ∑ j : X, |(M.P i u j).toReal *
            (M.g i u j + M.α * if M.cluster j = ℓ then v j else r_ℓ (M.cluster j)) -
          (M.P i u j).toReal *
            (M.g i u j + M.α * if M.cluster j = ℓ then aggFixedValue M j
              else aggFixedConsensus M (M.cluster j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : X, (M.P i u j).toReal * (M.α * R) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdiff : (M.P i u j).toReal *
              (M.g i u j + M.α * if M.cluster j = ℓ then v j else r_ℓ (M.cluster j)) -
            (M.P i u j).toReal *
              (M.g i u j + M.α * if M.cluster j = ℓ then aggFixedValue M j
                else aggFixedConsensus M (M.cluster j)) =
            (M.P i u j).toReal * M.α *
              ((if M.cluster j = ℓ then v j else r_ℓ (M.cluster j)) -
               (if M.cluster j = ℓ then aggFixedValue M j
                else aggFixedConsensus M (M.cluster j))) := by ring
          rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg M.hα₀), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine mul_le_mul_of_nonneg_left ?_ M.hα₀
          by_cases hj : M.cluster j = ℓ
          · simp only [hj, ↓reduceIte]
            exact hv j (mem_clusterStates_iff.mpr hj)
          · simp only [hj, ↓reduceIte]
            exact hr (M.cluster j) hj
      _ = M.α * R := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ localBellmanActionVal M ℓ v r_ℓ i u)
    rw [hu]
    have hu' := (abs_le.mp (hact u)).1
    have hle := Finset.inf'_le
      (f := fun u' : U i ↦ localBellmanActionVal M ℓ (aggFixedValue M) (aggFixedConsensus M) i u')
      (Finset.mem_univ u)
    linarith
  · rw [tsub_le_iff_right]
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ localBellmanActionVal M ℓ (aggFixedValue M) (aggFixedConsensus M) i u)
    rw [hu]
    have hu' := (abs_le.mp (hact u)).2
    have hle := Finset.inf'_le
      (fun u' ↦ localBellmanActionVal M ℓ v r_ℓ i u') (Finset.mem_univ u)
    linarith

end SyncContraction

section GaussSeidelContraction
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

private lemma gaussSeidelUpdate_invariant_and_contract {ℓ : L} {order : List X}
    (hnodup : order.Nodup) {v : X → ℝ} {r_ℓ : L → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ j ∈ clusterStates M.cluster ℓ, |v j - aggFixedValue M j| ≤ R)
    (hr : ∀ m : L, m ≠ ℓ → |r_ℓ m - aggFixedConsensus M m| ≤ R) :
    (∀ j ∈ clusterStates M.cluster ℓ,
      |gaussSeidelUpdate M ℓ order v r_ℓ j - aggFixedValue M j| ≤ R) ∧
    (∀ j ∈ clusterStates M.cluster ℓ, j ∈ order →
      |gaussSeidelUpdate M ℓ order v r_ℓ j - aggFixedValue M j| ≤ M.α * R) := by
  induction order generalizing v with
  | nil =>
    simp only [gaussSeidelUpdate_nil]
    exact ⟨hv, fun _ _ hj ↦ absurd hj List.not_mem_nil⟩
  | cons i rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hi_notMem, hrest_nodup⟩ := hnodup
    set v' := Function.update v i (syncLocalBellmanOp M ℓ v r_ℓ i)
    have hv' : ∀ j ∈ clusterStates M.cluster ℓ, |v' j - aggFixedValue M j| ≤ R := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [v', Function.update_self]
        exact (abs_syncLocalBellmanOp_sub_aggFixedValue_le M hv hr hj).trans
          (mul_le_of_le_one_left hR M.hα₁.le)
      · simp only [v', Function.update_of_ne hji]
        exact hv j hj
    obtain ⟨ih_inv, ih_con⟩ := ih hrest_nodup hv'
    simp only [gaussSeidelUpdate_cons]
    refine ⟨ih_inv, fun j hj hjmem ↦ ?_⟩
    rcases List.mem_cons.mp hjmem with rfl | hjrest
    · rw [gaussSeidelUpdate_apply_of_notMem M ℓ v' r_ℓ hi_notMem]
      simp only [v', Function.update_self]
      exact abs_syncLocalBellmanOp_sub_aggFixedValue_le M hv hr hj
    · exact ih_con j hj hjrest

/-- In-place Gauss-Seidel sweep `gaussSeidelUpdate M ℓ order` contracts the error on agent `ℓ`'s
cluster $I_\ell$ by at least `M.α` whenever `order` is duplicate-free and covers $I_\ell$. -/
theorem abs_gaussSeidelUpdate_sub_aggFixedValue_le {ℓ : L} {order : List X}
    (hnodup : order.Nodup) (hcover : ∀ i ∈ clusterStates M.cluster ℓ, i ∈ order)
    {v : X → ℝ} {r_ℓ : L → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ j ∈ clusterStates M.cluster ℓ, |v j - aggFixedValue M j| ≤ R)
    (hr : ∀ m : L, m ≠ ℓ → |r_ℓ m - aggFixedConsensus M m| ≤ R)
    {i : X} (hi : i ∈ clusterStates M.cluster ℓ) :
    |gaussSeidelUpdate M ℓ order v r_ℓ i - aggFixedValue M i| ≤ M.α * R :=
  (gaussSeidelUpdate_invariant_and_contract M hnodup hR hv hr).2 i hi (hcover i hi)

end GaussSeidelContraction

/-! ### Joint Radius Invariance and Multi-Step Window Contraction -/

section WindowContraction
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Joint $\ell^\infty$ radius predicate asserting that every local value entry $V_\ell(i)$ ($i \in
I_\ell$) and every inter-agent aggregate entry $r_{\ell,m}$ lies within $R \ge 0$ of
$(V^*(i), \bar{r}_m)$. -/
def WithinRadius (R : ℝ) (s : DistVIState X L) : Prop :=
  0 ≤ R ∧
    (∀ (ℓ : L) (i : X), i ∈ clusterStates M.cluster ℓ → |s.V ℓ i - aggFixedValue M i| ≤ R) ∧
    (∀ (ℓ m : L), |s.r ℓ m - aggFixedConsensus M m| ≤ R)

/-- Nonexpansiveness of `WithinRadius`: a single step of `distVIStep` preserves any radius $R \ge
0$ whenever every agent's sweep order is duplicate-free and covers its cluster. -/
lemma withinRadius_distVIStep {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    (comm : ℕ → Set (L × L)) (k : ℕ) {s : DistVIState X L} {R : ℝ}
    (hs : WithinRadius M R s) :
    WithinRadius M R (distVIStep M orders comm k s) := by
  obtain ⟨hR, hV, hr⟩ := hs
  have hV_con : ∀ (ℓ : L) (i : X), i ∈ clusterStates M.cluster ℓ →
      |(distVIStep M orders comm k s).V ℓ i - aggFixedValue M i| ≤ M.α * R := by
    intro ℓ i hi
    rw [distVIStep_V]
    exact abs_gaussSeidelUpdate_sub_aggFixedValue_le M (hnodup ℓ) (hcover ℓ) hR (hV ℓ)
      (fun m _ ↦ hr ℓ m) hi
  have hrSelf_con : ∀ ℓ : L,
      |(distVIStep M orders comm k s).r ℓ ℓ - aggFixedConsensus M ℓ| ≤ M.α * R := by
    intro ℓ
    rw [distVIStep_r_self, aggFixedConsensus_def, ← Finset.sum_sub_distrib]
    have hrew : ∑ j : X, (M.d ℓ j * (distVIStep M orders comm k s).V ℓ j -
        M.d ℓ j * aggFixedValue M j) =
        ∑ j : X, M.d ℓ j * ((distVIStep M orders comm k s).V ℓ j - aggFixedValue M j) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact abs_sum_disagg_mul_le M ℓ _ fun j hj ↦ hV_con ℓ j hj
  refine ⟨hR, fun ℓ i hi ↦ (hV_con ℓ i hi).trans (mul_le_of_le_one_left hR M.hα₁.le), ?_⟩
  intro ℓ m
  by_cases hmℓ : m = ℓ
  · subst hmℓ
    exact (hrSelf_con m).trans (mul_le_of_le_one_left hR M.hα₁.le)
  · rw [distVIStep_r_of_ne M orders comm k s hmℓ]
    classical
    split_ifs
    · exact (hrSelf_con m).trans (mul_le_of_le_one_left hR M.hα₁.le)
    · exact hr ℓ m

/-- Multi-step nonexpansiveness along `distVIRun`: if `WithinRadius M R (run k)`, then
`WithinRadius M R (run (k + d))` for all $d \ge 0$. -/
lemma withinRadius_distVIRun_add {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    (comm : ℕ → Set (L × L)) (s₀ : DistVIState X L) (k : ℕ) {R : ℝ}
    (hk : WithinRadius M R (distVIRun M orders comm s₀ k)) (d : ℕ) :
    WithinRadius M R (distVIRun M orders comm s₀ (k + d)) := by
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc, distVIRun_succ]
    exact withinRadius_distVIStep M hnodup hcover comm (k + d) ih

/-- Over any window of $B + 1$ iterations starting at $k$, `PeriodicConnectivity B E` contracts the
joint radius from $R$ to $\alpha R$. -/
theorem withinRadius_distVIRun_add_window {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (k : ℕ) {R : ℝ}
    (hk : WithinRadius M R (distVIRun M orders E s₀ k)) :
    WithinRadius M (M.α * R) (distVIRun M orders E s₀ (k + B + 1)) := by
  have hR : 0 ≤ R := hk.1
  have hαR : 0 ≤ M.α * R := mul_nonneg M.hα₀ hR
  have hstep_V : ∀ (t : ℕ) (ℓ : L) (i : X), i ∈ clusterStates M.cluster ℓ →
      |(distVIRun M orders E s₀ (k + t + 1)).V ℓ i - aggFixedValue M i| ≤ M.α * R := by
    intro t ℓ i hi
    have hkt := withinRadius_distVIRun_add M hnodup hcover E s₀ k hk t
    rw [distVIRun_succ, distVIStep_V]
    exact abs_gaussSeidelUpdate_sub_aggFixedValue_le M (hnodup ℓ) (hcover ℓ) hkt.1 (hkt.2.1 ℓ)
      (fun m _ ↦ hkt.2.2 ℓ m) hi
  have hstep_rSelf : ∀ (t : ℕ) (m : L),
      |(distVIRun M orders E s₀ (k + t + 1)).r m m - aggFixedConsensus M m| ≤ M.α * R := by
    intro t m
    have hr_eq : (distVIRun M orders E s₀ (k + t + 1)).r m m =
        ∑ j : X, M.d m j * (distVIRun M orders E s₀ (k + t + 1)).V m j := by
      rw [distVIRun_succ, distVIStep_r_self, ← distVIRun_succ]
    rw [hr_eq, aggFixedConsensus_def, ← Finset.sum_sub_distrib]
    have hrew : ∑ j : X, (M.d m j * (distVIRun M orders E s₀ (k + t + 1)).V m j -
        M.d m j * aggFixedValue M j) =
        ∑ j : X, M.d m j * ((distVIRun M orders E s₀ (k + t + 1)).V m j - aggFixedValue M j) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact abs_sum_disagg_mul_le M m _ fun j hj ↦ hstep_V t m j hj
  refine ⟨hαR, hstep_V B, ?_⟩
  intro ℓ m
  by_cases hmℓ : m = ℓ
  · subst hmℓ
    exact hstep_rSelf B m
  · obtain ⟨t, htIcc, hEdge⟩ := periodicConnectivity_iff.mp hconn k m ℓ hmℓ
    rw [Finset.mem_Icc] at htIcc
    obtain ⟨hkt_le, htkB_le⟩ := htIcc
    set d₀ := t - k
    have ht_eq : k + d₀ = t := Nat.add_sub_of_le hkt_le
    have hBase : |(distVIRun M orders E s₀ (t + 1)).r ℓ m - aggFixedConsensus M m| ≤ M.α * R := by
      rw [distVIRun_succ, distVIStep_r_of_ne M orders E t _ hmℓ]
      classical
      split_ifs
      rw [← distVIRun_succ, ← ht_eq]
      exact hstep_rSelf d₀ m
    have hProp : ∀ s : ℕ,
        |(distVIRun M orders E s₀ (t + 1 + s)).r ℓ m - aggFixedConsensus M m| ≤ M.α * R := by
      intro s
      induction s with
      | zero => simpa using hBase
      | succ s ih =>
        rw [← Nat.add_assoc, distVIRun_succ, distVIStep_r_of_ne M orders E (t + 1 + s) _ hmℓ]
        classical
        split_ifs
        · rw [← distVIRun_succ]
          have hshift : t + 1 + s + 1 = k + (d₀ + s + 1) + 1 := by omega
          rw [hshift]
          exact hstep_rSelf (d₀ + s + 1) m
        · exact ih
    have hFinal : t + 1 + (k + B - t) = k + B + 1 := by omega
    rw [← hFinal]
    exact hProp (k + B - t)

/-- Joint $\ell^\infty$ error norm between `s : DistVIState X L` and the aggregated fixed point
$(V^*, \bar{r})$. -/
def jointError [Nonempty L] (s : DistVIState X L) : ℝ :=
  have : Nonempty X := by
    obtain ⟨ℓ₀⟩ := ‹Nonempty L›
    obtain ⟨i₀, _⟩ := M.hcluster ℓ₀
    exact ⟨i₀⟩
  max
    (Finset.univ.sup' Finset.univ_nonempty fun p : L × X ↦
      if p.2 ∈ clusterStates M.cluster p.1 then |s.V p.1 p.2 - aggFixedValue M p.2| else 0)
    (Finset.univ.sup' Finset.univ_nonempty fun p : L × L ↦
      |s.r p.1 p.2 - aggFixedConsensus M p.2|)

/-- `jointError M s` is nonnegative. -/
lemma jointError_nonneg [Nonempty L] (s : DistVIState X L) : 0 ≤ jointError M s := by
  obtain ⟨ℓ₀⟩ := ‹Nonempty L›
  exact le_max_of_le_right ((abs_nonneg _).trans
    (Finset.le_sup' (fun p : L × L ↦ |s.r p.1 p.2 - aggFixedConsensus M p.2|)
      (Finset.mem_univ (ℓ₀, ℓ₀))))

/-- `s` satisfies `WithinRadius M (jointError M s) s`. -/
lemma withinRadius_jointError [Nonempty L] (s : DistVIState X L) :
    WithinRadius M (jointError M s) s := by
  refine ⟨jointError_nonneg M s, fun ℓ i hi ↦ ?_, fun ℓ m ↦ ?_⟩
  · refine le_max_of_le_left ?_
    have hle := Finset.le_sup'
      (fun p : L × X ↦ if p.2 ∈ clusterStates M.cluster p.1
        then |s.V p.1 p.2 - aggFixedValue M p.2| else 0)
      (Finset.mem_univ (ℓ, i))
    simp only [hi, ↓reduceIte] at hle
    exact hle
  · refine le_max_of_le_right ?_
    exact Finset.le_sup' (fun p : L × L ↦ |s.r p.1 p.2 - aggFixedConsensus M p.2|)
      (Finset.mem_univ (ℓ, m))

/-- Any `WithinRadius M R s` upper-bounds `jointError M s` by `R`. -/
lemma jointError_le_of_withinRadius [Nonempty L] {R : ℝ} {s : DistVIState X L}
    (hs : WithinRadius M R s) : jointError M s ≤ R := by
  have : Nonempty X := by
    obtain ⟨ℓ₀⟩ := ‹Nonempty L›
    obtain ⟨i₀, _⟩ := M.hcluster ℓ₀
    exact ⟨i₀⟩
  obtain ⟨hR, hV, hr⟩ := hs
  refine max_le (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ hr p.1 p.2)
  split_ifs with hp
  · exact hV p.1 p.2 hp
  · exact hR

/-- Single $(B + 1)$-step window contraction of `jointError` along `distVIRun`:
$\mathrm{jointError}(V^{k + B + 1}, r^{k + B + 1}) \le \alpha\,\mathrm{jointError}(V^k, r^k)$. -/
theorem jointError_add_window_le [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (k : ℕ) :
    jointError M (distVIRun M orders E s₀ (k + B + 1)) ≤
      M.α * jointError M (distVIRun M orders E s₀ k) :=
  jointError_le_of_withinRadius M
    (withinRadius_distVIRun_add_window M hnodup hcover hconn s₀ k
      (withinRadius_jointError M _))

/-- Explicit geometric error bound
$\mathrm{jointError}(V^k, r^k) \le \alpha^{\lfloor k / (B + 1) \rfloor}\,\mathrm{jointError}(V^0,
r^0)$ for all iterations $k \ge 0$. -/
theorem jointError_distVIRun_le [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (k : ℕ) :
    jointError M (distVIRun M orders E s₀ k) ≤ M.α ^ (k / (B + 1)) * jointError M s₀ := by
  have hblocks : ∀ q : ℕ,
      WithinRadius M (M.α ^ q * jointError M s₀) (distVIRun M orders E s₀ (q * (B + 1))) := by
    intro q
    induction q with
    | zero => simpa using withinRadius_jointError M s₀
    | succ q ih =>
      have hstep := withinRadius_distVIRun_add_window M hnodup hcover hconn s₀ (q * (B + 1)) ih
      have hidx : q * (B + 1) + B + 1 = (q + 1) * (B + 1) := by ring
      rw [hidx] at hstep
      simpa [pow_succ', mul_assoc] using hstep
  have hrem : k = (k / (B + 1)) * (B + 1) + k % (B + 1) := (Nat.div_add_mod' k (B + 1)).symm
  conv_lhs => rw [hrem]
  exact jointError_le_of_withinRadius M
    (withinRadius_distVIRun_add M hnodup hcover E s₀ ((k / (B + 1)) * (B + 1))
      (hblocks (k / (B + 1))) (k % (B + 1)))

end WindowContraction

/-! ### Main Theorem 1: Asymptotic Consensus and Local Value Convergence -/

section ConsensusTheorem
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- **Theorem 1 — Consensus of Aggregate Vectors**:
Under Assumption 1 (`PeriodicConnectivity B E`), for every agent $\ell \in L$ and every
initialization $s_0$, the sequence of local aggregate vectors $\{r_\ell^k\}_{k \ge 0}$ generated
by Algorithm 1 converges asymptotically to the common consensus vector $\bar{r} =
\mathrm{aggFixedConsensus}(M)$. -/
theorem consensus_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (ℓ : L) :
    Tendsto (fun k ↦ (distVIRun M orders E s₀ k).r ℓ) atTop (𝓝 (aggFixedConsensus M)) := by
  rw [tendsto_pi_nhds]
  intro m
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdiv : Tendsto (fun k : ℕ ↦ k / (B + 1)) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.succ_ne_zero B)
  have hpow : Tendsto (fun k : ℕ ↦ M.α ^ (k / (B + 1)) * jointError M s₀) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ M.α ^ n * jointError M s₀) atTop (𝓝 (0 * jointError M s₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.hα₀ M.hα₁).mul_const _
    rw [zero_mul] at h0
    exact h0.comp hdiv
  filter_upwards [(Metric.tendsto_nhds.mp hpow) ε hε] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (pow_nonneg M.hα₀ _) (jointError_nonneg M s₀))] at hk
  rw [Real.dist_eq]
  have hbound : |(distVIRun M orders E s₀ k).r ℓ m - aggFixedConsensus M m| ≤
      jointError M (distVIRun M orders E s₀ k) :=
    (withinRadius_jointError M _).2.2 ℓ m
  exact hbound.trans_lt ((jointError_distVIRun_le M hnodup hcover hconn s₀ k).trans_lt hk)

/-- Norm-convergence form of **Theorem 1 (`\label{thm:consensus}`, `main.tex:197`)**:
$\lim_{k \to \infty} \|r_\ell^k - \bar{r}\| = 0$ for every agent $\ell \in L$. -/
theorem consensus_norm_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (ℓ : L) :
    Tendsto (fun k ↦ ‖(distVIRun M orders E s₀ k).r ℓ - aggFixedConsensus M‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (consensus_convergence M hnodup hcover hconn s₀ ℓ)

/-- **Theorem 1 — Convergence of Local Value Functions**:
Under Assumption 1 (`PeriodicConnectivity B E`), for every agent $\ell \in L$ and every state
$i \in I_\ell$, the sequence $\{V_\ell^k(i)\}_{k \ge 0}$ generated by Algorithm 1 converges
asymptotically to $V^*(i) = \mathrm{aggFixedValue}(M)(i)$. -/
theorem localValue_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (ℓ : L) {i : X} (hi : i ∈ clusterStates M.cluster ℓ) :
    Tendsto (fun k ↦ (distVIRun M orders E s₀ k).V ℓ i) atTop (𝓝 (aggFixedValue M i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdiv : Tendsto (fun k : ℕ ↦ k / (B + 1)) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.succ_ne_zero B)
  have hpow : Tendsto (fun k : ℕ ↦ M.α ^ (k / (B + 1)) * jointError M s₀) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ M.α ^ n * jointError M s₀) atTop (𝓝 (0 * jointError M s₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.hα₀ M.hα₁).mul_const _
    rw [zero_mul] at h0
    exact h0.comp hdiv
  filter_upwards [(Metric.tendsto_nhds.mp hpow) ε hε] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (pow_nonneg M.hα₀ _) (jointError_nonneg M s₀))] at hk
  rw [Real.dist_eq]
  have hbound : |(distVIRun M orders E s₀ k).V ℓ i - aggFixedValue M i| ≤
      jointError M (distVIRun M orders E s₀ k) :=
    (withinRadius_jointError M _).2.1 ℓ i hi
  exact hbound.trans_lt ((jointError_distVIRun_le M hnodup hcover hconn s₀ k).trans_lt hk)

/-- Combined statement of **Theorem 1**: under `PeriodicConnectivity B E`,
both the aggregate estimates $r_\ell^k \to \bar{r}$ and the local value functions
$V_\ell^k(i) \to V^*(i)$ ($i \in I_\ell$) converge asymptotically for all agents $\ell \in L$. -/
theorem consensus_and_value_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) :
    (∀ ℓ : L, Tendsto (fun k ↦ (distVIRun M orders E s₀ k).r ℓ) atTop
      (𝓝 (aggFixedConsensus M))) ∧
    (∀ (ℓ : L) (i : X), i ∈ clusterStates M.cluster ℓ →
      Tendsto (fun k ↦ (distVIRun M orders E s₀ k).V ℓ i) atTop (𝓝 (aggFixedValue M i))) :=
  ⟨fun ℓ ↦ consensus_convergence M hnodup hcover hconn s₀ ℓ,
   fun ℓ _ hi ↦ localValue_convergence M hnodup hcover hconn s₀ ℓ hi⟩

/-- **Theorem 1 (`\label{thm:consensus}`, `main.tex:198`) — All-State Local Value Convergence**:
When agent `ℓ`'s sweep order `orders ℓ` only modifies states inside its own cluster $I_\ell$
(as holds for `defaultClusterOrder M ℓ`), `(distVIRun M orders E s₀ k).V ℓ i` converges for
every state $i \in \mathcal{X}$: to $V^*(i)$ on $I_\ell$, and constantly to $s_0.V\ \ell\ i$
outside $I_\ell$. -/
theorem localValue_convergence_all [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    (hsub : ∀ ℓ, ∀ i ∈ orders ℓ, i ∈ clusterStates M.cluster ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (ℓ : L) (i : X) :
    Tendsto (fun k ↦ (distVIRun M orders E s₀ k).V ℓ i) atTop
      (𝓝 (if i ∈ clusterStates M.cluster ℓ then aggFixedValue M i else s₀.V ℓ i)) := by
  by_cases hi : i ∈ clusterStates M.cluster ℓ
  · simp only [hi, ↓reduceIte]
    exact localValue_convergence M hnodup hcover hconn s₀ ℓ hi
  · simp only [hi, ↓reduceIte]
    have hnotMem : i ∉ orders ℓ := fun hmem ↦ hi (hsub ℓ i hmem)
    have hconst : ∀ k : ℕ, (distVIRun M orders E s₀ k).V ℓ i = s₀.V ℓ i := by
      intro k
      induction k with
      | zero => rw [distVIRun_zero]
      | succ k ih =>
        rw [distVIRun_succ, distVIStep_V,
          gaussSeidelUpdate_apply_of_notMem M ℓ _ _ hnotMem, ih]
    simp_rw [hconst]
    exact tendsto_const_nhds

/-- **Algorithm 1 Stopping Criterion (`main.tex:172`)**: for every positive tolerance
$\mathrm{tolerance} > 0$, there exists an iteration $k \in \mathbb{N}$ at which
$\|r_\ell^{k+1} - r_\ell^k\| \le \mathrm{tolerance}$ simultaneously for all agents $\ell \in L$. -/
theorem distVIRun_stopping_criterion [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) {tolerance : ℝ} (htol : 0 < tolerance) :
    ∃ k : ℕ, ∀ ℓ : L,
      ‖(distVIRun M orders E s₀ (k + 1)).r ℓ - (distVIRun M orders E s₀ k).r ℓ‖ ≤ tolerance := by
  have hconv : ∀ ℓ : L,
      Tendsto (fun k ↦ ‖(distVIRun M orders E s₀ (k + 1)).r ℓ - (distVIRun M orders E s₀ k).r ℓ‖)
        atTop (𝓝 0) := by
    intro ℓ
    have h1 := (consensus_convergence M hnodup hcover hconn s₀ ℓ).comp (tendsto_add_atTop_nat 1)
    have h2 := consensus_convergence M hnodup hcover hconn s₀ ℓ
    have hsub : Tendsto
        (fun k ↦ (distVIRun M orders E s₀ (k + 1)).r ℓ - (distVIRun M orders E s₀ k).r ℓ)
        atTop (𝓝 (aggFixedConsensus M - aggFixedConsensus M)) := h1.sub h2
    rw [sub_self] at hsub
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp hsub
  have hev : ∀ᶠ k in atTop, ∀ ℓ : L,
      ‖(distVIRun M orders E s₀ (k + 1)).r ℓ - (distVIRun M orders E s₀ k).r ℓ‖ ≤ tolerance := by
    rw [eventually_all]
    intro ℓ
    exact (Metric.tendsto_nhds.mp (hconv ℓ) tolerance htol).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
      exact hk.le
  exact hev.exists

/-- Subsequence convergence under threshold-filtered transmission (`main.tex:206-207`): any
strictly monotone subsequence $\{r_{\ell,\ell}^{\varphi(n)}\}_{n \ge 0}$ of transmitted local
aggregates converges to the same consensus entry $\bar{r}_\ell$. -/
theorem threshold_broadcast_subseq_converges [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (s₀ : DistVIState X L) (ℓ : L) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun n ↦ (distVIRun M orders E s₀ (φ n)).r ℓ ℓ) atTop
      (𝓝 (aggFixedConsensus M ℓ)) :=
  ((tendsto_pi_nhds.mp (consensus_convergence M hnodup hcover hconn s₀ ℓ)) ℓ).comp
    hφ.tendsto_atTop

/-! ### Convergence and Geometric Rate for Repaired Threshold-Gated Algorithm 1 -/

/-- Explicit geometric error bound $\mathrm{jointError}(V^k, r^k) \le \alpha^{\lfloor k / (2B + 1)
\rfloor}\,\mathrm{jointError}(V^0, r^0)$ for the repaired threshold-gated Algorithm 1
(`thresholdDistVIRun`) under `PeriodicConnectivity B E`. -/
theorem threshold_jointError_distVIRun_le [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (k : ℕ) :
    jointError M (thresholdDistVIRun M orders E B cThresh s₀ k).core ≤
      M.α ^ (k / (2 * B + 1)) * jointError M s₀.core := by
  rw [thresholdDistVIRun_core_eq]
  exact jointError_distVIRun_le M hnodup hcover
    (periodicConnectivity_thresholdComm M orders cThresh s₀ hconn) s₀.core k

/-- Asymptotic consensus $\lim_{k \to \infty} r_\ell^k = \bar{r}$ for every agent $\ell \in L$
under the repaired threshold-gated Algorithm 1 (`thresholdDistVIRun`). -/
theorem threshold_consensus_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (ℓ : L) :
    Tendsto (fun k ↦ (thresholdDistVIRun M orders E B cThresh s₀ k).core.r ℓ) atTop
      (𝓝 (aggFixedConsensus M)) := by
  simp_rw [thresholdDistVIRun_core_eq]
  exact consensus_convergence M hnodup hcover
    (periodicConnectivity_thresholdComm M orders cThresh s₀ hconn) s₀.core ℓ

/-- Norm-convergence form $\lim_{k \to \infty} \|r_\ell^k - \bar{r}\| = 0$ for every agent
$\ell \in L$ under the repaired threshold-gated Algorithm 1 (`thresholdDistVIRun`). -/
theorem threshold_consensus_norm_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (ℓ : L) :
    Tendsto (fun k ↦ ‖(thresholdDistVIRun M orders E B cThresh s₀ k).core.r ℓ -
      aggFixedConsensus M‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp
    (threshold_consensus_convergence M hnodup hcover hconn cThresh s₀ ℓ)

/-- Asymptotic local value convergence $\lim_{k \to \infty} V_\ell^k(i) = V^*(i)$ for every agent
$\ell \in L$ and state $i \in I_\ell$ under the repaired threshold-gated Algorithm 1
(`thresholdDistVIRun`). -/
theorem threshold_localValue_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (ℓ : L) {i : X}
    (hi : i ∈ clusterStates M.cluster ℓ) :
    Tendsto (fun k ↦ (thresholdDistVIRun M orders E B cThresh s₀ k).core.V ℓ i) atTop
      (𝓝 (aggFixedValue M i)) := by
  simp_rw [thresholdDistVIRun_core_eq]
  exact localValue_convergence M hnodup hcover
    (periodicConnectivity_thresholdComm M orders cThresh s₀ hconn) s₀.core ℓ hi

/-- All-state local value convergence under the repaired threshold-gated Algorithm 1
(`thresholdDistVIRun`) when sweep orders are supported on $I_\ell$. -/
theorem threshold_localValue_convergence_all [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    (hsub : ∀ ℓ, ∀ i ∈ orders ℓ, i ∈ clusterStates M.cluster ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (ℓ : L) (i : X) :
    Tendsto (fun k ↦ (thresholdDistVIRun M orders E B cThresh s₀ k).core.V ℓ i) atTop
      (𝓝 (if i ∈ clusterStates M.cluster ℓ then aggFixedValue M i else s₀.core.V ℓ i)) := by
  simp_rw [thresholdDistVIRun_core_eq]
  exact localValue_convergence_all M hnodup hcover hsub
    (periodicConnectivity_thresholdComm M orders cThresh s₀ hconn) s₀.core ℓ i

/-- Finite-time attainment of Algorithm 1's stopping criterion (`main.tex:172`) under the repaired
threshold-gated Algorithm 1 (`thresholdDistVIRun`). -/
theorem thresholdDistVIRun_stopping_criterion [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) {tolerance : ℝ} (htol : 0 < tolerance) :
    ∃ k : ℕ, ∀ ℓ : L,
      ‖(thresholdDistVIRun M orders E B cThresh s₀ (k + 1)).core.r ℓ -
        (thresholdDistVIRun M orders E B cThresh s₀ k).core.r ℓ‖ ≤ tolerance := by
  simp_rw [thresholdDistVIRun_core_eq]
  exact distVIRun_stopping_criterion M hnodup hcover
    (periodicConnectivity_thresholdComm M orders cThresh s₀ hconn) s₀.core htol

/-- Combined consensus and local value convergence for the repaired threshold-gated Algorithm 1
(`thresholdDistVIRun`) under `PeriodicConnectivity B E`. -/
theorem threshold_consensus_and_value_convergence [Nonempty L] {orders : L → List X}
    (hnodup : ∀ ℓ, (orders ℓ).Nodup)
    (hcover : ∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ)
    {B : ℕ} {E : ℕ → Set (L × L)} (hconn : PeriodicConnectivity B E)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) :
    (∀ ℓ : L, Tendsto (fun k ↦ (thresholdDistVIRun M orders E B cThresh s₀ k).core.r ℓ) atTop
      (𝓝 (aggFixedConsensus M))) ∧
    (∀ (ℓ : L) (i : X), i ∈ clusterStates M.cluster ℓ →
      Tendsto (fun k ↦ (thresholdDistVIRun M orders E B cThresh s₀ k).core.V ℓ i) atTop
        (𝓝 (aggFixedValue M i))) :=
  ⟨fun ℓ ↦ threshold_consensus_convergence M hnodup hcover hconn cThresh s₀ ℓ,
   fun ℓ _ hi ↦ threshold_localValue_convergence M hnodup hcover hconn cThresh s₀ ℓ hi⟩

end ConsensusTheorem

end Papers.arxiv_2303_10675
