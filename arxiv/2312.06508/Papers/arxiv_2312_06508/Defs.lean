module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AsynchronousIteration
public import Papers.arxiv_2312_06508.Objectives

import PaperLib.Optimization.NonsmoothOptimization.SubgradientLineSearch
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Asynchronous Iterations, Assumptions 2–8, and Delay-Free Parameters

This module formalizes the asynchronous Prox-DGD and DGD-ATC trajectories, delay-adaptive epoch
sequence, realized epoch counts, Assumptions 2–8, step-size ranges, contraction rates, and the
implication from strong convexity (`AsmProb` + `AsmStrongConvexity`) to `AsmOptSolExist` for
`arXiv:2312.06508v2` (`arxiv.tex`, Sections II–IV).

All results in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Formalization notes: None in this file (the `\label{eq:rhodgdatc}`,
and `\label{eq:shrink_error_adapt}` notes are documented in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Asynchronous Trajectories and Delay-Adaptive Epochs -/

section AsynchronousAlgorithms
variable {n d : ℕ}

/-- Effective timestamp extension $t_{i,j}^k = s_{i,j}^k$ on closed graph neighborhoods
$\bar{\mathcal{N}}_i = \mathcal{N}_i \cup \{i\}$ and $t_{i,j}^k = k$ otherwise. -/
noncomputable def effTimestamp (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℕ → ℕ)
    (i j : Fin n) (k : ℕ) : ℕ := by
  classical
  exact if G.Adj i j ∨ i = j then s i j k else k

theorem effTimestamp_def (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℕ → ℕ)
    (i j : Fin n) (k : ℕ) :
    effTimestamp G s i j k = by classical exact if G.Adj i j ∨ i = j then s i j k else k := by
  unfold effTimestamp; rfl

theorem effTimestamp_of_adj (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℕ → ℕ)
    {i j : Fin n} (hij : G.Adj i j) (k : ℕ) : effTimestamp G s i j k = s i j k := by
  classical simp [effTimestamp, hij]

@[simp] theorem effTimestamp_self (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℕ → ℕ)
    (i : Fin n) (k : ℕ) : effTimestamp G s i i k = s i i k := by
  classical simp [effTimestamp]

theorem effTimestamp_of_not_adj_ne (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℕ → ℕ)
    {i j : Fin n} (hnadj : ¬ G.Adj i j) (hne : i ≠ j) (k : ℕ) :
    effTimestamp G s i j k = k := by
  classical simp [effTimestamp, hnadj, hne]

/-- Asynchronous Prox-DGD trajectory $\{\mathbf{x}^k\}_{k \ge 0}$. -/
noncomputable def asyncProxDgdIter (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d) (k : ℕ) :
    NetState n d :=
  WithLp.toLp 2 (Optimization.asyncIter
    (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (proxDgdOp W α f h (WithLp.toLp 2 u)))
    K (effTimestamp G s) (WithLp.ofLp x₀) k)

theorem asyncProxDgdIter_def (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d) (k : ℕ) :
    asyncProxDgdIter G W α f h K s x₀ k =
      WithLp.toLp 2 (Optimization.asyncIter
        (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (proxDgdOp W α f h (WithLp.toLp 2 u)))
        K (effTimestamp G s) (WithLp.ofLp x₀) k) := by
  unfold asyncProxDgdIter; rfl

@[simp] theorem asyncProxDgdIter_zero (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d) :
    asyncProxDgdIter G W α f h K s x₀ 0 = x₀ := by
  rw [asyncProxDgdIter_def, Optimization.asyncIter_zero]

theorem asyncProxDgdIter_succ_of_notMem (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d)
    {k : ℕ} {i : Fin n} (hk : k ∉ K i) :
    asyncProxDgdIter G W α f h K s x₀ (k + 1) i = asyncProxDgdIter G W α f h K s x₀ k i := by
  rw [asyncProxDgdIter_def, asyncProxDgdIter_def]
  exact Optimization.asyncIter_succ_of_notMem _ K (effTimestamp G s) (WithLp.ofLp x₀) hk

theorem asyncProxDgdIter_succ_of_mem {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    (hprop : ∀ i, TauCeti.IsProper (h i)) (hlsc : ∀ i, LowerSemicontinuous (h i))
    (hconv : ∀ i, Convex ℝ {p : LocalSpace d × ℝ | h i p.1 ≤ p.2})
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hsSelf : ∀ i k, k ∈ K i → s i i k = k)
    (hsCausal : ∀ i j k, k ∈ K i → G.Adj i j → s i j k ≤ k)
    (x₀ : NetState n d) {k : ℕ} {i : Fin n} (hk : k ∈ K i) :
    asyncProxDgdIter G W α f h K s x₀ (k + 1) i =
      TauCeti.proximalMap (h i) (Real.toNNReal α)
        (W i i • asyncProxDgdIter G W α f h K s x₀ k i +
          (∑ j ∈ Finset.univ.erase i,
            W i j • asyncProxDgdIter G W α f h K s x₀ (s i j k) j) -
          α • gradient (f i) (asyncProxDgdIter G W α f h K s x₀ k i)) := by
  classical
  have ht : ∀ j, effTimestamp G s i j k ≤ k := fun j ↦ by
    by_cases hadj : G.Adj i j
    · rw [effTimestamp_of_adj G s hadj]; exact hsCausal i j k hk hadj
    · by_cases hij : i = j
      · subst hij; rw [effTimestamp_self, hsSelf i k hk]
      · rw [effTimestamp_of_not_adj_ne G s hadj hij]
  rw [asyncProxDgdIter_def]
  change Optimization.asyncIter _ K (effTimestamp G s) (WithLp.ofLp x₀) (k + 1) i = _
  rw [Optimization.asyncIter_succ_of_mem _ K (effTimestamp G s) (WithLp.ofLp x₀) hk ht]
  change proxDgdOp W α f h (WithLp.toLp 2 fun j ↦
    Optimization.asyncIter _ K (effTimestamp G s) (WithLp.ofLp x₀)
      (effTimestamp G s i j k) j) i = _
  rw [proxDgdOp_apply hprop hlsc hconv W hα]
  simp only [effTimestamp_self, hsSelf i k hk, mixOp_apply]
  congr 2
  have hsum_eq : (∑ j : Fin n, W i j • asyncProxDgdIter G W α f h K s x₀
      (effTimestamp G s i j k) j) =
      W i i • asyncProxDgdIter G W α f h K s x₀ k i +
        ∑ j ∈ Finset.univ.erase i, W i j • asyncProxDgdIter G W α f h K s x₀ (s i j k) j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), effTimestamp_self, hsSelf i k hk]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    by_cases hadj : G.Adj i j
    · rw [effTimestamp_of_adj G s hadj, asyncProxDgdIter_def]
    · have hw0 : W i j = 0 := (hW.eq_zero_iff i j).mpr ⟨hadj, hne⟩
      simp [hw0]
  simpa [asyncProxDgdIter_def] using hsum_eq

theorem asyncProxDgdIter_eq_iterate_of_synchronous (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) (x₀ : NetState n d) (k : ℕ) :
    asyncProxDgdIter G W α f h (fun _ ↦ Set.univ) (fun _ _ t ↦ t) x₀ k =
      (proxDgdOp W α f h)^[k] x₀ := by
  have heff : effTimestamp G (fun _ _ t ↦ t) = fun _ _ t ↦ t := by
    ext i j t; dsimp [effTimestamp]; split_ifs <;> rfl
  rw [asyncProxDgdIter_def, heff, Optimization.asyncIter_eq_self_of_synchronous _
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (WithLp.ofLp x₀)]
  clear heff
  induction k generalizing x₀ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (proxDgdOp W α f h x₀)

/-- Asynchronous DGD-ATC trajectory $\{\mathbf{x}^k\}_{k \ge 0}$. -/
noncomputable def asyncDgdAtcIter (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d) (k : ℕ) :
    NetState n d :=
  WithLp.toLp 2 (Optimization.asyncIter
    (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u)))
    K (effTimestamp G s) (WithLp.ofLp x₀) k)

theorem asyncDgdAtcIter_def (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d) (k : ℕ) :
    asyncDgdAtcIter G W α f K s x₀ k =
      WithLp.toLp 2 (Optimization.asyncIter
        (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (dgdAtcOp W α f (WithLp.toLp 2 u)))
        K (effTimestamp G s) (WithLp.ofLp x₀) k) := by
  unfold asyncDgdAtcIter; rfl

@[simp] theorem asyncDgdAtcIter_zero (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d) :
    asyncDgdAtcIter G W α f K s x₀ 0 = x₀ := by
  rw [asyncDgdAtcIter_def, Optimization.asyncIter_zero]

theorem asyncDgdAtcIter_succ_of_notMem (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (x₀ : NetState n d)
    {k : ℕ} {i : Fin n} (hk : k ∉ K i) :
    asyncDgdAtcIter G W α f K s x₀ (k + 1) i = asyncDgdAtcIter G W α f K s x₀ k i := by
  rw [asyncDgdAtcIter_def, asyncDgdAtcIter_def]
  exact Optimization.asyncIter_succ_of_notMem _ K (effTimestamp G s) (WithLp.ofLp x₀) hk

theorem asyncDgdAtcIter_succ_of_mem {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hsSelf : ∀ i k, k ∈ K i → s i i k = k)
    (hsCausal : ∀ i j k, k ∈ K i → G.Adj i j → s i j k ≤ k)
    (x₀ : NetState n d) {k : ℕ} {i : Fin n} (hk : k ∈ K i) :
    asyncDgdAtcIter G W α f K s x₀ (k + 1) i =
      W i i • (asyncDgdAtcIter G W α f K s x₀ k i -
          α • gradient (f i) (asyncDgdAtcIter G W α f K s x₀ k i)) +
        ∑ j ∈ Finset.univ.erase i,
          W i j • (asyncDgdAtcIter G W α f K s x₀ (s i j k) j -
            α • gradient (f j) (asyncDgdAtcIter G W α f K s x₀ (s i j k) j)) := by
  classical
  have ht : ∀ j, effTimestamp G s i j k ≤ k := fun j ↦ by
    by_cases hadj : G.Adj i j
    · rw [effTimestamp_of_adj G s hadj]; exact hsCausal i j k hk hadj
    · by_cases hij : i = j
      · subst hij; rw [effTimestamp_self, hsSelf i k hk]
      · rw [effTimestamp_of_not_adj_ne G s hadj hij]
  rw [asyncDgdAtcIter_def]
  change Optimization.asyncIter _ K (effTimestamp G s) (WithLp.ofLp x₀) (k + 1) i = _
  rw [Optimization.asyncIter_succ_of_mem _ K (effTimestamp G s) (WithLp.ofLp x₀) hk ht]
  change dgdAtcOp W α f (WithLp.toLp 2 fun j ↦
    Optimization.asyncIter _ K (effTimestamp G s) (WithLp.ofLp x₀)
      (effTimestamp G s i j k) j) i = _
  rw [dgdAtcOp_apply]
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), effTimestamp_self, hsSelf i k hk]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  by_cases hadj : G.Adj i j
  · rw [effTimestamp_of_adj G s hadj]; simp [asyncDgdAtcIter_def]
  · have hw0 : W i j = 0 := (hW.eq_zero_iff i j).mpr ⟨hadj, hne⟩
    simp [hw0]

theorem asyncDgdAtcIter_eq_iterate_of_synchronous (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (x₀ : NetState n d) (k : ℕ) :
    asyncDgdAtcIter G W α f (fun _ ↦ Set.univ) (fun _ _ t ↦ t) x₀ k =
      (dgdAtcOp W α f)^[k] x₀ := by
  have heff : effTimestamp G (fun _ _ t ↦ t) = fun _ _ t ↦ t := by
    ext i j t; dsimp [effTimestamp]; split_ifs <;> rfl
  rw [asyncDgdAtcIter_def, heff, Optimization.asyncIter_eq_self_of_synchronous _
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (WithLp.ofLp x₀)]
  clear heff
  induction k generalizing x₀ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (dgdAtcOp W α f x₀)

/-- Delay-adaptive epoch sequence $\{k^m\}_{m \ge 0}$ in $\mathbb{N}\cup\{\infty\}$. -/
noncomputable def delayEpoch (G : SimpleGraph (Fin n)) (K : Fin n → Set ℕ)
    (s : Fin n → Fin n → ℕ → ℕ) (m : ℕ) : ℕ∞ :=
  Optimization.asyncEpoch K (effTimestamp G s) m

theorem delayEpoch_def (G : SimpleGraph (Fin n)) (K : Fin n → Set ℕ)
    (s : Fin n → Fin n → ℕ → ℕ) (m : ℕ) :
    delayEpoch G K s m = Optimization.asyncEpoch K (effTimestamp G s) m := by
  unfold delayEpoch; rfl

@[simp] theorem delayEpoch_zero (G : SimpleGraph (Fin n)) (K : Fin n → Set ℕ)
    (s : Fin n → Fin n → ℕ → ℕ) : delayEpoch G K s 0 = 0 := by
  rw [delayEpoch_def, Optimization.asyncEpoch_zero]

/-- Realized adaptive epoch count $m^k = \max\{m \in \mathbb{N}_0 : k^m \le k\}$ for $n \ge 1$. -/
noncomputable def realizedEpochCount (G : SimpleGraph (Fin n)) (K : Fin n → Set ℕ)
    (s : Fin n → Fin n → ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.findGreatest (fun m ↦ delayEpoch G K s m ≤ (k : ℕ∞)) k

theorem realizedEpochCount_def (G : SimpleGraph (Fin n)) (K : Fin n → Set ℕ)
    (s : Fin n → Fin n → ℕ → ℕ) (k : ℕ) :
    realizedEpochCount G K s k =
      Nat.findGreatest (fun m ↦ delayEpoch G K s m ≤ (k : ℕ∞)) k := by
  unfold realizedEpochCount; rfl

theorem le_delayEpoch_of_causal [NeZero n] {G : SimpleGraph (Fin n)} {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s)) (m : ℕ) :
    (m : ℕ∞) ≤ delayEpoch G K s m := by
  rw [delayEpoch_def]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Optimization.asyncEpoch_succ]
    refine le_sInf_add_one ?_
    rintro q ⟨k₀, rfl, hk₀⟩
    obtain ⟨hAct, hEp⟩ := hk₀ k₀ le_rfl 0
    have hLA_mem : Optimization.lastActive K 0 k₀ ∈ K 0 := Optimization.lastActive_mem hAct
    have hLA_le : Optimization.lastActive K 0 k₀ ≤ k₀ := Optimization.lastActive_le K 0 k₀
    have hc : effTimestamp G s 0 0 (Optimization.lastActive K 0 k₀) ≤
        Optimization.lastActive K 0 k₀ :=
      (Optimization.isCausalSchedule_iff.mp hCausal) 0 0 _ hLA_mem
    exact ih.trans ((hEp 0).trans (Nat.cast_le.mpr (hc.trans hLA_le)))
where
  le_sInf_add_one {S : Set ℕ∞} {m : ℕ} (h : ∀ q ∈ S, (m : ℕ∞) ≤ q) :
      ((m + 1 : ℕ) : ℕ∞) ≤ sInf S + 1 := by
    have hs : (m : ℕ∞) ≤ sInf S := le_sInf h
    calc
      ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by norm_cast
      _ ≤ sInf S + 1 := add_le_add hs le_rfl

theorem delayEpoch_le_of_le_realizedEpochCount {G : SimpleGraph (Fin n)} {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} {m k : ℕ} (hm : m ≤ k)
    (hepoch : delayEpoch G K s m ≤ (k : ℕ∞)) :
    m ≤ realizedEpochCount G K s k := by
  rw [realizedEpochCount_def]
  exact Nat.le_findGreatest hm hepoch

theorem delayEpoch_realizedEpochCount_le {G : SimpleGraph (Fin n)}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (k : ℕ) :
    delayEpoch G K s (realizedEpochCount G K s k) ≤ (k : ℕ∞) := by
  rw [realizedEpochCount_def]
  exact Nat.findGreatest_spec (P := fun m ↦ delayEpoch G K s m ≤ (k : ℕ∞))
    (Nat.zero_le k) (by simp)

theorem le_realizedEpochCount_iff [NeZero n] {G : SimpleGraph (Fin n)} {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s)) (m k : ℕ) :
    m ≤ realizedEpochCount G K s k ↔ delayEpoch G K s m ≤ (k : ℕ∞) := by
  constructor
  · intro hmk
    have hm : delayEpoch G K s (realizedEpochCount G K s k) ≤ (k : ℕ∞) :=
      delayEpoch_realizedEpochCount_le k
    suffices hmono : Monotone (delayEpoch G K s) from (hmono hmk).trans hm
    refine monotone_nat_of_le_succ fun r ↦ ?_
    rw [delayEpoch_def, delayEpoch_def, Optimization.asyncEpoch_succ]
    refine le_add_of_le_left (le_sInf ?_)
    rintro q ⟨k₀, rfl, hk₀⟩
    obtain ⟨hAct, hEp⟩ := hk₀ k₀ le_rfl 0
    have hLA_mem : Optimization.lastActive K 0 k₀ ∈ K 0 := Optimization.lastActive_mem hAct
    have hLA_le : Optimization.lastActive K 0 k₀ ≤ k₀ := Optimization.lastActive_le K 0 k₀
    have hc := (Optimization.isCausalSchedule_iff.mp hCausal) 0 0 _ hLA_mem
    exact (hEp 0).trans (Nat.cast_le.mpr (hc.trans hLA_le))
  · intro hmk
    have hle : (m : ℕ∞) ≤ (k : ℕ∞) := (le_delayEpoch_of_causal hCausal m).trans hmk
    exact delayEpoch_le_of_le_realizedEpochCount (Nat.cast_le.mp hle) hmk

end AsynchronousAlgorithms

/-! ### Assumptions 2–8 and Step-Size / Contraction-Rate Definitions -/

section Assumptions
variable {n d : ℕ}

/-- Assumption 2 (`asm:optsolexist`): for every $\alpha > 0$, the penalized objective
$F(\mathbf{x}) + \frac{1}{2\alpha}\langle \mathbf{x}, (I - \mathbf{W})\mathbf{x} \rangle$
admits a global minimizer. -/
def AsmOptSolExist (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ xStar : NetState n d, IsMinOn (penalizedObj W α f h) Set.univ xStar

theorem asmOptSolExist_def (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) :
    AsmOptSolExist W f h =
      (∀ α : ℝ, 0 < α → ∃ xStar : NetState n d, IsMinOn (penalizedObj W α f h) Set.univ xStar) := by
  unfold AsmOptSolExist; rfl

@[simp] theorem asmOptSolExist_iff {W : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} :
    AsmOptSolExist W f h ↔
      ∀ α : ℝ, 0 < α → ∃ xStar : NetState n d, IsMinOn (penalizedObj W α f h) Set.univ xStar :=
  Iff.rfl

/-- Assumption 3 (`asm:prob`): proper, closed, convex $f_i, h_i$ with $L_i$-smooth $f_i$
($L_i > 0$), $f_i + h_i$ bounded below, and problem `(eq:consensusprob)` attains its minimum. -/
structure AsmProb (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (L : Fin n → ℝ) : Prop where
  f_convex : ∀ i, ConvexOn ℝ Set.univ (f i)
  f_diff : ∀ i, Differentiable ℝ (f i)
  smooth_pos : ∀ i, 0 < L i
  f_smooth : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L i * ‖x - y‖
  h_proper : ∀ i, TauCeti.IsProper (h i)
  h_lsc : ∀ i, LowerSemicontinuous (h i)
  h_convex : ∀ i, Convex ℝ {p : LocalSpace d × ℝ | h i p.1 ≤ p.2}
  bdd_below : ∀ i, ∃ c : ℝ, ∀ x, (c : EReal) ≤ (f i x : EReal) + h i x
  opt_nonempty : ∃ z : LocalSpace d,
    consensusObj f h z ≠ ⊤ ∧ IsMinOn (consensusObj f h) Set.univ z

namespace AsmProb

theorem f_hasGradientAt {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) (i : Fin n) (x : LocalSpace d) :
    HasGradientAt (f i) (gradient (f i) x) x :=
  (hp.f_diff i x).hasGradientAt

theorem lipschitzWith_grad {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) (i : Fin n) :
    LipschitzWith ⟨L i, (hp.smooth_pos i).le⟩ (gradient (f i)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change ‖gradient (f i) x - gradient (f i) y‖ ≤ L i * ‖x - y‖
    exact hp.f_smooth i x y

theorem h_ne_bot {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) (i : Fin n) (x : LocalSpace d) : h i x ≠ ⊥ :=
  (hp.h_proper i).ne_bot x

theorem netReg_proper {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) : TauCeti.IsProper (netReg h) :=
  netReg_isProper hp.h_proper

theorem netReg_lsc {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) : LowerSemicontinuous (netReg h) :=
  netReg_lowerSemicontinuous hp.h_ne_bot hp.h_lsc

theorem netReg_convex {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) :
    Convex ℝ {p : NetState n d × ℝ | netReg h p.1 ≤ p.2} :=
  netReg_convex_epigraph hp.h_ne_bot hp.h_convex

end AsmProb

/-- Optimal consensus value $F_{\mathrm{opt}} \in \mathbb{R}$ when `AsmProb` holds. -/
noncomputable def optVal (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (zOpt : LocalSpace d) : ℝ :=
  (consensusObj f h zOpt).toReal

theorem optVal_def (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (zOpt : LocalSpace d) : optVal f h zOpt = (consensusObj f h zOpt).toReal := by
  unfold optVal; rfl

theorem coe_optVal {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {zOpt : LocalSpace d}
    (hz_top : consensusObj f h zOpt ≠ ⊤) :
    ((optVal f h zOpt : ℝ) : EReal) = consensusObj f h zOpt := by
  rw [optVal_def]
  exact EReal.coe_toReal hz_top (by
    rw [consensusObj_def, netObj_def]
    exact TauCeti.erealCompositeObj_ne_bot hp.netReg_proper.ne_bot _)

/-- Assumption 4 (`asm:strongercond`): for general (possibly non-identical) $h_i$, either
(i) each $f_i + h_i$ is globally Lipschitz on $\mathbb{R}^d$, or
(ii) each $\mathrm{dom}\,h_i = \mathbb{R}^d$ and $f_i + h_i$ is coercive. -/
def AsmStrongerCond (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) : Prop :=
  ((∀ i x, h i x ≠ ⊤) ∧
    ∃ G : ℝ, 0 ≤ G ∧
      ∀ i x y, |(f i x + (h i x).toReal) - (f i y + (h i y).toReal)| ≤ G * ‖x - y‖) ∨
  ((∀ i x, h i x ≠ ⊤) ∧
    ∀ i, Filter.Tendsto (fun x ↦ (f i x : EReal) + h i x)
      (Filter.cocompact (LocalSpace d)) (nhds (⊤ : EReal)))

theorem asmStrongerCond_def (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) :
    AsmStrongerCond f h =
      (((∀ i x, h i x ≠ ⊤) ∧
        ∃ G : ℝ, 0 ≤ G ∧
          ∀ i x y, |(f i x + (h i x).toReal) - (f i y + (h i y).toReal)| ≤ G * ‖x - y‖) ∨
      ((∀ i x, h i x ≠ ⊤) ∧
        ∀ i, Filter.Tendsto (fun x ↦ (f i x : EReal) + h i x)
          (Filter.cocompact (LocalSpace d)) (nhds (⊤ : EReal)))) := by
  unfold AsmStrongerCond; rfl

/-- Assumption 5 (`asm:identicalstrongcond`): all $h_i$ are identical, and either
(i) each $f_i$ and $h_i$ are bounded from below,
(ii) each $f_i$ is globally Lipschitz, or
(iii) each $f_i + h_i$ is coercive. -/
def AsmIdenticalStrongCond (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) : Prop :=
  (∃ h₀ : LocalSpace d → EReal, ∀ i, h i = h₀) ∧
    ((∃ fLow hLow : ℝ, ∀ i x, fLow ≤ f i x ∧ (hLow : EReal) ≤ h i x) ∨
     (∃ G : ℝ, 0 ≤ G ∧ ∀ i x y, |f i x - f i y| ≤ G * ‖x - y‖) ∨
     (∀ i, Filter.Tendsto (fun x ↦ (f i x : EReal) + h i x)
        (Filter.cocompact (LocalSpace d)) (nhds (⊤ : EReal))))

theorem asmIdenticalStrongCond_def (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) :
    AsmIdenticalStrongCond f h =
      ((∃ h₀ : LocalSpace d → EReal, ∀ i, h i = h₀) ∧
        ((∃ fLow hLow : ℝ, ∀ i x, fLow ≤ f i x ∧ (hLow : EReal) ≤ h i x) ∨
         (∃ G : ℝ, 0 ≤ G ∧ ∀ i x y, |f i x - f i y| ≤ G * ‖x - y‖) ∨
         (∀ i, Filter.Tendsto (fun x ↦ (f i x : EReal) + h i x)
            (Filter.cocompact (LocalSpace d)) (nhds (⊤ : EReal))))) := by
  unfold AsmIdenticalStrongCond; rfl

/-- Assumption 6 (`asm:totalasynchrony`): total asynchrony over graph $G$. -/
structure AsmTotalAsync (G : SimpleGraph (Fin n)) (K : Fin n → Set ℕ)
    (s : Fin n → Fin n → ℕ → ℕ) : Prop where
  active_infinite : ∀ i, (K i).Infinite
  s_self : ∀ i k, k ∈ K i → s i i k = k
  s_causal : ∀ i j k, k ∈ K i → G.Adj i j → s i j k ≤ k
  s_tendsto : ∀ i j, G.Adj i j →
    Filter.Tendsto (s i j) (Filter.atTop ⊓ Filter.principal (K i)) Filter.atTop

theorem AsmTotalAsync.isCausalSchedule {G : SimpleGraph (Fin n)} {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hTA : AsmTotalAsync G K s) :
    Optimization.IsCausalSchedule K (effTimestamp G s) := by
  rw [Optimization.isCausalSchedule_iff]
  intro i j k hk
  by_cases hadj : G.Adj i j
  · rw [effTimestamp_of_adj G s hadj]; exact hTA.s_causal i j k hk hadj
  · by_cases hij : i = j
    · subst hij; rw [effTimestamp_self, hTA.s_self i k hk]
    · rw [effTimestamp_of_not_adj_ne G s hadj hij]

theorem AsmTotalAsync.isTotallyAsynchronous {G : SimpleGraph (Fin n)} {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hTA : AsmTotalAsync G K s) :
    Optimization.IsTotallyAsyncSchedule K (effTimestamp G s) := by
  rw [Optimization.isTotallyAsyncSchedule_iff]
  refine ⟨hTA.active_infinite, fun i j ↦ ?_⟩
  by_cases hadj : G.Adj i j
  · exact (hTA.s_tendsto i j hadj).congr fun k ↦ (effTimestamp_of_adj G s hadj k).symm
  · by_cases hij : i = j
    · subst hij
      have hself : ∀ k ∈ K i, k = effTimestamp G s i i k := fun k hk ↦ by
        rw [effTimestamp_self, hTA.s_self i k hk]
      exact (Filter.tendsto_id.mono_left inf_le_left).congr'
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall hself))
    · have hconst : effTimestamp G s i j = id := funext fun k ↦
        effTimestamp_of_not_adj_ne G s hadj hij k
      rw [hconst]
      exact Filter.tendsto_id.mono_left inf_le_left

/-- Assumption 7 (`asm:strongconvexity`): each $f_i$ is $\mu_i$-strongly convex with $\mu_i > 0$. -/
structure AsmStrongConvexity (f : Fin n → LocalSpace d → ℝ) (μ : Fin n → ℝ) : Prop where
  mu_pos : ∀ i, 0 < μ i
  strong_convex : ∀ i, StrongConvexOn Set.univ (μ i) (f i)

/-- Assumption 8 (`asm:partialasynchrony`): $(B, D)$-partial asynchrony over graph $G$. -/
structure AsmPartialAsync (G : SimpleGraph (Fin n)) (B D : ℕ) (K : Fin n → Set ℕ)
    (s : Fin n → Fin n → ℕ → ℕ) : Prop where
  bounded_update : ∀ i k, ∃ m ∈ Finset.Icc k (k + B), m ∈ K i
  s_self : ∀ i k, k ∈ K i → s i i k = k
  bounded_delay : ∀ i j k, k ∈ K i → G.Adj i j → k ≤ s i j k + D ∧ s i j k ≤ k

theorem AsmPartialAsync.isPartiallyAsynchronous {G : SimpleGraph (Fin n)} {B D : ℕ}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) :
    Optimization.IsPartiallyAsyncSchedule B D K (effTimestamp G s) := by
  rw [Optimization.isPartiallyAsyncSchedule_iff]
  refine ⟨hPA.bounded_update, fun i j k hk ↦ ?_⟩
  by_cases hadj : G.Adj i j
  · rw [effTimestamp_of_adj G s hadj]; exact hPA.bounded_delay i j k hk hadj
  · by_cases hij : i = j
    · subst hij; rw [effTimestamp_self, hPA.s_self i k hk]; omega
    · rw [effTimestamp_of_not_adj_ne G s hadj hij]; omega

theorem AsmPartialAsync.hasZeroSelfDelay {G : SimpleGraph (Fin n)} {B D : ℕ}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) :
    Optimization.HasZeroSelfDelay K (effTimestamp G s) := by
  rw [Optimization.hasZeroSelfDelay_iff]
  intro i k hk
  rw [effTimestamp_self, hPA.s_self i k hk]

theorem AsmPartialAsync.to_asmTotalAsync {G : SimpleGraph (Fin n)} {B D : ℕ}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) :
    AsmTotalAsync G K s := by
  have hPA' := hPA.isPartiallyAsynchronous
  have hTA' := Optimization.isTotallyAsyncSchedule_iff.mp hPA'.isTotallyAsyncSchedule
  refine ⟨hTA'.1, hPA.s_self, fun i j k hk hadj ↦ (hPA.bounded_delay i j k hk hadj).2, ?_⟩
  intro i j hadj
  exact (hTA'.2 i j).congr fun k ↦ effTimestamp_of_adj G s hadj k

/-- Delay-free Prox-DGD step-size condition `(eq:stepsizecond)`:
$0 < \alpha < 2 \min_i (w_{ii} / L_i)$. -/
def proxDgdStepCond (W : Matrix (Fin n) (Fin n) ℝ) (L : Fin n → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ i, α < 2 * W i i / L i

theorem proxDgdStepCond_def (W : Matrix (Fin n) (Fin n) ℝ) (L : Fin n → ℝ) (α : ℝ) :
    proxDgdStepCond W L α = (0 < α ∧ ∀ i, α < 2 * W i i / L i) := by
  unfold proxDgdStepCond; rfl

@[simp] theorem proxDgdStepCond_iff {W : Matrix (Fin n) (Fin n) ℝ} {L : Fin n → ℝ} {α : ℝ} :
    proxDgdStepCond W L α ↔ 0 < α ∧ ∀ i, α < 2 * W i i / L i :=
  Iff.rfl

/-- Prox-DGD linear contraction factor `(eq:rhodgd)`:
$\rho = \sqrt{1 - \alpha \min_i (\mu_i (2 - \alpha L_i / w_{ii}))}$. -/
noncomputable def proxDgdRate [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ)
    (L μ : Fin n → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt
    (1 - α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i * (2 - α * L i / W i i))

theorem proxDgdRate_def [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (L μ : Fin n → ℝ) (α : ℝ) :
    proxDgdRate W L μ α =
      Real.sqrt
        (1 - α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i * (2 - α * L i / W i i)) := by
  unfold proxDgdRate; rfl

theorem proxDgdRate_nonneg [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (L μ : Fin n → ℝ) (α : ℝ) :
    0 ≤ proxDgdRate W L μ α :=
  Real.sqrt_nonneg _

theorem proxDgdRate_lt_one [NeZero n] {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {L μ : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hμ : ∀ i, 0 < μ i)
    {α : ℝ} (hα : proxDgdStepCond W L α) : proxDgdRate W L μ α < 1 := by
  rw [proxDgdRate_def, Real.sqrt_lt' one_pos, one_pow, sub_lt_self_iff]
  refine mul_pos hα.1 ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_)
  have hw_pos : 0 < W i i := hW.diag_pos i
  have hlt : α * L i / W i i < 2 := by
    have h1 := (lt_div_iff₀ (hL i)).mp (hα.2 i)
    rw [div_lt_iff₀ hw_pos]; linarith
  exact mul_pos (hμ i) (sub_pos.mpr hlt)

/-- Delay-free DGD-ATC step-size condition `(eq:stepsizecondATC)`:
$0 < \alpha < 2 / \max_i L_i$. -/
def dgdAtcStepCond (L : Fin n → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ i, α < 2 / L i

theorem dgdAtcStepCond_def (L : Fin n → ℝ) (α : ℝ) :
    dgdAtcStepCond L α = (0 < α ∧ ∀ i, α < 2 / L i) := by
  unfold dgdAtcStepCond; rfl

@[simp] theorem dgdAtcStepCond_iff {L : Fin n → ℝ} {α : ℝ} :
    dgdAtcStepCond L α ↔ 0 < α ∧ ∀ i, α < 2 / L i :=
  Iff.rfl

/-- DGD-ATC linear contraction factor `(eq:rhodgdatc)`:
$\hat{\rho} = \sqrt{1 - \alpha \min_i (\mu_i (2 - \alpha L_i))}$. -/
noncomputable def dgdAtcRate [NeZero n] (L μ : Fin n → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (1 - α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i * (2 - α * L i))

theorem dgdAtcRate_def [NeZero n] (L μ : Fin n → ℝ) (α : ℝ) :
    dgdAtcRate L μ α =
      Real.sqrt (1 - α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i * (2 - α * L i)) := by
  unfold dgdAtcRate; rfl

theorem dgdAtcRate_nonneg [NeZero n] (L μ : Fin n → ℝ) (α : ℝ) : 0 ≤ dgdAtcRate L μ α :=
  Real.sqrt_nonneg _

theorem dgdAtcRate_lt_one [NeZero n] {L μ : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hμ : ∀ i, 0 < μ i)
    {α : ℝ} (hα : dgdAtcStepCond L α) : dgdAtcRate L μ α < 1 := by
  rw [dgdAtcRate_def, Real.sqrt_lt' one_pos, one_pow, sub_lt_self_iff]
  refine mul_pos hα.1 ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_)
  have hlt : α * L i < 2 := (lt_div_iff₀ (hL i)).mp (hα.2 i)
  exact mul_pos (hμ i) (sub_pos.mpr hlt)

end Assumptions

/-! ### Strong Convexity Implies Assumption 2 (`AsmOptSolExist`) -/

section Existence
variable {n d : ℕ}

private lemma strongConvexOn_add_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {m : ℝ} {f g : E → ℝ} (hf : StrongConvexOn s m f) (hg : ConvexOn ℝ s g) :
    StrongConvexOn s m (fun x ↦ f x + g x) := by
  rw [strongConvexOn_iff_convex] at hf ⊢
  have heq : (fun x ↦ f x + g x - m / (2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ (f x - m / (2 : ℝ) * ‖x‖ ^ 2) + g x := by ext x; ring
  rw [heq]
  exact hf.add hg

/-- Assumptions 3 (`AsmProb`) and 7 (`AsmStrongConvexity`) imply Assumption 2 (`AsmOptSolExist`). -/
theorem asmOptSolExist_of_strongConvexity [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) : AsmOptSolExist W f h := by
  intro α hα
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμ_pos : 0 < μmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hsc.mu_pos i
  have hμ_le : ∀ i, μmin ≤ μ i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hnet_sc : StrongConvexOn Set.univ μmin (netCost f) :=
    strongConvexOn_netCost hsc.strong_convex hμ_le
  have hquad_cvx : ConvexOn ℝ Set.univ
      (fun z : NetState n d ↦ (1 / (2 * α)) * ⟪z, z - mixOp W z⟫_ℝ) := by
    have h0 := convexOn_penalizedSmooth (d := d) hW hα
      (f := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ convexOn_const 0 convex_univ)
    have hfun : (fun z : NetState n d ↦ (1 / (2 * α)) * ⟪z, z - mixOp W z⟫_ℝ) =
        penalizedSmooth W α (fun _ _ ↦ (0 : ℝ)) := funext fun z ↦ by
      rw [penalizedSmooth_def, netCost_def]; simp
    rwa [hfun]
  have hpen_sc : StrongConvexOn Set.univ μmin (penalizedSmooth W α f) := by
    have hfun : penalizedSmooth W α f = fun z : NetState n d ↦
        netCost f z + (1 / (2 * α)) * ⟪z, z - mixOp W z⟫_ℝ :=
      funext fun z ↦ penalizedSmooth_def W α f z
    rw [hfun]
    exact strongConvexOn_add_convexOn hnet_sc hquad_cvx
  obtain ⟨x₀, r₀, hr₀⟩ := hp.netReg_proper.exists_eq_coe
  let p : NetState n d := TauCeti.proximalMap (netReg h) 1 0
  let g : NetState n d := (0 : NetState n d) - p
  have hg_sub : g ∈ TauCeti.subdifferential (innerₗ (NetState n d)) (netReg h) p := by
    have hm := TauCeti.smul_sub_proximalMap_mem_subdifferential
      hp.netReg_proper hp.netReg_convex hp.netReg_lsc one_pos (0 : NetState n d)
    simpa [g, p] using hm
  have hp_top : netReg h p ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hp.netReg_proper hp.netReg_convex hp.netReg_lsc one_pos 0
  have hp_bot : netReg h p ≠ ⊥ := hp.netReg_proper.ne_bot p
  let pr : ℝ := (netReg h p).toReal
  have hminor : ∀ x : NetState n d, ((pr + ⟪g, x - p⟫_ℝ : ℝ) : EReal) ≤ netReg h x := fun x ↦ by
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ (NetState n d)) hg_sub x
    change netReg h p + (⟪x - p, g⟫_ℝ : EReal) ≤ netReg h x at hle
    rwa [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_add, real_inner_comm] at hle
  let q : NetState n d → ℝ := fun x ↦ penalizedSmooth W α f x + pr + ⟪g, x - p⟫_ℝ
  have hq_sc : StrongConvexOn Set.univ μmin q := by
    have haff : ConvexOn ℝ Set.univ (fun x : NetState n d ↦ pr + ⟪g, x - p⟫_ℝ) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      dsimp only
      have hlin : a • x + b • y - p = a • (x - p) + b • (y - p) := by
        calc
          a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
          _ = a • (x - p) + b • (y - p) := by module
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp only [smul_eq_mul, mul_add]
      linarith [show a * pr + b * pr = pr by rw [← add_mul, hab, one_mul]]
    simpa [q, add_assoc] using strongConvexOn_add_convexOn hpen_sc haff
  let c₀ : ℝ := penalizedSmooth W α f x₀ + r₀
  have hc₀ : penalizedObj W α f h x₀ = (c₀ : EReal) := by
    rw [penalizedObj_def, TauCeti.erealCompositeObj_def, hr₀, EReal.coe_add]
  let S : Set (NetState n d) := {x : NetState n d | q x ≤ c₀}
  have hS_comp : IsCompact S := Optimization.isCompact_sublevel_of_strongConvexOn hq_sc hμ_pos c₀
  let K : Set (NetState n d) := {x : NetState n d | penalizedObj W α f h x ≤ (c₀ : EReal)}
  have hK_sub : K ⊆ S := fun x hx ↦ by
    have hle_x : (q x : EReal) ≤ penalizedObj W α f h x := by
      rw [penalizedObj_def, TauCeti.erealCompositeObj_def]
      calc
        (q x : EReal) = (penalizedSmooth W α f x : EReal) +
            ((pr + ⟪g, x - p⟫_ℝ : ℝ) : EReal) := by simp [q, add_assoc]
        _ ≤ (penalizedSmooth W α f x : EReal) + netReg h x := add_le_add le_rfl (hminor x)
    exact EReal.coe_le_coe_iff.mp (hle_x.trans hx)
  have hpen_lsc : LowerSemicontinuous (penalizedObj W α f h) := by
    have hcont : Continuous (penalizedSmooth W α f) :=
      continuousOn_univ.mp
        (ConvexOn.continuousOn isOpen_univ (convexOn_penalizedSmooth hW hα hp.f_convex))
    have hlsc_sm : LowerSemicontinuous fun x ↦ (penalizedSmooth W α f x : EReal) :=
      (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
    have hfun : penalizedObj W α f h =
        fun x ↦ (penalizedSmooth W α f x : EReal) + netReg h x :=
      funext fun x ↦ by rw [penalizedObj_def, TauCeti.erealCompositeObj_def]
    rw [hfun]
    exact hlsc_sm.add' hp.netReg_lsc fun x ↦ EReal.continuousAt_add
      (Or.inr (hp.netReg_proper.ne_bot x)) (Or.inl (EReal.coe_ne_bot _))
  have hK_closed : IsClosed K :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp hpen_lsc) (c₀ : EReal)
  have hK_comp : IsCompact K := hS_comp.of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨x₀, by simp [K, hc₀]⟩
  obtain ⟨xStar, _, hxStar⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hK_ne hK_comp (hpen_lsc.lowerSemicontinuousOn K)
  refine ⟨xStar, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ K
  · exact hxStar hy
  · have hy_gt : (c₀ : EReal) < penalizedObj W α f h y := by simpa [K] using hy
    exact (hxStar (show x₀ ∈ K by simp [K, hc₀])).trans (hc₀.symm ▸ hy_gt.le)

end Existence

end Papers.arxiv_2312_06508
