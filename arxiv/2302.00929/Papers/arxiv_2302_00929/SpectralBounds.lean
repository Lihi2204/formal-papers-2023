module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A hook formula for
   eigenvalues of k-point fixing graph", arXiv:2302.00929 (v1), https://arxiv.org/abs/2302.00929v1.
   Original paper copyright (c) 2023 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or copyright holder is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.DerangementSpectrum
public import Papers.arxiv_2302_00929.MainTheorem

/-!
# Spectral Bounds and Extremal Eigenvalues for $\mathcal{F}(n, k)$

This module formalizes Lemma , the subdiagram derangement maximum $M_k(\lambda)$, and
Corollary  (parts (a)--(d)) from Mahdi Ebrahimi, *A hook formula for eigenvalues of
$k$-point fixing graph* (`arXiv:2302.00929v1`, `main.tex`, lines
112--121, 189--192, and 270--290), together with concrete counterexamples witnessing the omitted
sign factor $(-1)^{n - k - 1}$ in part (c), inside `namespace Papers.arxiv_2302_00929`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `isLeast_spectrumMultiset_pointFixingGraph_zero`: least adjacency eigenvalue
  $-|S(n, 0)| / (n - 1)$ of $\mathcal{F}(n, 0)$ for $n \ge 2$.
- `maxSubDerangementEigenval`: subdiagram derangement maximum $M_k(\lambda)$.
- `abs_pointFixingEigenval_le_choose_mul_maxSubDerangementEigenval`: upper bound
  $|\eta_\lambda(k)| \le \binom{n}{k} M_k(\lambda)$.
- `pointFixingEigenval_mem_Icc`, `mem_Icc_of_mem_spectrumMultiset_pointFixingGraph`: spectral
  interval $[-|S(n, k)| / (n - k - 1), |S(n, k)|]$ for $k + 1 < n$, complemented by
  `pointFixingEigenval_sub_one` at $k = n - 1$.
- `pointFixingEigenval_indiscrete`, `pointFixingEigenval_ones`, `baund_c_parity_counterexample`:
  extreme-partition evaluations $\eta_{(n)}(k)$ and $\eta_{(1^n)}(k)$ with parity-sign witnesses.
- `isLeast_spectrumMultiset_pointFixingGraph_sub_two`,
  `isLeast_spectrumMultiset_pointFixingGraph_sub_four`,
  `isLeast_spectrumMultiset_pointFixingGraph_of_sub_two_or_four`: least eigenvalue of
  $\mathcal{F}(n, k)$ when $k \in \{n - 2, n - 4\}$.

## Source correspondence

- `main.tex`:
  - Lemma  (lines 189--192): `isLeast_spectrumMultiset_pointFixingGraph_zero`.
  - Definition of $M_k(\lambda)$ (line 112): `maxSubDerangementEigenval`.
  - Corollary  (a)--(d) (lines 114--121 and 270--290):
    `abs_pointFixingEigenval_le_choose_mul_maxSubDerangementEigenval`,
    `pointFixingEigenval_mem_Icc`, `mem_Icc_of_mem_spectrumMultiset_pointFixingGraph`,
    `pointFixingEigenval_indiscrete`, `pointFixingEigenval_ones`,
    `isLeast_spectrumMultiset_pointFixingGraph_of_sub_two_or_four`.

## Formalization Notes

- Corollary (c) (`main.tex`, line 119) displays
  $\eta_{(1^n)}(k) = -(n - k - 1)\binom{n}{k}$, omitting the parity factor $(-1)^{n - k - 1}$.
  `baund_c_parity_counterexample` witnesses the un-signed expression at $(n, k) = (3, 0)$ and
  $(n, k) = (4, 1)$, and `pointFixingEigenval_ones` proves the sharp identity
  $\eta_{(1^n)}(k) = (-1)^{n - k - 1}(n - k - 1)\binom{n}{k}$ (see
  `Papers/arxiv_2302_00929/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_00929

open PaperLib SimpleGraph TauCeti
open scoped BigOperators Nat

/-! ### 1. Least Derangement Eigenvalue and Subdiagram Maximum $M_k(\lambda)$ -/

section DerangementLeastAndMax

/-- For $n \ge 2$, the least adjacency eigenvalue of $\mathcal{F}(n, 0)$ is
$-|S(n, 0)| / (n - 1)$. -/
theorem isLeast_spectrumMultiset_pointFixingGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {θ : ℝ | θ ∈ (pointFixingGraph n 0).spectrumMultiset}
      (-((n.rencontreNumber 0 : ℝ) / ((n : ℝ) - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, fun θ hθ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, mem_spectrumMultiset_pointFixingGraph_iff (by omega)]
    refine ⟨TauCeti.Nat.Partition.singletonSecondRow m, ?_⟩
    rw [pointFixingEigenval_zero_eq_normalCayleyCharVal_derangements,
      re_normalCayleyCharVal_derangements_singletonSecondRow, Nat.rencontreNumber_zero]
    push_cast
    ring
  · rw [Set.mem_ofPred_eq, mem_spectrumMultiset_pointFixingGraph_iff (by omega)] at hθ
    obtain ⟨lam, rfl⟩ := hθ
    rw [pointFixingEigenval_zero_eq_normalCayleyCharVal_derangements, Nat.rencontreNumber_zero]
    exact renteln_derangement_eigenval_ge hn lam

/-- Existence of a subpartition $\mu \vdash m$ with $\mu \subseteq \lambda$ whenever $m \le n$ and
$\lambda \vdash n$. -/
theorem subPartitions_nonempty {n m : ℕ} (hm : m ≤ n) (lam : n.Partition)
    [DecidablePred fun μ : m.Partition ↦
      YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam] :
    (Finset.univ.filter (fun μ : m.Partition ↦
      YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdeg := standardCount_ofPartition_eq_sum_skew_mul hm lam
  rw [Finset.filter_congr_decidable (s := Finset.univ)
      (p := fun μ : m.Partition ↦ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
    hemp, Finset.sum_empty] at hdeg
  have hpos : 0 < standardCount (YoungDiagram.ofPartition lam) := by
    rw [← finrank_spechtModule lam]
    exact finrank_spechtModule_pos (R := ℚ) lam
  omega

/-- Subdiagram derangement maximum $M_k(\lambda)$: for $k \le n$ and $\lambda \vdash n$,
$$M_k(\lambda) := \max\{|\eta_\mu(0)| \mid \mu \vdash n - k \text{ and } \mu \subseteq \lambda\}$$
(and $0$ when $n < k$). -/
noncomputable def maxSubDerangementEigenval {n : ℕ} (k : ℕ) (lam : n.Partition) : ℝ := by
  classical
  exact if _ : k ≤ n then
    (Finset.univ.filter (fun μ : (n - k).Partition ↦
      YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam)).sup'
      (subPartitions_nonempty (Nat.sub_le n k) lam)
      (fun μ ↦ |pointFixingEigenval μ 0|)
  else 0

/-- Definitional unfolding of `maxSubDerangementEigenval` in its intended domain $k \le n$. -/
theorem maxSubDerangementEigenval_eq_sup' {n k : ℕ} (hk : k ≤ n) (lam : n.Partition)
    [DecidablePred fun μ : (n - k).Partition ↦
      YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam] :
    maxSubDerangementEigenval k lam =
      (Finset.univ.filter (fun μ : (n - k).Partition ↦
        YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam)).sup'
        (subPartitions_nonempty (Nat.sub_le n k) lam)
        (fun μ ↦ |pointFixingEigenval μ 0|) := by
  unfold maxSubDerangementEigenval
  rw [dite_eq_left hk]
  congr!

/-- Every subpartition $\mu \vdash (n - k)$ with $\mu \subseteq \lambda$ ($k \le n$) satisfies
$|\eta_\mu(0)| \le M_k(\lambda)$. -/
theorem abs_pointFixingEigenval_zero_le_maxSubDerangementEigenval {n k : ℕ} (hk : k ≤ n)
    {lam : n.Partition} {μ : (n - k).Partition}
    (hμ : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam) :
    |pointFixingEigenval μ 0| ≤ maxSubDerangementEigenval k lam := by
  classical
  rw [maxSubDerangementEigenval_eq_sup' hk lam]
  exact Finset.le_sup' (f := fun ν : (n - k).Partition ↦ |pointFixingEigenval ν 0|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩)

/-- For $k \le n$ and $\lambda \vdash n$, $M_k(\lambda)$ is attained at some $\mu \vdash (n - k)$
with $\mu \subseteq \lambda$. -/
theorem exists_eq_maxSubDerangementEigenval {n k : ℕ} (hk : k ≤ n) (lam : n.Partition) :
    ∃ μ : (n - k).Partition,
      YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam ∧
        |pointFixingEigenval μ 0| = maxSubDerangementEigenval k lam := by
  classical
  rw [maxSubDerangementEigenval_eq_sup' hk lam]
  obtain ⟨μ, hμ, heq⟩ := Finset.exists_mem_eq_sup'
    (subPartitions_nonempty (Nat.sub_le n k) lam)
    (fun ν : (n - k).Partition ↦ |pointFixingEigenval ν 0|)
  exact ⟨μ, (Finset.mem_filter.mp hμ).2, heq.symm⟩

end DerangementLeastAndMax

/-! ### 2. Spectral Bounds and Extremal Eigenvalues -/

section CorollaryBaundAD

/-- For $k \le n$ and every partition $\lambda \vdash n$,
$$|\eta_\lambda(k)| \le \binom{n}{k} M_k(\lambda).$$ -/
theorem abs_pointFixingEigenval_le_choose_mul_maxSubDerangementEigenval {n k : ℕ} (hk : k ≤ n)
    (lam : n.Partition) :
    |pointFixingEigenval lam k| ≤ (n.choose k : ℝ) * maxSubDerangementEigenval k lam := by
  classical
  rw [pointFixingEigenval_eq_sum_derangement_mul_excited hk lam]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
        YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
      |(pointFixingEigenval μ 0 /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
        ∑ E ∈ YoungDiagram.excitedDiagrams
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
          ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)|
      ≤ ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
          YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        maxSubDerangementEigenval k lam *
          ((∑ E ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
            ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) /
            ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
              ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) := by
      refine Finset.sum_le_sum fun μ hμ ↦ ?_
      have hprod_pos : 0 < ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
          ((YoungDiagram.ofPartition μ).hookLength u : ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_pos.mpr (YoungDiagram.ofPartition μ).prod_hookLength_pos
      have hexc_nonneg : 0 ≤ ∑ E ∈ YoungDiagram.excitedDiagrams
          (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
          ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      rw [abs_mul, abs_div, abs_of_pos hprod_pos, abs_of_nonneg hexc_nonneg, div_mul_eq_mul_div,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (abs_pointFixingEigenval_zero_le_maxSubDerangementEigenval hk (Finset.mem_filter.mp hμ).2)
          hexc_nonneg)
        hprod_pos.le
    _ = maxSubDerangementEigenval k lam *
        ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
            YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
          (∑ E ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
            ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) /
            ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
              ((YoungDiagram.ofPartition μ).hookLength u : ℝ) := by
      rw [← Finset.mul_sum]
    _ = (n.choose k : ℝ) * maxSubDerangementEigenval k lam := by
      rw [← choose_eq_sum_excited_hook_div_prod_hookLength hk lam, mul_comm]

/-- Degenerate boundary $k = n - 1$ ($n \ge 1$): since no permutation fixes $n - 1$ points,
$S(n, n - 1) = \emptyset$ and $\eta_\lambda(n - 1) = 0$ for all $\lambda \vdash n$. -/
theorem pointFixingEigenval_sub_one {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    pointFixingEigenval lam (n - 1) = 0 := by
  have hempty : Equiv.Perm.rencontres (Fin n) (n - 1) = ∅ := by
    simpa [Fintype.card_fin] using
      Equiv.Perm.rencontres_sub_one_eq_empty (α := Fin n) (by simpa using hn)
  rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank, hempty, Finset.sum_empty, zero_div]

/-- For $k + 1 < n$ and every partition $\lambda \vdash n$,
$$-\frac{|S(n, k)|}{n - k - 1} \le \eta_\lambda(k) \le |S(n, k)|.$$ -/
theorem pointFixingEigenval_mem_Icc {n k : ℕ} (hk : k + 1 < n) (lam : n.Partition) :
    pointFixingEigenval lam k ∈
      Set.Icc (-((n.rencontreNumber k : ℝ) / ((n : ℝ) - k - 1))) (n.rencontreNumber k : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hkle : k ≤ n := by omega
    have hnk2 : 2 ≤ n - k := by omega
    have hsub_cast : (((n - k : ℕ) : ℝ) - 1) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub hkle]
    rw [pointFixingEigenval_eq_sum_derangement_mul_excited hkle lam]
    calc
      -((n.rencontreNumber k : ℝ) / ((n : ℝ) - k - 1))
        = (-((numDerangements (n - k) : ℝ) / (((n - k : ℕ) : ℝ) - 1))) * (n.choose k : ℝ) := by
          rw [Nat.rencontreNumber_eq_choose_mul_numDerangements, Nat.cast_mul, hsub_cast]
          ring
      _ = (-((numDerangements (n - k) : ℝ) / (((n - k : ℕ) : ℝ) - 1))) *
          ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
              YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
            (∑ E ∈ YoungDiagram.excitedDiagrams
                (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
              ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) /
              ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
                ((YoungDiagram.ofPartition μ).hookLength u : ℝ) := by
          rw [← choose_eq_sum_excited_hook_div_prod_hookLength hkle lam]
      _ = ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
              YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
            ((-((numDerangements (n - k) : ℝ) / (((n - k : ℕ) : ℝ) - 1))) /
              ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
                ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
              ∑ E ∈ YoungDiagram.excitedDiagrams
                  (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
                ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
              YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
            (pointFixingEigenval μ 0 /
              ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
                ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
              ∑ E ∈ YoungDiagram.excitedDiagrams
                  (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
                ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ) := by
          refine Finset.sum_le_sum fun μ _ ↦ ?_
          have hprod_pos : 0 < ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
              ((YoungDiagram.ofPartition μ).hookLength u : ℝ) := by
            rw [← Nat.cast_prod]
            exact Nat.cast_pos.mpr (YoungDiagram.ofPartition μ).prod_hookLength_pos
          have hexc_nonneg : 0 ≤ ∑ E ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
              ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
          have hku : -((numDerangements (n - k) : ℝ) / (((n - k : ℕ) : ℝ) - 1)) ≤
              pointFixingEigenval μ 0 := by
            rw [pointFixingEigenval_zero_eq_normalCayleyCharVal_derangements]
            exact renteln_derangement_eigenval_ge hnk2 μ
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hku hprod_pos.le) hexc_nonneg
  · have hlt : k < n := by omega
    have hreg := isRegularOfDegree_pointFixingGraph hlt
    have hmem := pointFixingEigenval_mem_spectrumMultiset hlt lam
    exact (abs_le.mp (abs_le_of_isRegularOfDegree_of_mem_spectrumMultiset hreg hmem)).2

/-- For $k + 1 < n$, every adjacency eigenvalue of $\mathcal{F}(n, k)$ lies in
$[-|S(n, k)| / (n - k - 1), |S(n, k)|]$. -/
theorem mem_Icc_of_mem_spectrumMultiset_pointFixingGraph {n k : ℕ} (hk : k + 1 < n) {θ : ℝ}
    (hθ : θ ∈ (pointFixingGraph n k).spectrumMultiset) :
    θ ∈ Set.Icc (-((n.rencontreNumber k : ℝ) / ((n : ℝ) - k - 1))) (n.rencontreNumber k : ℝ) := by
  obtain ⟨lam, rfl⟩ := (mem_spectrumMultiset_pointFixingGraph_iff (by omega) θ).mp hθ
  exact pointFixingEigenval_mem_Icc hk lam

/-- For every $n, k \in \mathbb{N}$, the trivial partition $\lambda = (n)$ has character eigenvalue
$\eta_{(n)}(k) = |S(n, k)|$. -/
theorem pointFixingEigenval_indiscrete (n k : ℕ) :
    pointFixingEigenval (Nat.Partition.indiscrete n) k = (n.rencontreNumber k : ℝ) := by
  rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank,
    Finset.sum_congr rfl fun σ _ ↦ by rw [spechtChar_indiscrete, Int.cast_one],
    Finset.sum_const, Nat.card_rencontres_fin, nsmul_eq_mul, mul_one,
    finrank_spechtModule_indiscrete, Nat.cast_one, div_one]

/-- For $k < n$, the sign partition $\lambda = (1^n)$ has character eigenvalue
$$\eta_{(1^n)}(k) = (-1)^{n - k - 1} (n - k - 1) \binom{n}{k}.$$ -/
theorem pointFixingEigenval_ones {n k : ℕ} (hk : k < n) :
    pointFixingEigenval (TauCeti.Nat.Partition.ones n) k =
      (-1 : ℝ) ^ (n - k - 1) * (((n - k - 1 : ℕ) : ℝ) * (n.choose k : ℝ)) := by
  let e : Fin (n - k) ↪ Fin n := ⟨Fin.castLE (Nat.sub_le n k), Fin.castLE_injective _⟩
  have hsum := sum_rencontres_spechtChar_eq_choose_mul hk.le (TauCeti.Nat.Partition.ones n) e
  have hsign : ∀ τ : Equiv.Perm (Fin (n - k)),
      spechtChar (TauCeti.Nat.Partition.ones n) (Equiv.Perm.embedOfEmbedding e τ) =
        (Equiv.Perm.sign τ : ℤ) := fun τ ↦ by
    rw [spechtChar_ones, Equiv.Perm.sign_embedOfEmbedding]
  rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank, ← Int.cast_sum, hsum,
    Finset.sum_congr rfl fun τ _ ↦ hsign τ,
    Equiv.Perm.sum_derangements_sign_of_pos (by omega : 1 ≤ n - k),
    finrank_spechtModule_ones, Nat.cast_one, div_one]
  push_cast
  ring

/-- Concrete counterexamples witnessing the omitted parity factor $(-1)^{n - k - 1}$ in the
un-signed formula $-(n - k - 1)\binom{n}{k}$: at $(n, k) = (3, 0)$ one has
$\eta_{(1^3)}(0) = 2 \ne -2$, and at $(n, k) = (4, 1)$ ($1 \le k$ and $k + 1 < n$) every element of
$S(4, 1)$ is an even $3$-cycle so $\eta_{(1^4)}(1) = 8 \ne -8$. -/
theorem baund_c_parity_counterexample :
    (pointFixingEigenval (TauCeti.Nat.Partition.ones 3) 0 = 2 ∧
      pointFixingEigenval (TauCeti.Nat.Partition.ones 3) 0 ≠
        -(((3 : ℝ) - 0 - 1) * ((3 : ℕ).choose 0 : ℝ))) ∧
    (pointFixingEigenval (TauCeti.Nat.Partition.ones 4) 1 = 8 ∧
      pointFixingEigenval (TauCeti.Nat.Partition.ones 4) 1 ≠
        -(((4 : ℝ) - 1 - 1) * ((4 : ℕ).choose 1 : ℝ))) := by
  have h30 := pointFixingEigenval_ones (n := 3) (k := 0) (by decide)
  have h41 := pointFixingEigenval_ones (n := 4) (k := 1) (by decide)
  norm_num at h30 h41
  refine ⟨⟨h30, ?_⟩, ⟨h41, ?_⟩⟩
  · rw [h30]; norm_num
  · rw [h41]; norm_num

/-- At $k = n - 2$ ($n \ge 2$) or $k = n - 4$ ($n \ge 4$), $\eta_{(1^n)}(k)$ attains the lower
bound $-|S(n, k)| / (n - k - 1)$ because $n - k - 1 \in \{1, 3\}$ is odd and $D_2 = 1$, $D_4 = 9$.
-/
theorem pointFixingEigenval_ones_eq_neg_div_of_sub_two_or_four {n k : ℕ}
    (h : (2 ≤ n ∧ k = n - 2) ∨ (4 ≤ n ∧ k = n - 4)) :
    pointFixingEigenval (TauCeti.Nat.Partition.ones n) k =
      -((n.rencontreNumber k : ℝ) / ((n : ℝ) - k - 1)) := by
  rcases h with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
  · have hlt : n - 2 < n := by omega
    have hsub : n - (n - 2) = 2 := Nat.sub_sub_self hn
    have hsubR : (n : ℝ) - (n - 2 : ℕ) - 1 = 1 := by
      rw [← Nat.cast_sub (Nat.sub_le n 2), hsub]; norm_num
    rw [pointFixingEigenval_ones hlt, Nat.rencontreNumber_eq_choose_mul_numDerangements, hsub,
      hsubR, show numDerangements 2 = 1 by decide]
    norm_num
  · have hlt : n - 4 < n := by omega
    have hsub : n - (n - 4) = 4 := Nat.sub_sub_self hn
    have hsubR : (n : ℝ) - (n - 4 : ℕ) - 1 = 3 := by
      rw [← Nat.cast_sub (Nat.sub_le n 4), hsub]; norm_num
    rw [pointFixingEigenval_ones hlt, Nat.rencontreNumber_eq_choose_mul_numDerangements, hsub,
      hsubR, show numDerangements 4 = 9 by decide]
    push_cast
    ring

/-- For $n \ge 2$, the least adjacency eigenvalue of $\mathcal{F}(n, n - 2)$ is
$-|S(n, n - 2)| / (n - (n - 2) - 1)$. -/
theorem isLeast_spectrumMultiset_pointFixingGraph_sub_two {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {θ : ℝ | θ ∈ (pointFixingGraph n (n - 2)).spectrumMultiset}
      (-((n.rencontreNumber (n - 2) : ℝ) / ((n : ℝ) - (n - 2 : ℕ) - 1))) := by
  refine ⟨?_, fun θ hθ ↦ (mem_Icc_of_mem_spectrumMultiset_pointFixingGraph (by omega) hθ).1⟩
  rw [← pointFixingEigenval_ones_eq_neg_div_of_sub_two_or_four (Or.inl ⟨hn, rfl⟩)]
  exact pointFixingEigenval_mem_spectrumMultiset (by omega) (TauCeti.Nat.Partition.ones n)

/-- For $n \ge 4$, the least adjacency eigenvalue of $\mathcal{F}(n, n - 4)$ is
$-|S(n, n - 4)| / (n - (n - 4) - 1)$. -/
theorem isLeast_spectrumMultiset_pointFixingGraph_sub_four {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {θ : ℝ | θ ∈ (pointFixingGraph n (n - 4)).spectrumMultiset}
      (-((n.rencontreNumber (n - 4) : ℝ) / ((n : ℝ) - (n - 4 : ℕ) - 1))) := by
  refine ⟨?_, fun θ hθ ↦ (mem_Icc_of_mem_spectrumMultiset_pointFixingGraph (by omega) hθ).1⟩
  rw [← pointFixingEigenval_ones_eq_neg_div_of_sub_two_or_four (Or.inr ⟨hn, rfl⟩)]
  exact pointFixingEigenval_mem_spectrumMultiset (by omega) (TauCeti.Nat.Partition.ones n)

/-- If $k + 2 = n$ or $k + 4 = n$, then the least adjacency eigenvalue of $\mathcal{F}(n, k)$ is
$-|S(n, k)| / (n - k - 1)$. -/
theorem isLeast_spectrumMultiset_pointFixingGraph_of_sub_two_or_four {n k : ℕ}
    (hk : k + 2 = n ∨ k + 4 = n) :
    IsLeast {θ : ℝ | θ ∈ (pointFixingGraph n k).spectrumMultiset}
      (-((n.rencontreNumber k : ℝ) / ((n : ℝ) - k - 1))) := by
  rcases hk with h2 | h4
  · have hn : 2 ≤ n := by omega
    have hkeq : k = n - 2 := by omega
    subst hkeq
    exact isLeast_spectrumMultiset_pointFixingGraph_sub_two hn
  · have hn : 4 ≤ n := by omega
    have hkeq : k = n - 4 := by omega
    subst hkeq
    exact isLeast_spectrumMultiset_pointFixingGraph_sub_four hn

end CorollaryBaundAD

end Papers.arxiv_2302_00929
