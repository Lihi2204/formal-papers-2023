module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_09804.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2311_09804.PairJaccardMoments
import TauCeti.Probability.Moments.Chebyshev

/-!
# Expectation and Linear-Part Central Limit Theorem for the Average Jaccard Index

This module formalizes the exact expectation of the average Jaccard index $J_n$, the exact
edge-count and two-path algebraic decomposition of the linear part of $J_n - p / (2 - p)$, its
Hoeffding centered-edge decomposition, and the Lindeberg–Feller central limit theorem for the
normalized linear-two-path combination in `G(Fin n, p)`, proved under standard Lean axioms.

## Main declarations

- **Expectation of the average Jaccard index**: `integral_avgJaccardIndex` proves
  $\mathbb{E}[J_n] = p / (2 - p)$ for all $n \ge 2$ and $p \in [0, 1]$.
- **Linear-part and centered-edge decompositions**:
  - `sum_pairCount_linComb_eq` and `sum_pairCount_linComb_div_eq` express the sum of pair linear
    terms $((2 - p) S_{ij}^{(n)} - p T_{ij}^{(n)}) / ((n - 2) p (2 - p)^2)$ via `edgeCount`
    ($P_{1,n}$) and `twoPathCount` ($P_{2,n}$).
  - `linearTwoPathDiff` ($-P_{1,n} / (n p) + P_{2,n} / (n (n - 2) p^2)$), `centeredEdge`
    ($\tilde{I}_{ij} = I_{ij} - p$), and `twoPathQuadTerm`.
  - `edgeCount_sub_mean_eq_sum_centeredEdge`, `edgeCount_sub_mean_eq_sum_lt_centeredEdge`,
    `edgeInd_mul_sub_sq_eq_centeredEdge`, `twoPathCount_sub_mean_eq_centeredEdge`, and
    `linearTwoPathDiff_eq_centeredEdge`.
  - `integral_sq_twoPathQuadTerm` computes the exact second moment of the quadratic two-path
    remainder.
- **Central limit theorem for the linear-two-path combination**:
  `linearTwoPathDiff_tendstoInDistribution` shows that when $n p_n \to \infty$ and
  $n^2 (1 - p_n) \to \infty$, the rescaled combination
  $\sqrt{2 p_n / (1 - p_n)} (-P_{1,n} / (n p_n) + P_{2,n} / (n (n - 2) p_n^2))$ converges in
  distribution to $\mathcal{N}(0, 1)$.

## Source correspondence

`main.tex` (Section 3):
- Expectation of $J_n$ (line 368): `integral_avgJaccardIndex`.
- Linear-part identities in $P_{1,n}$ and $P_{2,n}$ (eqs. `(21)`–`(22)`, lines 461–488):
  `sum_pairCount_linComb_eq`,
  `sum_pairCount_linComb_div_eq`, `linearTwoPathDiff`, `avgJaccardLinearPart_eq_linearTwoPathDiff`,
  `avgJaccardLinearPart_rescaled_eq`.
- Asymptotic normality of $-P_{1,n}/(n p) + P_{2,n}/(n(n-2)p^2)$
  (eq. `(23)`): `linearTwoPathDiff_tendstoInDistribution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09804

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Exact expectation of the average Jaccard index -/

section AvgExpectation

/-- Exact expectation of the average Jaccard index `avgJaccardIndex n p G` under `G(Fin n, p)`
for all `n ≥ 2` and `p : unitInterval`. -/
theorem integral_avgJaccardIndex {n : ℕ} (hn : 2 ≤ n) (p : unitInterval) :
    ∫ G : SimpleGraph (Fin n), avgJaccardIndex n p G ∂G(Fin n, p) =
      (p : ℝ) / (2 - (p : ℝ)) := by
  have hfun : (avgJaccardIndex n p) = fun G : SimpleGraph (Fin n) ↦
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ e : {q : Fin n × Fin n // q.1 < q.2}, pairJaccardIndex p G e.1.1 e.1.2 := by
    ext G
    rw [avgJaccardIndex_def, sum_lt_eq_sum_upperPairs]
  rw [hfun, integral_const_mul,
    integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  have hterm : ∀ e : {q : Fin n × Fin n // q.1 < q.2},
      ∫ G : SimpleGraph (Fin n), pairJaccardIndex p G e.1.1 e.1.2 ∂G(Fin n, p) =
        (p : ℝ) / (2 - (p : ℝ)) := fun e ↦
    integral_pairJaccardIndex p e.2.ne
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_upperPairs, nsmul_eq_mul,
    choose_two_cast_eq]
  have hn_gt : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hn_ne, hn1_ne]

end AvgExpectation

/-! ### 2. Centered edges, linear-two-path combination, and algebraic decompositions -/

section AlgebraicDecompositions

/-- The centered edge indicator $\tilde{I}_{ij} = I_{ij} - p$. -/
noncomputable def centeredEdge {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) : ℝ :=
  edgeInd G i j - (p : ℝ)

theorem centeredEdge_def {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    centeredEdge p G i j = edgeInd G i j - (p : ℝ) := rfl

theorem centeredEdge_comm {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    centeredEdge p G i j = centeredEdge p G j i := by
  simp only [centeredEdge_def, edgeInd_comm]

theorem abs_centeredEdge_le_one {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) : |centeredEdge p G i j| ≤ 1 := by
  rw [centeredEdge_def, abs_sub_le_iff]
  constructor <;> linarith [edgeInd_nonneg G i j, edgeInd_le_one G i j, p.2.1, p.2.2]

@[fun_prop]
theorem measurable_centeredEdge {n : ℕ} (p : unitInterval) (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ centeredEdge p G i j) :=
  (measurable_edgeInd i j).sub measurable_const

theorem integral_centeredEdge {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), centeredEdge p G i j ∂G(Fin n, p) = 0 := by
  have hfun : (fun G : SimpleGraph (Fin n) ↦ centeredEdge p G i j) =
      fun G ↦ edgeInd G i j - (p : ℝ) := rfl
  rw [hfun, integral_sub (integrable_binomialRandom_fun p _) (integrable_const _),
    integral_edgeInd p hij, integral_const, probReal_univ, one_smul, sub_self]

theorem integral_sq_centeredEdge {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), centeredEdge p G i j ^ 2 ∂G(Fin n, p) =
      (p : ℝ) * (1 - (p : ℝ)) := by
  have hvar := variance_edgeInd (n := n) p hij
  rw [variance_eq_integral (measurable_edgeInd i j).aemeasurable, integral_edgeInd p hij] at hvar
  simpa only [centeredEdge_def] using hvar

/-- The linear-two-path combination $-P_{1,n} / (n p) + P_{2,n} / (n (n - 2) p^2)$. -/
noncomputable def linearTwoPathDiff (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) : ℝ :=
  -(edgeCount G) / ((n : ℝ) * (p : ℝ)) +
    twoPathCount G / ((n : ℝ) * ((n : ℝ) - 2) * (p : ℝ) ^ 2)

theorem linearTwoPathDiff_def (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    linearTwoPathDiff n p G =
      -(edgeCount G) / ((n : ℝ) * (p : ℝ)) +
        twoPathCount G / ((n : ℝ) * ((n : ℝ) - 2) * (p : ℝ) ^ 2) := rfl

@[fun_prop]
theorem measurable_linearTwoPathDiff (n : ℕ) (p : unitInterval) :
    Measurable (linearTwoPathDiff n p) :=
  (measurable_edgeCount.neg.div_const _).add (measurable_twoPathCount.div_const _)

/-- The centered quadratic two-path remainder
$\sum_{i < j} \sum_{k \neq i, j} \tilde{I}_{ik} \tilde{I}_{jk}$. -/
noncomputable def twoPathQuadTerm (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
      centeredEdge p G i k * centeredEdge p G j k

theorem twoPathQuadTerm_def (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    twoPathQuadTerm n p G =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
          centeredEdge p G i k * centeredEdge p G j k := rfl

@[fun_prop]
theorem measurable_twoPathQuadTerm (n : ℕ) (p : unitInterval) :
    Measurable (twoPathQuadTerm n p) :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun k _ ↦
      (measurable_centeredEdge p i k).mul (measurable_centeredEdge p j k)

private lemma sum_filter_ne_eq_two_mul_sum_lt {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hg : ∀ a b, g a b = g b a) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), g i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), g i j) =
      ∑ p : Fin n × Fin n, if p.2 ≠ p.1 then g p.1 p.2 else 0 := by
    simp_rw [Finset.sum_filter]
    exact (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦
      if p.2 ≠ p.1 then g p.1 p.2 else 0)).symm
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g i j) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0 := by
    simp_rw [Finset.sum_filter]
    exact (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦
      if p.1 < p.2 then g p.1 p.2 else 0)).symm
  have hsplit : (∑ p : Fin n × Fin n, if p.2 ≠ p.1 then g p.1 p.2 else 0) =
      (∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0) +
        ∑ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp [hlt, hlt.ne', not_lt.mpr hlt.le]
    · simp [heq]
    · simp [hgt, hgt.ne, not_lt.mpr hgt.le]
  have hswap : (∑ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun p ↦ ?_
    dsimp
    rw [hg p.1 p.2]
  linarith [h1, h2, hsplit, hswap]

private lemma sum_lt_sum_ne_ne_add_eq_of_symm {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), (f i k + f j k)) =
      2 * ((n : ℝ) - 2) * ∑ e : {q : Fin n × Fin n // q.1 < q.2}, f e.1.1 e.1.2 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · have h0 : ∀ i j : Fin 1, ¬ (i < j) := fun i j hij ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j] at hij
        exact lt_irrefl _ hij
      have hLHS : (∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (i < ·),
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), (f i k + f j k)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        exact False.elim (h0 i j (Finset.mem_filter.mp hj).2)
      have hRHS : (∑ e : {q : Fin 1 × Fin 1 // q.1 < q.2}, f e.1.1 e.1.2) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ False.elim (h0 e.1.1 e.1.2 e.2)
      rw [hLHS, hRHS, mul_zero]
  · let g : Fin n → Fin n → ℝ := fun i j ↦
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), (f i k + f j k)
    have hg : ∀ a b, g a b = g b a := fun a b ↦ by
      dsimp only [g]
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ k ≠ a ∧ k ≠ b) =
          Finset.univ.filter fun k : Fin n ↦ k ≠ b ∧ k ≠ a := by
        ext k; simp [and_comm]
      rw [hfilt]
      exact Finset.sum_congr rfl fun k _ ↦ add_comm _ _
    have hdouble : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), g i j) =
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g i j :=
      sum_filter_ne_eq_two_mul_sum_lt g hg
    have hsplit_g : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), g i j) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i),
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f i k) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i),
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f j k) := by
      simp_rw [g, Finset.sum_add_distrib]
    have hswap_j : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i),
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f j k) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i),
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f i k := by
      have hL : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i),
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f j k) =
          ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f j k else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
      have hR : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i),
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f i k) =
          ∑ j : Fin n, ∑ i : Fin n, if i ≠ j then
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ i), f j k else 0 :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_filter _ _
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j) =
          Finset.univ.filter fun k : Fin n ↦ k ≠ j ∧ k ≠ i := by
        ext k; simp [and_comm]
      by_cases hji : j ≠ i
      · simp [hji, hji.symm, hfilt]
      · simp [hji, show ¬ i ≠ j from fun h ↦ hji h.symm]
    have hinner : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i),
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f i k) =
        ((n : ℝ) - 2) * ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ i), f i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (∑ j ∈ Finset.univ.filter (· ≠ i),
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f i k) =
          ∑ j : Fin n, ∑ k : Fin n, if j ≠ i ∧ k ≠ i ∧ k ≠ j then f i k else 0 := by
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ≠ i
        · simp [hj]
        · simp [hj]
      have h2 : (∑ j : Fin n, ∑ k : Fin n, if j ≠ i ∧ k ≠ i ∧ k ≠ j then f i k else 0) =
          ∑ k : Fin n, ∑ j : Fin n, if k ≠ i ∧ j ≠ i ∧ j ≠ k then f i k else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j ≠ i <;> by_cases hki : k ≠ i <;> by_cases hkj : k ≠ j <;>
          simp [hji, hki, hkj, ne_comm]
      have h3 : (∑ k : Fin n, ∑ j : Fin n, if k ≠ i ∧ j ≠ i ∧ j ≠ k then f i k else 0) =
          ∑ k ∈ Finset.univ.filter (· ≠ i),
            ∑ _j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ k), f i k := by
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k ≠ i
        · simp [hk]
        · simp [hk]
      rw [h1, h2, h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : i ≠ k := (Finset.mem_filter.mp hk).2.symm
      rw [Finset.sum_const, card_filter_ne_ne hki, nsmul_eq_mul, Nat.cast_sub hn]
      ring
    have houter : (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ i), f i k) =
        2 * ∑ e : {q : Fin n × Fin n // q.1 < q.2}, f e.1.1 e.1.2 := by
      rw [sum_filter_ne_eq_two_mul_sum_lt f hf, sum_lt_eq_sum_upperPairs]
    dsimp only [g] at hdouble hsplit_g
    rw [houter] at hinner
    linarith [hdouble, hsplit_g, hswap_j, hinner]

/-- Sum of `edgeInd G i k + edgeInd G j k` over triples `i < j`, `k ≠ i, j`. -/
theorem sum_lt_sum_ne_ne_edgeInd_add {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), (edgeInd G i k + edgeInd G j k)) =
      2 * ((n : ℝ) - 2) * edgeCount G := by
  rw [sum_lt_sum_ne_ne_add_eq_of_symm (edgeInd G) (edgeInd_comm G),
    ← edgeCount_eq_sum_upperPairs]

/-- Linear-combination identity expressing the un-normalized numerator sum of `(2 - p) S_{ij} -
p T_{ij}` in terms of `edgeCount` and `twoPathCount`. -/
theorem sum_pairCount_linComb_eq {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
          (p : ℝ) * (pairUnionCount G i j : ℝ)) =
      -2 * ((n : ℝ) - 2) * (p : ℝ) * edgeCount G + 2 * twoPathCount G := by
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
        (p : ℝ) * (pairUnionCount G i j : ℝ))) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
          (2 * (edgeInd G i k * edgeInd G j k) - (p : ℝ) * (edgeInd G i k + edgeInd G j k)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_centeredPairContrib]
    refine Finset.sum_congr rfl fun k _ ↦ centeredPairContrib_eq_two_mul_sub p G i j k
  rw [h1]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← twoPathCount_def,
    sum_lt_sum_ne_ne_edgeInd_add]
  ring

/-- Normalized linear-combination identity expressing the sum of pair linear terms via `edgeCount`
and `twoPathCount` for `n ≥ 3` and `0 < p`. -/
theorem sum_pairCount_linComb_div_eq {n : ℕ} (hn : 3 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (G : SimpleGraph (Fin n)) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
          (p : ℝ) * (pairUnionCount G i j : ℝ)) /
          (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) =
      -2 * edgeCount G / ((2 - (p : ℝ)) ^ 2) +
        2 * twoPathCount G / (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) := by
  simp_rw [← Finset.sum_div, sum_pairCount_linComb_eq]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
  have h2p_ne : 2 - (p : ℝ) ≠ 0 := by linarith [p.2.2]
  field_simp [hn2_ne, hp_ne, h2p_ne]

/-- Relation between the `(2 / (n (n - 1)))`-averaged linear pair sum in `avgJaccardIndex` and
`linearTwoPathDiff`. -/
theorem avgJaccardLinearPart_eq_linearTwoPathDiff {n : ℕ} (hn : 3 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (G : SimpleGraph (Fin n)) :
    (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
            (p : ℝ) * (pairUnionCount G i j : ℝ)) /
            (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) =
      (4 * (p : ℝ) / (((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2)) * linearTwoPathDiff n p G := by
  rw [sum_pairCount_linComb_div_eq hn p hp0 G, linearTwoPathDiff_def]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
  have h2p_ne : 2 - (p : ℝ) ≠ 0 := by linarith [p.2.2]
  field_simp [hn_ne, hn1_ne, hn2_ne, hp_ne, h2p_ne]
  ring

/-- Rescaling identity linking the `(n - 1) (2 - p)^2 / √(8 p (1 - p))` normalization of the
average Jaccard linear part to `√(2 p / (1 - p)) * linearTwoPathDiff`. -/
theorem avgJaccardLinearPart_rescaled_eq {n : ℕ} (hn : 3 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (G : SimpleGraph (Fin n)) :
    ((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2 / Real.sqrt (8 * (p : ℝ) * (1 - (p : ℝ))) *
        ((4 * (p : ℝ) / (((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2)) * linearTwoPathDiff n p G) =
      Real.sqrt (2 * (p : ℝ) / (1 - (p : ℝ))) * linearTwoPathDiff n p G := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2p_ne : 2 - (p : ℝ) ≠ 0 := by linarith [p.2.2]
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hden_pos : 0 < Real.sqrt (8 * (p : ℝ) * (1 - (p : ℝ))) := Real.sqrt_pos.mpr (by positivity)
  have hcoeff :
      ((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2 / Real.sqrt (8 * (p : ℝ) * (1 - (p : ℝ))) *
          (4 * (p : ℝ) / (((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2)) =
        Real.sqrt (2 * (p : ℝ) / (1 - (p : ℝ))) := by
    have hlhs :
        ((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2 / Real.sqrt (8 * (p : ℝ) * (1 - (p : ℝ))) *
            (4 * (p : ℝ) / (((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2)) =
          4 * (p : ℝ) / Real.sqrt (8 * (p : ℝ) * (1 - (p : ℝ))) := by
      field_simp [hn1_ne, h2p_ne, hden_pos.ne']
    rw [hlhs]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hp0.ne', h1p_pos.ne']
    ring
  rw [← mul_assoc, hcoeff]

/-- Centered-edge decomposition of `edgeCount`:
`P_{1,n} - n(n-1)p/2 = ∑_{i < j} \tilde{I}_{ij}`. -/
theorem edgeCount_sub_mean_eq_sum_centeredEdge {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) :
    edgeCount G - (n : ℝ) * ((n : ℝ) - 1) / 2 * (p : ℝ) =
      ∑ e : {q : Fin n × Fin n // q.1 < q.2}, centeredEdge p G e.1.1 e.1.2 := by
  rw [edgeCount_eq_sum_upperPairs]
  simp_rw [centeredEdge_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_upperPairs, nsmul_eq_mul, choose_two_cast_eq]

/-- Double-sum centered-edge decomposition of `edgeCount`. -/
theorem edgeCount_sub_mean_eq_sum_lt_centeredEdge {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) :
    edgeCount G - (n : ℝ) * ((n : ℝ) - 1) / 2 * (p : ℝ) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), centeredEdge p G i j := by
  rw [edgeCount_sub_mean_eq_sum_centeredEdge, sum_lt_eq_sum_upperPairs]

/-- Pointwise centered-edge expansion of `I_{ik} I_{jk} - p^2`. -/
theorem edgeInd_mul_sub_sq_eq_centeredEdge {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) (i j k : Fin n) :
    edgeInd G i k * edgeInd G j k - (p : ℝ) ^ 2 =
      (p : ℝ) * (centeredEdge p G i k + centeredEdge p G j k) +
        centeredEdge p G i k * centeredEdge p G j k := by
  simp only [centeredEdge_def]
  ring

private lemma sum_lt_sum_ne_ne_one (n : ℕ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ _k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), (1 : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
  rw [sum_lt_eq_sum_upperPairs]
  have hterm : ∀ e : {q : Fin n × Fin n // q.1 < q.2},
      (∑ _k ∈ Finset.univ.filter (fun k ↦ k ≠ e.1.1 ∧ k ≠ e.1.2), (1 : ℝ)) =
        ((n - 2 : ℕ) : ℝ) := fun e ↦ by
    rw [Finset.sum_const, card_filter_ne_ne e.2.ne, nsmul_eq_mul, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_upperPairs, nsmul_eq_mul]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [choose_two_cast_eq, Nat.cast_sub hn]
    norm_num
    ring

/-- Centered-edge (Hoeffding) decomposition of `twoPathCount`:
`P_{2,n} - n(n-1)(n-2)p^2/2 = 2(n-2)p ∑_{i < j} \tilde{I}_{ij} + twoPathQuadTerm`. -/
theorem twoPathCount_sub_mean_eq_centeredEdge {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) :
    twoPathCount G - (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (p : ℝ) ^ 2 =
      2 * ((n : ℝ) - 2) * (p : ℝ) *
          (∑ e : {q : Fin n × Fin n // q.1 < q.2}, centeredEdge p G e.1.1 e.1.2) +
        twoPathQuadTerm n p G := by
  have hconst : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (p : ℝ) ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ _k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), (p : ℝ) ^ 2 := by
    rw [← sum_lt_sum_ne_ne_one n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    simp only [one_mul]
  rw [hconst, twoPathCount_def]
  simp_rw [← Finset.sum_sub_distrib, edgeInd_mul_sub_sq_eq_centeredEdge, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← twoPathQuadTerm_def]
  rw [sum_lt_sum_ne_ne_add_eq_of_symm (centeredEdge p G) (centeredEdge_comm p G)]
  ring

/-- Exact Hoeffding / centered-edge decomposition of `linearTwoPathDiff n p G` for `n ≥ 3` and
`0 < p`: the constant terms cancel identically, leaving only the linear centered-edge sum and the
quadratic two-path remainder. -/
theorem linearTwoPathDiff_eq_centeredEdge {n : ℕ} (hn : 3 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (G : SimpleGraph (Fin n)) :
    linearTwoPathDiff n p G =
      (1 / ((n : ℝ) * (p : ℝ))) *
          (∑ e : {q : Fin n × Fin n // q.1 < q.2}, centeredEdge p G e.1.1 e.1.2) +
        (1 / ((n : ℝ) * ((n : ℝ) - 2) * (p : ℝ) ^ 2)) * twoPathQuadTerm n p G := by
  have h1 : edgeCount G =
      (∑ e : {q : Fin n × Fin n // q.1 < q.2}, centeredEdge p G e.1.1 e.1.2) +
        (n : ℝ) * ((n : ℝ) - 1) / 2 * (p : ℝ) := by
    linarith [edgeCount_sub_mean_eq_sum_centeredEdge p G]
  have h2 : twoPathCount G =
      2 * ((n : ℝ) - 2) * (p : ℝ) *
          (∑ e : {q : Fin n × Fin n // q.1 < q.2}, centeredEdge p G e.1.1 e.1.2) +
        twoPathQuadTerm n p G +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (p : ℝ) ^ 2 := by
    linarith [twoPathCount_sub_mean_eq_centeredEdge p G]
  rw [linearTwoPathDiff_def, h1, h2]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
  field_simp [hn_ne, hn2_ne, hp_ne]
  ring

end AlgebraicDecompositions

/-! ### 3. Second moment of the quadratic two-path remainder -/

section QuadSecondMoment

private abbrev TwoPathTriple (n : ℕ) : Type :=
  Σ e : {q : Fin n × Fin n // q.1 < q.2}, {k : Fin n // k ≠ e.1.1 ∧ k ≠ e.1.2}

private noncomputable def twoPathTerm (p : unitInterval) {n : ℕ} (t : TwoPathTriple n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  centeredEdge p G t.1.1.1 t.2.1 * centeredEdge p G t.1.1.2 t.2.1

@[fun_prop]
private lemma measurable_twoPathTerm (p : unitInterval) {n : ℕ} (t : TwoPathTriple n) :
    Measurable (twoPathTerm p t) :=
  (measurable_centeredEdge p t.1.1.1 t.2.1).mul (measurable_centeredEdge p t.1.1.2 t.2.1)

private lemma twoPathQuadTerm_eq_sum_triple (n : ℕ) (p : unitInterval)
    (G : SimpleGraph (Fin n)) :
    twoPathQuadTerm n p G = ∑ t : TwoPathTriple n, twoPathTerm p t G := by
  rw [twoPathQuadTerm_def, sum_lt_eq_sum_upperPairs, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun k : Fin n ↦ k ≠ e.1.1 ∧ k ≠ e.1.2)]
  let eqv : {k : Fin n // k ≠ e.1.1 ∧ k ≠ e.1.2} ≃
      {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ e.1.1 ∧ k ≠ e.1.2} :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm

private lemma card_twoPathTriple (n : ℕ) :
    Fintype.card (TwoPathTriple n) = n.choose 2 * (n - 2) := by
  rw [Fintype.card_sigma]
  have hterm : ∀ e : {q : Fin n × Fin n // q.1 < q.2},
      Fintype.card {k : Fin n // k ≠ e.1.1 ∧ k ≠ e.1.2} = n - 2 := fun e ↦ by
    let eqv : {k : Fin n // k ≠ e.1.1 ∧ k ≠ e.1.2} ≃
        {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ e.1.1 ∧ k ≠ e.1.2} :=
      { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_coe, card_filter_ne_ne e.2.ne]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_upperPairs, smul_eq_mul]

private def twoPathEdgePair {n : ℕ} (t : TwoPathTriple n) : Finset (Sym2 (Fin n)) :=
  {s(t.1.1.1, t.2.1), s(t.1.1.2, t.2.1)}

private lemma twoPathEdge_ne {n : ℕ} (t : TwoPathTriple n) :
    s(t.1.1.1, t.2.1) ≠ s(t.1.1.2, t.2.1) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact t.1.2.ne h1
  · exact t.2.2.1 h1.symm

private lemma card_twoPathEdgePair {n : ℕ} (t : TwoPathTriple n) :
    (twoPathEdgePair t).card = 2 :=
  Finset.card_pair (twoPathEdge_ne t)

private lemma twoPathEdgePair_injective {n : ℕ} :
    Function.Injective (twoPathEdgePair (n := n)) := by
  rintro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, ⟨k₁, hki₁, hkj₁⟩⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, ⟨k₂, hki₂, hkj₂⟩⟩ heq
  dsimp only [twoPathEdgePair] at heq
  have hne₁ : s(i₁, k₁) ≠ s(j₁, k₁) := twoPathEdge_ne ⟨⟨⟨i₁, j₁⟩, hij₁⟩, ⟨k₁, hki₁, hkj₁⟩⟩
  have hmem₁ : s(i₁, k₁) ∈ ({s(i₂, k₂), s(j₂, k₂)} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  have hmem₂ : s(j₁, k₁) ∈ ({s(i₂, k₂), s(j₂, k₂)} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
  have hijk : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
    rcases hmem₁ with h1 | h1
    · have h2 : s(j₁, k₁) = s(j₂, k₂) := hmem₂.resolve_left (fun h ↦ hne₁ (h1.trans h.symm))
      rcases Sym2.eq_iff.mp h1 with ⟨hi, hk⟩ | ⟨hi, hk⟩
      · subst hi hk
        rcases Sym2.eq_iff.mp h2 with ⟨hj, _⟩ | ⟨_, hkj⟩
        · exact ⟨rfl, hj, rfl⟩
        · exact False.elim (hkj₂ hkj)
      · subst hi hk
        rcases Sym2.eq_iff.mp h2 with ⟨_, hki⟩ | ⟨hjk, _⟩
        · exact False.elim (hki₂ hki.symm)
        · exact False.elim (hij₁.ne hjk.symm)
    · have h2 : s(j₁, k₁) = s(i₂, k₂) := hmem₂.resolve_right (fun h ↦ hne₁ (h1.trans h.symm))
      rcases Sym2.eq_iff.mp h1 with ⟨hi, hk⟩ | ⟨hi, hk⟩
      · subst hi hk
        rcases Sym2.eq_iff.mp h2 with ⟨hji, _⟩ | ⟨_, hki⟩
        · exact False.elim (lt_asymm (hij₁.trans_eq hji) hij₂)
        · exact False.elim (hki₂ hki)
      · subst hi hk
        rcases Sym2.eq_iff.mp h2 with ⟨_, hjk⟩ | ⟨hjk, _⟩
        · exact False.elim (hkj₂ hjk.symm)
        · exact False.elim (hij₁.ne hjk.symm)
  rcases hijk with ⟨rfl, rfl, rfl⟩
  rfl

private lemma centeredEdge_congr_edgeSet_inter {n : ℕ} (p : unitInterval)
    {S : Set (Sym2 (Fin n))} {a b : Fin n} (hab : s(a, b) ∈ S) {G₁ G₂ : SimpleGraph (Fin n)}
    (h : G₁.edgeSet ∩ S = G₂.edgeSet ∩ S) :
    centeredEdge p G₁ a b = centeredEdge p G₂ a b := by
  have hadj : G₁.Adj a b ↔ G₂.Adj a b := by
    have hm : s(a, b) ∈ G₁.edgeSet ∩ S ↔ s(a, b) ∈ G₂.edgeSet ∩ S := by rw [h]
    simpa [SimpleGraph.mem_edgeSet, hab] using hm
  by_cases h1 : G₁.Adj a b
  · simp [centeredEdge_def, h1, hadj.mp h1]
  · simp [centeredEdge_def, h1, mt hadj.mpr h1]

private lemma integral_twoPathTerm_mul_of_ne {n : ℕ} (p : unitInterval)
    {t₁ t₂ : TwoPathTriple n} (hne : t₁ ≠ t₂) :
    ∫ G : SimpleGraph (Fin n), twoPathTerm p t₁ G * twoPathTerm p t₂ G ∂G(Fin n, p) = 0 := by
  have hpair_ne : twoPathEdgePair t₁ ≠ twoPathEdgePair t₂ := twoPathEdgePair_injective.ne hne
  have hnot_sub : ¬ twoPathEdgePair t₁ ⊆ twoPathEdgePair t₂ := fun hsub ↦
    hpair_ne (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_twoPathEdgePair, card_twoPathEdgePair]))
  obtain ⟨e₀, he₀₁, he₀₂⟩ := Finset.not_subset.mp hnot_sub
  dsimp only [twoPathEdgePair] at he₀₁
  simp only [Finset.mem_insert, Finset.mem_singleton] at he₀₁
  have hnot_mem : ∀ e ∈ twoPathEdgePair t₂, e ≠ e₀ := fun e he h ↦ he₀₂ (h ▸ he)
  have hf₁ : s(t₂.1.1.1, t₂.2.1) ≠ e₀ := hnot_mem _ (by simp [twoPathEdgePair])
  have hf₂ : s(t₂.1.1.2, t₂.2.1) ≠ e₀ := hnot_mem _ (by simp [twoPathEdgePair])
  rcases he₀₁ with rfl | rfl
  · let f : SimpleGraph (Fin n) → ℝ := fun G ↦ centeredEdge p G t₁.1.1.1 t₁.2.1
    let g : SimpleGraph (Fin n) → ℝ :=
      fun G ↦ centeredEdge p G t₁.1.1.2 t₁.2.1 * twoPathTerm p t₂ G
    have hprod : (fun G ↦ twoPathTerm p t₁ G * twoPathTerm p t₂ G) = fun G ↦ f G * g G := by
      ext G; dsimp only [f, g, twoPathTerm]; ring
    let S : Set (Sym2 (Fin n)) := {s(t₁.1.1.1, t₁.2.1)}
    let T : Set (Sym2 (Fin n)) := Sᶜ
    have hind : IndepFun f g G(Fin n, p) := by
      refine indepFun_of_disjoint_edgeSet_blocks (S := S) (T := T) disjoint_compl_right
        (fun G₁ G₂ h ↦ ?_) (fun G₁ G₂ h ↦ ?_) p
      · exact centeredEdge_congr_edgeSet_inter p (Set.mem_singleton _) h
      · have h1 : s(t₁.1.1.2, t₁.2.1) ∈ T :=
          (Set.mem_compl_iff _ _).mpr (by simpa [S] using (twoPathEdge_ne t₁).symm)
        have h2 : s(t₂.1.1.1, t₂.2.1) ∈ T :=
          (Set.mem_compl_iff _ _).mpr (by simpa [S] using hf₁)
        have h3 : s(t₂.1.1.2, t₂.2.1) ∈ T :=
          (Set.mem_compl_iff _ _).mpr (by simpa [S] using hf₂)
        dsimp only [g, twoPathTerm]
        rw [centeredEdge_congr_edgeSet_inter p h1 h, centeredEdge_congr_edgeSet_inter p h2 h,
          centeredEdge_congr_edgeSet_inter p h3 h]
    rw [hprod, hind.integral_fun_mul_eq_mul_integral
      (measurable_centeredEdge p t₁.1.1.1 t₁.2.1).aestronglyMeasurable
      ((measurable_centeredEdge p t₁.1.1.2 t₁.2.1).mul
        (measurable_twoPathTerm p t₂)).aestronglyMeasurable]
    change (∫ G, centeredEdge p G t₁.1.1.1 t₁.2.1 ∂G(Fin n, p)) * (∫ G, g G ∂G(Fin n, p)) = 0
    rw [integral_centeredEdge p t₁.2.2.1.symm, zero_mul]
  · let f : SimpleGraph (Fin n) → ℝ := fun G ↦ centeredEdge p G t₁.1.1.2 t₁.2.1
    let g : SimpleGraph (Fin n) → ℝ :=
      fun G ↦ centeredEdge p G t₁.1.1.1 t₁.2.1 * twoPathTerm p t₂ G
    have hprod : (fun G ↦ twoPathTerm p t₁ G * twoPathTerm p t₂ G) = fun G ↦ f G * g G := by
      ext G; dsimp only [f, g, twoPathTerm]; ring
    let S : Set (Sym2 (Fin n)) := {s(t₁.1.1.2, t₁.2.1)}
    let T : Set (Sym2 (Fin n)) := Sᶜ
    have hind : IndepFun f g G(Fin n, p) := by
      refine indepFun_of_disjoint_edgeSet_blocks (S := S) (T := T) disjoint_compl_right
        (fun G₁ G₂ h ↦ ?_) (fun G₁ G₂ h ↦ ?_) p
      · exact centeredEdge_congr_edgeSet_inter p (Set.mem_singleton _) h
      · have h1 : s(t₁.1.1.1, t₁.2.1) ∈ T :=
          (Set.mem_compl_iff _ _).mpr (by simpa [S] using twoPathEdge_ne t₁)
        have h2 : s(t₂.1.1.1, t₂.2.1) ∈ T :=
          (Set.mem_compl_iff _ _).mpr (by simpa [S] using hf₁)
        have h3 : s(t₂.1.1.2, t₂.2.1) ∈ T :=
          (Set.mem_compl_iff _ _).mpr (by simpa [S] using hf₂)
        dsimp only [g, twoPathTerm]
        rw [centeredEdge_congr_edgeSet_inter p h1 h, centeredEdge_congr_edgeSet_inter p h2 h,
          centeredEdge_congr_edgeSet_inter p h3 h]
    rw [hprod, hind.integral_fun_mul_eq_mul_integral
      (measurable_centeredEdge p t₁.1.1.2 t₁.2.1).aestronglyMeasurable
      ((measurable_centeredEdge p t₁.1.1.1 t₁.2.1).mul
        (measurable_twoPathTerm p t₂)).aestronglyMeasurable]
    change (∫ G, centeredEdge p G t₁.1.1.2 t₁.2.1 ∂G(Fin n, p)) * (∫ G, g G ∂G(Fin n, p)) = 0
    rw [integral_centeredEdge p t₁.2.2.2.symm, zero_mul]

private lemma integral_twoPathTerm_sq {n : ℕ} (p : unitInterval) (t : TwoPathTriple n) :
    ∫ G : SimpleGraph (Fin n), twoPathTerm p t G * twoPathTerm p t G ∂G(Fin n, p) =
      (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := by
  let f : SimpleGraph (Fin n) → ℝ := fun G ↦ centeredEdge p G t.1.1.1 t.2.1 ^ 2
  let g : SimpleGraph (Fin n) → ℝ := fun G ↦ centeredEdge p G t.1.1.2 t.2.1 ^ 2
  have hprod : (fun G ↦ twoPathTerm p t G * twoPathTerm p t G) = fun G ↦ f G * g G := by
    ext G; dsimp only [f, g, twoPathTerm]; ring
  let S : Set (Sym2 (Fin n)) := {s(t.1.1.1, t.2.1)}
  let T : Set (Sym2 (Fin n)) := Sᶜ
  have hind : IndepFun f g G(Fin n, p) := by
    refine indepFun_of_disjoint_edgeSet_blocks (S := S) (T := T) disjoint_compl_right
      (fun G₁ G₂ h ↦ ?_) (fun G₁ G₂ h ↦ ?_) p
    · dsimp only [f]
      rw [centeredEdge_congr_edgeSet_inter p (Set.mem_singleton _) h]
    · have h1 : s(t.1.1.2, t.2.1) ∈ T :=
        (Set.mem_compl_iff _ _).mpr (by simpa [S] using (twoPathEdge_ne t).symm)
      dsimp only [g]
      rw [centeredEdge_congr_edgeSet_inter p h1 h]
  rw [hprod, hind.integral_fun_mul_eq_mul_integral
    ((measurable_centeredEdge p t.1.1.1 t.2.1).pow_const 2).aestronglyMeasurable
    ((measurable_centeredEdge p t.1.1.2 t.2.1).pow_const 2).aestronglyMeasurable]
  change (∫ G, f G ∂G(Fin n, p)) * (∫ G, g G ∂G(Fin n, p)) = _
  dsimp only [f, g]
  rw [integral_sq_centeredEdge p t.2.2.1.symm, integral_sq_centeredEdge p t.2.2.2.symm]
  ring

/-- Exact second moment of the quadratic two-path remainder `twoPathQuadTerm n p` under
`G(Fin n, p)`. -/
theorem integral_sq_twoPathQuadTerm {n : ℕ} (p : unitInterval) :
    ∫ G : SimpleGraph (Fin n), twoPathQuadTerm n p G ^ 2 ∂G(Fin n, p) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := by
  have hsq : (fun G : SimpleGraph (Fin n) ↦ twoPathQuadTerm n p G ^ 2) =
      fun G ↦ ∑ t₁ : TwoPathTriple n, ∑ t₂ : TwoPathTriple n,
        twoPathTerm p t₁ G * twoPathTerm p t₂ G := by
    ext G
    rw [twoPathQuadTerm_eq_sum_triple, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hsq, integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  have hrow : ∀ t₁ : TwoPathTriple n,
      (∫ G : SimpleGraph (Fin n),
        ∑ t₂ : TwoPathTriple n, twoPathTerm p t₁ G * twoPathTerm p t₂ G ∂G(Fin n, p)) =
        (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := fun t₁ ↦ by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _,
      Finset.sum_eq_single t₁]
    · exact integral_twoPathTerm_sq p t₁
    · intro t₂ _ hne
      exact integral_twoPathTerm_mul_of_ne p hne.symm
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ t₁))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, card_twoPathTriple, nsmul_eq_mul,
    Nat.cast_mul]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [choose_two_cast_eq, Nat.cast_sub hn]
    norm_num
    ring

end QuadSecondMoment

/-! ### 4. Central limit theorem for `linearTwoPathDiff` -/

section LinearPartCLT

private lemma tendsto_natCast_of_tendsto_mul_unitInterval {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ mul_le_of_le_one_right (Nat.cast_nonneg n) (p n).2.2) hp

private lemma tendsto_sq_mul_p_mul_one_sub {p : ℕ → unitInterval}
    (hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (hp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ) * (1 - (p n : ℝ))) atTop atTop := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp1
  rw [tendsto_atTop] at hp1 hp2 ⊢
  intro M
  filter_upwards [hn_top.eventually_ge_atTop 1, hp1 (2 * M), hp2 (2 * M)] with n hn1 hnp1 hnp2
  rcases le_or_gt (p n : ℝ) (1 / 2) with hle | hgt
  · have h1p : (1 / 2 : ℝ) ≤ 1 - (p n : ℝ) := by linarith
    have hn_sq : (n : ℝ) * (p n : ℝ) ≤ (n : ℝ) ^ 2 * (p n : ℝ) := by
      have hnp_nn : 0 ≤ (n : ℝ) * (p n : ℝ) := mul_nonneg (Nat.cast_nonneg n) (p n).2.1
      calc (n : ℝ) * (p n : ℝ) = 1 * ((n : ℝ) * (p n : ℝ)) := (one_mul _).symm
        _ ≤ (n : ℝ) * ((n : ℝ) * (p n : ℝ)) := mul_le_mul_of_nonneg_right hn1 hnp_nn
        _ = (n : ℝ) ^ 2 * (p n : ℝ) := by ring
    calc M = (2 * M) * (1 / 2) := by ring
      _ ≤ ((n : ℝ) * (p n : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_right hnp1 (by norm_num)
      _ ≤ ((n : ℝ) ^ 2 * (p n : ℝ)) * (1 - (p n : ℝ)) :=
          mul_le_mul hn_sq h1p (by norm_num) (mul_nonneg (sq_nonneg _) (p n).2.1)
  · have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
    calc M = (1 / 2 : ℝ) * (2 * M) := by ring
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * (1 - (p n : ℝ))) :=
          mul_le_mul_of_nonneg_left hnp2 (by norm_num)
      _ ≤ (p n : ℝ) * ((n : ℝ) ^ 2 * (1 - (p n : ℝ))) :=
          mul_le_mul_of_nonneg_right hgt.le (mul_nonneg (sq_nonneg _) h1p_nn)
      _ = (n : ℝ) ^ 2 * (p n : ℝ) * (1 - (p n : ℝ)) := by ring

/-- **Central limit theorem for the linear-two-path combination**:
if `n * p n → ∞` and `n^2 * (1 - p n) → ∞`, then
`√(2 * p n / (1 - p n)) * (-P_{1,n} / (n * p n) + P_{2,n} / (n * (n - 2) * (p n)^2))`
converges in distribution to the standard normal law `gaussianReal 0 1` under `G(Fin n, p n)`. -/
theorem linearTwoPathDiff_tendstoInDistribution {p : ℕ → unitInterval}
    (hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (hp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        Real.sqrt (2 * (p n : ℝ) / (1 - (p n : ℝ))) * linearTwoPathDiff n (p n) G)
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  classical
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp1
  have hnp1p_top := tendsto_sq_mul_p_mul_one_sub hp1 hp2
  have hp_pos_ev : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [hp1.eventually_gt_atTop 0] with n hnp
    exact (mul_pos_iff_of_pos_left (by
      by_contra hle
      have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg n)
      simp [hn0] at hnp)).mp hnp
  have hp_lt_one_ev : ∀ᶠ n in atTop, (p n : ℝ) < 1 := by
    filter_upwards [hp2.eventually_gt_atTop 0] with n hnp
    have h1p : 0 < 1 - (p n : ℝ) := (mul_pos_iff_of_pos_left (by
      by_contra hle
      have hn0 : (n : ℝ) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg (n : ℝ))
      simp [hn0] at hnp)).mp hnp
    linarith
  let cL : ℕ → ℝ := fun n ↦
    Real.sqrt (2 * (p n : ℝ) / (1 - (p n : ℝ))) / ((n : ℝ) * (p n : ℝ))
  let cQ : ℕ → ℝ := fun n ↦
    Real.sqrt (2 * (p n : ℝ) / (1 - (p n : ℝ))) / ((n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ) ^ 2)
  let L : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ := fun n G ↦
    cL n * ∑ e : {q : Fin n × Fin n // q.1 < q.2}, centeredEdge (p n) G e.1.1 e.1.2
  let Q : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ := fun n G ↦
    cQ n * twoPathQuadTerm n (p n) G
  let k : ℕ → ℕ := fun n ↦ n.choose 2
  let eEquiv : ∀ n, Fin (k n) ≃ {q : Fin n × Fin n // q.1 < q.2} :=
    fun n ↦ (Fintype.equivFinOfCardEq (card_upperPairs n)).symm
  let X : (n : ℕ) → ℕ → SimpleGraph (Fin n) → ℝ := fun n m G ↦
    if hm : m < k n then
      cL n * centeredEdge (p n) G (eEquiv n ⟨m, hm⟩).1.1 (eEquiv n ⟨m, hm⟩).1.2
    else 0
  have hX_sum : ∀ n (G : SimpleGraph (Fin n)), (∑ m ∈ Finset.range (k n), X n m G) = L n G := by
    intro n G
    dsimp only [L]
    rw [← Finset.sum_coe_sort (Finset.range (k n)), Finset.mul_sum]
    let eqv : {m : ℕ // m ∈ Finset.range (k n)} ≃ {q : Fin n × Fin n // q.1 < q.2} :=
      { toFun := fun m ↦ eEquiv n ⟨m.1, Finset.mem_range.mp m.2⟩
        invFun := fun e ↦ ⟨((eEquiv n).symm e).1, Finset.mem_range.mpr ((eEquiv n).symm e).2⟩
        left_inv := fun m ↦ by ext; simp
        right_inv := fun e ↦ by simp }
    refine Fintype.sum_equiv eqv _ _ fun m ↦ ?_
    have hm : m.1 < k n := Finset.mem_range.mp m.2
    simp [X, hm, eqv]
  have hLindeberg : IsLindebergArray X k (fun n ↦ G(Fin n, p n)) := by
    rw [isLindebergArray_iff]
    refine ⟨fun n m _ ↦ memLp_two_binomialRandom_fun (p n) (X n m), fun ε hε ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp_pos_ev, hp_lt_one_ev, hn_top.eventually_ge_atTop 1,
      hnp1p_top.eventually_gt_atTop (2 / ε ^ 2)] with n hp0 hp1_lt hn1 hbig
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp1_lt
    have hcL_sq : cL n ^ 2 = 2 / ((n : ℝ) ^ 2 * (p n : ℝ) * (1 - (p n : ℝ))) := by
      dsimp only [cL]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne', hp0.ne', h1p_pos.ne']
    have hcL_lt : cL n < ε := by
      have hcL_nn : 0 ≤ cL n := by dsimp only [cL]; positivity
      have hcL_sq_lt : cL n ^ 2 < ε ^ 2 := by
        rw [hcL_sq, div_lt_iff₀ (by positivity)]
        have hlt := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hbig
        linarith
      nlinarith [sq_nonneg (cL n - ε)]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hemp : {G : SimpleGraph (Fin n) | ε < |X n m G|} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      dsimp only [X]
      split_ifs with hm
      · rw [abs_mul, abs_of_nonneg (by dsimp only [cL]; positivity)]
        calc cL n * |centeredEdge (p n) G _ _|
            ≤ cL n * 1 := mul_le_mul_of_nonneg_left (abs_centeredEdge_le_one _ _ _ _)
              (by dsimp only [cL]; positivity)
          _ = cL n := mul_one _
          _ ≤ ε := hcL_lt.le
      · simpa using hε.le
    simp [hemp]
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) G(Fin n, p n) := by
    intro n
    let idx : Finset.range (k n) → {q : Fin n × Fin n // q.1 < q.2} :=
      fun m ↦ eEquiv n ⟨m.1, Finset.mem_range.mp m.2⟩
    have hidx : Function.Injective idx := by
      intro m₁ m₂ hm
      have hfin : (⟨m₁.1, Finset.mem_range.mp m₁.2⟩ : Fin (k n)) =
          ⟨m₂.1, Finset.mem_range.mp m₂.2⟩ := (eEquiv n).injective hm
      exact Subtype.ext (congrArg Fin.val hfin)
    have hbase := ((iIndepFun_edgeInd_upperPairs (p n)).precomp hidx).comp
      (fun _ x ↦ cL n * (x - (p n : ℝ))) (fun _ ↦ by fun_prop)
    have heq : (fun m : Finset.range (k n) ↦
        (fun x ↦ cL n * (x - (p n : ℝ))) ∘
          fun G : SimpleGraph (Fin n) ↦ edgeInd G (idx m).1.1 (idx m).1.2) =
        (Finset.range (k n)).restrict (X n) := by
      ext m G
      have hm : m.1 < k n := Finset.mem_range.mp m.2
      simp [Finset.restrict, X, hm, idx, centeredEdge_def]
    rwa [heq] at hbase
  have hmean : ∀ n, ∀ m < k n, ∫ G, X n m G ∂G(Fin n, p n) = 0 := by
    intro n m hm
    simp only [X, hm, ↓reduceDIte]
    rw [integral_const_mul, integral_centeredEdge (p n) (eEquiv n ⟨m, hm⟩).2.ne, mul_zero]
  have hvar :
      Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ G, X n m G ^ 2 ∂G(Fin n, p n))
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one]
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hp_pos_ev, hp_lt_one_ev, hn_top.eventually_ge_atTop 2] with n hp0 hp1_lt hn2
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp1_lt
    have hterm : ∀ m ∈ Finset.range (k n),
        ∫ G, X n m G ^ 2 ∂G(Fin n, p n) = 2 / (n : ℝ) ^ 2 := fun m hm ↦ by
      have hm' : m < k n := Finset.mem_range.mp hm
      have hrew : (fun G ↦ X n m G ^ 2) =
          fun G ↦ cL n ^ 2 *
            centeredEdge (p n) G (eEquiv n ⟨m, hm'⟩).1.1 (eEquiv n ⟨m, hm'⟩).1.2 ^ 2 := by
        ext G; simp [X, hm', mul_pow]
      rw [hrew, integral_const_mul, integral_sq_centeredEdge (p n) (eEquiv n ⟨m, hm'⟩).2.ne]
      dsimp only [cL]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne', hp0.ne', h1p_pos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [k]
    rw [choose_two_cast_eq]
    field_simp [hn_pos.ne']
  have hL_sum_dist :
      TendstoInDistribution (fun n G ↦ ∑ m ∈ Finset.range (k n), X n m G)
        atTop Z (fun n ↦ G(Fin n, p n)) P' :=
    hLindeberg.tendstoInDistribution_sum hindep hmean hvar hZ
  have hL_dist : TendstoInDistribution L atTop Z (fun n ↦ G(Fin n, p n)) P' := by
    simpa only [hX_sum] using hL_sum_dist
  have hQ_sq_tend :
      Tendsto (fun n ↦ ∫ G : SimpleGraph (Fin n), ‖Q n G‖ ^ 2 ∂G(Fin n, p n)) atTop (𝓝 0) := by
    have h2np : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * (p n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hp1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2np
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hp_pos_ev, hp_lt_one_ev, hn_top.eventually_ge_atTop 3] with n hp0 hp1_lt hn3
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp1_lt
    have hrew : (fun G : SimpleGraph (Fin n) ↦ ‖Q n G‖ ^ 2) =
        fun G ↦ cQ n ^ 2 * twoPathQuadTerm n (p n) G ^ 2 := by
      ext G
      simp only [Q, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hrew, integral_const_mul, integral_sq_twoPathQuadTerm]
    have hcq_eq : cQ n ^ 2 *
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ 2) =
        ((n : ℝ) - 1) * (1 - (p n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ)) := by
      dsimp only [cQ]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne', hn2_pos.ne', hp0.ne', h1p_pos.ne']
    rw [hcq_eq]
    have hnum_le : ((n : ℝ) - 1) * (1 - (p n : ℝ)) ≤ 2 * ((n : ℝ) - 2) := by
      have h1 : (n : ℝ) - 1 ≤ 2 * ((n : ℝ) - 2) := by linarith
      have h2 : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 (p n).2.1
      nlinarith
    calc ((n : ℝ) - 1) * (1 - (p n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ))
        ≤ 2 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 2 / ((n : ℝ) * (p n : ℝ)) := by
          field_simp [hn_pos.ne', hn2_pos.ne', hp0.ne']
  have hY_aem : ∀ n, AEMeasurable (fun G : SimpleGraph (Fin n) ↦
      Real.sqrt (2 * (p n : ℝ) / (1 - (p n : ℝ))) * linearTwoPathDiff n (p n) G)
      G(Fin n, p n) := fun n ↦
    (measurable_const.mul (measurable_linearTwoPathDiff n (p n))).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hL_dist hY_aem fun ε hε ↦ ?_
  have hcheb_lim : Tendsto (fun n ↦ (∫ G, ‖Q n G‖ ^ 2 ∂G(Fin n, p n)) / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hQ_sq_tend.div_const (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb_lim
  filter_upwards [hp_pos_ev, hn_top.eventually_ge_atTop 3] with n hp0 hn3
  have hn3' : 3 ≤ n := by exact_mod_cast hn3
  have hpt : ∀ G : SimpleGraph (Fin n),
      Real.sqrt (2 * (p n : ℝ) / (1 - (p n : ℝ))) * linearTwoPathDiff n (p n) G =
        L n G + Q n G := fun G ↦ by
    rw [linearTwoPathDiff_eq_centeredEdge hn3' (p n) hp0 G]
    dsimp only [L, Q, cL, cQ]
    ring
  have hset : {G : SimpleGraph (Fin n) |
      ε ≤ dist (Real.sqrt (2 * (p n : ℝ) / (1 - (p n : ℝ))) * linearTwoPathDiff n (p n) G)
        (L n G)} = {G : SimpleGraph (Fin n) | ε ≤ ‖Q n G‖} := by
    ext G
    simp only [Set.mem_ofPred_eq, hpt G, Real.dist_eq, add_sub_cancel_left, Real.norm_eq_abs]
  rw [hset, Measure.real]
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq
    (integrable_binomialRandom_fun (p n) (fun G ↦ ‖Q n G‖ ^ 2)) hε
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hint_nn : 0 ≤ (∫ G, ‖Q n G‖ ^ 2 ∂G(Fin n, p n)) / ε ^ 2 :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg ε)
  rwa [ENNReal.toReal_ofReal hint_nn] at htoReal

end LinearPartCLT

end Papers.arxiv_2311_09804
