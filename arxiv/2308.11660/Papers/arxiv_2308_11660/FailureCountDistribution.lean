module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Density.OrderStatistic
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import Papers.arxiv_2308_11660.ModelAndDuration
public import TauCeti.Probability.Distributions.PoissonBinomial.Count

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.Cdf

/-!
# Distribution and Expectation of Observed Failure Count $K$

Formalizes the failure-count distribution and expectation analysis in Section 3 of K. K. Anakha and
V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for Lifetime Data Analysis*
(`arXiv:2308.11660v1`, `mixture.tex:149-160`):

1. **Paper's unconditioned binomial weights (`mixture.tex:154, 159`)**:
   - `paperFailureMass` and `paperExpectedFailures`, together with the abstract normalization
     disproof `sum_paperFailureMass_lt_one` and concrete i.i.d. `weibullRateMeasure 1 1` `Fin 2`
     counterexamples (`integral_sum_paperFailureMass_fin2_eq_half` and
     `integral_paperExpectedFailures_fin2_ne_integral_observedFailureCount`).
2. **Repaired conditional binomial law of $K$ given $X_{m:n}$ (`README.md#formalization-notes` Item
   1)**:
   - `condAdditionalFailureMass` ($P(K = r \mid X_{m:n} = q) = \binom{n-m}{r-m} q_S^{r-m}
     (1 - q_S)^{n-r}$), normalization (`sum_condAdditionalFailureMass_eq_one`), conditional
     expectation (`condExpectedFailures_eq`), sample-path identity
     `observedFailureCount_eq_add_card_upper`, and exact i.i.d. disintegration theorem
     `measureReal_threshold_and_observedFailureCount_eq_integral` via
     `ProbabilityTheory.measureReal_threshold_and_sum_upperOrderStats_eq_integral` and
     `TauCeti.Probability.hasLaw_card_filter_mem_pi`.

## Main declarations

- `Papers.arxiv_2308_11660.paperFailureMass`,
  `Papers.arxiv_2308_11660.paperExpectedFailures`,
  `Papers.arxiv_2308_11660.condAdditionalFailureMass`
- `Papers.arxiv_2308_11660.sum_paperFailureMass_lt_one`,
  `Papers.arxiv_2308_11660.sum_condAdditionalFailureMass_eq_one`,
  `Papers.arxiv_2308_11660.condExpectedFailures_eq`
- `Papers.arxiv_2308_11660.observedFailureCount_eq_add_card_upper`,
  `Papers.arxiv_2308_11660.measureReal_threshold_and_observedFailureCount_eq_integral`
- `Papers.arxiv_2308_11660.integral_sum_paperFailureMass_fin2_eq_half`,
  `Papers.arxiv_2308_11660.integral_paperExpectedFailures_fin2_ne_integral_observedFailureCount`

## Source correspondence

- `mixture.tex:153-160` (distribution and expectation of $K$): `paperFailureMass`,
  `paperExpectedFailures`, `condAdditionalFailureMass`, `sum_condAdditionalFailureMass_eq_one`,
  `condExpectedFailures_eq`, `observedFailureCount_eq_add_card_upper`,
  `measureReal_threshold_and_observedFailureCount_eq_integral`, `sum_paperFailureMass_lt_one`,
  `integral_sum_paperFailureMass_fin2_eq_half`,
  `integral_paperExpectedFailures_fin2_ne_integral_observedFailureCount`.

## Formalization Notes

- `mixture.tex:154, 159` (`README.md#formalization-notes` Item 1): `sum_paperFailureMass_lt_one`,
  `integral_sum_paperFailureMass_fin2_eq_half`,
  `integral_paperExpectedFailures_fin2_ne_integral_observedFailureCount`.
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Distribution and Expectation of Observed Failure Count $K$ -/

section FailureCountDistribution

private lemma Icc_zero_eq_range (n : ℕ) : Finset.Icc 0 n = Finset.range (n + 1) := by
  ext r
  simp

/-- The paper's binomial probability term $\binom{n}{r} p^r (1 - p)^{n - r}$ at cumulative failure
probability $p = F(T^*; \theta)$ (`mixture.tex:154`). -/
@[expose] def paperFailureMass (n r : ℕ) (p : ℝ) : ℝ :=
  (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)

/-- Definitional expansion of `paperFailureMass`. -/
theorem paperFailureMass_def (n r : ℕ) (p : ℝ) :
    paperFailureMass n r p = (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) := rfl

/-- The paper's truncated binomial expectation formula
$\sum_{r=m}^n r \binom{n}{r} p^r (1 - p)^{n - r}$ (`mixture.tex:159`). -/
@[expose] def paperExpectedFailures (n m : ℕ) (p : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc m n, (r : ℝ) * paperFailureMass n r p

/-- Definitional expansion of `paperExpectedFailures`. -/
theorem paperExpectedFailures_def (n m : ℕ) (p : ℝ) :
    paperExpectedFailures n m p =
      ∑ r ∈ Finset.Icc m n, (r : ℝ) * paperFailureMass n r p := rfl

/-- When $m = 0$, the binomial masses `paperFailureMass n r p` sum to $1$ over $0 \le r \le n$. -/
theorem sum_paperFailureMass_zero_eq_one (n : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.Icc 0 n, paperFailureMass n r p = 1 := by
  have hbinom := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at hbinom
  rw [Icc_zero_eq_range, ← hbinom]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [paperFailureMass_def]
  ring

/-- **Disproof of normalization for unconditioned `paperFailureMass` on `m ≤ r ≤ n`
(`mixture.tex:154`, `README.md#formalization-notes` Item 1)**: whenever $1 \le m$ and $0 < p < 1$,
the sum
$\sum_{r=m}^n \binom{n}{r} p^r (1 - p)^{n - r}$ is strictly less than $1$ because the positive
lower-tail terms $0 \le r < m$ are omitted. -/
theorem sum_paperFailureMass_lt_one {n m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ r ∈ Finset.Icc m n, paperFailureMass n r p < 1 := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hnonneg : ∀ r ∈ Finset.Icc 0 n, 0 ≤ paperFailureMass n r p := by
    intro r _
    rw [paperFailureMass_def]
    positivity
  have hsub : Finset.Icc m n ⊆ Finset.Icc 0 n :=
    Finset.Icc_subset_Icc (Nat.zero_le m) le_rfl
  have h0_mem : 0 ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩
  have h0_notMem : 0 ∉ Finset.Icc m n := by
    simp only [Finset.mem_Icc, not_and]
    intro h0m
    omega
  have h0_pos : 0 < paperFailureMass n 0 p := by
    rw [paperFailureMass_def, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
      one_mul, one_mul]
    exact pow_pos h1mp n
  have hlt : ∑ r ∈ Finset.Icc m n, paperFailureMass n r p <
      ∑ r ∈ Finset.Icc 0 n, paperFailureMass n r p :=
    Finset.sum_lt_sum_of_subset hsub h0_mem h0_notMem h0_pos fun r hr _ ↦ hnonneg r hr
  rwa [sum_paperFailureMass_zero_eq_one n p] at hlt

/-- The **repaired conditional probability mass** of observing $r \in \{m, \dots, n\}$ total
failures under T1–T2 mixture censoring given $X_{m:n} = x$, where each of the remaining $n - m$
units fails in $(x, x + S]$ independently with conditional probability
$q = \frac{F(x + S) - F(x)}{1 - F(x)}$:
$P(K = r \mid X_{m:n} = x) = \binom{n - m}{r - m} q^{r - m} (1 - q)^{n - r}$. -/
@[expose] def condAdditionalFailureMass (n m r : ℕ) (q : ℝ) : ℝ :=
  ((n - m).choose (r - m) : ℝ) * q ^ (r - m) * (1 - q) ^ (n - r)

/-- Definitional expansion of `condAdditionalFailureMass`. -/
theorem condAdditionalFailureMass_def (n m r : ℕ) (q : ℝ) :
    condAdditionalFailureMass n m r q =
      ((n - m).choose (r - m) : ℝ) * q ^ (r - m) * (1 - q) ^ (n - r) := rfl

/-- The repaired conditional failure distribution `condAdditionalFailureMass n m r q` is properly
normalized to $1$ over $m \le r \le n$. -/
theorem sum_condAdditionalFailureMass_eq_one {n m : ℕ} (hmn : m ≤ n) (q : ℝ) :
    ∑ r ∈ Finset.Icc m n, condAdditionalFailureMass n m r q = 1 := by
  have hbij : ∑ r ∈ Finset.Icc m n, condAdditionalFailureMass n m r q =
      ∑ j ∈ Finset.Icc 0 (n - m), paperFailureMass (n - m) j q := by
    refine Finset.sum_bij (fun r _ ↦ r - m) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j m⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hsub : n - m - (r - m) = n - r := by omega
      simp [condAdditionalFailureMass_def, paperFailureMass_def, hsub]
  rw [hbij, sum_paperFailureMass_zero_eq_one]

/-- Under the repaired conditional distribution `condAdditionalFailureMass`, the conditional
expected number of observed failures given $X_{m:n} = x$ equals $m + (n - m) q$, where
$q = \frac{F(x + S) - F(x)}{1 - F(x)}$. -/
theorem condExpectedFailures_eq {n m : ℕ} (hmn : m ≤ n) (q : ℝ) :
    ∑ r ∈ Finset.Icc m n, (r : ℝ) * condAdditionalFailureMass n m r q =
      (m : ℝ) + (n - m : ℕ) * q := by
  have hshift : ∑ r ∈ Finset.Icc m n, (r : ℝ) * condAdditionalFailureMass n m r q =
      (m : ℝ) * (∑ r ∈ Finset.Icc m n, condAdditionalFailureMass n m r q) +
        ∑ j ∈ Finset.range (n - m + 1), (j : ℝ) * paperFailureMass (n - m) j q := by
    have hsplit : ∀ r ∈ Finset.Icc m n,
        (r : ℝ) * condAdditionalFailureMass n m r q =
          (m : ℝ) * condAdditionalFailureMass n m r q +
            ((r - m : ℕ) : ℝ) * condAdditionalFailureMass n m r q := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hr_eq : (r : ℝ) = (m : ℝ) + ((r - m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hr.1).symm
      rw [hr_eq, add_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Icc_zero_eq_range]
    refine Finset.sum_bij (fun r _ ↦ r - m) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j m⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hsub : n - m - (r - m) = n - r := by omega
      simp [condAdditionalFailureMass_def, paperFailureMass_def, hsub]
  rw [hshift, sum_condAdditionalFailureMass_eq_one hmn q, mul_one]
  congr 1
  rcases Nat.eq_zero_or_pos (n - m) with hk | hk
  · simp [hk]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hd, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        ((j + 1 : ℕ) : ℝ) * paperFailureMass (d + 1) (j + 1) q =
          ((d + 1 : ℕ) : ℝ) * q * paperFailureMass d j q := by
      intro j _
      have hchoose : ((j + 1) * (d + 1).choose (j + 1) : ℕ) = (d + 1) * d.choose j := by
        rw [mul_comm (j + 1), ← Nat.add_one_mul_choose_eq d j]
      have hchoose_cast :
          ((j + 1 : ℕ) : ℝ) * ((d + 1).choose (j + 1) : ℝ) =
            ((d + 1 : ℕ) : ℝ) * (d.choose j : ℝ) := by
        exact_mod_cast hchoose
      rw [paperFailureMass_def, paperFailureMass_def, Nat.succ_sub_succ, pow_succ']
      calc ((j + 1 : ℕ) : ℝ) * (((d + 1).choose (j + 1) : ℝ) * (q * q ^ j) * (1 - q) ^ (d - j))
          = (((j + 1 : ℕ) : ℝ) * ((d + 1).choose (j + 1) : ℝ)) * q * q ^ j *
              (1 - q) ^ (d - j) := by ring
        _ = (((d + 1 : ℕ) : ℝ) * (d.choose j : ℝ)) * q * q ^ j * (1 - q) ^ (d - j) := by
            rw [hchoose_cast]
        _ = ((d + 1 : ℕ) : ℝ) * q * ((d.choose j : ℝ) * q ^ j * (1 - q) ^ (d - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Icc_zero_eq_range,
      sum_paperFailureMass_zero_eq_one, mul_one]

/-- Sample-path identity decomposing `observedFailureCount` into the guaranteed `m + 1` failures up
to $X_{m:n}$ plus the count of upper order statistics falling in $(X_{m:n}, X_{m:n} + S]$. -/
theorem observedFailureCount_eq_add_card_upper {n m : ℕ} (hm : m < n + 1) {S : ℝ} (hS : 0 ≤ S)
    (x : Fin (n + 1) → ℝ) :
    observedFailureCount ⟨m, hm⟩ S x =
      (m + 1) +
        #{i : Fin (n - m) |
          orderStatistic ⟨m + 1 + i.1, by omega⟩ x ≤ orderStatistic ⟨m, hm⟩ x + S} := by
  rw [observedFailureCount_def]
  have hperm : #{i : Fin (n + 1) | x i ≤ t1t2StoppingTime ⟨m, hm⟩ S x} =
      #{r : Fin (n + 1) | orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x} := by
    refine Finset.card_bij (fun i _ ↦ (Tuple.sort x).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [orderStatistic_def, Equiv.apply_symm_apply]
    · intro i₁ _ i₂ _ h
      exact (Tuple.sort x).symm.injective h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨Tuple.sort x r, ?_, Equiv.symm_apply_apply _ _⟩
      simpa [orderStatistic_def] using hr
  rw [hperm]
  let sLo : Finset (Fin (n + 1)) := Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 ≤ m
  let sHi : Finset (Fin (n + 1)) := Finset.univ.filter fun r : Fin (n + 1) ↦ m < r.1
  have hpart : (Finset.univ.filter fun r : Fin (n + 1) ↦
        orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x) =
      (sLo.filter fun r ↦ orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x) ∪
        (sHi.filter fun r ↦ orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sLo, sHi]
    have hcases : r.1 ≤ m ∨ m < r.1 := le_or_gt r.1 m
    tauto
  have hdisj : Disjoint
      (sLo.filter fun r ↦ orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x)
      (sHi.filter fun r ↦ orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLo, sHi] at hr1 hr2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hlo : (sLo.filter fun r ↦ orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x).card =
      m + 1 := by
    have heq : (sLo.filter fun r ↦ orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x) = sLo := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp, sLo]
      intro hrm
      have h1 : orderStatistic r x ≤ orderStatistic ⟨m, hm⟩ x := by
        rw [orderStatistic_def, orderStatistic_def]
        exact Tuple.monotone_sort x hrm
      exact h1.trans (orderStatistic_le_t1t2StoppingTime ⟨m, hm⟩ hS x)
    rw [heq]
    have heq_fin : (Finset.univ : Finset (Fin (m + 1))).card = sLo.card := by
      refine Finset.card_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLo]
        omega
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (fun z : Fin (n + 1) ↦ z.1) h)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLo] at hr
        exact ⟨⟨r.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    rw [← heq_fin, Finset.card_univ, Fintype.card_fin]
  have hhi : (sHi.filter fun r ↦ orderStatistic r x ≤ t1t2StoppingTime ⟨m, hm⟩ S x).card =
      #{i : Fin (n - m) |
        orderStatistic ⟨m + 1 + i.1, by omega⟩ x ≤ orderStatistic ⟨m, hm⟩ x + S} := by
    refine Finset.card_bij
      (fun r hr ↦ (⟨r.1 - (m + 1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sHi] at hr
        omega⟩ : Fin (n - m))) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sHi] at hr ⊢
      have hidx : (⟨m + 1 + (r.1 - (m + 1)), by omega⟩ : Fin (n + 1)) = r := by
        ext; dsimp; omega
      rw [hidx]
      exact hr.2.trans (min_le_right _ _)
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sHi] at hr₁ hr₂
      ext
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨m + 1 + i.1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sHi]
        exact ⟨show m < m + 1 + i.1 by omega,
          le_min (orderStatistic_le_last ⟨m + 1 + i.1, by omega⟩ x) hi⟩
      · ext; dsimp; omega
  rw [hlo, hhi]

/-- **Repaired exact conditional binomial law of $K$ on an i.i.d. sample
(`mixture.tex:153-160`, `README.md#formalization-notes` Item 1)**: for an atomless i.i.d. process
`X : ℕ → Ω → ℝ` of total sample size `n + 1`, threshold index `m < n + 1`, nonnegative `S ≥ 0`,
measurable threshold set `A ⊆ {q | cdf μ q < 1}` (where `μ = P.map (X 0)`), and integer
`m + 1 ≤ r ≤ n + 1`, the joint probability `{X_{(m+1:n+1)} ∈ A ∧ K = r}` disintegrates against
the law of `X_{(m+1:n+1)}` as the conditional binomial mass
`condAdditionalFailureMass (n + 1) (m + 1) r ((cdf μ (q + S) - cdf μ q) / (1 - cdf μ q))`. -/
theorem measureReal_threshold_and_observedFailureCount_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    [NullSingletonClass (P.map (X 0))] {n m r : ℕ} (hm : m < n + 1) (hmr : m + 1 ≤ r)
    (hrn : r ≤ n + 1) {S : ℝ} (hS : 0 ≤ S) {A : Set ℝ} (hA : MeasurableSet A)
    (hA_lt : A ⊆ {q | cdf (P.map (X 0)) q < 1}) :
    P.real {ω | thresholdOrderStat X (n + 1) (n - m) ω ∈ A ∧
        observedFailureCount ⟨m, hm⟩ S (fun j : Fin (n + 1) ↦ X j ω) = r} =
      ∫ q in A,
        condAdditionalFailureMass (n + 1) (m + 1) r
          ((cdf (P.map (X 0)) (q + S) - cdf (P.map (X 0)) q) /
            (1 - cdf (P.map (X 0)) q))
          ∂(P.map (thresholdOrderStat X (n + 1) (n - m))) := by
  let k := n - m
  have hk_lt : k < n + 1 := by dsimp [k]; omega
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let φ : ℝ → ℝ → ℝ := fun q u ↦ if u ≤ q + S then 1 else 0
  have hφ : Measurable (Function.uncurry φ) :=
    Measurable.ite (measurableSet_le measurable_snd (measurable_fst.add_const S))
      measurable_const measurable_const
  let c : ℝ := ((r - (m + 1) : ℕ) : ℝ)
  have hset_eq : {ω | thresholdOrderStat X (n + 1) k ω ∈ A ∧
      observedFailureCount ⟨m, hm⟩ S (fun j : Fin (n + 1) ↦ X j ω) = r} =
      {ω | thresholdOrderStat X (n + 1) k ω ∈ A ∧
        (∑ i : Fin k, φ (thresholdOrderStat X (n + 1) k ω)
          (upperOrderStats X (n + 1) k ω i)) ∈ ({c} : Set ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ ?_
    have hcount := observedFailureCount_eq_add_card_upper hm hS (fun j : Fin (n + 1) ↦ X j ω)
    have hthr : thresholdOrderStat X (n + 1) k ω =
        orderStatistic ⟨m, hm⟩ (fun j : Fin (n + 1) ↦ X j ω) := by
      rw [thresholdOrderStat_eq_orderStatistic X hk_lt ω]
      congr 1; ext; dsimp [k]; omega
    have hup : ∀ i : Fin k, upperOrderStats X (n + 1) k ω i =
        orderStatistic ⟨m + 1 + i.1, by dsimp [k] at *; omega⟩
          (fun j : Fin (n + 1) ↦ X j ω) := fun i ↦ by
      rw [upperOrderStats_eq_orderStatistic X hk_lt.le ω i]
      congr 1; ext; dsimp [k]; omega
    have hsum : (∑ i : Fin k, φ (thresholdOrderStat X (n + 1) k ω)
          (upperOrderStats X (n + 1) k ω i)) =
        ((#{i : Fin (n - m) | orderStatistic ⟨m + 1 + i.1, by omega⟩
          (fun j : Fin (n + 1) ↦ X j ω) ≤
            orderStatistic ⟨m, hm⟩ (fun j : Fin (n + 1) ↦ X j ω) + S} : ℕ) : ℝ) := by
      simp only [φ, hthr, hup, Finset.sum_boole]
      congr 1
    rw [hsum, hcount]
    set N := #{i : Fin (n - m) | orderStatistic ⟨m + 1 + i.1, by omega⟩
      (fun j : Fin (n + 1) ↦ X j ω) ≤
        orderStatistic ⟨m, hm⟩ (fun j : Fin (n + 1) ↦ X j ω) + S}
    constructor
    · intro heq
      have hcard : N = r - (m + 1) := by omega
      dsimp only [c]
      rw [hcard]
    · intro heq
      have hnat : N = r - (m + 1) := Nat.cast_injective heq
      omega
  rw [hset_eq,
    measureReal_threshold_and_sum_upperOrderStats_eq_integral hindep hident hmeas hk_lt hA hA_lt
      hφ (measurableSet_singleton c)]
  refine setIntegral_congr_fun hA fun q hqA ↦ ?_
  have hq : cdf μ q < 1 := hA_lt hqA
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  let p_val : ℝ := (cdf μ (q + S) - cdf μ q) / (1 - cdf μ q)
  have hp_real : (cond μ (Set.Ioi q)).real (Set.Iic (q + S)) = p_val := by
    have hcdf := cdf_cond_Ioi hq (q + S)
    have hp_eq : (cdf (cond μ (Set.Ioi q)) (q + S) : ℝ) =
        (cond μ (Set.Ioi q)).real (Set.Iic (q + S)) :=
      ProbabilityTheory.cdf_eq_real (cond μ (Set.Ioi q)) (q + S)
    rw [← hp_eq, hcdf]
    split_ifs with hle
    · have heq : q + S = q := le_antisymm hle (le_add_of_nonneg_right hS)
      simp [p_val, heq]
    · rfl
  let p_ui : unitInterval := ⟨(cond μ (Set.Ioi q)).real (Set.Iic (q + S)),
    ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  have hpb_eq : (poissonBinomialMeasure fun _ : Fin k ↦ p_ui) = binomial k p_ui := by
    simp [Fintype.card_fin]
  have hlaw : HasLaw (fun y : Fin k → ℝ ↦ #{i : Fin k | y i ∈ Set.Iic (q + S)})
      (binomial k p_ui) (Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)) := by
    rw [← hpb_eq]
    exact TauCeti.Probability.hasLaw_card_filter_mem_pi
      (fun _ : Fin k ↦ cond μ (Set.Ioi q)) (s := fun _ ↦ Set.Iic (q + S))
      (fun _ ↦ measurableSet_Iic)
  have hev : {x : Fin k → ℝ | (∑ i : Fin k, φ q (x i)) ∈ ({c} : Set ℝ)} =
      (fun y : Fin k → ℝ ↦ #{i : Fin k | y i ∈ Set.Iic (q + S)}) ⁻¹' {r - (m + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_preimage, φ, Finset.sum_boole,
      Set.mem_Iic, c]
    exact ⟨fun h ↦ Nat.cast_injective h, fun h ↦ by rw [h]⟩
  rw [hev]
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton _), hlaw.map_eq, ← Measure.real, binomial_real_singleton]
  have hsub : k - (r - (m + 1)) = n + 1 - r := by dsimp [k]; omega
  rw [condAdditionalFailureMass_def, Nat.add_sub_add_right, ← hsub]
  change (k.choose (r - (m + 1)) : ℝ) * ((p_ui : ℝ) ^ (r - (m + 1))) *
      (1 - (p_ui : ℝ)) ^ (k - (r - (m + 1))) =
    (k.choose (r - (m + 1)) : ℝ) * p_val ^ (r - (m + 1)) * (1 - p_val) ^ (k - (r - (m + 1)))
  have hpui_eq : (p_ui : ℝ) = p_val := hp_real
  rw [hpui_eq]

/-- Pushforward law of the minimum of two i.i.d. `weibullRateMeasure 1 1` lifetimes is
`weibullRateMeasure 1 2` (`Exp(2)`), obtained directly from
`ProbabilityTheory.map_orderStatistic_pi_eq_withDensity`. -/
private lemma map_orderStatistic_zero_fin2_weibullOneOne :
    (Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1).map
        (TauCeti.orderStatistic (0 : Fin 2)) =
      weibullRateMeasure 1 2 := by
  let _ : IsProbabilityMeasure (weibullRateMeasure 1 1) :=
    isProbabilityMeasure_weibullRateMeasure one_pos one_pos
  rw [map_orderStatistic_pi_eq_withDensity (0 : Fin 2)
      (weibullRateMeasure_eq_withDensity 1 1) (measurable_weibullRatePDFReal 1 1).aemeasurable
      (ae_of_all _ fun t ↦ weibullRatePDFReal_nonneg 1 1 t),
    weibullRateMeasure_eq_withDensity 1 2]
  congr 1
  funext t
  rw [orderStatMarginalPDF_def]
  congr 1
  by_cases ht : 0 < t
  · have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [Fin.val_zero, orderStatMarginalPDFReal_of_lt (by norm_num : 0 < 2),
      cdf_weibullRateMeasure_eq one_pos one_pos ht,
      weibullRatePDFReal_eq one_pos one_pos ht,
      weibullRatePDFReal_eq one_pos h2pos ht]
    simp only [Nat.cast_one, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.cast_ofNat,
      sub_self, Real.rpow_zero, one_mul, Nat.sub_zero]
    rw [sub_sub_cancel, pow_one, mul_assoc, ← Real.exp_add]
    ring_nf
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [Fin.val_zero, orderStatMarginalPDFReal_of_lt (by norm_num : 0 < 2),
      weibullRatePDFReal_of_nonpos hle 1 1, weibullRatePDFReal_of_nonpos hle 1 2]
    ring

/-- **Real-sample `Fin 2` counterexample to normalization of `paperFailureMass`
(`mixture.tex:154`, `README.md#formalization-notes` Item 1)**: under i.i.d. `weibullRateMeasure 1 1`
lifetimes of
$N = 2$ units with $m = 1$ (0-indexed `0 : Fin 2`) and $S = 0$, the expected value of
$\sum_{r=1}^2 \binom{2}{r} F(T^*)^r (1 - F(T^*))^{2 - r}$ equals $1 / 2 < 1$. -/
theorem integral_sum_paperFailureMass_fin2_eq_half :
    ∫ x : Fin 2 → ℝ,
        (∑ r ∈ Finset.Icc 1 2,
          paperFailureMass 2 r (cdf (weibullRateMeasure 1 1) (t1t2StoppingTime 0 0 x)))
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1) = 1 / 2 := by
  let P₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1
  let _ : IsProbabilityMeasure (weibullRateMeasure 1 1) :=
    isProbabilityMeasure_weibullRateMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (weibullRateMeasure 1 2) :=
    isProbabilityMeasure_weibullRateMeasure one_pos (by norm_num)
  let _ : IsProbabilityMeasure (weibullRateMeasure 1 4) :=
    isProbabilityMeasure_weibullRateMeasure one_pos (by norm_num)
  let g : ℝ → ℝ := fun t ↦
    ∑ r ∈ Finset.Icc 1 2, paperFailureMass 2 r (cdf (weibullRateMeasure 1 1) t)
  have hg_meas : AEStronglyMeasurable g (P₂.map (TauCeti.orderStatistic (0 : Fin 2))) := by
    refine (Finset.measurable_sum _ fun r _ ↦ ?_).aestronglyMeasurable
    exact ((measurable_const.mul ((monotone_cdf _).measurable.pow_const r)).mul
      ((measurable_const.sub (monotone_cdf _).measurable).pow_const (2 - r)))
  have heq : (fun x : Fin 2 → ℝ ↦
      ∑ r ∈ Finset.Icc 1 2,
        paperFailureMass 2 r (cdf (weibullRateMeasure 1 1) (t1t2StoppingTime 0 0 x))) =
      fun x : Fin 2 → ℝ ↦ g (TauCeti.orderStatistic (0 : Fin 2) x) := by
    funext x
    simp [g, t1t2StoppingTime_zero]
  rw [heq, ← integral_map (TauCeti.measurable_orderStatistic (0 : Fin 2)).aemeasurable hg_meas,
    map_orderStatistic_zero_fin2_weibullOneOne]
  have hcongr : (fun t ↦ g t) =ᵐ[weibullRateMeasure 1 2] fun t ↦ 1 - Real.exp (-2 * t) := by
    filter_upwards [ae_pos_weibullMeasure 1 _] with t ht
    have ht_pos : 0 < t := ht
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [g, hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), paperFailureMass_def,
      cdf_weibullRateMeasure_eq one_pos one_pos ht_pos]
    norm_num
    have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have heq_neg : Real.exp (-(2 * t)) = Real.exp (-2 * t) := by congr 1; ring
    rw [heq_neg]
    linarith [hexp]
  rw [integral_congr_ae hcongr]
  have hexp_int : ∫ t : ℝ, Real.exp (-2 * t) ∂(weibullRateMeasure 1 2) = 1 / 2 := by
    rw [weibullRateMeasure_def, integral_weibullMeasure_eq]
    simp_rw [smul_eq_mul]
    have hcongr2 : (fun t : ℝ ↦
          weibullPDFReal 1 ((2 : ℝ) ^ (-1 / (1 : ℝ))) t * Real.exp (-2 * t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * weibullRatePDFReal 1 4 t := by
      ext t
      by_cases ht : 0 < t
      · have h1 : weibullPDFReal 1 ((2 : ℝ) ^ (-1 / (1 : ℝ))) t = weibullRatePDFReal 1 2 t := rfl
        rw [h1, weibullRatePDFReal_eq one_pos (by norm_num) ht,
          weibullRatePDFReal_eq one_pos (by norm_num) ht, Real.rpow_one, sub_self, Real.rpow_zero]
        have hexp : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
          rw [← Real.exp_add]; ring_nf
        linarith [hexp]
      · simp [weibullPDFReal_of_nonpos (not_lt.mp ht), weibullRatePDFReal_of_nonpos (not_lt.mp ht)]
    rw [hcongr2, integral_const_mul, integral_weibullRatePDFReal_eq_one one_pos (by norm_num),
      mul_one]
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-2 * t)) (weibullRateMeasure 1 2) := by
    rw [weibullRateMeasure_def, integrable_weibullMeasure_iff]
    simp_rw [smul_eq_mul]
    have hcongr2 : (fun t : ℝ ↦
          weibullPDFReal 1 ((2 : ℝ) ^ (-1 / (1 : ℝ))) t * Real.exp (-2 * t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * weibullRatePDFReal 1 4 t := by
      ext t
      by_cases ht : 0 < t
      · have h1 : weibullPDFReal 1 ((2 : ℝ) ^ (-1 / (1 : ℝ))) t = weibullRatePDFReal 1 2 t := rfl
        rw [h1, weibullRatePDFReal_eq one_pos (by norm_num) ht,
          weibullRatePDFReal_eq one_pos (by norm_num) ht, Real.rpow_one, sub_self, Real.rpow_zero]
        have hexp : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
          rw [← Real.exp_add]; ring_nf
        linarith [hexp]
      · simp [weibullPDFReal_of_nonpos (not_lt.mp ht), weibullRatePDFReal_of_nonpos (not_lt.mp ht)]
    rw [hcongr2]
    exact (integrable_weibullPDFReal 1 _).const_mul (1 / 2)
  rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul,
    hexp_int]
  norm_num

/-- **Real-sample `Fin 2` counterexample to `paperExpectedFailures` (`mixture.tex:159`,
`README.md#formalization-notes` Item 1)**: under i.i.d. `weibullRateMeasure 1 1` lifetimes of
$N = 2$ units with
$m = 1$ (0-indexed `0 : Fin 2`) and $S = 0$, the expected value of the paper's formula
`paperExpectedFailures 2 1 (F(T*))` equals $2 / 3$, whereas the true expected failure count is
$E[K] = 1$. -/
theorem integral_paperExpectedFailures_fin2_ne_integral_observedFailureCount :
    (∫ x : Fin 2 → ℝ,
        paperExpectedFailures 2 1 (cdf (weibullRateMeasure 1 1) (t1t2StoppingTime 0 0 x))
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1)) ≠
      ∫ x : Fin 2 → ℝ, (observedFailureCount (0 : Fin 2) 0 x : ℝ)
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1) := by
  let P₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1
  let _ : IsProbabilityMeasure (weibullRateMeasure 1 1) :=
    isProbabilityMeasure_weibullRateMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (weibullRateMeasure 1 2) :=
    isProbabilityMeasure_weibullRateMeasure one_pos (by norm_num)
  let _ : NullSingletonClass (weibullRateMeasure 1 1) :=
    nullSingletonClass_weibullRateMeasure 1 1
  let g : ℝ → ℝ := fun t ↦ paperExpectedFailures 2 1 (cdf (weibullRateMeasure 1 1) t)
  have hg_meas : AEStronglyMeasurable g (P₂.map (TauCeti.orderStatistic (0 : Fin 2))) := by
    refine (Finset.measurable_sum _ fun r _ ↦ ?_).aestronglyMeasurable
    exact measurable_const.mul ((measurable_const.mul ((monotone_cdf _).measurable.pow_const r)).mul
      ((measurable_const.sub (monotone_cdf _).measurable).pow_const (2 - r)))
  have hlhs : (∫ x : Fin 2 → ℝ,
      paperExpectedFailures 2 1 (cdf (weibullRateMeasure 1 1) (t1t2StoppingTime 0 0 x)) ∂P₂) =
      2 / 3 := by
    have heq : (fun x : Fin 2 → ℝ ↦
        paperExpectedFailures 2 1 (cdf (weibullRateMeasure 1 1) (t1t2StoppingTime 0 0 x))) =
        fun x : Fin 2 → ℝ ↦ g (TauCeti.orderStatistic (0 : Fin 2) x) := by
      funext x; simp [g, t1t2StoppingTime_zero]
    rw [heq, ← integral_map (TauCeti.measurable_orderStatistic (0 : Fin 2)).aemeasurable hg_meas,
      map_orderStatistic_zero_fin2_weibullOneOne]
    have hcongr : (fun t ↦ g t) =ᵐ[weibullRateMeasure 1 2] fun t ↦ 2 * (1 - Real.exp (-t)) := by
      filter_upwards [ae_pos_weibullMeasure 1 _] with t ht
      have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      simp only [g, paperExpectedFailures_def, hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2),
        paperFailureMass_def, cdf_weibullRateMeasure_eq one_pos one_pos ht]
      norm_num
      ring
    rw [integral_congr_ae hcongr, integral_const_mul]
    have h3 : (fun t : ℝ ↦ weibullPDFReal 1 ((2 : ℝ) ^ (-1 / (1 : ℝ))) t * Real.exp (-t)) =
        fun t : ℝ ↦ (2 / 3 : ℝ) * weibullRatePDFReal 1 3 t := by
      ext t
      by_cases ht : 0 < t
      · have h1 : weibullPDFReal 1 ((2 : ℝ) ^ (-1 / (1 : ℝ))) t = weibullRatePDFReal 1 2 t := rfl
        rw [h1, weibullRatePDFReal_eq one_pos (by norm_num) ht,
          weibullRatePDFReal_eq one_pos (by norm_num) ht, Real.rpow_one, sub_self, Real.rpow_zero]
        have hexp : Real.exp (-2 * t) * Real.exp (-t) = Real.exp (-3 * t) := by
          rw [← Real.exp_add]; ring_nf
        linarith [hexp]
      · simp [weibullPDFReal_of_nonpos (not_lt.mp ht), weibullRatePDFReal_of_nonpos (not_lt.mp ht)]
    have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-t)) (weibullRateMeasure 1 2) := by
      rw [weibullRateMeasure_def, integrable_weibullMeasure_iff]
      simp_rw [smul_eq_mul, h3]
      exact (integrable_weibullPDFReal 1 _).const_mul (2 / 3)
    have hexp_int : ∫ t : ℝ, Real.exp (-t) ∂(weibullRateMeasure 1 2) = 2 / 3 := by
      rw [weibullRateMeasure_def, integral_weibullMeasure_eq]
      simp_rw [smul_eq_mul, h3]
      rw [integral_const_mul, integral_weibullRatePDFReal_eq_one one_pos (by norm_num), mul_one]
    rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul,
      hexp_int]
    norm_num
  have hrhs : (∫ x : Fin 2 → ℝ, (observedFailureCount (0 : Fin 2) 0 x : ℝ) ∂P₂) = 1 := by
    have hne : ∀ᵐ x : Fin 2 → ℝ ∂P₂, x 0 ≠ x 1 := by
      rw [ae_iff]
      have hdiag : {x : Fin 2 → ℝ | ¬ x 0 ≠ x 1} =
          (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
        ext x; simp
      have hmeas_eq : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      dsimp only [P₂]
      let π₂ := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ weibullRateMeasure 1 1)
      rw [hdiag, π₂.measure_preimage hmeas_eq.nullMeasurableSet]
      rw [Measure.prod_apply hmeas_eq]
      have hnull : ∀ a : ℝ, weibullRateMeasure 1 1 (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
        fun a ↦ by
          have hpre : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by
            ext b; simp [eq_comm]
          rw [hpre, measure_singleton]
      simp
    have hae : (fun x : Fin 2 → ℝ ↦ (observedFailureCount (0 : Fin 2) 0 x : ℝ)) =ᵐ[P₂]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hne] with x hx
      have hmin : t1t2StoppingTime (0 : Fin 2) 0 x = min (x 0) (x 1) := by
        rw [t1t2StoppingTime_zero, orderStatistic_zero]
        apply le_antisymm
        · exact le_min (Finset.inf'_le x (Finset.mem_univ 0))
            (Finset.inf'_le x (Finset.mem_univ 1))
        · exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp
      rw [observedFailureCount_def, hmin]
      have hcard : #{i : Fin 2 | x i ≤ min (x 0) (x 1)} = 1 := by
        rcases lt_or_gt_of_ne hx with h01 | h10
        · rw [min_eq_left h01.le]
          have hset : (Finset.univ.filter fun i : Fin 2 ↦ x i ≤ x 0) = {0} := by
            ext i; fin_cases i <;> simp [not_le.mpr h01]
          rw [hset, Finset.card_singleton]
        · rw [min_eq_right h10.le]
          have hset : (Finset.univ.filter fun i : Fin 2 ↦ x i ≤ x 1) = {1} := by
            ext i; fin_cases i <;> simp [not_le.mpr h10]
          rw [hset, Finset.card_singleton]
      rw [hcard, Nat.cast_one]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rw [hlhs, hrhs]
  norm_num

end FailureCountDistribution

end Papers.arxiv_2308_11660
