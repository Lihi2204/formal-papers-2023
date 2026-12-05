module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari,
   "Correction Factor of FWER for Normal Distribution in Nearly Independent Setup",
   arXiv:2306.10546 (v1), https://arxiv.org/abs/2306.10546. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10546.JointTailExpansion

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Family-Wise Error Rate Correction Formula, Fixed-Truncation Counterexamples, and Expansions

This module formalizes in Lean with standard axioms the family-wise error rate ($\mathrm{FWER}$)
approximation and second-order correlation correction analysis for simultaneous one-sided normal
testing in the nearly independent setup:

1. **Polynomial independence and correlation correction coefficients**: `fwerIndepPoly`,
   `fwerCorrectionPoly`, and the $K$-term approximation `fwerApproxFormula`, together with their
   exact Maclaurin representations and $K \to \infty$ limits $1 - e^{-\alpha}$ and
   $-\alpha^2 e^{-\alpha}$.
2. **Unconditional first-order limit and asymptotic equivalence to independence**: under
   $n Q(c_n) \to \alpha > 0$ and $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$ (and hence under
   `IsNearlyIndependentSeq R β`), each $i$-th homogeneous Bonferroni sum converges to
   $\alpha^i / i!$, each $K$-truncated sum converges to `fwerIndepPoly K α`, and
   $\mathrm{FWER}(R_n, c_n) \to 1 - e^{-\alpha}$, establishing
   $\mathrm{FWER}(R_n, c_n) \sim \mathrm{FWER}(I_n, c_n)$.
3. **Fixed-$K$ counterexamples and $\beta \ge 1$ discretization dominance**: for every fixed
   $K \in \mathbb{N}$ and $\alpha > 0$, `fwerIndepPoly K α ≠ 1 - Real.exp (-α)`, so literal
   asymptotic equivalence $\mathrm{FWER}(R_n, c_n) \sim \mathrm{fwerApproxFormula}_K(\alpha, c_n,
   R_n)$ as $n \to \infty$ fails for every nearly independent sequence; moreover, at $\beta = 2$ and
   $K = 2$, the $\Theta(1 / n)$ binomial-to-factorial discretization shift dominates the
   $O((\log n) / n^2)$ correlation correction.
4. **Sharp finite-$K$ Bonferroni envelope and iterated limit**: as $n \to \infty$,
   $\mathrm{FWER}(R_n, c_n) - \mathrm{fwerApproxFormula}_K(\alpha, c_n, R_n)$ converges to
   $1 - e^{-\alpha} - \mathrm{fwerIndepPoly}_K(\alpha)$, which alternates in sign with the parity
   of $K$, is bounded in modulus by $\alpha^{K+1} / (K + 1)!$, and vanishes as $K \to \infty$.
5. **Exact second-order correlation correction on truncated $\mathrm{FWER}$**: relative to
   finite-$n$ independence `fwerTruncated K 1 (c n)`, the correlation shift equals
   $\frac{1}{2} c_n^2 \bar{\rho}_n\,\mathrm{fwerCorrectionPoly}_K(\alpha) +
   o(c_n^2 \max_{i \neq j} |(R_n)_{ij}|)$ for all $\beta > 0$, specializes to asymptotic equivalence
   along equicorrelated sequences whenever `fwerCorrectionPoly K α ≠ 0`, and yields the expanded
   factorial formula up to $o(c_n^2 n^{-\beta})$ under Bonferroni thresholds whenever
   $0 < \beta < 1$.
6. **Non-degenerate intended-domain joint witness**: concrete equicorrelated sequence
   $M_n(n^{-1/2})$ at nominal level $\alpha = 1 / 20$ simultaneously inhabiting positive
   definiteness, positive mean correlation, `IsNearlyIndependentSeq`, the first-order limit, and
   both second-order expansions (`intendedDomain_nearlyIndependent_witness`).

## Main declarations

- `Papers.«arxiv-2306.10546».fwerIndepPoly`, `Papers.«arxiv-2306.10546».fwerCorrectionPoly`,
  `Papers.«arxiv-2306.10546».fwerApproxFormula`,
  `Papers.«arxiv-2306.10546».tendsto_fwerIndepPoly_atTop`,
  `Papers.«arxiv-2306.10546».tendsto_fwerCorrectionPoly_atTop`
- `Papers.«arxiv-2306.10546».tendsto_sum_powersetCard_subsetJointTail`,
  `Papers.«arxiv-2306.10546».tendsto_fwerTruncated`,
  `Papers.«arxiv-2306.10546».tendsto_fwer_of_sq_mul_maxOffDiagAbs_zero`,
  `Papers.«arxiv-2306.10546».isEquivalent_fwer_indep_of_sq_mul_maxOffDiagAbs_zero`,
  `Papers.«arxiv-2306.10546».tendsto_fwer_nearlyIndependent`,
  `Papers.«arxiv-2306.10546».isEquivalent_fwer_nearlyIndependent_indep`
- `Papers.«arxiv-2306.10546».fwerIndepPoly_ne_one_sub_exp_neg`,
  `Papers.«arxiv-2306.10546».not_isEquivalent_fwer_fwerApproxFormula_fixed_K`,
  `Papers.«arxiv-2306.10546».errata_thm41_fixed_K_counterexample`,
  `Papers.«arxiv-2306.10546».errata_thm41_discretization_dominates_beta_two`
- `Papers.«arxiv-2306.10546».tendsto_fwer_sub_fwerApproxFormula`,
  `Papers.«arxiv-2306.10546».one_sub_exp_neg_sub_fwerIndepPoly_nonpos_of_odd`,
  `Papers.«arxiv-2306.10546».one_sub_exp_neg_sub_fwerIndepPoly_nonneg_of_even`,
  `Papers.«arxiv-2306.10546».abs_one_sub_exp_neg_sub_fwerIndepPoly_le`,
  `Papers.«arxiv-2306.10546».tendsto_one_sub_exp_neg_sub_fwerIndepPoly_zero`
- `Papers.«arxiv-2306.10546».fwerTruncated_sub_indep_isLittleO`,
  `Papers.«arxiv-2306.10546».fwerTruncated_sub_indep_isLittleO_nearlyIndependent`,
  `Papers.«arxiv-2306.10546».isEquivalent_fwerTruncated_sub_indep_equicorr`,
  `Papers.«arxiv-2306.10546».fwerTruncated_sub_fwerApproxFormula_isLittleO_of_beta_lt_one`,
  `Papers.«arxiv-2306.10546».intendedDomain_nearlyIndependent_witness`

## Source correspondence

`main.tex` (`arXiv:2306.10546v1`):
- Section 4, Theorem 4.1 and Remarks (lines 132–141, 234–276) and Section 5 discussion (line 345):
  `fwerIndepPoly`, `fwerCorrectionPoly`, `fwerApproxFormula`, `tendsto_fwer_nearlyIndependent`,
  `isEquivalent_fwer_nearlyIndependent_indep`, `tendsto_fwer_sub_fwerApproxFormula`,
  `fwerTruncated_sub_indep_isLittleO`,
  `fwerTruncated_sub_fwerApproxFormula_isLittleO_of_beta_lt_one`.

## Asymptotic remarks

For any fixed truncation order $K \in \mathbb{N}$ and $\alpha > 0$, $c_n^2 \bar{\rho}_n \to 0$ in
the nearly independent setup while $\mathrm{FWER}(R_n, c_n) \to 1 - e^{-\alpha}$ and the
degree-$K$ Maclaurin polynomial `fwerIndepPoly K α` never equals $1 - e^{-\alpha}$, so fixed-$K$
asymptotic equivalence `~` as $n \to \infty$ fails
(`not_isEquivalent_fwer_fwerApproxFormula_fixed_K`, `errata_thm41_fixed_K_counterexample`). The
approximation holds as an iterated $(n \to \infty, K \to \infty)$ envelope
(`tendsto_fwer_sub_fwerApproxFormula`, `abs_one_sub_exp_neg_sub_fwerIndepPoly_le`) and as a
second-order expansion of the $K$-truncated inclusion-exclusion sum
(`fwerTruncated_sub_indep_isLittleO`). Moreover, replacing $\binom{n}{i} (\alpha / n)^i$ by
$\alpha^i / i!$ introduces an $O(1 / n)$ discretization shift, which is $o(c_n^2 n^{-\beta})$ for
$0 < \beta < 1$ (`fwerTruncated_sub_fwerApproxFormula_isLittleO_of_beta_lt_one`) but can dominate
the $O((\log n) n^{-\beta})$ correlation term for $\beta \ge 1$
(`errata_thm41_discretization_dominates_beta_two`); relative to exact finite-$n$ independence
`fwerTruncated K 1 (c n)`, the correlation correction holds for all $\beta > 0$. See `README.md`
for detailed formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10546

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Topology NNReal RealInnerProductSpace

/-! ### 1. Polynomial Independence and Correlation Correction Coefficients -/

/-- The $K$-term alternating Maclaurin polynomial $\sum_{i=1}^K (-1)^{i-1} \alpha^i / i!$
approximating the limiting independence family-wise error rate $1 - e^{-\alpha}$. -/
def fwerIndepPoly (K : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (i - 1) * α ^ i / (Nat.factorial i : ℝ)

/-- Definitional unfolding of `fwerIndepPoly`. -/
theorem fwerIndepPoly_def (K : ℕ) (α : ℝ) :
    fwerIndepPoly K α =
      ∑ i ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (i - 1) * α ^ i / (Nat.factorial i : ℝ) := by
  rfl

/-- At truncation order $K = 0$, `fwerIndepPoly 0 α` vanishes. -/
@[simp, grind =]
theorem fwerIndepPoly_zero (α : ℝ) : fwerIndepPoly 0 α = 0 := by
  simp [fwerIndepPoly_def]

/-- Step recurrence appending the $(K + 1)$-st alternating factorial term to `fwerIndepPoly K α`. -/
theorem fwerIndepPoly_succ (K : ℕ) (α : ℝ) :
    fwerIndepPoly (K + 1) α =
      fwerIndepPoly K α + (-1 : ℝ) ^ K * α ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) := by
  rw [fwerIndepPoly_def, fwerIndepPoly_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K),
    Nat.add_sub_cancel]

/-- At truncation order $K = 1$, `fwerIndepPoly 1 α = α`. -/
@[simp, grind =]
theorem fwerIndepPoly_one (α : ℝ) : fwerIndepPoly 1 α = α := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, fwerIndepPoly_succ, fwerIndepPoly_zero]
  simp

private lemma one_sub_fwerIndepPoly_eq_expNegTaylorPoly (K : ℕ) (α : ℝ) :
    1 - fwerIndepPoly K α = Real.expNegTaylorPoly (K + 1) α := by
  induction K with
  | zero =>
    rw [fwerIndepPoly_zero, sub_zero, Real.expNegTaylorPoly_succ, Real.expNegTaylorPoly_zero]
    simp
  | succ k ih =>
    rw [fwerIndepPoly_succ, sub_add_eq_sub_sub, ih, Real.expNegTaylorPoly_succ (k + 1) α]
    have hpow : (-α) ^ (k + 1) = -((-1 : ℝ) ^ k * α ^ (k + 1)) := by
      rw [neg_eq_neg_one_mul α, mul_pow, pow_succ (-1 : ℝ)]
      ring
    rw [hpow, neg_div, sub_eq_add_neg]

/-- Exact complementary Maclaurin identity
$1 - \mathrm{fwerIndepPoly}_K(\alpha) = \sum_{j=0}^K (-\alpha)^j / j!$. -/
theorem one_sub_fwerIndepPoly (K : ℕ) (α : ℝ) :
    1 - fwerIndepPoly K α =
      ∑ j ∈ Finset.range (K + 1), (-α) ^ j / (Nat.factorial j : ℝ) := by
  rw [one_sub_fwerIndepPoly_eq_expNegTaylorPoly, Real.expNegTaylorPoly_def]

private lemma tendsto_expNegTaylorPoly_atTop (α : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.expNegTaylorPoly n α) Filter.atTop (nhds (Real.exp (-α))) := by
  have hsum : HasSum (fun k : ℕ ↦ (-α) ^ k / (Nat.factorial k : ℝ)) (Real.exp (-α)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-α)
  simpa only [← Real.expNegTaylorPoly_def] using hsum.tendsto_sum_nat

/-- As $K \to \infty$, `fwerIndepPoly K α` converges to $1 - e^{-\alpha}$. -/
theorem tendsto_fwerIndepPoly_atTop (α : ℝ) :
    Filter.Tendsto (fun K : ℕ ↦ fwerIndepPoly K α) Filter.atTop
      (nhds (1 - Real.exp (-α))) := by
  have h1 : Filter.Tendsto (fun K : ℕ ↦ 1 - Real.expNegTaylorPoly (K + 1) α) Filter.atTop
      (nhds (1 - Real.exp (-α))) :=
    tendsto_const_nhds.sub
      ((tendsto_expNegTaylorPoly_atTop α).comp (Filter.tendsto_add_atTop_nat 1))
  refine h1.congr fun K ↦ ?_
  linarith [one_sub_fwerIndepPoly_eq_expNegTaylorPoly K α]

/-- The $K$-term correlation correction polynomial
$\sum_{i=2}^K (-1)^{i-1} \alpha^i / (i - 2)!$. -/
def fwerCorrectionPoly (K : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 K, (-1 : ℝ) ^ (i - 1) * α ^ i / (Nat.factorial (i - 2) : ℝ)

/-- Definitional unfolding of `fwerCorrectionPoly`. -/
theorem fwerCorrectionPoly_def (K : ℕ) (α : ℝ) :
    fwerCorrectionPoly K α =
      ∑ i ∈ Finset.Icc 2 K, (-1 : ℝ) ^ (i - 1) * α ^ i / (Nat.factorial (i - 2) : ℝ) := by
  rfl

/-- When $K < 2$, the range $\{2, \dots, K\}$ is empty and `fwerCorrectionPoly K α = 0`. -/
@[simp]
theorem fwerCorrectionPoly_of_lt_two {K : ℕ} (hK : K < 2) (α : ℝ) :
    fwerCorrectionPoly K α = 0 := by
  rw [fwerCorrectionPoly_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- At truncation order $K = 2$, `fwerCorrectionPoly 2 α = -α ^ 2`. -/
@[simp, grind =]
theorem fwerCorrectionPoly_two (α : ℝ) : fwerCorrectionPoly 2 α = -α ^ 2 := by
  rw [fwerCorrectionPoly_def, Finset.Icc_self, Finset.sum_singleton]
  norm_num

/-- For $\alpha \neq 0$, the leading correlation correction polynomial `fwerCorrectionPoly 2 α` is
strictly nonzero. -/
theorem fwerCorrectionPoly_two_ne_zero {α : ℝ} (hα : α ≠ 0) :
    fwerCorrectionPoly 2 α ≠ 0 := by
  rw [fwerCorrectionPoly_two]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hα)

private lemma fwerCorrectionPoly_eq_neg_sq_mul_expNegTaylorPoly (K : ℕ) (α : ℝ) :
    fwerCorrectionPoly K α = -α ^ 2 * Real.expNegTaylorPoly (K - 1) α := by
  by_cases hK : K < 2
  · rw [fwerCorrectionPoly_of_lt_two hK, show K - 1 = 0 by omega, Real.expNegTaylorPoly_zero,
      mul_zero]
  · rw [fwerCorrectionPoly_def, Real.expNegTaylorPoly_def, Finset.mul_sum]
    refine Finset.sum_nbij' (fun i ↦ i - 2) (fun j ↦ j + 2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
      omega
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
    · intro j _
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have hsub1 : j + 2 - 1 = j + 1 := by omega
      have hsub2 : j + 2 - 2 = j := by omega
      rw [hsub1, hsub2, neg_eq_neg_one_mul α, mul_pow (-1 : ℝ) α j]
      simp only [pow_add, pow_one, pow_two]
      ring

/-- As $K \to \infty$, `fwerCorrectionPoly K α` converges to $-\alpha^2 e^{-\alpha}$. -/
theorem tendsto_fwerCorrectionPoly_atTop (α : ℝ) :
    Filter.Tendsto (fun K : ℕ ↦ fwerCorrectionPoly K α) Filter.atTop
      (nhds (-α ^ 2 * Real.exp (-α))) := by
  have hsub : Filter.Tendsto (fun K : ℕ ↦ K - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨b + 1, fun K hK ↦ by omega⟩
  have hlim := ((tendsto_expNegTaylorPoly_atTop α).comp hsub).const_mul (-α ^ 2)
  exact hlim.congr fun K ↦ (fwerCorrectionPoly_eq_neg_sq_mul_expNegTaylorPoly K α).symm

/-- For $\alpha \neq 0$, `fwerCorrectionPoly K α` is eventually nonzero as $K \to \infty$. -/
theorem eventually_fwerCorrectionPoly_ne_zero {α : ℝ} (hα : α ≠ 0) :
    ∀ᶠ K : ℕ in Filter.atTop, fwerCorrectionPoly K α ≠ 0 := by
  have hlim_ne : -α ^ 2 * Real.exp (-α) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hα)) (Real.exp_ne_zero _)
  exact (tendsto_fwerCorrectionPoly_atTop α).eventually_ne hlim_ne

/-- The $K$-term correlation-corrected $\mathrm{FWER}$ approximation formula
$\mathrm{fwerIndepPoly}_K(\alpha) +
\frac{c^2 \bar{\rho}}{2}\,\mathrm{fwerCorrectionPoly}_K(\alpha)$. -/
def fwerApproxFormula {n : ℕ} (K : ℕ) (α c : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  fwerIndepPoly K α + (c ^ 2 * meanCorr R / 2) * fwerCorrectionPoly K α

/-- Definitional unfolding of `fwerApproxFormula`. -/
theorem fwerApproxFormula_def {n : ℕ} (K : ℕ) (α c : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    fwerApproxFormula K α c R =
      fwerIndepPoly K α + (c ^ 2 * meanCorr R / 2) * fwerCorrectionPoly K α := by
  rfl

/-- On the identity correlation matrix $I_n$, `fwerApproxFormula` reduces to `fwerIndepPoly K α`. -/
@[simp, grind =]
theorem fwerApproxFormula_one {n : ℕ} (K : ℕ) (α c : ℝ) :
    fwerApproxFormula K α c (1 : Matrix (Fin n) (Fin n) ℝ) = fwerIndepPoly K α := by
  simp [fwerApproxFormula_def]

/-! ### 2. Unconditional First-Order Limit and Equivalence to Independence -/

private lemma prod_one_sub_bounds (m : ℕ) (x : ℕ → ℝ)
    (hx0 : ∀ j < m, 0 ≤ x j) (hx1 : ∀ j < m, x j ≤ 1) :
    1 - ∑ j ∈ Finset.range m, x j ≤ ∏ j ∈ Finset.range m, (1 - x j) ∧
      ∏ j ∈ Finset.range m, (1 - x j) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := ih (fun j hj ↦ hx0 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hx1 j (Nat.lt_succ_of_lt hj))
    have hxk0 : 0 ≤ x k := hx0 k (Nat.lt_succ_self k)
    have hxk1 : 0 ≤ 1 - x k := sub_nonneg.mpr (hx1 k (Nat.lt_succ_self k))
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range k, x j :=
      Finset.sum_nonneg fun j hj ↦ hx0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hprod0 : 0 ≤ ∏ j ∈ Finset.range k, (1 - x j) :=
      Finset.prod_nonneg fun j hj ↦
        sub_nonneg.mpr (hx1 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right hlo hxk1
      nlinarith
    · exact (mul_le_mul hhi (by linarith) hxk1 zero_le_one).trans_eq (one_mul 1)

private lemma choose_div_pow_eq_prod {n i : ℕ} (hni : i ≤ n) (hn1 : 1 ≤ n) :
    (Nat.choose n i : ℝ) / (n : ℝ) ^ i =
      (∏ j ∈ Finset.range i, (1 - (j : ℝ) / (n : ℝ))) / (Nat.factorial i : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hdesc : (Nat.factorial i : ℝ) * (Nat.choose n i : ℝ) =
      ∏ j ∈ Finset.range i, ((n : ℝ) - (j : ℝ)) := by
    have hnat := (Nat.descFactorial_eq_factorial_mul_choose n i).symm.trans
      (Nat.descFactorial_eq_prod_range n i)
    have hcast : ((i.factorial * n.choose i : ℕ) : ℝ) =
        ((∏ j ∈ Finset.range i, (n - j) : ℕ) : ℝ) := congrArg Nat.cast hnat
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    exact hcast.trans (Finset.prod_congr rfl fun j hj ↦
      Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hni))
  have hprod : (∏ j ∈ Finset.range i, ((n : ℝ) - (j : ℝ))) / (n : ℝ) ^ i =
      ∏ j ∈ Finset.range i, (1 - (j : ℝ) / (n : ℝ)) := by
    rw [show (n : ℝ) ^ i = ∏ _j ∈ Finset.range i, (n : ℝ) by simp, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [sub_div, div_self hn0]
  rw [eq_div_iff hfac0, div_mul_eq_mul_div, mul_comm, hdesc, hprod]

private lemma isBigO_choose_div_pow_sub_inv_factorial (i : ℕ) :
    (fun n : ℕ ↦ (Nat.choose n i : ℝ) / (n : ℝ) ^ i - 1 / (Nat.factorial i : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(i : ℝ) ^ 2 / (Nat.factorial i : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max i 1)] with n hn
  have hni : i ≤ n := (le_max_left i 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right i 1).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hfac_pos : (0 : ℝ) < Nat.factorial i := Nat.cast_pos.mpr (Nat.factorial_pos i)
  rw [choose_div_pow_eq_prod hni hn1, ← sub_div]
  obtain ⟨hlo, hhi⟩ := prod_one_sub_bounds i (fun j ↦ (j : ℝ) / (n : ℝ))
    (fun j _ ↦ div_nonneg (Nat.cast_nonneg j) hn_pos.le)
    (fun j hj ↦ (div_le_one hn_pos).mpr (by exact_mod_cast hj.le.trans hni))
  have hsum_le : ∑ j ∈ Finset.range i, (j : ℝ) / (n : ℝ) ≤ (i : ℝ) ^ 2 / (n : ℝ) := by
    calc ∑ j ∈ Finset.range i, (j : ℝ) / (n : ℝ)
      _ ≤ ∑ _j ∈ Finset.range i, (i : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_right
            (by exact_mod_cast (Finset.mem_range.mp hj).le) hn_pos.le
      _ = (i : ℝ) ^ 2 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsq_nn : 0 ≤ (i : ℝ) ^ 2 / (n : ℝ) := div_nonneg (sq_nonneg (i : ℝ)) hn_pos.le
  have habs_num : |∏ j ∈ Finset.range i, (1 - (j : ℝ) / (n : ℝ)) - 1| ≤
      (i : ℝ) ^ 2 / (n : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hfac_pos, Real.norm_of_nonneg (by positivity)]
  calc |∏ j ∈ Finset.range i, (1 - (j : ℝ) / (n : ℝ)) - 1| / (Nat.factorial i : ℝ)
    _ ≤ ((i : ℝ) ^ 2 / (n : ℝ)) / (Nat.factorial i : ℝ) :=
        div_le_div_of_nonneg_right habs_num hfac_pos.le
    _ = (i : ℝ) ^ 2 / (Nat.factorial i : ℝ) * (1 / (n : ℝ)) := by ring

private lemma tendsto_choose_div_pow (i : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.choose n i : ℝ) / (n : ℝ) ^ i) Filter.atTop
      (nhds (1 / (Nat.factorial i : ℝ))) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦
      (one_div (n : ℝ)).symm
  have hsub := (isBigO_choose_div_pow_sub_inv_factorial i).trans_tendsto h0
  simpa using hsub.add_const (1 / (Nat.factorial i : ℝ))

private lemma tendsto_choose_mul_gaussianQ_pow (i : ℕ) {c : ℕ → ℝ} {α : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.choose n i : ℝ) * ProbabilityTheory.gaussianQ (c n) ^ i)
      Filter.atTop (nhds (α ^ i / (Nat.factorial i : ℝ))) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((Nat.choose n i : ℝ) / (n : ℝ) ^ i) *
        ((n : ℝ) * ProbabilityTheory.gaussianQ (c n)) ^ i)
      Filter.atTop (nhds ((1 / (Nat.factorial i : ℝ)) * α ^ i)) :=
    (tendsto_choose_div_pow i).mul (hc.pow i)
  rw [one_div_mul_eq_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ^ i ≠ 0 := pow_ne_zero i (Nat.cast_ne_zero.mpr (by omega))
  rw [mul_pow]
  field_simp [hn0]

private lemma abs_subset_offDiag_sum_le {n i : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin n)} (hS : S.card = i) :
    |∑ u ∈ S, ∑ v ∈ S.erase u, R u v| ≤ (i : ℝ) ^ 2 * maxOffDiagAbs R :=
  calc |∑ u ∈ S, ∑ v ∈ S.erase u, R u v|
    _ ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, |R u v| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _u ∈ S, ∑ _v ∈ S, maxOffDiagAbs R :=
        Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun v hv ↦
          abs_apply_le_maxOffDiagAbs R (Finset.ne_of_mem_erase hv).symm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u S)
            fun _ _ _ ↦ maxOffDiagAbs_nonneg R)
    _ = (i : ℝ) ^ 2 * maxOffDiagAbs R := by
        simp only [Finset.sum_const, hS, nsmul_eq_mul]; ring

/-- Under $n Q(c_n) \to \alpha > 0$ and $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$, the $i$-th
homogeneous joint-tail sum $\sum_{|S| = i} \mathbb{P}(\forall u \in S,\, X_{n, u} > c_n)$ converges
to $\alpha^i / i!$. -/
theorem tendsto_sum_powersetCard_subsetJointTail (i : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        subsetJointTail (R n) (c n) S)
      Filter.atTop (nhds (α ^ i / (Nat.factorial i : ℝ))) := by
  have hindep := tendsto_choose_mul_gaussianQ_pow i hc
  have hM_pos : 0 < α ^ i / (Nat.factorial i : ℝ) + 1 :=
    add_pos (div_pos (pow_pos hα i) (Nat.cast_pos.mpr (Nat.factorial_pos i))) zero_lt_one
  suffices hdiff : Filter.Tendsto
      (fun n : ℕ ↦ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          subsetJointTail (R n) (c n) S) -
        (Nat.choose n i : ℝ) * ProbabilityTheory.gaussianQ (c n) ^ i)
      Filter.atTop (nhds 0) by
    simpa using hdiff.add hindep
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := α ^ i / (Nat.factorial i : ℝ) + 1
  set δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM_pos)
  have hunif := subsetJointTail_div_gaussianQ_pow_uniform i hR hc hc_r (1 : ℝ) zero_lt_one
  have hcr_small := hc_r.eventually_lt_const
    (div_pos hδ (by positivity : (0 : ℝ) < 1 + (i : ℝ) ^ 2 / 2))
  have hbound_indep := hindep.eventually (Iio_mem_nhds (show α ^ i / (Nat.factorial i : ℝ) < M by
    dsimp only [M]; linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif.and (hcr_small.and hbound_indep))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hunif_n, hcr_n, hindep_n⟩ := hN n hn
  set Qn : ℝ := ProbabilityTheory.gaussianQ (c n)
  have hQn_pos : 0 < Qn ^ i := pow_pos (ProbabilityTheory.gaussianQ_pos (c n)) i
  have hcard : (Nat.choose n i : ℝ) * Qn ^ i =
      ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, Qn ^ i := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Real.dist_eq, sub_zero, hcard, ← Finset.sum_sub_distrib]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      |subsetJointTail (R n) (c n) S - Qn ^ i| ≤ δ * Qn ^ i := fun S hS ↦ by
    have hSi : S.card = i := (Finset.mem_powersetCard.mp hS).2
    have hdiv : |subsetJointTail (R n) (c n) S / Qn ^ i - 1| ≤ δ := by
      have h1 := hunif_n S hS
      have hoff : |(c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v| ≤
          ((i : ℝ) ^ 2 / 2) * ((c n) ^ 2 * maxOffDiagAbs (R n)) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
        exact (mul_le_mul_of_nonneg_left (abs_subset_offDiag_sum_le (R n) hSi)
          (div_nonneg (sq_nonneg _) zero_le_two)).trans_eq (by ring)
      have htri : |subsetJointTail (R n) (c n) S / Qn ^ i - 1| ≤
          (1 + (i : ℝ) ^ 2 / 2) * ((c n) ^ 2 * maxOffDiagAbs (R n)) := by
        rw [show subsetJointTail (R n) (c n) S / Qn ^ i - 1 =
          (subsetJointTail (R n) (c n) S / Qn ^ i -
            (1 + (c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v)) +
            (c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v by ring]
        linarith [abs_add_le
          (subsetJointTail (R n) (c n) S / Qn ^ i -
            (1 + (c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v))
          ((c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v)]
      have hcr_le := (lt_div_iff₀' (by positivity : (0 : ℝ) < 1 + (i : ℝ) ^ 2 / 2)).mp hcr_n
      exact htri.trans hcr_le.le
    calc |subsetJointTail (R n) (c n) S - Qn ^ i|
      _ = |(subsetJointTail (R n) (c n) S / Qn ^ i - 1) * Qn ^ i| := by
          rw [sub_mul, div_mul_cancel₀ _ hQn_pos.ne', one_mul]
      _ = |subsetJointTail (R n) (c n) S / Qn ^ i - 1| * Qn ^ i := by
          rw [abs_mul, abs_of_pos hQn_pos]
      _ ≤ δ * Qn ^ i := mul_le_mul_of_nonneg_right hdiv hQn_pos.le
  calc |∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        (subsetJointTail (R n) (c n) S - Qn ^ i)|
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          |subsetJointTail (R n) (c n) S - Qn ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, δ * Qn ^ i :=
        Finset.sum_le_sum hterm
    _ = δ * ((Nat.choose n i : ℝ) * Qn ^ i) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
    _ ≤ δ * M := mul_le_mul_of_nonneg_left hindep_n.le hδ.le
    _ = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- For every fixed truncation order $K \in \mathbb{N}$, under $n Q(c_n) \to \alpha > 0$ and
$c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$, the $K$-truncated inclusion-exclusion sum
`fwerTruncated K (R n) (c n)` converges to `fwerIndepPoly K α`. -/
theorem tendsto_fwerTruncated (K : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ fwerTruncated K (R n) (c n))
      Filter.atTop (nhds (fwerIndepPoly K α)) := by
  simp_rw [fwerTruncated_def, fwerIndepPoly_def, mul_div_assoc]
  classical
  induction (Finset.Icc 1 K) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((tendsto_sum_powersetCard_subsetJointTail a hR hα hc hc_r).const_mul _).add ih

/-- **First-order $\mathrm{FWER}$ limit under $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$**: for any
sequence of correlation matrices $R_n$ and thresholds $c_n$ with $n Q(c_n) \to \alpha > 0$ and
$c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$, $\mathrm{FWER}(R_n, c_n) \to 1 - e^{-\alpha}$. -/
theorem tendsto_fwer_of_sq_mul_maxOffDiagAbs_zero
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ fwer (R n) (c n))
      Filter.atTop (nhds (1 - Real.exp (-α))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_fwerIndepPoly_atTop α) (ε / 2) (half_pos hε)
  have hEven : Even (2 * M) := even_two_mul M
  have hOdd : Odd (2 * M + 1) := odd_two_mul_add_one M
  have hpoly_even := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hM (2 * M) (by omega))
  have hpoly_odd := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hM (2 * M + 1) (by omega))
  have hlim_even := Metric.tendsto_atTop.mp
    (tendsto_fwerTruncated (2 * M) hR hα hc hc_r) (ε / 2) (half_pos hε)
  have hlim_odd := Metric.tendsto_atTop.mp
    (tendsto_fwerTruncated (2 * M + 1) hR hα hc hc_r) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := hlim_even
  obtain ⟨N₂, hN₂⟩ := hlim_odd
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ := abs_sub_lt_iff.mp
    (by simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn))
  have hn₂ := abs_sub_lt_iff.mp
    (by simpa [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn))
  have hlo := fwerTruncated_le_fwer_of_even hEven (R n) (c n)
  have hhi := fwer_le_fwerTruncated_of_odd hOdd (R n) (c n)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Asymptotic equivalence to independence under $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$**:
whenever $n Q(c_n) \to \alpha > 0$ and $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$,
$\mathrm{FWER}(R_n, c_n) \sim \mathrm{FWER}(I_n, c_n)$ as $n \to \infty$. -/
theorem isEquivalent_fwer_indep_of_sq_mul_maxOffDiagAbs_zero
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    (fun n : ℕ ↦ fwer (R n) (c n)) ~[Filter.atTop]
      (fun n : ℕ ↦ fwer (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) := by
  have hpos : 0 < 1 - Real.exp (-α) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  have hdiv := (tendsto_fwer_of_sq_mul_maxOffDiagAbs_zero hR hα hc hc_r).div
    (tendsto_fwer_one hc) hpos.ne'
  rw [div_self hpos.ne'] at hdiv
  exact Asymptotics.isEquivalent_of_tendsto_one hdiv

/-- **First-order $\mathrm{FWER}$ limit in the nearly independent setup**: under
`IsNearlyIndependentSeq R β` and $n Q(c_n) \to \alpha > 0$,
$\mathrm{FWER}(R_n, c_n) \to 1 - e^{-\alpha}$ as $n \to \infty$. -/
theorem tendsto_fwer_nearlyIndependent
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ ↦ fwer (R n) (c n))
      Filter.atTop (nhds (1 - Real.exp (-α))) :=
  tendsto_fwer_of_sq_mul_maxOffDiagAbs_zero hR.isCorrelationMatrix hα hc
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc)

/-- **Asymptotic equivalence to independence in the nearly independent setup**: under
`IsNearlyIndependentSeq R β` and $n Q(c_n) \to \alpha > 0$,
$\mathrm{FWER}(R_n, c_n) \sim \mathrm{FWER}(I_n, c_n)$ as $n \to \infty$. -/
theorem isEquivalent_fwer_nearlyIndependent_indep
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    (fun n : ℕ ↦ fwer (R n) (c n)) ~[Filter.atTop]
      (fun n : ℕ ↦ fwer (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) :=
  isEquivalent_fwer_indep_of_sq_mul_maxOffDiagAbs_zero hR.isCorrelationMatrix hα hc
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc)

/-! ### 3. Disproof of Literal Fixed-$K$ Equivalence and $\beta \ge 1$ Discretization Dominance -/

/-- For every fixed $K \in \mathbb{N}$ and $\alpha > 0$, the finite polynomial
`fwerIndepPoly K α` strictly differs from $1 - e^{-\alpha}$. -/
theorem fwerIndepPoly_ne_one_sub_exp_neg {K : ℕ} {α : ℝ} (hα : 0 < α) :
    fwerIndepPoly K α ≠ 1 - Real.exp (-α) := by
  intro heq
  have hpos := Real.neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_pos (K + 1) hα
  have hsub : Real.expNegTaylorPoly (K + 1) α = Real.exp (-α) := by
    linarith [one_sub_fwerIndepPoly_eq_expNegTaylorPoly K α]
  rw [hsub, sub_self, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Whenever $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$, the $K$-term approximation formula
`fwerApproxFormula K α (c n) (R n)` converges to `fwerIndepPoly K α` as $n \to \infty$. -/
theorem tendsto_fwerApproxFormula_of_sq_mul_maxOffDiagAbs_zero (K : ℕ) (α : ℝ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {c : ℕ → ℝ}
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ fwerApproxFormula K α (c n) (R n))
      Filter.atTop (nhds (fwerIndepPoly K α)) := by
  have hmean : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * meanCorr (R n))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hc_r
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (c n))]
    exact mul_le_mul_of_nonneg_left
      ((abs_meanCorr_le_meanAbsCorr (R n)).trans (meanAbsCorr_le_maxOffDiagAbs (R n)))
      (sq_nonneg (c n))
  have hcorr : Filter.Tendsto
      (fun n : ℕ ↦ ((c n) ^ 2 * meanCorr (R n) / 2) * fwerCorrectionPoly K α)
      Filter.atTop (nhds 0) := by
    simpa using (hmean.div_const 2).mul_const (fwerCorrectionPoly K α)
  simpa [fwerApproxFormula_def] using tendsto_const_nhds.add hcorr

/-- Under `IsNearlyIndependentSeq R β` and $n Q(c_n) \to \alpha > 0$,
`fwerApproxFormula K α (c n) (R n)` converges to `fwerIndepPoly K α` as $n \to \infty$. -/
theorem tendsto_fwerApproxFormula_nearlyIndependent (K : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ ↦ fwerApproxFormula K α (c n) (R n))
      Filter.atTop (nhds (fwerIndepPoly K α)) :=
  tendsto_fwerApproxFormula_of_sq_mul_maxOffDiagAbs_zero K α
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc)

/-- **Disproof of literal fixed-$K$ asymptotic equivalence**: for every fixed $K \in \mathbb{N}$,
every $\alpha > 0$, every $\beta \in \mathbb{R}$, and every nearly independent sequence $(R_n)$ and
threshold sequence $(c_n)$ with $n Q(c_n) \to \alpha$, $\mathrm{FWER}(R_n, c_n)$ is **not**
asymptotically equivalent as $n \to \infty$ to `fwerApproxFormula K α (c n) (R n)`. -/
theorem not_isEquivalent_fwer_fwerApproxFormula_fixed_K (K : ℕ) {α β : ℝ}
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    ¬ Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ fwer (R n) (c n))
        (fun n : ℕ ↦ fwerApproxFormula K α (c n) (R n)) := by
  intro heqv
  have hlim₁ := heqv.tendsto_nhds (tendsto_fwer_nearlyIndependent hR hα hc)
  have hlim₂ := tendsto_fwerApproxFormula_nearlyIndependent K hR hα hc
  exact fwerIndepPoly_ne_one_sub_exp_neg hα (tendsto_nhds_unique hlim₂ hlim₁)

private lemma equicorrMatrix_of_le_one {n : ℕ} (hn : n ≤ 1) (ρ : ℝ) :
    equicorrMatrix n ρ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp

/-- For every $\beta > 0$ and $n \in \mathbb{N}$, the equicorrelation matrix $M_n(n^{-\beta})$ is
strictly positive definite. -/
theorem posDef_equicorrMatrix_neg_rpow {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (equicorrMatrix n ((n : ℝ) ^ (-β))).PosDef := by
  by_cases hn : n ≤ 1
  · rw [equicorrMatrix_of_le_one hn]
    exact Matrix.PosDef.one
  · have hn2 : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact posDef_equicorrMatrix_of_nonneg (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hn2 (neg_lt_zero.mpr hβ))

/-- For every $\beta > 0$, the equicorrelation sequence $M_n(n^{-\beta})$ satisfies
`IsNearlyIndependentSeq` with exponent $\beta$. -/
theorem isNearlyIndependentSeq_equicorrMatrix_neg_rpow {β : ℝ} (hβ : 0 < β) :
    IsNearlyIndependentSeq (fun n : ℕ ↦ equicorrMatrix n ((n : ℝ) ^ (-β))) β := by
  rw [isNearlyIndependentSeq_def]
  refine ⟨fun n ↦ ⟨(posDef_equicorrMatrix_neg_rpow hβ n).posSemidef,
    equicorrMatrix_apply_self n _⟩, hβ, ?_⟩
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hnn : 0 ≤ (n : ℝ) ^ (-β) := by positivity
  rw [maxOffDiagAbs_equicorrMatrix hn, abs_of_nonneg hnn, Real.norm_of_nonneg hnn, one_mul]

/-- **Concrete intended-domain counterexample to literal fixed-$K$ asymptotic equivalence**: for any
$\alpha > 0$, $\beta > 0$, and $K \in \mathbb{N}$, the strictly positive-definite equicorrelated
sequence $R_n = M_n(n^{-\beta})$ and Bonferroni thresholds $c_n = c_n(\alpha)$ satisfy all standing
assumptions of the nearly independent setup (`IsNearlyIndependentSeq R β`, strict positive
definiteness, positive mean correlation for $n \ge 2$, and $n Q(c_n) \to \alpha$), yet
`fwer (R n) (c n)` is not asymptotically equivalent to `fwerApproxFormula K α (c n) (R n)`. -/
theorem errata_thm41_fixed_K_counterexample (K : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ :=
      fun n ↦ equicorrMatrix n ((n : ℝ) ^ (-β))
    let c : ℕ → ℝ := bonferroniThreshold α
    (∀ n : ℕ, (R n).PosDef) ∧
      (∀ n ≥ 2, 0 < meanCorr (R n)) ∧
      IsNearlyIndependentSeq R β ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
        Filter.atTop (nhds α) ∧
      ¬ Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ ↦ fwer (R n) (c n))
          (fun n : ℕ ↦ fwerApproxFormula K α (c n) (R n)) := by
  intro R c
  have hR : IsNearlyIndependentSeq R β := isNearlyIndependentSeq_equicorrMatrix_neg_rpow hβ
  have hc := tendsto_mul_gaussianQ_bonferroniThreshold hα
  refine ⟨posDef_equicorrMatrix_neg_rpow hβ, fun n hn ↦ ?_, hR, hc,
    not_isEquivalent_fwer_fwerApproxFormula_fixed_K K hR hα hc⟩
  dsimp only [R]
  rw [meanCorr_equicorrMatrix hn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Real.rpow_pos_of_pos hn_pos (-β)

/-! ### 4. Sharp Finite-$K$ Bonferroni Envelope and Vanishing Iterated Limit -/

/-- Under $n Q(c_n) \to \alpha > 0$ and $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$, the asymptotic
residual $\mathrm{FWER}(R_n, c_n) - \mathrm{fwerApproxFormula}_K(\alpha, c_n, R_n)$ converges to
$1 - e^{-\alpha} - \mathrm{fwerIndepPoly}_K(\alpha)$ as $n \to \infty$. -/
theorem tendsto_fwer_sub_fwerApproxFormula_of_sq_mul_maxOffDiagAbs_zero (K : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ fwer (R n) (c n) - fwerApproxFormula K α (c n) (R n))
      Filter.atTop (nhds (1 - Real.exp (-α) - fwerIndepPoly K α)) :=
  (tendsto_fwer_of_sq_mul_maxOffDiagAbs_zero hR hα hc hc_r).sub
    (tendsto_fwerApproxFormula_of_sq_mul_maxOffDiagAbs_zero K α hc_r)

/-- **Finite-$K$ asymptotic residual limit in the nearly independent setup**: under
`IsNearlyIndependentSeq R β` and $n Q(c_n) \to \alpha > 0$,
$\mathrm{FWER}(R_n, c_n) - \mathrm{fwerApproxFormula}_K(\alpha, c_n, R_n) \to
1 - e^{-\alpha} - \mathrm{fwerIndepPoly}_K(\alpha)$ as $n \to \infty$. -/
theorem tendsto_fwer_sub_fwerApproxFormula (K : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto
      (fun n : ℕ ↦ fwer (R n) (c n) - fwerApproxFormula K α (c n) (R n))
      Filter.atTop (nhds (1 - Real.exp (-α) - fwerIndepPoly K α)) :=
  tendsto_fwer_sub_fwerApproxFormula_of_sq_mul_maxOffDiagAbs_zero K hR.isCorrelationMatrix hα hc
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc)

/-- Odd-order Bonferroni asymptotic over-approximation: when $K$ is odd and $\alpha \ge 0$,
$1 - e^{-\alpha} - \mathrm{fwerIndepPoly}_K(\alpha) \le 0$. -/
theorem one_sub_exp_neg_sub_fwerIndepPoly_nonpos_of_odd {K : ℕ} (hK : Odd K) {α : ℝ}
    (hα : 0 ≤ α) :
    1 - Real.exp (-α) - fwerIndepPoly K α ≤ 0 := by
  obtain ⟨m, rfl⟩ := hK
  have heq : 1 - Real.exp (-α) - fwerIndepPoly (2 * m + 1) α =
      Real.expNegTaylorPoly (2 * (m + 1)) α - Real.exp (-α) := by
    have h1 := one_sub_fwerIndepPoly_eq_expNegTaylorPoly (2 * m + 1) α
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1
    linarith
  rw [heq]
  exact sub_nonpos.mpr (Real.expNegTaylorPoly_even_le_exp_neg (m + 1) hα)

/-- Even-order Bonferroni asymptotic under-approximation: when $K$ is even and $\alpha \ge 0$,
$0 \le 1 - e^{-\alpha} - \mathrm{fwerIndepPoly}_K(\alpha)$. -/
theorem one_sub_exp_neg_sub_fwerIndepPoly_nonneg_of_even {K : ℕ} (hK : Even K) {α : ℝ}
    (hα : 0 ≤ α) :
    0 ≤ 1 - Real.exp (-α) - fwerIndepPoly K α := by
  obtain ⟨m, rfl⟩ := hK
  have heq : 1 - Real.exp (-α) - fwerIndepPoly (m + m) α =
      Real.expNegTaylorPoly (2 * m + 1) α - Real.exp (-α) := by
    have h1 := one_sub_fwerIndepPoly_eq_expNegTaylorPoly (m + m) α
    rw [show m + m + 1 = 2 * m + 1 by omega] at h1
    linarith
  rw [heq]
  exact sub_nonneg.mpr (Real.exp_neg_le_expNegTaylorPoly_odd m hα)

/-- Sharp alternating remainder bound: for every $K \in \mathbb{N}$ and $\alpha \ge 0$,
$|1 - e^{-\alpha} - \mathrm{fwerIndepPoly}_K(\alpha)| \le \alpha^{K+1} / (K + 1)!$. -/
theorem abs_one_sub_exp_neg_sub_fwerIndepPoly_le (K : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    |1 - Real.exp (-α) - fwerIndepPoly K α| ≤ α ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) := by
  have hstep := fwerIndepPoly_succ K α
  rcases Nat.even_or_odd K with hK | hK
  · have hlo := one_sub_exp_neg_sub_fwerIndepPoly_nonneg_of_even hK hα
    have hhi := one_sub_exp_neg_sub_fwerIndepPoly_nonpos_of_odd hK.add_one hα
    rw [hK.neg_one_pow, one_mul] at hstep
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hhi := one_sub_exp_neg_sub_fwerIndepPoly_nonpos_of_odd hK hα
    have hlo := one_sub_exp_neg_sub_fwerIndepPoly_nonneg_of_even hK.add_one hα
    rw [hK.neg_one_pow, neg_one_mul, neg_div] at hstep
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Vanishing iterated limit: as $K \to \infty$, the finite-$K$ residual
$1 - e^{-\alpha} - \mathrm{fwerIndepPoly}_K(\alpha)$ converges to $0$. -/
theorem tendsto_one_sub_exp_neg_sub_fwerIndepPoly_zero (α : ℝ) :
    Filter.Tendsto (fun K : ℕ ↦ 1 - Real.exp (-α) - fwerIndepPoly K α)
      Filter.atTop (nhds 0) := by
  have h := (tendsto_const_nhds (x := (1 - Real.exp (-α) : ℝ))).sub
    (tendsto_fwerIndepPoly_atTop α)
  rw [sub_self] at h
  exact h

/-! ### 5. Exact Second-Order Correlation Correction on Truncated FWER -/

private lemma tendsto_pair_coeff_mul_gaussianQ_pow {i : ℕ} (hi₂ : 2 ≤ i) {c : ℕ → ℝ} {α : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.choose (n - 2) (i - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) *
        ProbabilityTheory.gaussianQ (c n) ^ i)
      Filter.atTop (nhds (α ^ i / (Nat.factorial (i - 2) : ℝ))) := by
  have hsub2 : Filter.Tendsto (fun n : ℕ ↦ n - 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨b + 2, fun n hn ↦ by omega⟩
  have hchoose : Filter.Tendsto
      (fun n : ℕ ↦ (Nat.choose (n - 2) (i - 2) : ℝ) / ((n - 2 : ℕ) : ℝ) ^ (i - 2))
      Filter.atTop (nhds (1 / (Nat.factorial (i - 2) : ℝ))) :=
    (tendsto_choose_div_pow (i - 2)).comp hsub2
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1_sub : ∀ a : ℝ, Filter.Tendsto (fun n : ℕ ↦ 1 - a / (n : ℝ)) Filter.atTop (nhds 1) :=
    fun a ↦ by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ a * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
        simpa using hinv.const_mul a
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub h0
  have hrat : Filter.Tendsto
      (fun n : ℕ ↦ (1 - 2 / (n : ℝ)) ^ (i - 2) * (1 - 1 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using ((h1_sub 2).pow (i - 2)).mul (h1_sub 1)
  have hcomb : Filter.Tendsto
      (fun n : ℕ ↦ ((Nat.choose (n - 2) (i - 2) : ℝ) / ((n - 2 : ℕ) : ℝ) ^ (i - 2)) *
        ((1 - 2 / (n : ℝ)) ^ (i - 2) * (1 - 1 / (n : ℝ))) *
        ((n : ℝ) * ProbabilityTheory.gaussianQ (c n)) ^ i)
      Filter.atTop (nhds (α ^ i / (Nat.factorial (i - 2) : ℝ))) := by
    have hmul := (hchoose.mul hrat).mul (hc.pow i)
    simpa [div_eq_mul_inv, mul_comm] using hmul
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2_0 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ n)
  have h12 : 1 - 2 / (n : ℝ) = ((n - 2 : ℕ) : ℝ) / (n : ℝ) := by
    rw [hn2_cast, sub_div, div_self hn0]
  have h11 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by
    rw [sub_div, div_self hn0]
  have hpow_i : (n : ℝ) ^ i = (n : ℝ) ^ (i - 2) * (n : ℝ) * (n : ℝ) := by
    conv_lhs => rw [show i = (i - 2) + 2 by omega, pow_add, sq]
    ring
  rw [h12, h11, div_pow, mul_pow, hpow_i]
  field_simp [hn0, hn2_0]

private lemma powersetCard_jointTail_sub_indep_isLittleO {i : ℕ} (hi₂ : 2 ≤ i)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    (fun n : ℕ ↦
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        (subsetJointTail (R n) (c n) S - ProbabilityTheory.gaussianQ (c n) ^ i)) -
      ((c n) ^ 2 * meanCorr (R n) / 2) * (α ^ i / (Nat.factorial (i - 2) : ℝ)))
      =o[Filter.atTop] (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set M : ℝ := α ^ i / (Nat.factorial i : ℝ) + 1
  have hM_pos : 0 < M :=
    add_pos (div_pos (pow_pos hα i) (Nat.cast_pos.mpr (Nat.factorial_pos i))) zero_lt_one
  set ε₁ : ℝ := ε / (2 * M)
  have hε₁ : 0 < ε₁ := div_pos hε (mul_pos two_pos hM_pos)
  have hunif := subsetJointTail_div_gaussianQ_pow_uniform i hR hc hc_r ε₁ hε₁
  have hindep := (tendsto_choose_mul_gaussianQ_pow i hc).eventually
    (Iio_mem_nhds (show α ^ i / (Nat.factorial i : ℝ) < M by dsimp only [M]; linarith))
  have hpair := Metric.tendsto_atTop.mp (tendsto_pair_coeff_mul_gaussianQ_pow hi₂ hc) ε hε
  obtain ⟨N₀, hN₀⟩ := hpair
  filter_upwards [hunif, hindep, Filter.eventually_ge_atTop (max N₀ 2)] with n hunif_n hindep_n hn
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
  have hpair_n : |(Nat.choose (n - 2) (i - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) *
      ProbabilityTheory.gaussianQ (c n) ^ i - α ^ i / (Nat.factorial (i - 2) : ℝ)| < ε := by
    simpa [Real.dist_eq] using hN₀ n ((le_max_left N₀ 2).trans hn)
  set Qn : ℝ := ProbabilityTheory.gaussianQ (c n)
  set xn : ℝ := (c n) ^ 2 * maxOffDiagAbs (R n)
  have hQn_pos : 0 < Qn ^ i := pow_pos (ProbabilityTheory.gaussianQ_pos (c n)) i
  have hxn_nonneg : 0 ≤ xn := mul_nonneg (sq_nonneg _) (maxOffDiagAbs_nonneg _)
  have hmean_abs : |(c n) ^ 2 * meanCorr (R n) / 2| ≤ xn / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        ((abs_meanCorr_le_meanAbsCorr (R n)).trans (meanAbsCorr_le_maxOffDiagAbs (R n)))
        (sq_nonneg _)) zero_le_two
  have hsum_err :
      |(∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          (subsetJointTail (R n) (c n) S - Qn ^ i)) -
        ((Nat.choose (n - 2) (i - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) * Qn ^ i) *
          ((c n) ^ 2 * meanCorr (R n) / 2)| ≤
      ((Nat.choose n i : ℝ) * Qn ^ i) * (ε₁ * xn) := by
    have hdouble :
        ((Nat.choose (n - 2) (i - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) * Qn ^ i) *
          ((c n) ^ 2 * meanCorr (R n) / 2) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          Qn ^ i * ((c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v) := by
      simp_rw [← Finset.mul_sum]
      rw [sum_powersetCard_offDiag_eq_mul_meanCorr hi₂ hn2 (R n)]
      ring
    rw [hdouble, ← Finset.sum_sub_distrib]
    calc |∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            ((subsetJointTail (R n) (c n) S - Qn ^ i) -
              Qn ^ i * ((c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v))|
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            |(subsetJointTail (R n) (c n) S - Qn ^ i) -
              Qn ^ i * ((c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, Qn ^ i * (ε₁ * xn) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hmul :
              |Qn ^ i * (subsetJointTail (R n) (c n) S / Qn ^ i -
                (1 + c n ^ 2 / 2 * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v))| ≤
                Qn ^ i * (ε₁ * xn) := by
            rw [abs_mul, abs_of_pos hQn_pos]
            exact mul_le_mul_of_nonneg_left (hunif_n S hS) hQn_pos.le
          rwa [mul_sub, mul_div_cancel₀ _ hQn_pos.ne', mul_add, mul_one,
            sub_add_eq_sub_sub] at hmul
      _ = ((Nat.choose n i : ℝ) * Qn ^ i) * (ε₁ * xn) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
  set An : ℝ := (Nat.choose (n - 2) (i - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) * Qn ^ i
  set A : ℝ := α ^ i / (Nat.factorial (i - 2) : ℝ)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hxn_nonneg,
    show (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        (subsetJointTail (R n) (c n) S - Qn ^ i)) - ((c n) ^ 2 * meanCorr (R n) / 2) * A =
      ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          (subsetJointTail (R n) (c n) S - Qn ^ i)) -
        An * ((c n) ^ 2 * meanCorr (R n) / 2)) +
      (An - A) * ((c n) ^ 2 * meanCorr (R n) / 2) by ring]
  have h1 : ((Nat.choose n i : ℝ) * Qn ^ i) * (ε₁ * xn) ≤ (ε / 2) * xn := by
    calc ((Nat.choose n i : ℝ) * Qn ^ i) * (ε₁ * xn)
      _ ≤ M * (ε₁ * xn) := mul_le_mul_of_nonneg_right hindep_n.le (mul_nonneg hε₁.le hxn_nonneg)
      _ = (ε / 2) * xn := by dsimp only [ε₁]; field_simp [hM_pos.ne']
  have h2 : |(An - A) * ((c n) ^ 2 * meanCorr (R n) / 2)| ≤ (ε / 2) * xn := by
    rw [abs_mul]
    calc |An - A| * |(c n) ^ 2 * meanCorr (R n) / 2|
      _ ≤ ε * (xn / 2) := mul_le_mul hpair_n.le hmean_abs (abs_nonneg _) hε.le
      _ = (ε / 2) * xn := by ring
  exact (abs_add_le _ _).trans ((add_le_add (hsum_err.trans h1) h2).trans_eq (by ring))

/-- **Second-order correlation expansion of $K$-truncated $\mathrm{FWER}$ relative to finite-$n$
independence**: for every fixed $K \in \mathbb{N}$, whenever $R_n$ are correlation matrices with
$n Q(c_n) \to \alpha > 0$ and $c_n^2 \max_{i \neq j} |(R_n)_{ij}| \to 0$,
$$(\mathrm{fwerTruncated}_K(R_n, c_n) - \mathrm{fwerTruncated}_K(I_n, c_n)) -
  \frac{c_n^2 \bar{\rho}_n}{2}\,\mathrm{fwerCorrectionPoly}_K(\alpha) =
  o\bigl(c_n^2 \max_{i \neq j} |(R_n)_{ij}|\bigr).$$ -/
theorem fwerTruncated_sub_indep_isLittleO (K : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n))
      Filter.atTop (nhds 0)) :
    (fun n : ℕ ↦
      (fwerTruncated K (R n) (c n) -
        fwerTruncated K (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) -
      ((c n) ^ 2 * meanCorr (R n) / 2) * fwerCorrectionPoly K α)
      =o[Filter.atTop] (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) := by
  have hrewrite : ∀ n : ℕ,
      (fwerTruncated K (R n) (c n) -
          fwerTruncated K (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) -
        ((c n) ^ 2 * meanCorr (R n) / 2) * fwerCorrectionPoly K α =
      ∑ i ∈ Finset.Icc 2 K, (-1 : ℝ) ^ (i - 1) *
        ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            (subsetJointTail (R n) (c n) S - ProbabilityTheory.gaussianQ (c n) ^ i)) -
          ((c n) ^ 2 * meanCorr (R n) / 2) * (α ^ i / (Nat.factorial (i - 2) : ℝ))) := fun n ↦ by
    by_cases hK : K < 2
    · interval_cases K
      · simp [fwerCorrectionPoly_of_lt_two]
      · rw [fwerTruncated_one_step (hR n), fwerTruncated_one_step isCorrelationMatrix_one,
          sub_self, fwerCorrectionPoly_of_lt_two (by omega), mul_zero, sub_zero,
          Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    · have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hdiff_trunc :
          fwerTruncated K (R n) (c n) - fwerTruncated K (1 : Matrix (Fin n) (Fin n) ℝ) (c n) =
          ∑ i ∈ Finset.Icc 2 K, (-1 : ℝ) ^ (i - 1) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
              (subsetJointTail (R n) (c n) S - ProbabilityTheory.gaussianQ (c n) ^ i) := by
        rw [fwerTruncated_def, fwerTruncated_def, ← Finset.sum_sub_distrib, hIcc,
          Finset.sum_insert (by simp)]
        have h1_zero :
            (-1 : ℝ) ^ (1 - 1) *
              (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, subsetJointTail (R n) (c n) S) -
            (-1 : ℝ) ^ (1 - 1) *
              (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1,
                subsetJointTail (1 : Matrix (Fin n) (Fin n) ℝ) (c n) S) = 0 := by
          simp [Finset.powersetCard_one, subsetJointTail_singleton (hR n)]
        rw [h1_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [subsetJointTail_one, (Finset.mem_powersetCard.mp hS).2]
      rw [hdiff_trunc, fwerCorrectionPoly_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hsum :
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 2 K, (-1 : ℝ) ^ (i - 1) *
        ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            (subsetJointTail (R n) (c n) S - ProbabilityTheory.gaussianQ (c n) ^ i)) -
          ((c n) ^ 2 * meanCorr (R n) / 2) * (α ^ i / (Nat.factorial (i - 2) : ℝ))))
        =o[Filter.atTop] (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) := by
    classical
    have hgen : ∀ s : Finset ℕ, (∀ i ∈ s, 2 ≤ i) →
        (fun n : ℕ ↦ ∑ i ∈ s, (-1 : ℝ) ^ (i - 1) *
          ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
              (subsetJointTail (R n) (c n) S - ProbabilityTheory.gaussianQ (c n) ^ i)) -
            ((c n) ^ 2 * meanCorr (R n) / 2) * (α ^ i / (Nat.factorial (i - 2) : ℝ))))
          =o[Filter.atTop] (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        simp_rw [Finset.sum_insert ha]
        exact ((powersetCard_jointTail_sub_indep_isLittleO
            (hs a (Finset.mem_insert_self a s)) hR hα hc hc_r).const_mul_left _).add
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    exact hgen (Finset.Icc 2 K) fun i hi ↦ (Finset.mem_Icc.mp hi).1
  exact hsum.congr' (Filter.Eventually.of_forall fun n ↦ (hrewrite n).symm) EventuallyEq.rfl

/-- Second-order correlation expansion of `fwerTruncated` specialized to
`IsNearlyIndependentSeq R β`. -/
theorem fwerTruncated_sub_indep_isLittleO_nearlyIndependent (K : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    (fun n : ℕ ↦
      (fwerTruncated K (R n) (c n) -
        fwerTruncated K (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) -
      ((c n) ^ 2 * meanCorr (R n) / 2) * fwerCorrectionPoly K α)
      =o[Filter.atTop] (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) :=
  fwerTruncated_sub_indep_isLittleO K hR.isCorrelationMatrix hα hc
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc)

/-- **Equicorrelated asymptotic equivalence of the truncated $\mathrm{FWER}$ shift**: along any
sequence of equicorrelated correlation matrices $M_n(\rho_n)$ with $n Q(c_n) \to \alpha > 0$,
$c_n^2 \rho_n \to 0$, and `fwerCorrectionPoly K α ≠ 0`,
$$\mathrm{fwerTruncated}_K(M_n(\rho_n), c_n) - \mathrm{fwerTruncated}_K(I_n, c_n) \sim
  \frac{c_n^2 \rho_n}{2}\,\mathrm{fwerCorrectionPoly}_K(\alpha).$$ -/
theorem isEquivalent_fwerTruncated_sub_indep_equicorr (K : ℕ)
    {ρ c : ℕ → ℝ} {α : ℝ}
    (hR : ∀ n : ℕ, IsCorrelationMatrix (equicorrMatrix n (ρ n)))
    (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_ρ : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * ρ n) Filter.atTop (nhds 0))
    (hK : fwerCorrectionPoly K α ≠ 0) :
    (fun n : ℕ ↦ fwerTruncated K (equicorrMatrix n (ρ n)) (c n) -
        fwerTruncated K (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) ~[Filter.atTop]
      (fun n : ℕ ↦ ((c n) ^ 2 * ρ n / 2) * fwerCorrectionPoly K α) := by
  have hc_r : Filter.Tendsto
      (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (equicorrMatrix n (ρ n)))
      Filter.atTop (nhds 0) := by
    have habs : Filter.Tendsto (fun n : ℕ ↦ |(c n) ^ 2 * ρ n|) Filter.atTop (nhds 0) := by
      simpa using hc_ρ.abs
    refine habs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [abs_mul, abs_of_nonneg (sq_nonneg (c n)), maxOffDiagAbs_equicorrMatrix hn]
  have hlo := fwerTruncated_sub_indep_isLittleO K hR hα hc hc_r
  have hbig : (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (equicorrMatrix n (ρ n))) =O[Filter.atTop]
      (fun n : ℕ ↦ ((c n) ^ 2 * ρ n / 2) * fwerCorrectionPoly K α) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2 / |fwerCorrectionPoly K α|, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hpos : 0 < |fwerCorrectionPoly K α| := abs_pos.mpr hK
    rw [maxOffDiagAbs_equicorrMatrix hn, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (c n)),
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    field_simp [hpos.ne']
    exact le_rfl
  refine (hlo.trans_isBigO hbig).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  dsimp only [Pi.sub_apply]
  rw [meanCorr_equicorrMatrix hn]

/-- Under Bonferroni critical thresholds $c_n(\alpha)$ ($\alpha > 0$), the discretization gap
between finite-$n$ independence `fwerTruncated K 1 (bonferroniThreshold α n)` and the Maclaurin
polynomial `fwerIndepPoly K α` is $O(1 / n)$ for every fixed $K \in \mathbb{N}$. -/
theorem fwerTruncated_one_sub_fwerIndepPoly_isBigO (K : ℕ) {α : ℝ} (hα : 0 < α) :
    (fun n : ℕ ↦ fwerTruncated K (1 : Matrix (Fin n) (Fin n) ℝ) (bonferroniThreshold α n) -
      fwerIndepPoly K α) =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hsum :
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (i - 1) * α ^ i *
        ((Nat.choose n i : ℝ) / (n : ℝ) ^ i - 1 / (Nat.factorial i : ℝ)))
        =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    classical
    induction (Finset.Icc 1 K) using Finset.induction_on with
    | empty => simp [Asymptotics.isBigO_zero]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((isBigO_choose_div_pow_sub_inv_factorial a).const_mul_left _).add ih
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop α] with n hn
  rw [fwerTruncated_indep, fwerIndepPoly_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gaussianQ_bonferroniThreshold hα hn, div_pow]
  ring

/-- **Expanded factorial approximation for $0 < \beta < 1$ under Bonferroni thresholds**: when
`IsNearlyIndependentSeq R β` holds with $\beta < 1$ and $\alpha > 0$, the discretization shift
$O(1 / n)$ is negligible compared with $c_n(\alpha)^2 n^{-\beta}$, so for every fixed $K \in
\mathbb{N}$,
$$\mathrm{fwerTruncated}_K(R_n, c_n(\alpha)) -
  \mathrm{fwerApproxFormula}_K(\alpha, c_n(\alpha), R_n) =
  o\bigl(c_n(\alpha)^2 n^{-\beta}\bigr).$$ -/
theorem fwerTruncated_sub_fwerApproxFormula_isLittleO_of_beta_lt_one
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ}
    (hR : IsNearlyIndependentSeq R β) (hβ₁ : β < 1) (hα : 0 < α) (K : ℕ) :
    (fun n : ℕ ↦
      fwerTruncated K (R n) (bonferroniThreshold α n) -
        fwerApproxFormula K α (bonferroniThreshold α n) (R n))
      =o[Filter.atTop] (fun n : ℕ ↦ (bonferroniThreshold α n) ^ 2 * (n : ℝ) ^ (-β)) := by
  set c : ℕ → ℝ := bonferroniThreshold α
  have hc := tendsto_mul_gaussianQ_bonferroniThreshold hα
  have h1_o := fwerTruncated_sub_indep_isLittleO_nearlyIndependent K hR hα hc
  have h1_O : (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) =O[Filter.atTop]
      (fun n : ℕ ↦ (c n) ^ 2 * (n : ℝ) ^ (-β)) :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (c n) ^ 2) Filter.atTop).mul hR.isBigO_maxOffDiagAbs
  have hpiece1 := h1_o.trans_isBigO h1_O
  have hinv_n_o : (fun n : ℕ ↦ 1 / (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (c n) ^ 2 * (n : ℝ) ^ (-β)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ : 0 < 1 - β := sub_pos.mpr hβ₁
    have hrpow_zero : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - β))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow_zero.eventually_le_const hε,
      (tendsto_bonferroniThreshold_atTop hα).eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 1] with n hn_eps hc1 hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hcsq : 1 ≤ (c n) ^ 2 := by nlinarith
    have hsplit : 1 / (n : ℝ) = (n : ℝ) ^ (-(1 - β)) * (n : ℝ) ^ (-β) := by
      rw [← Real.rpow_add hn_pos, show -(1 - β) + -β = -(1 : ℝ) by ring, Real.rpow_neg_one,
        one_div]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hsplit]
    calc (n : ℝ) ^ (-(1 - β)) * (n : ℝ) ^ (-β)
      _ ≤ ε * (n : ℝ) ^ (-β) := mul_le_mul_of_nonneg_right hn_eps (by positivity)
      _ ≤ ε * ((c n) ^ 2 * (n : ℝ) ^ (-β)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hcsq) hε.le
  have hpiece2 := (fwerTruncated_one_sub_fwerIndepPoly_isBigO K hα).trans_isLittleO hinv_n_o
  refine (hpiece1.add hpiece2).congr' ?_ EventuallyEq.rfl
  refine Filter.Eventually.of_forall fun n ↦ ?_
  dsimp only [c]
  rw [fwerApproxFormula_def]
  ring

/-- **$\beta \ge 1$ discretization dominance witness at $\beta = 2$ and $K = 2$**: for $\alpha > 0$,
$R_n = M_n(n^{-2})$, and Bonferroni thresholds $c_n = c_n(\alpha)$, the sequence satisfies
`IsNearlyIndependentSeq R 2`, yet
$$\mathrm{fwerTruncated}_2(R_n, c_n) - \mathrm{fwerApproxFormula}_2(\alpha, c_n, R_n) \sim
  \frac{\alpha^2}{2 n},$$
showing that replacing $\binom{n}{2} (\alpha / n)^2$ with $\alpha^2 / 2!$ introduces an exact
$\alpha^2 / (2 n)$ discretization shift that strictly dominates the $O((\log n) / n^2)$ correlation
correction. -/
theorem errata_thm41_discretization_dominates_beta_two {α : ℝ} (hα : 0 < α) :
    let R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ :=
      fun n ↦ equicorrMatrix n ((n : ℝ) ^ (-(2 : ℝ)))
    let c : ℕ → ℝ := bonferroniThreshold α
    IsNearlyIndependentSeq R 2 ∧
      ((fun n : ℕ ↦ fwerTruncated 2 (R n) (c n) - fwerApproxFormula 2 α (c n) (R n))
        ~[Filter.atTop] (fun n : ℕ ↦ α ^ 2 / (2 * (n : ℝ)))) := by
  intro R c
  have hR : IsNearlyIndependentSeq R 2 :=
    isNearlyIndependentSeq_equicorrMatrix_neg_rpow two_pos
  refine ⟨hR, ?_⟩
  have hc := tendsto_mul_gaussianQ_bonferroniThreshold hα
  have hcsq_o_n : (fun n : ℕ ↦ (c n) ^ 2) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    simpa only [Real.rpow_one] using isLittleO_sq_threshold_rpow hα zero_lt_one hc
  have hcorr_scale_o : (fun n : ℕ ↦ (c n) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ α ^ 2 / (2 * (n : ℝ))) := by
    have h1 : (fun n : ℕ ↦ (c n) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) :=
      hcsq_o_n.mul_isBigO (Asymptotics.isBigO_refl _ _)
    have h2 : (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) =O[Filter.atTop]
        (fun n : ℕ ↦ α ^ 2 / (2 * (n : ℝ))) := by
      refine Asymptotics.isBigO_iff.mpr ⟨2 / α ^ 2, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
      have hid : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) = 1 / (n : ℝ) := by
        have h1n : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one (n : ℝ)).symm
        calc (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by rw [← h1n]
          _ = (n : ℝ) ^ ((1 : ℝ) + -(2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
          _ = 1 / (n : ℝ) := by rw [show (1 : ℝ) + -(2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
              one_div]
      rw [hid, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      field_simp [hα2.ne', hn_pos.ne']
      exact le_rfl
    exact h1.trans_isBigO h2
  have hmax_o : (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) =o[Filter.atTop]
      (fun n : ℕ ↦ α ^ 2 / (2 * (n : ℝ))) :=
    ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (c n) ^ 2) Filter.atTop).mul
      hR.isBigO_maxOffDiagAbs).trans_isLittleO hcorr_scale_o
  have hrem_o : (fun n : ℕ ↦
      (fwerTruncated 2 (R n) (c n) - fwerTruncated 2 (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) -
        ((c n) ^ 2 * meanCorr (R n) / 2) * fwerCorrectionPoly 2 α) =o[Filter.atTop]
      (fun n : ℕ ↦ α ^ 2 / (2 * (n : ℝ))) :=
    (fwerTruncated_sub_indep_isLittleO_nearlyIndependent 2 hR hα hc).trans hmax_o
  have hindep_eq : (fun n : ℕ ↦
      fwerTruncated 2 (1 : Matrix (Fin n) (Fin n) ℝ) (c n) - fwerIndepPoly 2 α) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ α ^ 2 / (2 * (n : ℝ))) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop α,
      Filter.eventually_ge_atTop 2] with n hnα hn2
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hchoose2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 2
      rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_one,
        Nat.sub_zero, Nat.factorial_two] at hdesc
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hdesc.symm
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one] at hcast
      linarith
    dsimp only [c]
    rw [fwerTruncated_indep, fwerIndepPoly_def, hIcc, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), gaussianQ_bonferroniThreshold hα hnα, Nat.choose_one_right,
      hchoose2, Nat.factorial_one, Nat.factorial_two]
    norm_num
    field_simp [hn0]
    ring
  have heqv_base : (fun n : ℕ ↦
      fwerTruncated 2 (1 : Matrix (Fin n) (Fin n) ℝ) (c n) - fwerIndepPoly 2 α)
      ~[Filter.atTop] (fun n : ℕ ↦ α ^ 2 / (2 * (n : ℝ))) :=
    Asymptotics.IsEquivalent.refl.congr_left hindep_eq.symm
  refine (heqv_base.add_isLittleO hrem_o).congr_left ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  simp only [Pi.add_apply, fwerApproxFormula_def]
  ring

/-! ### 6. Concrete Non-Degenerate Intended-Domain Joint Inhabitation Witness -/

/-- **Intended-domain joint inhabitation witness**: at nominal significance level $\alpha = 1 / 20$
($0.05$) and correlation decay exponent $\beta = 1 / 2$, the equicorrelated Gaussian sequence
$R_n = M_n(n^{-1/2})$ with Bonferroni critical thresholds $c_n = c_n(1 / 20)$ simultaneously
satisfies:
1. strict positive definiteness, `IsCorrelationMatrix`, and strictly positive mean correlation for
   all $n \ge 2$,
2. `IsNearlyIndependentSeq R (1 / 2)`,
3. the first-order limit $\mathrm{FWER}(R_n, c_n) \to 1 - e^{-1/20}$,
4. asymptotic equivalence of the second-order truncated $\mathrm{FWER}$ shift at $K = 2$, and
5. the expanded factorial approximation up to $o(c_n^2 n^{-1/2})$ at the simulation truncation order
   $K = 15$. -/
theorem intendedDomain_nearlyIndependent_witness :
    let R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ :=
      fun n ↦ equicorrMatrix n ((n : ℝ) ^ (-(1 / 2 : ℝ)))
    let c : ℕ → ℝ := bonferroniThreshold (1 / 20)
    (∀ n ≥ 2, (R n).PosDef ∧ IsCorrelationMatrix (R n) ∧ 0 < meanCorr (R n)) ∧
      IsNearlyIndependentSeq R (1 / 2) ∧
      Filter.Tendsto (fun n : ℕ ↦ fwer (R n) (c n))
        Filter.atTop (nhds (1 - Real.exp (-(1 / 20)))) ∧
      ((fun n : ℕ ↦ fwerTruncated 2 (R n) (c n) -
          fwerTruncated 2 (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) ~[Filter.atTop]
        (fun n : ℕ ↦ ((c n) ^ 2 * meanCorr (R n) / 2) * fwerCorrectionPoly 2 (1 / 20))) ∧
      ((fun n : ℕ ↦ fwerTruncated 15 (R n) (c n) -
          fwerApproxFormula 15 (1 / 20) (c n) (R n)) =o[Filter.atTop]
        (fun n : ℕ ↦ (c n) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro R c
  have hα : (0 : ℝ) < 1 / 20 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hR : IsNearlyIndependentSeq R (1 / 2) := isNearlyIndependentSeq_equicorrMatrix_neg_rpow hβ
  have hc := tendsto_mul_gaussianQ_bonferroniThreshold hα
  have hc_ρ : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds 0) := by
    refine (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    dsimp only [R]
    rw [maxOffDiagAbs_equicorrMatrix hn, abs_of_nonneg (by positivity)]
  have heqv_ρ := isEquivalent_fwerTruncated_sub_indep_equicorr 2 hR.isCorrelationMatrix hα hc hc_ρ
    (fwerCorrectionPoly_two_ne_zero hα.ne')
  have heqv_mean :
      (fun n : ℕ ↦ fwerTruncated 2 (R n) (c n) -
          fwerTruncated 2 (1 : Matrix (Fin n) (Fin n) ℝ) (c n)) ~[Filter.atTop]
        (fun n : ℕ ↦ ((c n) ^ 2 * meanCorr (R n) / 2) * fwerCorrectionPoly 2 (1 / 20)) := by
    refine heqv_ρ.congr_right ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    dsimp only [R]
    rw [meanCorr_equicorrMatrix hn]
  refine ⟨fun n hn ↦ ⟨posDef_equicorrMatrix_neg_rpow hβ n, hR.isCorrelationMatrix n, ?_⟩,
    hR, tendsto_fwer_nearlyIndependent hR hα hc, heqv_mean,
    fwerTruncated_sub_fwerApproxFormula_isLittleO_of_beta_lt_one hR hβ₁ hα 15⟩
  dsimp only [R]
  rw [meanCorr_equicorrMatrix hn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Real.rpow_pos_of_pos hn_pos _

end Papers.arxiv_2306_10546

end
end
