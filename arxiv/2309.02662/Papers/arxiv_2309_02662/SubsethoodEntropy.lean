module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liquan Zhao, Yiyu Yao, "Subsethood Measures
   of Spatial Granules", arXiv:2309.02662 (v1), https://arxiv.org/abs/2309.02662. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2309_02662.GranuleMonotonicity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsethood Entropy of Spatial Granules (`Papers.arxiv_2309_02662.SubsethoodEntropy`)

Formalizes Subsection III-C (`\label{section_subsethood}`, lines 433–560) of Zhao and Yao,
*Subsethood Measures of Spatial Granules* (`arXiv:2309.02662v1`):

- **Conditional fineness entropy $H'_i(B|A)$** (`conditionalFinenessEntropy`): Definition 3.9.
- **Scaled log-subsethood expectation and conditional granularity entropy $H_i(B|A)$**
  (`scaledLogSubsethoodExpectation`, `conditionalGranularityEntropy`,
  `scaledLogSubsethoodExpectation_le_conditionalGranularityEntropy`): Equations (9)–(12) and
  Definition 3.10.
- **Unconditional granularity and fineness entropies $H_i(A)$ and $H'_i(A)$**
  (`granularityEntropy`, `finenessEntropy`, `finenessEntropy_eq_shannon_of_lt_three`,
  `granularityEntropy_eq_hartley_of_lt_three`): Definition 3.11 and identification with classical
  Shannon and Hartley/granularity entropies for $i \in \{1, 2, 3\}$.
- **Range bounds for $H_i(B|A)$ and $H'_i(B|A)$** (`conditionalGranularityEntropy_bounds_of_pos`,
  `conditionalFinenessEntropy_bounds_of_pos`, `conditionalGranularityEntropy_bounds_of_lt_three`,
  `conditionalFinenessEntropy_bounds_of_lt_three`): Theorem 3.11
  ($0 \le H_i(B|A), H'_i(B|A) \le \log n$) proved without invoking Lean's totalized
  `Real.log 0 = 0`, together with `counterexample_entropy_sh4_sh5_log_singularity` witnessing
  $sh_4(b, X) = sh_5(b, X) = 0$ on intersecting quotient blocks.
- **Coarse-fine and independence characterization of $H'_i(B|A) = 0$ and
  $H_i(B|A) = \frac{m}{n} \log n$**: Theorems 3.12 and 3.13, Corollaries 2 and 3, and
  `counterexample_thm3_12_partial`.
- **Log-Sum Inequality and coarse-fine monotonicity of $H_i$ and $H'_i$**: `mul_log_sum_div_sum_le`,
  Lemma 3.14 (`lemma_entropy_left_*`, `lemma_finenessEntropy_right_*`, `lemma_entropy_right_*`),
  and Theorems 3.15–3.16, where
  Theorem 3.16 (A4$'$) and the $H'_i$ half of Lemma 3.14 hold without any support-inclusion
  hypothesis on partial granules. The Section III-C monotonicity counterexamples and joint
  non-vacuity witness live in `Papers.arxiv_2309_02662.EntropyVerification`.

## Main declarations

- `Papers.arxiv_2309_02662.conditionalFinenessEntropy`: $H'_i(B|A)$ (Definition 3.9).
- `Papers.arxiv_2309_02662.conditionalGranularityEntropy`:
  $H_i(B|A) = \frac{m}{n} \log n - H'_i(B|A)$ (Definition 3.10).
- `Papers.arxiv_2309_02662.granularityEntropy`, `finenessEntropy`,
  `finenessEntropy_eq_shannon_of_lt_three`, `granularityEntropy_eq_hartley_of_lt_three`:
  $H_i(A) = H_i(A|\{X\})$ and $H'_i(A) = H'_i(A|\{X\})$ (Definition 3.11).
- `Papers.arxiv_2309_02662.conditionalGranularityEntropy_bounds_of_pos`,
  `conditionalFinenessEntropy_bounds_of_pos`, `conditionalGranularityEntropy_bounds_of_lt_three`,
  `conditionalFinenessEntropy_bounds_of_lt_three`: Theorem 3.11.
- `Papers.arxiv_2309_02662.conditionalFinenessEntropy_eq_zero_of_isFiner`,
  `isFiner_or_areIndependent_of_conditionalFinenessEntropy_eq_zero`: Theorem 3.12.
- `Papers.arxiv_2309_02662.conditionalGranularityEntropy_eq_of_isFiner`,
  `isFiner_or_areIndependent_of_conditionalGranularityEntropy_eq`: Theorem 3.13.
- `Papers.arxiv_2309_02662.isFiner_iff_conditionalGranularityEntropy_eq_of_isQuotient`,
  `isFiner_iff_conditionalFinenessEntropy_eq_zero_of_isQuotient`,
  `isFiner_iff_conditionalGranularityEntropy_eq_of_pos_of_isQuotient`: Corollaries 2 and 3.
- `Papers.arxiv_2309_02662.mul_log_sum_div_sum_le`: the finite Log-Sum Inequality used in the
  $i = 2$ (`sh2`) case of Theorems 3.15(A4) and 3.16(A4$'$).
- `Papers.arxiv_2309_02662.conditionalGranularityEntropy_mono_left_of_lt_three`,
  `conditionalGranularityEntropy_mono_left_of_pos_of_lt_four`,
  `conditionalGranularityEntropy_anti_right_of_lt_three`,
  `conditionalFinenessEntropy_anti_left_of_lt_three`,
  `conditionalFinenessEntropy_mono_right_of_lt_three`,
  `Papers.arxiv_2309_02662.lemma_finenessEntropy_right_of_lt_three`:
  Lemma 3.14 and Theorems 3.15–3.16.

## Source correspondence

- `Subsethood_Measures_of_Spatial_Granules.tex`
  (`arXiv:2309.02662v1`):
  Subsection III-C (lines 433–560), `\label{def_conditional-fineness-entropy}` (Definition 3.9),
  Equations (9)–(12) and `\label{def_conditional-granularity-entropy}` (Definition 3.10),
  Definition 3.11 (lines 467–473), Theorem 3.11 (lines 476–482), Theorem 3.12 (lines 484–498),
  Theorem 3.13 (lines 500–507), Corollary 2 (lines 511–518), Corollary 3 (lines 522–528),
  Lemma 3.14 (lines 532–539), `\label{thm_entropy-axiom3&4}` (Theorem 3.15), and
  `\label{thm_entropy-axiom3'&4'}` (Theorem 3.16).

## Formalization Notes

See `README.md#formalization-notes` Items 7–8 for the `sh4`/`sh5` $\log(0)$ singularity on
intersecting blocks (`counterexample_entropy_sh4_sh5_log_singularity`), the partial-granule
support discrepancy in Theorems 3.12–3.13 (`counterexample_thm3_12_partial`), and the Section III-C
monotonicity counterexamples in `Papers.arxiv_2309_02662.EntropyVerification`.
-/

@[expose] public section

namespace Papers.arxiv_2309_02662

open Finset

variable {X : Type*}

/-! ### Definitions 3.9, 3.10, and 3.11: Subsethood Entropies $H'_i(B|A)$ and $H_i(B|A)$ -/

/-- The conditional fineness entropy $H'_i(B|A) = H'_{sh_i}(B|A)$ of equivalence granule $B$ with
respect to $A$, defined as
$$H'_i(B|A) = -\sum_{a \in A} \sum_{b \in B} p(a \cap b) \log(sh_i(b, a)).$$ -/
noncomputable def conditionalFinenessEntropy [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) : ℝ :=
  -∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * Real.log (atomicSubsethood i b a)

lemma conditionalFinenessEntropy_def [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) :
    conditionalFinenessEntropy i B A =
      -∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * Real.log (atomicSubsethood i b a) := rfl

lemma conditionalFinenessEntropy_eq_sum_neg [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) :
    conditionalFinenessEntropy i B A =
      ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * (-Real.log (atomicSubsethood i b a)) := by
  unfold conditionalFinenessEntropy
  simp_rw [mul_neg, Finset.sum_neg_distrib]

/-- The expectation of $\log(n \, sh_i(b, a)) = \log n + \log(sh_i(b, a))$ with respect to
$P_{A \wedge B}$. -/
noncomputable def scaledLogSubsethoodExpectation [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) : ℝ :=
  ∑ a ∈ A.parts, ∑ b ∈ B.parts,
    interProb a b * (Real.log (Fintype.card X : ℝ) + Real.log (atomicSubsethood i b a))

/-- The conditional granularity entropy $H_i(B|A) = H_{sh_i}(B|A)$ of equivalence granule $B$ with
respect to $A$, defined as
$$H_i(B|A) = \frac{m}{n} \log n - H'_i(B|A),$$
where $n = |X|$ and $m = \min(|A|, |B|)$. -/
noncomputable def conditionalGranularityEntropy [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) : ℝ :=
  minSuppRatio A B * Real.log (Fintype.card X : ℝ) - conditionalFinenessEntropy i B A

lemma conditionalGranularityEntropy_def [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) :
    conditionalGranularityEntropy i B A =
      minSuppRatio A B * Real.log (Fintype.card X : ℝ) - conditionalFinenessEntropy i B A := rfl

lemma scaledLogSubsethoodExpectation_eq [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    scaledLogSubsethoodExpectation i B A =
      (∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b) * Real.log (Fintype.card X : ℝ) -
        conditionalFinenessEntropy i B A := by
  unfold scaledLogSubsethoodExpectation conditionalFinenessEntropy
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sub_neg_eq_add]

/-- The expectation of $\log n + \log(sh_i(b, a))$ under $P_{A \wedge B}$ is bounded above by the
conditional granularity entropy:
$$\sum_{a \in A} \sum_{b \in B} p(a \cap b) (\log n + \log(sh_i(b, a)))
  \le \frac{m}{n} \log n - H'_i(B|A) = H_i(B|A).$$ -/
theorem scaledLogSubsethoodExpectation_le_conditionalGranularityEntropy [Fintype X]
    (i : Fin 5) (B A : EquivGranule X) :
    scaledLogSubsethoodExpectation i B A ≤ conditionalGranularityEntropy i B A := by
  rw [scaledLogSubsethoodExpectation_eq, conditionalGranularityEntropy]
  refine sub_le_sub_right ?_ _
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0]
  · have hlog_nonneg : 0 ≤ Real.log (Fintype.card X : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hpos)
    exact mul_le_mul_of_nonneg_right (sum_interProb_le_minSuppRatio A B) hlog_nonneg

/-- Unconditional granularity entropy $H_i(A) = H_i(A | \{X\})$ ($i = 1, \dots, 5$). -/
noncomputable def granularityEntropy [Fintype X] [Nonempty X] (i : Fin 5)
    (A : EquivGranule X) : ℝ :=
  conditionalGranularityEntropy i A EquivGranule.univ

/-- Unconditional fineness entropy $H'_i(A) = H'_i(A | \{X\})$ ($i = 1, \dots, 5$). -/
noncomputable def finenessEntropy [Fintype X] [Nonempty X] (i : Fin 5)
    (A : EquivGranule X) : ℝ :=
  conditionalFinenessEntropy i A EquivGranule.univ

lemma finenessEntropy_eq [Fintype X] [Nonempty X] (i : Fin 5) (A : EquivGranule X) :
    finenessEntropy i A =
      -∑ b ∈ A.parts,
        ((b.card : ℝ) / (Fintype.card X : ℝ)) * Real.log (atomicSubsethood i b Finset.univ) := by
  classical
  unfold finenessEntropy conditionalFinenessEntropy
  rw [EquivGranule.univ_parts, Finset.sum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [interProb_def, Finset.univ_inter]

lemma granularityEntropy_eq [Fintype X] [Nonempty X] (i : Fin 5) (A : EquivGranule X) :
    granularityEntropy i A =
      ((A.supp.card : ℝ) / (Fintype.card X : ℝ)) * Real.log (Fintype.card X : ℝ) -
        finenessEntropy i A := by
  unfold granularityEntropy conditionalGranularityEntropy finenessEntropy
  rw [minSuppRatio_comm, minSuppRatio_eq_supp_div_of_isFiner (EquivGranule.isFiner_univ A)]

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), the unconditional fineness entropy $H'_i(A)$ equals the
Shannon entropy $-\sum_{b \in A} \frac{|b|}{|X|} \log\left(\frac{|b|}{|X|}\right)$. -/
theorem finenessEntropy_eq_shannon_of_lt_three [Fintype X] [Nonempty X] {i : Fin 5}
    (hi : i.val < 3) (A : EquivGranule X) :
    finenessEntropy i A =
      -∑ b ∈ A.parts,
        ((b.card : ℝ) / (Fintype.card X : ℝ)) *
          Real.log ((b.card : ℝ) / (Fintype.card X : ℝ)) := by
  rw [finenessEntropy_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [atomicSubsethood_univ_right_of_lt_three hi b]

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), the unconditional granularity entropy $H_i(A)$ equals
the weighted Hartley/granularity entropy $\sum_{b \in A} \frac{|b|}{|X|} \log |b|$. -/
theorem granularityEntropy_eq_hartley_of_lt_three [Fintype X] [Nonempty X] {i : Fin 5}
    (hi : i.val < 3) (A : EquivGranule X) :
    granularityEntropy i A =
      ∑ b ∈ A.parts, ((b.card : ℝ) / (Fintype.card X : ℝ)) * Real.log (b.card : ℝ) := by
  rw [granularityEntropy_eq, finenessEntropy_eq_shannon_of_lt_three hi, sub_neg_eq_add,
    A.card_supp, Nat.cast_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_ne : (b.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (A.nonempty_of_mem hb))
  have hX_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Real.log_div hb_ne hX_ne]
  ring

/-! ### Theorem 3.11: Nonnegativity and Upper Bounds for $H_i(B|A)$ and $H'_i(B|A)$ -/

/-- Whenever $0 < sh_i(b, a)$, $\log(sh_i(b, a)) \le 0$. -/
lemma log_atomicSubsethood_nonpos_of_pos [Fintype X] (i : Fin 5) {b a : Finset X}
    (hpos : 0 < atomicSubsethood i b a) :
    Real.log (atomicSubsethood i b a) ≤ 0 :=
  Real.log_nonpos hpos.le (atomicSubsethood_le_one i b a)

/-- Whenever $0 < sh_i(b, a)$, $0 \le -\log(sh_i(b, a))$. -/
lemma neg_log_atomicSubsethood_nonneg_of_pos [Fintype X] (i : Fin 5) {b a : Finset X}
    (hpos : 0 < atomicSubsethood i b a) :
    0 ≤ -Real.log (atomicSubsethood i b a) :=
  neg_nonneg.mpr (log_atomicSubsethood_nonpos_of_pos i hpos)

/-- Whenever $0 < sh_i(b, a)$ on a nonempty finite universe $X$,
$-\log(sh_i(b, a)) \le \log |X|$ (proved without invoking `Real.log 0 = 0`). -/
lemma neg_log_atomicSubsethood_le_log_card [Fintype X] [Nonempty X] (i : Fin 5)
    {b a : Finset X} (hpos : 0 < atomicSubsethood i b a) :
    -Real.log (atomicSubsethood i b a) ≤ Real.log (Fintype.card X : ℝ) := by
  have hle := inv_card_univ_le_atomicSubsethood_of_pos i hpos
  have hinv_pos : 0 < (1 : ℝ) / (Fintype.card X : ℝ) := by positivity
  have hlog := Real.log_le_log hinv_pos hle
  rw [one_div, Real.log_inv] at hlog
  linarith

private lemma interProb_mul_neg_log_nonneg [Fintype X] [DecidableEq X] {i : Fin 5}
    {a b : Finset X} (hpos : (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    0 ≤ interProb a b * (-Real.log (atomicSubsethood i b a)) := by
  rcases (a ∩ b).eq_empty_or_nonempty with hemp | hne
  · rw [interProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
  · exact mul_nonneg (interProb_nonneg a b) (neg_log_atomicSubsethood_nonneg_of_pos i (hpos hne))

/-- Nonnegativity of conditional fineness entropy $0 \le H'_i(B|A)$ for any $i \in \{1, \dots, 5\}$
whenever $sh_i(b, a) > 0$ on intersecting blocks (so `Real.log 0` is never evaluated on a
nonzero-weight summand). -/
theorem conditionalFinenessEntropy_nonneg_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    0 ≤ conditionalFinenessEntropy i B A := by
  rw [conditionalFinenessEntropy_eq_sum_neg]
  exact Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦
    interProb_mul_neg_log_nonneg (hpos a ha b hb)

/-- Unconditional nonnegativity $0 \le H'_i(B|A)$ for $i \in \{1, 2, 3\}$ (`i.val < 3`). -/
theorem conditionalFinenessEntropy_nonneg_of_lt_three [Fintype X] {i : Fin 5} (hi : i.val < 3)
    (B A : EquivGranule X) :
    0 ≤ conditionalFinenessEntropy i B A := by
  classical
  exact conditionalFinenessEntropy_nonneg_of_pos i fun _ _ _ _ hne ↦
    atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- Sharp upper bound $H'_i(B|A) \le \frac{m}{n} \log n$ for any $i \in \{1, \dots, 5\}$ whenever
$sh_i(b, a) > 0$ on intersecting blocks. -/
theorem conditionalFinenessEntropy_le_minSuppRatio_mul_log_of_pos [Fintype X] [DecidableEq X]
    (i : Fin 5) {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalFinenessEntropy i B A ≤ minSuppRatio A B * Real.log (Fintype.card X : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hXpos
  · rw [conditionalFinenessEntropy_eq_sum_neg]
    have hsum0 : ∑ a ∈ A.parts, ∑ b ∈ B.parts,
        interProb a b * (-Real.log (atomicSubsethood i b a)) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      simp [interProb_def, h0]
    rw [hsum0, minSuppRatio_def, h0, Nat.cast_zero, div_zero, zero_mul]
  · have : Nonempty X := Fintype.card_pos_iff.mp hXpos
    rw [conditionalFinenessEntropy_eq_sum_neg]
    calc ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * (-Real.log (atomicSubsethood i b a))
        ≤ ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * Real.log (Fintype.card X : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
          rcases (a ∩ b).eq_empty_or_nonempty with hemp | hne
          · rw [interProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left
              (neg_log_atomicSubsethood_le_log_card i (hpos a ha b hb hne))
              (interProb_nonneg a b)
      _ = (∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b) * Real.log (Fintype.card X : ℝ) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ minSuppRatio A B * Real.log (Fintype.card X : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_interProb_le_minSuppRatio A B)
            (Real.log_nonneg (Nat.one_le_cast.mpr hXpos))

/-- Unconditional sharp upper bound $H'_i(B|A) \le \frac{m}{n} \log n$ for
$i \in \{1, 2, 3\}$ (`i.val < 3`). -/
theorem conditionalFinenessEntropy_le_minSuppRatio_mul_log_of_lt_three [Fintype X] {i : Fin 5}
    (hi : i.val < 3) (B A : EquivGranule X) :
    conditionalFinenessEntropy i B A ≤ minSuppRatio A B * Real.log (Fintype.card X : ℝ) := by
  classical
  exact conditionalFinenessEntropy_le_minSuppRatio_mul_log_of_pos i fun _ _ _ _ hne ↦
    atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- Upper bound $H'_i(B|A) \le \log n$ under positivity on intersecting blocks. -/
theorem conditionalFinenessEntropy_le_log_card_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalFinenessEntropy i B A ≤ Real.log (Fintype.card X : ℝ) := by
  refine (conditionalFinenessEntropy_le_minSuppRatio_mul_log_of_pos i hpos).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hXpos
  · simp [h0]
  · exact mul_le_of_le_one_left (Real.log_nonneg (Nat.one_le_cast.mpr hXpos))
      (minSuppRatio_le_one A B)

/-- Range bounds $0 \le H'_i(B|A) \le \log n$ for any $i \in \{1, \dots, 5\}$ whenever
$sh_i(b, a) > 0$ on intersecting blocks. -/
theorem conditionalFinenessEntropy_bounds_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    0 ≤ conditionalFinenessEntropy i B A ∧
      conditionalFinenessEntropy i B A ≤ Real.log (Fintype.card X : ℝ) :=
  ⟨conditionalFinenessEntropy_nonneg_of_pos i hpos,
   conditionalFinenessEntropy_le_log_card_of_pos i hpos⟩

/-- Unconditional range bounds $0 \le H'_i(B|A) \le \log n$ for $i \in \{1, 2, 3\}$
(`i.val < 3`). -/
theorem conditionalFinenessEntropy_bounds_of_lt_three [Fintype X] {i : Fin 5} (hi : i.val < 3)
    (B A : EquivGranule X) :
    0 ≤ conditionalFinenessEntropy i B A ∧
      conditionalFinenessEntropy i B A ≤ Real.log (Fintype.card X : ℝ) := by
  classical
  exact conditionalFinenessEntropy_bounds_of_pos i fun _ _ _ _ hne ↦
    atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- Lower bound $0 \le H_i(B|A)$ under positivity on intersecting blocks. -/
theorem conditionalGranularityEntropy_nonneg_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    0 ≤ conditionalGranularityEntropy i B A := by
  unfold conditionalGranularityEntropy
  exact sub_nonneg.mpr (conditionalFinenessEntropy_le_minSuppRatio_mul_log_of_pos i hpos)

/-- Sharp upper bound $H_i(B|A) \le \frac{m}{n} \log n$ under positivity on intersecting blocks. -/
theorem conditionalGranularityEntropy_le_minSuppRatio_mul_log_of_pos [Fintype X] [DecidableEq X]
    (i : Fin 5) {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalGranularityEntropy i B A ≤ minSuppRatio A B * Real.log (Fintype.card X : ℝ) := by
  unfold conditionalGranularityEntropy
  linarith [conditionalFinenessEntropy_nonneg_of_pos i hpos]

/-- Upper bound $H_i(B|A) \le \log n$ under positivity on intersecting blocks. -/
theorem conditionalGranularityEntropy_le_log_card_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalGranularityEntropy i B A ≤ Real.log (Fintype.card X : ℝ) := by
  refine (conditionalGranularityEntropy_le_minSuppRatio_mul_log_of_pos i hpos).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hXpos
  · simp [h0]
  · exact mul_le_of_le_one_left (Real.log_nonneg (Nat.one_le_cast.mpr hXpos))
      (minSuppRatio_le_one A B)

/-- Range bounds $0 \le H_i(B|A) \le \log n$ for any $i \in \{1, \dots, 5\}$ whenever
$sh_i(b, a) > 0$ on intersecting blocks. -/
theorem conditionalGranularityEntropy_bounds_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    0 ≤ conditionalGranularityEntropy i B A ∧
      conditionalGranularityEntropy i B A ≤ Real.log (Fintype.card X : ℝ) :=
  ⟨conditionalGranularityEntropy_nonneg_of_pos i hpos,
   conditionalGranularityEntropy_le_log_card_of_pos i hpos⟩

/-- Unconditional range bounds $0 \le H_i(B|A) \le \log n$ for $i \in \{1, 2, 3\}$
(`i.val < 3`). -/
theorem conditionalGranularityEntropy_bounds_of_lt_three [Fintype X] {i : Fin 5} (hi : i.val < 3)
    (B A : EquivGranule X) :
    0 ≤ conditionalGranularityEntropy i B A ∧
      conditionalGranularityEntropy i B A ≤ Real.log (Fintype.card X : ℝ) := by
  classical
  exact conditionalGranularityEntropy_bounds_of_pos i fun _ _ _ _ hne ↦
    atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-! ### Theorems 3.12 & 3.13 and Corollaries 2 & 3: Coarse-Fine Determination by Entropy -/

lemma conditionalGranularityEntropy_eq_minSuppRatio_mul_log_iff [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) :
    conditionalGranularityEntropy i B A = minSuppRatio A B * Real.log (Fintype.card X : ℝ) ↔
      conditionalFinenessEntropy i B A = 0 := by
  unfold conditionalGranularityEntropy
  exact sub_eq_self

/-- For all $i = 1, \dots, 5$, if $B \succeq A$ (`A.IsFiner B`), then $H'_i(B|A) = 0$. -/
theorem conditionalFinenessEntropy_eq_zero_of_isFiner [Fintype X] [Nonempty X] (i : Fin 5)
    {A B : EquivGranule X} (h : A.IsFiner B) :
    conditionalFinenessEntropy i B A = 0 := by
  classical
  rw [conditionalFinenessEntropy_eq_sum_neg]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rcases EquivGranule.isFiner_iff_parts.mp h a ha with ⟨b₀, hb₀, hab₀⟩
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  by_cases hbb₀ : b = b₀
  · subst hbb₀
    rw [(atomicSubsethood_eq_one_iff i b a).mpr hab₀, Real.log_one, neg_zero, mul_zero]
  · have hdisj : Disjoint a b := Disjoint.mono_left hab₀ (B.pairwiseDisjoint hb₀ hb (Ne.symm hbb₀))
    rw [interProb_def, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty,
      Nat.cast_zero, zero_div, zero_mul]

/-- For all $i = 1, \dots, 5$, if $B \succeq A$ (`A.IsFiner B`), then
$H_i(B|A) = \frac{m}{n} \log n$. -/
theorem conditionalGranularityEntropy_eq_of_isFiner [Fintype X] [Nonempty X] (i : Fin 5)
    {A B : EquivGranule X} (h : A.IsFiner B) :
    conditionalGranularityEntropy i B A = minSuppRatio A B * Real.log (Fintype.card X : ℝ) := by
  rw [conditionalGranularityEntropy_eq_minSuppRatio_mul_log_iff]
  exact conditionalFinenessEntropy_eq_zero_of_isFiner i h

/-- If $A$ and $B$ are independent ($p(a \cap b) = 0$ for all $a \in A, b \in B$), then
$H'_i(B|A) = 0$. -/
theorem conditionalFinenessEntropy_eq_zero_of_areIndependent [Fintype X] (i : Fin 5)
    {A B : EquivGranule X} (h : A.AreIndependent B) :
    conditionalFinenessEntropy i B A = 0 := by
  rw [conditionalFinenessEntropy_eq_sum_neg]
  refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  rw [h a ha b hb, zero_mul]

/-- Blockwise characterization of $H'_i(B|A) = 0$: whenever $sh_i(b, a) > 0$ on intersecting
blocks (which holds unconditionally for $i \in \{1, 2, 3\}$), $H'_i(B|A) = 0$ if and only if for
every $a \in A$ and $b \in B$, either $a \cap b = \emptyset$ or $a \subseteq b$. -/
theorem conditionalFinenessEntropy_eq_zero_iff_forall_subset_of_pos [Fintype X] [Nonempty X]
    [DecidableEq X] {i : Fin 5} {A B : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalFinenessEntropy i B A = 0 ↔
      ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → a ⊆ b := by
  rw [conditionalFinenessEntropy_eq_sum_neg,
    Finset.sum_eq_zero_iff_of_nonneg (fun a ha ↦ Finset.sum_nonneg fun b hb ↦
      interProb_mul_neg_log_nonneg (hpos a ha b hb))]
  constructor
  · intro h a ha b hb hne
    have ha_sum := h a ha
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun b hb ↦
      interProb_mul_neg_log_nonneg (hpos a ha b hb))] at ha_sum
    have hab := ha_sum b hb
    have hp_ne : interProb a b ≠ 0 := by
      rw [ne_eq, interProb_eq_zero_iff]
      exact hne.ne_empty
    have hlog0 : Real.log (atomicSubsethood i b a) = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp hab).resolve_left hp_ne)
    have hsh_pos : 0 < atomicSubsethood i b a := hpos a ha b hb hne
    have hsh_eq_one : atomicSubsethood i b a = 1 := by
      rcases (Real.log_eq_zero.mp hlog0) with h0 | h1 | hneg1
      · linarith
      · exact h1
      · linarith
    exact (atomicSubsethood_eq_one_iff i b a).mp hsh_eq_one
  · intro h a ha
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rcases (a ∩ b).eq_empty_or_nonempty with hemp | hne
    · rw [interProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    · rw [(atomicSubsethood_eq_one_iff i b a).mpr (h a ha b hb hne), Real.log_one, neg_zero,
        mul_zero]

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), $H'_i(B|A) = 0$ if and only if every intersecting pair
of blocks $a \in A, b \in B$ satisfies $a \subseteq b$. -/
theorem conditionalFinenessEntropy_eq_zero_iff_of_lt_three [Fintype X] [Nonempty X]
    [DecidableEq X] {i : Fin 5} (hi : i.val < 3) (B A : EquivGranule X) :
    conditionalFinenessEntropy i B A = 0 ↔
      ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → a ⊆ b :=
  conditionalFinenessEntropy_eq_zero_iff_forall_subset_of_pos fun _ _ _ _ hne ↦
    atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- General form of Theorem 3.12(2) for all $i \in \{1, \dots, 5\}$ whenever $sh_i(b, a) > 0$
on intersecting blocks and $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ or
$|A.\mathrm{parts}| \le 1$. -/
theorem isFiner_or_areIndependent_of_conditionalFinenessEntropy_eq_zero_of_pos [Fintype X]
    [Nonempty X] [DecidableEq X] {i : Fin 5} {A B : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a)
    (hsupp : A.supp ⊆ B.supp ∨ A.parts.card ≤ 1)
    (h0 : conditionalFinenessEntropy i B A = 0) :
    A.IsFiner B ∨ A.AreIndependent B := by
  have hblock := (conditionalFinenessEntropy_eq_zero_iff_forall_subset_of_pos hpos).mp h0
  rcases hsupp with hsub | hle1
  · left
    rw [EquivGranule.isFiner_iff_parts]
    intro a ha
    rcases A.nonempty_of_mem ha with ⟨x, hxa⟩
    have hxB : x ∈ B.supp := hsub (A.subset_supp_of_mem_parts ha hxa)
    rcases B.mem_supp.mp hxB with ⟨b, hb, hxb⟩
    exact ⟨b, hb, hblock a ha b hb ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
  · by_cases hind : A.AreIndependent B
    · exact Or.inr hind
    · left
      rw [EquivGranule.areIndependent_def] at hind
      push Not at hind
      rcases hind with ⟨a₀, ha₀, b₀, hb₀, hp_ne⟩
      have hne₀ : (a₀ ∩ b₀).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (by rwa [ne_eq, interProb_eq_zero_iff] at hp_ne)
      rw [EquivGranule.isFiner_iff_parts]
      intro a ha
      have ha_eq : a = a₀ := Finset.card_le_one.mp hle1 a ha a₀ ha₀
      subst ha_eq
      exact ⟨b₀, hb₀, hblock a ha b₀ hb₀ hne₀⟩

/-- General form of Theorem 3.13(2) for all $i \in \{1, \dots, 5\}$ whenever $sh_i(b, a) > 0$
on intersecting blocks and $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ or
$|A.\mathrm{parts}| \le 1$. -/
theorem isFiner_or_areIndependent_of_conditionalGranularityEntropy_eq_of_pos [Fintype X]
    [Nonempty X] [DecidableEq X] {i : Fin 5} {A B : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a)
    (hsupp : A.supp ⊆ B.supp ∨ A.parts.card ≤ 1)
    (hEq : conditionalGranularityEntropy i B A =
      minSuppRatio A B * Real.log (Fintype.card X : ℝ)) :
    A.IsFiner B ∨ A.AreIndependent B := by
  rw [conditionalGranularityEntropy_eq_minSuppRatio_mul_log_iff] at hEq
  exact isFiner_or_areIndependent_of_conditionalFinenessEntropy_eq_zero_of_pos hpos hsupp hEq

/-- When $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ or $|A.\mathrm{parts}| \le 1$, if
$H'_i(B|A) = 0$ ($i \in \{1, 2, 3\}$), then $A$ is finer than $B$ or $A$ and $B$ are
independent. -/
theorem isFiner_or_areIndependent_of_conditionalFinenessEntropy_eq_zero [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) {A B : EquivGranule X}
    (hsupp : A.supp ⊆ B.supp ∨ A.parts.card ≤ 1)
    (h0 : conditionalFinenessEntropy i B A = 0) :
    A.IsFiner B ∨ A.AreIndependent B := by
  classical
  exact isFiner_or_areIndependent_of_conditionalFinenessEntropy_eq_zero_of_pos
    (fun _ _ _ _ hne ↦ atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne) hsupp h0

/-- When $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ or $|A.\mathrm{parts}| \le 1$, if
$H_i(B|A) = \frac{m}{n} \log n$ ($i \in \{1, 2, 3\}$), then $A$ is finer than $B$ or $A$ and $B$
are independent. -/
theorem isFiner_or_areIndependent_of_conditionalGranularityEntropy_eq [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) {A B : EquivGranule X}
    (hsupp : A.supp ⊆ B.supp ∨ A.parts.card ≤ 1)
    (hEq : conditionalGranularityEntropy i B A =
      minSuppRatio A B * Real.log (Fintype.card X : ℝ)) :
    A.IsFiner B ∨ A.AreIndependent B := by
  rw [conditionalGranularityEntropy_eq_minSuppRatio_mul_log_iff] at hEq
  exact isFiner_or_areIndependent_of_conditionalFinenessEntropy_eq_zero hi hsupp hEq

/-- General form for all $i \in \{1, \dots, 5\}$: when $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$
and $sh_i(b, a) > 0$ on intersecting blocks, $B \succeq A \iff H'_i(B|A) = 0$. -/
theorem isFiner_iff_conditionalFinenessEntropy_eq_zero_of_pos_of_supp_subset [Fintype X]
    [Nonempty X] [DecidableEq X] {i : Fin 5} {A B : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a)
    (hsupp : A.supp ⊆ B.supp) :
    A.IsFiner B ↔ conditionalFinenessEntropy i B A = 0 := by
  constructor
  · exact conditionalFinenessEntropy_eq_zero_of_isFiner i
  · intro h0
    have hblock := (conditionalFinenessEntropy_eq_zero_iff_forall_subset_of_pos hpos).mp h0
    rw [EquivGranule.isFiner_iff_parts]
    intro a ha
    rcases A.nonempty_of_mem ha with ⟨x, hxa⟩
    rcases B.mem_supp.mp (hsupp (A.subset_supp_of_mem_parts ha hxa)) with ⟨b, hb, hxb⟩
    exact ⟨b, hb, hblock a ha b hb ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩

/-- General form for all $i \in \{1, \dots, 5\}$: when $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$
and $sh_i(b, a) > 0$ on intersecting blocks, $B \succeq A \iff H_i(B|A) = \frac{m}{n} \log n$. -/
theorem isFiner_iff_conditionalGranularityEntropy_eq_of_pos_of_supp_subset [Fintype X]
    [Nonempty X] [DecidableEq X] {i : Fin 5} {A B : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a)
    (hsupp : A.supp ⊆ B.supp) :
    A.IsFiner B ↔
      conditionalGranularityEntropy i B A = minSuppRatio A B * Real.log (Fintype.card X : ℝ) := by
  rw [conditionalGranularityEntropy_eq_minSuppRatio_mul_log_iff,
    isFiner_iff_conditionalFinenessEntropy_eq_zero_of_pos_of_supp_subset hpos hsupp]

/-- General form of Corollary 3(2) for all $i \in \{1, \dots, 5\}$: for quotient granules $A, B$
with $sh_i(b, a) > 0$ on intersecting blocks, $A \preceq B \iff H'_i(B|A) = 0$. -/
theorem isFiner_iff_conditionalFinenessEntropy_eq_zero_of_pos_of_isQuotient [Fintype X]
    [Nonempty X] [DecidableEq X] {i : Fin 5} {A B : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a)
    (hA : A.IsQuotient) (hB : B.IsQuotient) :
    A.IsFiner B ↔ conditionalFinenessEntropy i B A = 0 :=
  isFiner_iff_conditionalFinenessEntropy_eq_zero_of_pos_of_supp_subset hpos (by rw [hA, hB])

/-- General form of Corollary 3(1) for all $i \in \{1, \dots, 5\}$: for quotient granules $A, B$
with $sh_i(b, a) > 0$ on intersecting blocks, $A \preceq B \iff H_i(B|A) = \log n$. -/
theorem isFiner_iff_conditionalGranularityEntropy_eq_of_pos_of_isQuotient [Fintype X]
    [Nonempty X] [DecidableEq X] {i : Fin 5} {A B : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a)
    (hA : A.IsQuotient) (hB : B.IsQuotient) :
    A.IsFiner B ↔ conditionalGranularityEntropy i B A = Real.log (Fintype.card X : ℝ) := by
  have hsupp : A.supp ⊆ B.supp := by rw [hA, hB]
  rw [isFiner_iff_conditionalGranularityEntropy_eq_of_pos_of_supp_subset hpos hsupp,
    minSuppRatio_eq_one_of_isQuotient hA hB, one_mul]

/-- For equivalence granules $A, B$ with $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ and
$i \in \{1, 2, 3\}$, $B \succeq A \iff H'_i(B|A) = 0$. -/
theorem isFiner_iff_conditionalFinenessEntropy_eq_zero_of_supp_subset [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) {A B : EquivGranule X} (hsupp : A.supp ⊆ B.supp) :
    A.IsFiner B ↔ conditionalFinenessEntropy i B A = 0 := by
  classical
  exact isFiner_iff_conditionalFinenessEntropy_eq_zero_of_pos_of_supp_subset
    (fun _ _ _ _ hne ↦ atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne) hsupp

/-- For equivalence granules $A, B$ with $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ and
$i \in \{1, 2, 3\}$, $B \succeq A \iff H_i(B|A) = \frac{m}{n} \log n$. -/
theorem isFiner_iff_conditionalGranularityEntropy_eq_of_supp_subset [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) {A B : EquivGranule X} (hsupp : A.supp ⊆ B.supp) :
    A.IsFiner B ↔
      conditionalGranularityEntropy i B A = minSuppRatio A B * Real.log (Fintype.card X : ℝ) := by
  rw [conditionalGranularityEntropy_eq_minSuppRatio_mul_log_iff,
    isFiner_iff_conditionalFinenessEntropy_eq_zero_of_supp_subset hi hsupp]

/-- For quotient granules $A, B$ on $X$ and $i \in \{1, 2, 3\}$, $A$ is finer than $B$ if and only
if $H'_i(B|A) = 0$. -/
theorem isFiner_iff_conditionalFinenessEntropy_eq_zero_of_isQuotient [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) {A B : EquivGranule X}
    (hA : A.IsQuotient) (hB : B.IsQuotient) :
    A.IsFiner B ↔ conditionalFinenessEntropy i B A = 0 := by
  apply isFiner_iff_conditionalFinenessEntropy_eq_zero_of_supp_subset hi
  rw [hA, hB]

/-- For quotient granules $A, B$ on $X$ and $i \in \{1, 2, 3\}$, $A$ is finer than $B$ if and only
if $H_i(B|A) = \log n$. -/
theorem isFiner_iff_conditionalGranularityEntropy_eq_of_isQuotient [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) {A B : EquivGranule X}
    (hA : A.IsQuotient) (hB : B.IsQuotient) :
    A.IsFiner B ↔ conditionalGranularityEntropy i B A = Real.log (Fintype.card X : ℝ) := by
  have hsupp : A.supp ⊆ B.supp := by rw [hA, hB]
  rw [isFiner_iff_conditionalGranularityEntropy_eq_of_supp_subset hi hsupp,
    minSuppRatio_eq_one_of_isQuotient hA hB, one_mul]

/-- Witness to the $\log(0)$ singularity for $sh_4$ and $sh_5$ in Section III-C: on
$X = \mathrm{Fin}\ 2$, the quotient granules $A = \{X\}$ (`EquivGranule.univ`) and
$B = \{\{0\}, \{1\}\}$ (`discreteGranuleFin2`) satisfy $p(X \cap b) > 0$ yet
$sh_4(b, X) = sh_5(b, X) = 0$ for every $b \in B$, so the literal expression
$-\sum p(a \cap b) \log(sh_i(b, a))$ evaluates $\log 0$ on nonzero-weight terms (and the
unconditional entropies $H'_i(B) = H'_i(B|\{X\})$ are singular for $i \in \{4, 5\}$). -/
theorem counterexample_entropy_sh4_sh5_log_singularity :
    (EquivGranule.univ (X := Fin 2)).IsQuotient ∧
      discreteGranuleFin2.IsQuotient ∧
      ∀ b ∈ discreteGranuleFin2.parts,
        (Finset.univ ∩ b).Nonempty ∧
          0 < interProb Finset.univ b ∧
          sh4 b Finset.univ = 0 ∧
          sh5 b Finset.univ = 0 := by
  refine ⟨EquivGranule.univ_isQuotient, discreteGranuleFin2_isQuotient, ?_⟩
  intro b hb
  have hb_cases : b = ({0} : Finset (Fin 2)) ∨ b = ({1} : Finset (Fin 2)) := by
    simpa [discreteGranuleFin2_parts] using hb
  rcases hb_cases with rfl | rfl
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [interProb_def]; norm_num [show (Finset.univ ∩ ({0} : Finset (Fin 2))).card = 1 by decide]
    · rw [sh4_def]; simp [show (Finset.univ : Finset (Fin 2))ᶜ = ∅ by decide,
        show ({0} : Finset (Fin 2))ᶜ ≠ ∅ by decide]
    · rw [sh5_def]; simp [show (Finset.univ : Finset (Fin 2))ᶜ = ∅ by decide,
        show ({0} : Finset (Fin 2))ᶜ ≠ ∅ by decide]
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [interProb_def]; norm_num [show (Finset.univ ∩ ({1} : Finset (Fin 2))).card = 1 by decide]
    · rw [sh4_def]; simp [show (Finset.univ : Finset (Fin 2))ᶜ = ∅ by decide,
        show ({1} : Finset (Fin 2))ᶜ ≠ ∅ by decide]
    · rw [sh5_def]; simp [show (Finset.univ : Finset (Fin 2))ᶜ = ∅ by decide,
        show ({1} : Finset (Fin 2))ᶜ ≠ ∅ by decide]

/-- Counterexample for partial equivalence granules with
$\mathrm{supp}(A) \not\subseteq \mathrm{supp}(B)$: on $X = \mathrm{Fin}\ 2$,
$A = \{\{0\}, \{1\}\}$ (`discreteGranuleFin2`) and $B = \{\{0\}\}$ (`singleZeroGranuleFin2`)
satisfy $H'_i(B|A) = 0$ and $H_i(B|A) = \frac{m}{n} \log n$ for all $i = 1, \dots, 5$, yet $A$ is
neither finer than $B$ nor independent of $B$. -/
theorem counterexample_thm3_12_partial (i : Fin 5) :
    conditionalFinenessEntropy i singleZeroGranuleFin2 discreteGranuleFin2 = 0 ∧
      conditionalGranularityEntropy i singleZeroGranuleFin2 discreteGranuleFin2 =
        minSuppRatio discreteGranuleFin2 singleZeroGranuleFin2 *
          Real.log (Fintype.card (Fin 2) : ℝ) ∧
      ¬discreteGranuleFin2.IsFiner singleZeroGranuleFin2 ∧
      ¬discreteGranuleFin2.AreIndependent singleZeroGranuleFin2 := by
  have hH' : conditionalFinenessEntropy i singleZeroGranuleFin2 discreteGranuleFin2 = 0 := by
    rw [conditionalFinenessEntropy_eq_sum_neg]
    have hpartsA : discreteGranuleFin2.parts = {{0}, {1}} := rfl
    have hpartsB : singleZeroGranuleFin2.parts = {{0}} := rfl
    rw [hpartsA, hpartsB, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
    have hsh0 : atomicSubsethood i ({0} : Finset (Fin 2)) {0} = 1 :=
      (atomicSubsethood_eq_one_iff i {0} {0}).mpr (Finset.Subset.refl _)
    have hp1 : interProb ({1} : Finset (Fin 2)) {0} = 0 := by
      rw [interProb_eq_zero_iff]
      decide
    rw [hsh0, Real.log_one, neg_zero, mul_zero, hp1, zero_mul, add_zero]
  refine ⟨hH', ?_, (counterexample_thm3_6 i).1.2, ?_⟩
  · rw [conditionalGranularityEntropy_eq_minSuppRatio_mul_log_iff]
    exact hH'
  · intro hind
    have h0 := hind {0} (by simp) {0} (by simp)
    rw [interProb_eq_zero_iff] at h0
    revert h0
    decide

/-! ### The Finite Log-Sum Inequality and Theorems 3.15 & 3.16: Monotonicity of $H_i$ and $H'_i$ -/

private lemma mul_log_add_sub_mul_le {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hr : 0 < r) :
    u * Real.log r + u - v * r ≤ u * Real.log (u / v) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hvr : 0 ≤ v * r := by positivity
    linarith
  · have hq : 0 < u / v := div_pos hu_pos hv
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr hq)
    rw [Real.log_div hr.ne' hq.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu
    have hsimpl : u * (r / (u / v) - 1) = v * r - u := by
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hv_ne : v ≠ 0 := hv.ne'
      field_simp
    linarith

/-- The Log-Sum Inequality over a finite set `s`: for $u_b \ge 0$ and $v_b > 0$ on $s$,
$$\left(\sum_{b \in s} u_b\right) \log\left(\frac{\sum_{b \in s} u_b}{\sum_{b \in s} v_b}\right)
  \le \sum_{b \in s} u_b \log\left(\frac{u_b}{v_b}\right).$$ -/
theorem mul_log_sum_div_sum_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ b ∈ s, 0 ≤ u b) (hv : ∀ b ∈ s, 0 < v b) :
    (∑ b ∈ s, u b) * Real.log ((∑ b ∈ s, u b) / (∑ b ∈ s, v b)) ≤
      ∑ b ∈ s, u b * Real.log (u b / v b) := by
  have hU_nonneg : 0 ≤ ∑ b ∈ s, u b := Finset.sum_nonneg hu
  rcases eq_or_lt_of_le hU_nonneg with hU0 | hU_pos
  · rw [← hU0, zero_mul]
    have hu0 : ∀ b ∈ s, u b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0.symm
    refine le_of_eq (Finset.sum_eq_zero fun b hb ↦ ?_).symm
    rw [hu0 b hb, zero_mul]
  · have hs_ne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hU_pos
      exact lt_irrefl 0 hU_pos
    have hV_pos : 0 < ∑ b ∈ s, v b := Finset.sum_pos hv hs_ne
    have hr_pos : 0 < (∑ b ∈ s, u b) / (∑ b ∈ s, v b) := div_pos hU_pos hV_pos
    have hsum := Finset.sum_le_sum fun b hb ↦
      mul_log_add_sub_mul_le (hu b hb) (hv b hb) hr_pos
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      mul_div_cancel₀ _ hV_pos.ne', add_sub_cancel_right] at hsum
    exact hsum

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), whenever $sh_i(b, a) > 0$ and $b \subseteq c$,
$\log(sh_i(b, a)) \le \log(sh_i(c, a))$. -/
lemma log_atomicSubsethood_mono_left_of_pos_of_lt_four [Fintype X] {i : Fin 5}
    (hi : i.val < 4) {a b c : Finset X} (hpos : 0 < atomicSubsethood i b a) (hbc : b ⊆ c) :
    Real.log (atomicSubsethood i b a) ≤ Real.log (atomicSubsethood i c a) :=
  Real.log_le_log hpos (atomicSubsethood_mono_left_of_lt_four hi (a := a) hbc)

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), if $C \succeq B$ (`B.IsFiner C`),
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, and $sh_i(b, a) > 0$ on intersecting blocks of
$A$ and $B$, then $H'_i(C|A) \le H'_i(B|A)$. -/
theorem conditionalFinenessEntropy_anti_left_of_pos_of_lt_four [Fintype X] [DecidableEq X]
    {i : Fin 5} (hi : i.val < 4) (A : EquivGranule X) {B C : EquivGranule X}
    (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp)
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalFinenessEntropy i C A ≤ conditionalFinenessEntropy i B A := by
  rw [conditionalFinenessEntropy_eq_sum_neg, conditionalFinenessEntropy_eq_sum_neg]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [B.sum_parts_eq_sum_filter_subset hBC]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hsum_p : interProb a c = ∑ b ∈ B.parts with b ⊆ c, interProb a b := by
    simp_rw [interProb_def, ← Finset.sum_div, ← Nat.cast_sum,
      B.sum_card_inter_filter_subset_eq hBC hsupp a hc]
  rw [hsum_p, Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rcases (a ∩ b).eq_empty_or_nonempty with hemp | hne
  · rw [interProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, zero_mul]
  · have hbB : b ∈ B.parts := (Finset.mem_filter.mp hb).1
    have hbc : b ⊆ c := (Finset.mem_filter.mp hb).2
    exact mul_le_mul_of_nonneg_left
      (neg_le_neg (log_atomicSubsethood_mono_left_of_pos_of_lt_four hi (hpos a ha b hbB hne) hbc))
      (interProb_nonneg a b)

/-- If $C \succeq B$ (`B.IsFiner C`), $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, and
$sh_i(b, a) > 0$ on intersecting blocks of $A$ and $B$, then for $i \in \{1, 2, 3, 4\}$
(`i.val < 4`), $H_i(B|A) \le H_i(C|A)$. -/
theorem conditionalGranularityEntropy_mono_left_of_pos_of_lt_four [Fintype X] [DecidableEq X]
    {i : Fin 5} (hi : i.val < 4) (A : EquivGranule X) {B C : EquivGranule X}
    (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp)
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalGranularityEntropy i B A ≤ conditionalGranularityEntropy i C A := by
  have hsupp_eq : B.supp = C.supp := Finset.Subset.antisymm hBC.supp_subset hsupp
  unfold conditionalGranularityEntropy
  have hmin : minSuppRatio A B = minSuppRatio A C := by
    simp only [minSuppRatio_def, hsupp_eq]
  rw [hmin]
  exact sub_le_sub_left
    (conditionalFinenessEntropy_anti_left_of_pos_of_lt_four hi A hBC hsupp hpos) _

/-- Unconditional left-antitonicity $H'_i(C|A) \le H'_i(B|A)$ for $i \in \{1, 2, 3\}$
(`i.val < 3`) when $B \preceq C$ and $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$. -/
theorem conditionalFinenessEntropy_anti_left_of_lt_three [Fintype X] {i : Fin 5} (hi : i.val < 3)
    (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) :
    conditionalFinenessEntropy i C A ≤ conditionalFinenessEntropy i B A := by
  classical
  exact conditionalFinenessEntropy_anti_left_of_pos_of_lt_four (Nat.lt_trans hi (by decide)) A hBC
    hsupp fun _ _ _ _ hne ↦ atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- Unconditional left-monotonicity $H_i(B|A) \le H_i(C|A)$ for $i \in \{1, 2, 3\}$
(`i.val < 3`) when $B \preceq C$ and $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$. -/
theorem conditionalGranularityEntropy_mono_left_of_lt_three [Fintype X] {i : Fin 5}
    (hi : i.val < 3) (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C)
    (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularityEntropy i B A ≤ conditionalGranularityEntropy i C A := by
  classical
  exact conditionalGranularityEntropy_mono_left_of_pos_of_lt_four (Nat.lt_trans hi (by decide)) A
    hBC hsupp fun _ _ _ _ hne ↦ atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- Left-antitonicity $H'_4(C|A) \le H'_4(B|A)$ for $i = 4$ (`sh4`) whenever
$X \notin A.\mathrm{parts}$ (which ensures $sh_4(b, a) > 0$ on every block $a \in A$, avoiding
the $\log 0$ singularity at $a = X$). -/
theorem conditionalFinenessEntropy_sh4_anti_left [Fintype X] {A B C : EquivGranule X}
    (hA : Finset.univ ∉ A.parts) (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) :
    conditionalFinenessEntropy 3 C A ≤ conditionalFinenessEntropy 3 B A := by
  classical
  refine conditionalFinenessEntropy_anti_left_of_pos_of_lt_four (by decide) A hBC hsupp ?_
  intro a ha b _ _
  exact sh4_pos_of_ne_univ (fun h ↦ hA (h ▸ ha))

/-- Left-monotonicity $H_4(B|A) \le H_4(C|A)$ for $i = 4$ (`sh4`) whenever
$X \notin A.\mathrm{parts}$. -/
theorem conditionalGranularityEntropy_sh4_mono_left [Fintype X] {A B C : EquivGranule X}
    (hA : Finset.univ ∉ A.parts) (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularityEntropy 3 B A ≤ conditionalGranularityEntropy 3 C A := by
  classical
  refine conditionalGranularityEntropy_mono_left_of_pos_of_lt_four (by decide) A hBC hsupp ?_
  intro a ha b _ _
  exact sh4_pos_of_ne_univ (fun h ↦ hA (h ▸ ha))

/-- Under the dual refinement hypothesis $A \succeq C \succeq B$ (`B.IsFiner C`, `C.IsFiner A`,
`C.supp ⊆ B.supp`) and $X \notin A.\mathrm{parts}$ (avoiding the $\log 0$ singularity at
$a = X$), $H'_5(C|A) \le H'_5(B|A)$. -/
theorem conditionalFinenessEntropy_sh5_anti_left_of_isFiner [Fintype X]
    {A B C : EquivGranule X} (hA : Finset.univ ∉ A.parts) (hBC : B.IsFiner C)
    (hCA : C.IsFiner A) (hsupp : C.supp ⊆ B.supp) :
    conditionalFinenessEntropy 4 C A ≤ conditionalFinenessEntropy 4 B A := by
  classical
  rw [conditionalFinenessEntropy_eq_sum_neg, conditionalFinenessEntropy_eq_sum_neg]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [B.sum_parts_eq_sum_filter_subset hBC]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hsum_p : interProb a c = ∑ b ∈ B.parts with b ⊆ c, interProb a b := by
    simp_rw [interProb_def, ← Finset.sum_div, ← Nat.cast_sum,
      B.sum_card_inter_filter_subset_eq hBC hsupp a hc]
  rw [hsum_p, Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hbc : b ⊆ c := (Finset.mem_filter.mp hb).2
  rcases (a ∩ b).eq_empty_or_nonempty with hemp | ⟨x, hxab⟩
  · rw [interProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, zero_mul]
  · rcases Finset.mem_inter.mp hxab with ⟨hxa, hxb⟩
    rcases EquivGranule.isFiner_iff_parts.mp hCA c hc with ⟨a', ha', hca'⟩
    have haa' : a = a' := A.eq_of_mem_parts_of_mem ha ha' hxa (hca' (hbc hxb))
    subst haa'
    have hca : c ⊆ a := hca'
    have hba : b ⊆ a := hbc.trans hca
    have hac : aᶜ ≠ ∅ := by
      intro hemp_c
      have ha_univ : a = Finset.univ := by rw [← compl_compl a, hemp_c]; simp
      exact hA (ha_univ ▸ ha)
    have hpos : 0 < sh5 b a := by
      rw [sh5_def]
      split_ifs with h
      · exact zero_lt_one
      · have hsub_compl : aᶜ ⊆ bᶜ := Finset.compl_subset_compl.mpr hba
        rw [Finset.inter_eq_left.mpr hsub_compl]
        exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hac)))
          (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)))
    have hlog : Real.log (sh5 b a) ≤ Real.log (sh5 c a) :=
      Real.log_le_log hpos (sh5_axiomA11 a b c hbc hca)
    exact mul_le_mul_of_nonneg_left (neg_le_neg hlog) (interProb_nonneg a b)

/-- Under the dual refinement hypothesis $A \succeq C \succeq B$,
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, and $X \notin A.\mathrm{parts}$,
$H_5(B|A) \le H_5(C|A)$. -/
theorem conditionalGranularityEntropy_sh5_mono_left_of_isFiner [Fintype X]
    {A B C : EquivGranule X} (hA : Finset.univ ∉ A.parts) (hBC : B.IsFiner C)
    (hCA : C.IsFiner A) (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularityEntropy 4 B A ≤ conditionalGranularityEntropy 4 C A := by
  have hsupp_eq : B.supp = C.supp := Finset.Subset.antisymm hBC.supp_subset hsupp
  unfold conditionalGranularityEntropy
  have hmin : minSuppRatio A B = minSuppRatio A C := by
    simp only [minSuppRatio_def, hsupp_eq]
  rw [hmin]
  exact sub_le_sub_left
    (conditionalFinenessEntropy_sh5_anti_left_of_isFiner hA hBC hCA hsupp) _

/-- For any $i = 1, \dots, 5$, if $C \succeq B$ (`B.IsFiner C`) and $sh_i(a, c) > 0$ on
intersecting blocks (which holds unconditionally for $i \in \{1, 2, 3\}$), then
$H'_i(A|B) \le H'_i(A|C)$ (without requiring $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$). -/
theorem conditionalFinenessEntropy_mono_right_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C)
    (hpos : ∀ a ∈ A.parts, ∀ c ∈ C.parts, (c ∩ a).Nonempty → 0 < atomicSubsethood i a c) :
    conditionalFinenessEntropy i A B ≤ conditionalFinenessEntropy i A C := by
  rw [conditionalFinenessEntropy_eq_sum_neg, conditionalFinenessEntropy_eq_sum_neg,
    Finset.sum_comm (s := B.parts), Finset.sum_comm (s := C.parts)]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [B.sum_parts_eq_sum_filter_subset hBC]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  by_cases hi : i = 1
  · subst hi
    simp only [atomicSubsethood_one, interProb_def]
    have hc_ne : c.Nonempty := C.nonempty_of_mem hc
    rw [sh2_of_nonempty hc_ne]
    let s : Finset (Finset X) := B.parts.filter (fun b ↦ b ⊆ c)
    have hsum_b : ∑ b ∈ s,
        ((b ∩ a).card : ℝ) / (Fintype.card X : ℝ) * (-Real.log (sh2 a b)) =
        -(1 / (Fintype.card X : ℝ)) *
          ∑ b ∈ s, ((a ∩ b).card : ℝ) * Real.log (((a ∩ b).card : ℝ) / (b.card : ℝ)) := by
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_ne : b.Nonempty := B.nonempty_of_mem (Finset.mem_filter.mp hb).1
      rw [sh2_of_nonempty hb_ne, Finset.inter_comm b a]
      ring
    have h_c : ((c ∩ a).card : ℝ) / (Fintype.card X : ℝ) *
        (-Real.log (((c ∩ a).card : ℝ) / (c.card : ℝ))) =
        -(1 / (Fintype.card X : ℝ)) *
          (((a ∩ c).card : ℝ) * Real.log (((a ∩ c).card : ℝ) / (c.card : ℝ))) := by
      rw [Finset.inter_comm c a]
      ring
    change ∑ b ∈ s, _ ≤ _
    rw [hsum_b, h_c, neg_mul, neg_mul, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let u : Finset X := s.biUnion id
    let d : Finset X := c \ u
    have hu_sub : u ⊆ c := by
      rw [Finset.biUnion_subset_iff_forall_subset]
      intro b hb
      exact (Finset.mem_filter.mp hb).2
    have hdu_disj : Disjoint d u := Finset.sdiff_disjoint
    have hdu_eq : d ∪ u = c := Finset.sdiff_union_of_subset hu_sub
    have hcard_u : u.card = ∑ b ∈ s, b.card := by
      rw [Finset.card_biUnion]
      · rfl
      · intro b₁ hb₁ b₂ hb₂ hbne
        exact B.pairwiseDisjoint (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hbne
    have hcard_au : (a ∩ u).card = ∑ b ∈ s, (a ∩ b).card := by
      rw [Finset.inter_biUnion, Finset.card_biUnion]
      · rfl
      · intro b₁ hb₁ b₂ hb₂ hbne
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (B.pairwiseDisjoint (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hbne)
    have hcard_c : c.card = d.card + ∑ b ∈ s, b.card := by
      rw [← hcard_u, ← Finset.card_union_of_disjoint hdu_disj, hdu_eq]
    have hcard_ac : (a ∩ c).card = (a ∩ d).card + ∑ b ∈ s, (a ∩ b).card := by
      rw [← hcard_au, ← Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdu_disj),
        ← Finset.inter_union_distrib_left, hdu_eq]
    rcases d.eq_empty_or_nonempty with hd_emp | hd_ne
    · have hnum : ((a ∩ c).card : ℝ) = ∑ b ∈ s, ((a ∩ b).card : ℝ) := by
        rw [← Nat.cast_sum, hcard_ac, hd_emp, Finset.inter_empty, Finset.card_empty, zero_add]
      have hden : (c.card : ℝ) = ∑ b ∈ s, (b.card : ℝ) := by
        rw [← Nat.cast_sum, hcard_c, hd_emp, Finset.card_empty, zero_add]
      rw [hnum, hden]
      exact mul_log_sum_div_sum_le s (fun b ↦ ((a ∩ b).card : ℝ)) (fun b ↦ (b.card : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _)
        (fun b hb ↦ Nat.cast_pos.mpr (Finset.card_pos.mpr
          (B.nonempty_of_mem (Finset.mem_filter.mp hb).1)))
    · have hd_notMem : d ∉ s := by
        intro hds
        rcases hd_ne with ⟨x, hxd⟩
        have hxu : x ∈ u := Finset.mem_biUnion.mpr ⟨d, hds, hxd⟩
        exact Finset.disjoint_left.mp hdu_disj hxd hxu
      have hnum : ((a ∩ c).card : ℝ) = ∑ b ∈ insert d s, ((a ∩ b).card : ℝ) := by
        rw [Finset.sum_insert hd_notMem, ← Nat.cast_sum, ← Nat.cast_add, hcard_ac]
      have hden : (c.card : ℝ) = ∑ b ∈ insert d s, (b.card : ℝ) := by
        rw [Finset.sum_insert hd_notMem, ← Nat.cast_sum, ← Nat.cast_add, hcard_c]
      have hlsi := mul_log_sum_div_sum_le (insert d s)
        (fun b ↦ ((a ∩ b).card : ℝ)) (fun b ↦ (b.card : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _)
        (fun b hb ↦ by
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hd_ne)
          · exact Nat.cast_pos.mpr (Finset.card_pos.mpr
              (B.nonempty_of_mem (Finset.mem_filter.mp hbs).1)))
      rw [← hnum, ← hden, Finset.sum_insert hd_notMem] at hlsi
      have hd_nonpos : ((a ∩ d).card : ℝ) * Real.log (((a ∩ d).card : ℝ) / (d.card : ℝ)) ≤ 0 := by
        rcases Nat.eq_zero_or_pos (a ∩ d).card with h0 | hpos_ad
        · simp [h0]
        · have hd_pos : (0 : ℝ) < d.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hd_ne)
          have hle1 : ((a ∩ d).card : ℝ) / (d.card : ℝ) ≤ 1 :=
            (div_le_one hd_pos).mpr
              (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
          have hlog_nonpos : Real.log (((a ∩ d).card : ℝ) / (d.card : ℝ)) ≤ 0 :=
            Real.log_nonpos (by positivity) hle1
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog_nonpos
      linarith
  · rcases (c ∩ a).eq_empty_or_nonempty with hca_emp | hca_ne
    · have hzero_left : ∑ b ∈ B.parts with b ⊆ c,
          interProb b a * (-Real.log (atomicSubsethood i a b)) = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hba_emp : b ∩ a = ∅ := Finset.subset_empty.mp
          (hca_emp ▸ Finset.inter_subset_inter_right (Finset.mem_filter.mp hb).2)
        rw [interProb_def, hba_emp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
      rw [hzero_left, interProb_def, hca_emp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    · have hpos_ac : 0 < atomicSubsethood i a c := hpos a ha c hc hca_ne
      calc ∑ b ∈ B.parts with b ⊆ c, interProb b a * (-Real.log (atomicSubsethood i a b))
          ≤ ∑ b ∈ B.parts with b ⊆ c, interProb b a * (-Real.log (atomicSubsethood i a c)) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hbc : b ⊆ c := (Finset.mem_filter.mp hb).2
            have hlog : Real.log (atomicSubsethood i a c) ≤ Real.log (atomicSubsethood i a b) :=
              Real.log_le_log hpos_ac (atomicSubsethood_mono_right_of_ne_one hi hbc)
            exact mul_le_mul_of_nonneg_left (neg_le_neg hlog) (interProb_nonneg b a)
        _ = (∑ b ∈ B.parts with b ⊆ c, interProb b a) * (-Real.log (atomicSubsethood i a c)) := by
            rw [← Finset.sum_mul]
        _ ≤ interProb c a * (-Real.log (atomicSubsethood i a c)) := by
            refine mul_le_mul_of_nonneg_right ?_ (neg_log_atomicSubsethood_nonneg_of_pos i hpos_ac)
            simp_rw [interProb_comm _ a, interProb_def, ← Finset.sum_div, ← Nat.cast_sum]
            exact div_le_div_of_nonneg_right
              (Nat.cast_le.mpr (B.sum_card_inter_filter_subset_le a c)) (Nat.cast_nonneg _)

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), if $C \succeq B$ (`B.IsFiner C`), then
$H'_i(A|B) \le H'_i(A|C)$ (unconditionally, without requiring
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$). -/
theorem conditionalFinenessEntropy_mono_right_of_lt_three [Fintype X] {i : Fin 5} (hi : i.val < 3)
    (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C) :
    conditionalFinenessEntropy i A B ≤ conditionalFinenessEntropy i A C := by
  classical
  exact conditionalFinenessEntropy_mono_right_of_pos i A hBC fun _ _ _ _ hne ↦
    atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- For any $i = 1, \dots, 5$, if $C \succeq B$ (`B.IsFiner C`),
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, and $sh_i(a, c) > 0$ on intersecting blocks, then
$H_i(A|C) \le H_i(A|B)$. -/
theorem conditionalGranularityEntropy_anti_right_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp)
    (hpos : ∀ a ∈ A.parts, ∀ c ∈ C.parts, (c ∩ a).Nonempty → 0 < atomicSubsethood i a c) :
    conditionalGranularityEntropy i A C ≤ conditionalGranularityEntropy i A B := by
  have hsupp_eq : B.supp = C.supp := Finset.Subset.antisymm hBC.supp_subset hsupp
  unfold conditionalGranularityEntropy
  have hmin : minSuppRatio C A = minSuppRatio B A := by
    simp only [minSuppRatio_def, hsupp_eq]
  rw [hmin]
  exact sub_le_sub_left (conditionalFinenessEntropy_mono_right_of_pos i A hBC hpos) _

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), if $C \succeq B$ (`B.IsFiner C`) and
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, then $H_i(A|C) \le H_i(A|B)$. -/
theorem conditionalGranularityEntropy_anti_right_of_lt_three [Fintype X] {i : Fin 5}
    (hi : i.val < 3) (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C)
    (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularityEntropy i A C ≤ conditionalGranularityEntropy i A B := by
  classical
  exact conditionalGranularityEntropy_anti_right_of_pos i A hBC hsupp fun _ _ _ _ hne ↦
    atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne

/-- Lemma 3.14 (left-argument part) under positivity on intersecting blocks: under a two-block
merge `IsTwoBlockMerge B C b₁ b₂ c₀` with $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$ and
$i \in \{1, 2, 3, 4\}$ (`i.val < 4`), $H_i(B|A) \le H_i(C|A)$ and $H'_i(C|A) \le H'_i(B|A)$. -/
theorem lemma_entropy_left_of_pos_of_lt_four [Fintype X] [DecidableEq X] {i : Fin 5}
    (hi : i.val < 4) (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c₀ : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c₀) (hsupp : C.supp ⊆ B.supp)
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalGranularityEntropy i B A ≤ conditionalGranularityEntropy i C A ∧
      conditionalFinenessEntropy i C A ≤ conditionalFinenessEntropy i B A :=
  ⟨conditionalGranularityEntropy_mono_left_of_pos_of_lt_four hi A hm.isFiner hsupp hpos,
   conditionalFinenessEntropy_anti_left_of_pos_of_lt_four hi A hm.isFiner hsupp hpos⟩

/-- Unconditional Lemma 3.14 (left-argument part) for $i \in \{1, 2, 3\}$ (`i.val < 3`): under a
two-block merge `IsTwoBlockMerge B C b₁ b₂ c₀` with $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$,
$H_i(B|A) \le H_i(C|A)$ and $H'_i(C|A) \le H'_i(B|A)$. -/
theorem lemma_entropy_left_of_lt_three [Fintype X] [DecidableEq X] {i : Fin 5} (hi : i.val < 3)
    (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c₀ : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c₀) (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularityEntropy i B A ≤ conditionalGranularityEntropy i C A ∧
      conditionalFinenessEntropy i C A ≤ conditionalFinenessEntropy i B A :=
  ⟨conditionalGranularityEntropy_mono_left_of_lt_three hi A hm.isFiner hsupp,
   conditionalFinenessEntropy_anti_left_of_lt_three hi A hm.isFiner hsupp⟩

/-- Lemma 3.14(2) right-monotonicity under positivity on intersecting blocks: for any
$i \in \{1, \dots, 5\}$, under a two-block merge `IsTwoBlockMerge B C b₁ b₂ c₀`,
$H'_i(A|B) \le H'_i(A|C)$ (without requiring $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$). -/
theorem lemma_finenessEntropy_right_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c₀ : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c₀)
    (hpos : ∀ a ∈ A.parts, ∀ c ∈ C.parts, (c ∩ a).Nonempty → 0 < atomicSubsethood i a c) :
    conditionalFinenessEntropy i A B ≤ conditionalFinenessEntropy i A C :=
  conditionalFinenessEntropy_mono_right_of_pos i A hm.isFiner hpos

/-- Unconditional Lemma 3.14(2) right-monotonicity for $i \in \{1, 2, 3\}$ (`i.val < 3`): under a
two-block merge `IsTwoBlockMerge B C b₁ b₂ c₀`, $H'_i(A|B) \le H'_i(A|C)$ (without requiring
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$). -/
theorem lemma_finenessEntropy_right_of_lt_three [Fintype X] [DecidableEq X] {i : Fin 5}
    (hi : i.val < 3) (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c₀ : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c₀) :
    conditionalFinenessEntropy i A B ≤ conditionalFinenessEntropy i A C :=
  conditionalFinenessEntropy_mono_right_of_lt_three hi A hm.isFiner

/-- Lemma 3.14 (combined right-argument part) under positivity on intersecting blocks: for any
$i \in \{1, \dots, 5\}$, under a two-block merge `IsTwoBlockMerge B C b₁ b₂ c₀` with
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, $H_i(A|C) \le H_i(A|B)$ and
$H'_i(A|B) \le H'_i(A|C)$. -/
theorem lemma_entropy_right_of_pos [Fintype X] [DecidableEq X] (i : Fin 5)
    (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c₀ : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c₀) (hsupp : C.supp ⊆ B.supp)
    (hpos : ∀ a ∈ A.parts, ∀ c ∈ C.parts, (c ∩ a).Nonempty → 0 < atomicSubsethood i a c) :
    conditionalGranularityEntropy i A C ≤ conditionalGranularityEntropy i A B ∧
      conditionalFinenessEntropy i A B ≤ conditionalFinenessEntropy i A C :=
  ⟨conditionalGranularityEntropy_anti_right_of_pos i A hm.isFiner hsupp hpos,
   conditionalFinenessEntropy_mono_right_of_pos i A hm.isFiner hpos⟩

/-- Unconditional Lemma 3.14 (combined right-argument part) for $i \in \{1, 2, 3\}$ (`i.val < 3`):
under a two-block merge `IsTwoBlockMerge B C b₁ b₂ c₀` with
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, $H_i(A|C) \le H_i(A|B)$ and
$H'_i(A|B) \le H'_i(A|C)$. -/
theorem lemma_entropy_right_of_lt_three [Fintype X] [DecidableEq X] {i : Fin 5} (hi : i.val < 3)
    (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c₀ : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c₀) (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularityEntropy i A C ≤ conditionalGranularityEntropy i A B ∧
      conditionalFinenessEntropy i A B ≤ conditionalFinenessEntropy i A C :=
  ⟨conditionalGranularityEntropy_anti_right_of_lt_three hi A hm.isFiner hsupp,
   conditionalFinenessEntropy_mono_right_of_lt_three hi A hm.isFiner⟩

end Papers.arxiv_2309_02662
