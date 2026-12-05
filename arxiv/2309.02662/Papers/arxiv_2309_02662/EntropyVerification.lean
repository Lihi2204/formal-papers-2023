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

public import Papers.arxiv_2309_02662.SubsethoodEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subsethood Entropy Counterexamples & Non-Vacuity (`Papers.arxiv_2309_02662.EntropyVerification`)

Companion verification module to `Papers.arxiv_2309_02662.SubsethoodEntropy` for Subsection III-C
(`\label{section_subsethood}`, lines 433–560) of Zhao and Yao, *Subsethood Measures of Spatial
Granules* (`arXiv:2309.02662v1`):

- **Left-monotonicity counterexample for $i = 5$ (`sh5`)** (`counterexample_thm3_15_sh5_A3`):
  refutes `(A3)` for $H_5$ and `(A3')` for $H'_5$ on quotient granules in `Fin 5` without any
  $\log 0$ singularity.
- **Partial-granule support counterexamples** (`counterexample_entropy_partial_supp_A3_A3'`,
  `counterexample_entropy_partial_supp_A4`, `counterexample_lem3_14_strict_subset`): witness why
  $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$ ($b_l \cup b_{l+1} = c_l$) is required for
  Theorem 3.15 `(A3)`/`(A4)`, Theorem 3.16 `(A3')`, and Lemma 3.14 (while Theorem 3.16 `(A4')`
  and Lemma 3.14(2) right-monotonicity hold without `C.supp ⊆ B.supp`), for all $i \in \{1, \dots,
  5\}$ with zero $\log 0$ singularities.
- **Joint intended-domain non-vacuity verification** (`intended_domain_nonvacuity`): simultaneously
  instantiates the strict coarse-fine order, conditional granularity/fineness, and conditional
  granularity/fineness entropy characterizations and monotonicity laws on `Fin 5`.

## Main declarations

- `Papers.arxiv_2309_02662.counterexample_thm3_15_sh5_A3`
- `Papers.arxiv_2309_02662.counterexample_entropy_partial_supp_A3_A3'`
- `Papers.arxiv_2309_02662.counterexample_entropy_partial_supp_A4`
- `Papers.arxiv_2309_02662.counterexample_lem3_14_strict_subset`
- `Papers.arxiv_2309_02662.intended_domain_nonvacuity`

## Source correspondence

- `Subsethood_Measures_of_Spatial_Granules.tex`
  (`arXiv:2309.02662v1`):
  Lemma 3.14 (lines 532–539), `\label{thm_entropy-axiom3&4}` (Theorem 3.15, lines 543–550), and
  `\label{thm_entropy-axiom3'&4'}` (Theorem 3.16, lines 552–559).

## Formalization Notes

See `README.md#formalization-notes` Item 8.
-/

@[expose] public section

namespace Papers.arxiv_2309_02662

open Finset

/-! ### Counterexample to Theorems 3.15 (A3) & 3.16 (A3$'$) for $i = 5$ (`sh5`) -/

private lemma interProb_mul_log_eq_zero_of_inter_empty {i : Fin 5} {a b : Finset (Fin 5)}
    (h : a ∩ b = ∅) :
    interProb a b * Real.log (atomicSubsethood i b a) = 0 := by
  rw [interProb_eq_zero_iff.mpr h, zero_mul]

private lemma interProb_mul_log_eq_zero_of_subset {i : Fin 5} {a b : Finset (Fin 5)}
    (h : a ⊆ b) :
    interProb a b * Real.log (atomicSubsethood i b a) = 0 := by
  rw [(atomicSubsethood_eq_one_iff i b a).mpr h, Real.log_one, mul_zero]

private lemma interProb_and_sh5_of_cards {b a : Finset (Fin 5)} {c_ab c_compl c_bc : ℕ}
    (hbc : bᶜ ≠ ∅) (h1 : (a ∩ b).card = c_ab) (h2 : (aᶜ ∩ bᶜ).card = c_compl)
    (h3 : bᶜ.card = c_bc) :
    interProb a b = (c_ab : ℝ) / 5 ∧
      atomicSubsethood 4 b a = (c_compl : ℝ) / (c_bc : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [interProb_def, h1, Fintype.card_fin]
    norm_num
  · rw [atomicSubsethood_four, sh5_def]
    simp only [hbc, ↓reduceIte, h2, h3]

/-- Exact value of $H'_5(B|A)$ on the `Fin 5` quotient granules `granuleAFin5` and
`granuleBFin5`:
$H'_5(B|A) = -\left(\frac{2}{5} \log\frac{2}{3} + \frac{1}{5} \log\frac{1}{2}\right)$. -/
lemma conditionalFinenessEntropy_sh5_granuleBFin5 :
    conditionalFinenessEntropy 4 granuleBFin5 granuleAFin5 =
      -((2 : ℝ) / 5 * Real.log (2 / 3) + (1 : ℝ) / 5 * Real.log (1 / 2)) := by
  rw [conditionalFinenessEntropy_def, granuleAFin5_parts, granuleBFin5_parts]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  have h_a1_b1 := interProb_and_sh5_of_cards (b := {2, 3}) (a := {0, 2, 3})
    (c_ab := 2) (c_compl := 2) (c_bc := 3) (by decide) (by decide) (by decide) (by decide)
  have h_a1_b3 := interProb_and_sh5_of_cards (b := {0}) (a := {0, 2, 3})
    (c_ab := 1) (c_compl := 2) (c_bc := 4) (by decide) (by decide) (by decide) (by decide)
  rw [h_a1_b1.1, h_a1_b1.2, h_a1_b3.1, h_a1_b3.2,
    interProb_mul_log_eq_zero_of_inter_empty (a := {0, 2, 3}) (b := {4}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {0, 2, 3}) (b := {1}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {1}) (b := {2, 3}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {1}) (b := {4}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {1}) (b := {0}) (by decide),
    interProb_mul_log_eq_zero_of_subset (a := {1}) (b := {1}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {4}) (b := {2, 3}) (by decide),
    interProb_mul_log_eq_zero_of_subset (a := {4}) (b := {4}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {4}) (b := {0}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {4}) (b := {1}) (by decide)]
  norm_num

/-- Exact value of $H'_5(C|A)$ on the `Fin 5` quotient granules `granuleAFin5` and
`granuleCFin5`:
$H'_5(C|A) = -\left(\frac{2}{5} \log\frac{2}{3} + \frac{1}{5} \log\frac{1}{3}\right)$. -/
lemma conditionalFinenessEntropy_sh5_granuleCFin5 :
    conditionalFinenessEntropy 4 granuleCFin5 granuleAFin5 =
      -((2 : ℝ) / 5 * Real.log (2 / 3) + (1 : ℝ) / 5 * Real.log (1 / 3)) := by
  rw [conditionalFinenessEntropy_def, granuleAFin5_parts, granuleCFin5_parts]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  have h_a1_c1 := interProb_and_sh5_of_cards (b := {2, 3}) (a := {0, 2, 3})
    (c_ab := 2) (c_compl := 2) (c_bc := 3) (by decide) (by decide) (by decide) (by decide)
  have h_a1_c3 := interProb_and_sh5_of_cards (b := {0, 1}) (a := {0, 2, 3})
    (c_ab := 1) (c_compl := 1) (c_bc := 3) (by decide) (by decide) (by decide) (by decide)
  rw [h_a1_c1.1, h_a1_c1.2, h_a1_c3.1, h_a1_c3.2,
    interProb_mul_log_eq_zero_of_inter_empty (a := {0, 2, 3}) (b := {4}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {1}) (b := {2, 3}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {1}) (b := {4}) (by decide),
    interProb_mul_log_eq_zero_of_subset (a := {1}) (b := {0, 1}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {4}) (b := {2, 3}) (by decide),
    interProb_mul_log_eq_zero_of_subset (a := {4}) (b := {4}) (by decide),
    interProb_mul_log_eq_zero_of_inter_empty (a := {4}) (b := {0, 1}) (by decide)]
  norm_num

private lemma sh5_pos_of_inter_compl_nonempty {b a : Finset (Fin 5)} (h : (aᶜ ∩ bᶜ).Nonempty) :
    0 < sh5 b a := by
  rw [sh5_def]
  split_ifs with hb
  · exact zero_lt_one
  · exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hb)))

/-- Counterexample for $i = 5$ (`sh5`) under arbitrary coarsening $B \preceq C$: although $A, B, C$
are quotient granules on `Fin 5`, $B \preceq C$ via a single two-block merge
(`granuleBFin5_isTwoBlockMerge_granuleCFin5`), and $sh_5(b, a) > 0$ on every intersecting pair of
blocks (so no $\log 0$ singularity occurs), $H'_5(B|A) < H'_5(C|A)$ and $H_5(C|A) < H_5(B|A)$,
violating (A3$'$) for $H'_5$ and (A3) for $H_5$ when $C \preceq A$ does not hold. -/
theorem counterexample_thm3_15_sh5_A3 :
    granuleAFin5.IsQuotient ∧ granuleBFin5.IsQuotient ∧ granuleCFin5.IsQuotient ∧
      granuleBFin5.IsFiner granuleCFin5 ∧
      (∀ a ∈ granuleAFin5.parts, ∀ b ∈ granuleBFin5.parts, (a ∩ b).Nonempty → 0 < sh5 b a) ∧
      (∀ a ∈ granuleAFin5.parts, ∀ c ∈ granuleCFin5.parts, (a ∩ c).Nonempty → 0 < sh5 c a) ∧
      conditionalFinenessEntropy 4 granuleBFin5 granuleAFin5 <
        conditionalFinenessEntropy 4 granuleCFin5 granuleAFin5 ∧
      conditionalGranularityEntropy 4 granuleCFin5 granuleAFin5 <
        conditionalGranularityEntropy 4 granuleBFin5 granuleAFin5 := by
  have hposAB : ∀ a ∈ granuleAFin5.parts, ∀ b ∈ granuleBFin5.parts,
      (a ∩ b).Nonempty → 0 < sh5 b a := by
    intro a ha b hb hne
    have hcasesA : a = ({0, 2, 3} : Finset (Fin 5)) ∨ a = {1} ∨ a = {4} := by
      simpa [granuleAFin5_parts] using ha
    have hcasesB : b = ({2, 3} : Finset (Fin 5)) ∨ b = {4} ∨ b = {0} ∨ b = {1} := by
      simpa [granuleBFin5_parts] using hb
    rcases hcasesA with rfl | rfl | rfl <;> rcases hcasesB with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd hne (by decide)
      | exact sh5_pos_of_inter_compl_nonempty (by decide)
  have hposAC : ∀ a ∈ granuleAFin5.parts, ∀ c ∈ granuleCFin5.parts,
      (a ∩ c).Nonempty → 0 < sh5 c a := by
    intro a ha c hc hne
    have hcasesA : a = ({0, 2, 3} : Finset (Fin 5)) ∨ a = {1} ∨ a = {4} := by
      simpa [granuleAFin5_parts] using ha
    have hcasesC : c = ({2, 3} : Finset (Fin 5)) ∨ c = {4} ∨ c = {0, 1} := by
      simpa [granuleCFin5_parts] using hc
    rcases hcasesA with rfl | rfl | rfl <;> rcases hcasesC with rfl | rfl | rfl
    all_goals first
      | exact absurd hne (by decide)
      | exact sh5_pos_of_inter_compl_nonempty (by decide)
  have hlt_log : Real.log ((1 : ℝ) / 3) < Real.log ((1 : ℝ) / 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hH' : conditionalFinenessEntropy 4 granuleBFin5 granuleAFin5 <
      conditionalFinenessEntropy 4 granuleCFin5 granuleAFin5 := by
    rw [conditionalFinenessEntropy_sh5_granuleBFin5, conditionalFinenessEntropy_sh5_granuleCFin5]
    linarith
  refine ⟨granuleAFin5_isQuotient, granuleBFin5_isQuotient, granuleCFin5_isQuotient,
    granuleBFin5_isTwoBlockMerge_granuleCFin5.isFiner, hposAB, hposAC, hH', ?_⟩
  rw [conditionalGranularityEntropy_def, conditionalGranularityEntropy_def,
    minSuppRatio_eq_one_of_isQuotient granuleAFin5_isQuotient granuleBFin5_isQuotient,
    minSuppRatio_eq_one_of_isQuotient granuleAFin5_isQuotient granuleCFin5_isQuotient]
  linarith

/-! ### Counterexamples for Partial-Granule Support in Section III-C Monotonicity -/

private lemma atomicSubsethood_pos_and_lt_one_fin3_singleton (i : Fin 5) {x : Fin 3}
    (hx : x = 0 ∨ x = 1) :
    0 < atomicSubsethood i ({x} : Finset (Fin 3)) {0, 1} ∧
      atomicSubsethood i ({x} : Finset (Fin 3)) {0, 1} < 1 := by
  have hlt1 : atomicSubsethood i ({x} : Finset (Fin 3)) {0, 1} < 1 := by
    refine lt_of_le_of_ne (atomicSubsethood_le_one i _ _) fun hEq ↦ ?_
    have hsub := (atomicSubsethood_eq_one_iff i ({x} : Finset (Fin 3)) {0, 1}).mp hEq
    rcases hx with rfl | rfl <;> revert hsub <;> decide
  refine ⟨?_, hlt1⟩
  rcases hx with rfl | rfl <;> fin_cases i
  · exact sh1_pos_of_inter_nonempty (by decide)
  · exact sh2_pos_of_inter_nonempty (by decide)
  · exact sh3_pos_of_inter_nonempty (by decide)
  · exact sh4_pos_of_ne_univ (by decide)
  · change 0 < sh5 ({0} : Finset (Fin 3)) {0, 1}
    rw [sh5_def]
    have hbc : (({0} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
    have hnum : (({0, 1} : Finset (Fin 3))ᶜ ∩ ({0} : Finset (Fin 3))ᶜ).card = 1 := by decide
    have hden : (({0} : Finset (Fin 3))ᶜ).card = 2 := by decide
    simp only [hbc, ↓reduceIte, hnum, hden]
    norm_num
  · exact sh1_pos_of_inter_nonempty (by decide)
  · exact sh2_pos_of_inter_nonempty (by decide)
  · exact sh3_pos_of_inter_nonempty (by decide)
  · exact sh4_pos_of_ne_univ (by decide)
  · change 0 < sh5 ({1} : Finset (Fin 3)) {0, 1}
    rw [sh5_def]
    have hbc : (({1} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
    have hnum : (({0, 1} : Finset (Fin 3))ᶜ ∩ ({1} : Finset (Fin 3))ᶜ).card = 1 := by decide
    have hden : (({1} : Finset (Fin 3))ᶜ).card = 2 := by decide
    simp only [hbc, ↓reduceIte, hnum, hden]
    norm_num

/-- Counterexample showing why $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$ is required for
left-monotonicity `(A3)` of $H_i(\cdot|A)$ (Theorem 3.15) and left-antitonicity `(A3')` of
$H'_i(\cdot|A)$ (Theorem 3.16) on partial granules: on `Fin 3`, $A = \{\{0, 1\}\}$,
$B = \{\{0\}, \{2\}\}$, and $C = \{\{0\}, \{1\}, \{2\}\}$ satisfy $B \preceq C$,
$\mathrm{supp}(C) \not\subseteq \mathrm{supp}(B)$, and $sh_i(b, a) > 0$ on every intersecting
pair of blocks (zero $\log 0$ singularities), yet $H'_i(B|A) < H'_i(C|A)$ and
$H_i(C|A) < H_i(B|A)$ for all $i \in \{1, \dots, 5\}$. -/
theorem counterexample_entropy_partial_supp_A3_A3' (i : Fin 5) :
    partialGranuleZeroTwoFin3.IsFiner discreteGranuleFin3 ∧
      ¬discreteGranuleFin3.supp ⊆ partialGranuleZeroTwoFin3.supp ∧
      (∀ a ∈ partialGranuleAFin3.parts, ∀ b ∈ partialGranuleZeroTwoFin3.parts,
        (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) ∧
      (∀ a ∈ partialGranuleAFin3.parts, ∀ c ∈ discreteGranuleFin3.parts,
        (a ∩ c).Nonempty → 0 < atomicSubsethood i c a) ∧
      conditionalFinenessEntropy i partialGranuleZeroTwoFin3 partialGranuleAFin3 <
        conditionalFinenessEntropy i discreteGranuleFin3 partialGranuleAFin3 ∧
      conditionalGranularityEntropy i discreteGranuleFin3 partialGranuleAFin3 <
        conditionalGranularityEntropy i partialGranuleZeroTwoFin3 partialGranuleAFin3 := by
  have hBC : partialGranuleZeroTwoFin3.IsFiner discreteGranuleFin3 := by
    rw [EquivGranule.isFiner_iff_parts]
    intro b hb
    have hb_cases : b = ({0} : Finset (Fin 3)) ∨ b = {2} := by
      simpa [partialGranuleZeroTwoFin3_parts] using hb
    rcases hb_cases with rfl | rfl
    · exact ⟨{0}, by simp [discreteGranuleFin3_parts], Finset.Subset.rfl⟩
    · exact ⟨{2}, by simp [discreteGranuleFin3_parts], Finset.Subset.rfl⟩
  have hnotSupp : ¬discreteGranuleFin3.supp ⊆ partialGranuleZeroTwoFin3.supp := by
    intro h
    have h1 : (1 : Fin 3) ∈ discreteGranuleFin3.supp :=
      EquivGranule.mem_supp.mpr ⟨{1}, by simp [discreteGranuleFin3_parts], by decide⟩
    rcases EquivGranule.mem_supp.mp (h h1) with ⟨b, hb, h1b⟩
    have hb_cases : b = ({0} : Finset (Fin 3)) ∨ b = {2} := by
      simpa [partialGranuleZeroTwoFin3_parts] using hb
    rcases hb_cases with rfl | rfl <;> revert h1b <;> decide
  have hposAB : ∀ a ∈ partialGranuleAFin3.parts, ∀ b ∈ partialGranuleZeroTwoFin3.parts,
      (a ∩ b).Nonempty → 0 < atomicSubsethood i b a := by
    intro a ha b hb hne
    have ha_eq : a = ({0, 1} : Finset (Fin 3)) := by simpa [partialGranuleAFin3_parts] using ha
    have hb_cases : b = ({0} : Finset (Fin 3)) ∨ b = {2} := by
      simpa [partialGranuleZeroTwoFin3_parts] using hb
    subst ha_eq
    rcases hb_cases with rfl | rfl
    · exact (atomicSubsethood_pos_and_lt_one_fin3_singleton i (Or.inl rfl)).1
    · exact absurd hne (by decide)
  have hposAC : ∀ a ∈ partialGranuleAFin3.parts, ∀ c ∈ discreteGranuleFin3.parts,
      (a ∩ c).Nonempty → 0 < atomicSubsethood i c a := by
    intro a ha c hc hne
    have ha_eq : a = ({0, 1} : Finset (Fin 3)) := by simpa [partialGranuleAFin3_parts] using ha
    have hc_cases : c = ({0} : Finset (Fin 3)) ∨ c = {1} ∨ c = {2} := by
      simpa [discreteGranuleFin3_parts] using hc
    subst ha_eq
    rcases hc_cases with rfl | rfl | rfl
    · exact (atomicSubsethood_pos_and_lt_one_fin3_singleton i (Or.inl rfl)).1
    · exact (atomicSubsethood_pos_and_lt_one_fin3_singleton i (Or.inr rfl)).1
    · exact absurd hne (by decide)
  have hH'B : conditionalFinenessEntropy i partialGranuleZeroTwoFin3 partialGranuleAFin3 =
      -(interProb ({0, 1} : Finset (Fin 3)) {0} *
        Real.log (atomicSubsethood i ({0} : Finset (Fin 3)) {0, 1})) := by
    rw [conditionalFinenessEntropy_def, partialGranuleAFin3_parts, partialGranuleZeroTwoFin3_parts,
      Finset.sum_singleton, Finset.sum_pair (by decide)]
    have hp2 : interProb ({0, 1} : Finset (Fin 3)) {2} = 0 :=
      interProb_eq_zero_iff.mpr (by decide)
    rw [hp2, zero_mul, add_zero]
  have hH'C : conditionalFinenessEntropy i discreteGranuleFin3 partialGranuleAFin3 =
      -(interProb ({0, 1} : Finset (Fin 3)) {0} *
          Real.log (atomicSubsethood i ({0} : Finset (Fin 3)) {0, 1}) +
        interProb ({0, 1} : Finset (Fin 3)) {1} *
          Real.log (atomicSubsethood i ({1} : Finset (Fin 3)) {0, 1})) := by
    rw [conditionalFinenessEntropy_def, partialGranuleAFin3_parts, discreteGranuleFin3_parts,
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hp2 : interProb ({0, 1} : Finset (Fin 3)) {2} = 0 :=
      interProb_eq_zero_iff.mpr (by decide)
    rw [hp2, zero_mul, add_zero]
  have hterm_neg : interProb ({0, 1} : Finset (Fin 3)) {1} *
      Real.log (atomicSubsethood i ({1} : Finset (Fin 3)) {0, 1}) < 0 := by
    have hp1 : 0 < interProb ({0, 1} : Finset (Fin 3)) {1} :=
      interProb_pos_iff.mpr (by decide)
    have hsh1 := atomicSubsethood_pos_and_lt_one_fin3_singleton i (Or.inr rfl)
    exact mul_neg_of_pos_of_neg hp1 (Real.log_neg hsh1.1 hsh1.2)
  have hH'_lt : conditionalFinenessEntropy i partialGranuleZeroTwoFin3 partialGranuleAFin3 <
      conditionalFinenessEntropy i discreteGranuleFin3 partialGranuleAFin3 := by
    rw [hH'B, hH'C]
    linarith
  have hminAB : minSuppRatio partialGranuleAFin3 partialGranuleZeroTwoFin3 = 2 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hB : partialGranuleZeroTwoFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hB, Fintype.card_fin]
    norm_num
  have hminAC : minSuppRatio partialGranuleAFin3 discreteGranuleFin3 = 2 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hC : discreteGranuleFin3.supp.card = 3 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hC, Fintype.card_fin]
    norm_num
  refine ⟨hBC, hnotSupp, hposAB, hposAC, hH'_lt, ?_⟩
  rw [conditionalGranularityEntropy_def, conditionalGranularityEntropy_def, hminAB, hminAC]
  linarith

/-- Counterexample showing why $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$ is required for
right-antitonicity `(A4)` of $H_i(A|\cdot)$ (Theorem 3.15) on partial granules: on `Fin 3`,
$A = \{\{0, 1\}\}$, $B = \{\{0\}\}$, and $C = \{\{0\}, \{2\}\}$ satisfy $B \preceq C$,
$\mathrm{supp}(C) \not\subseteq \mathrm{supp}(B)$, and $sh_i(a, b) = 1 > 0$ on every intersecting
pair (zero $\log 0$ singularities), yet
$H_i(A|B) = \frac{1}{3} \log 3 < \frac{2}{3} \log 3 = H_i(A|C)$ for all $i \in \{1, \dots, 5\}$. -/
theorem counterexample_entropy_partial_supp_A4 (i : Fin 5) :
    partialGranuleZeroFin3.IsFiner partialGranuleZeroTwoFin3 ∧
      ¬partialGranuleZeroTwoFin3.supp ⊆ partialGranuleZeroFin3.supp ∧
      (∀ a ∈ partialGranuleAFin3.parts, ∀ b ∈ partialGranuleZeroFin3.parts,
        (b ∩ a).Nonempty → 0 < atomicSubsethood i a b) ∧
      (∀ a ∈ partialGranuleAFin3.parts, ∀ c ∈ partialGranuleZeroTwoFin3.parts,
        (c ∩ a).Nonempty → 0 < atomicSubsethood i a c) ∧
      conditionalGranularityEntropy i partialGranuleAFin3 partialGranuleZeroFin3 <
        conditionalGranularityEntropy i partialGranuleAFin3 partialGranuleZeroTwoFin3 := by
  have hBC := (counterexample_partial_supp_A3' i).1
  have hnotSupp := (counterexample_partial_supp_A3' i).2.1
  have hposB : ∀ a ∈ partialGranuleAFin3.parts, ∀ b ∈ partialGranuleZeroFin3.parts,
      (b ∩ a).Nonempty → 0 < atomicSubsethood i a b := by
    intro a ha b hb _
    have ha_eq : a = ({0, 1} : Finset (Fin 3)) := by simpa [partialGranuleAFin3_parts] using ha
    have hb_eq : b = ({0} : Finset (Fin 3)) := by simpa [partialGranuleZeroFin3_parts] using hb
    subst ha_eq; subst hb_eq
    rw [(atomicSubsethood_eq_one_iff i {0, 1} {0}).mpr (by decide)]
    exact zero_lt_one
  have hposC : ∀ a ∈ partialGranuleAFin3.parts, ∀ c ∈ partialGranuleZeroTwoFin3.parts,
      (c ∩ a).Nonempty → 0 < atomicSubsethood i a c := by
    intro a ha c hc hne
    have ha_eq : a = ({0, 1} : Finset (Fin 3)) := by simpa [partialGranuleAFin3_parts] using ha
    have hc_cases : c = ({0} : Finset (Fin 3)) ∨ c = {2} := by
      simpa [partialGranuleZeroTwoFin3_parts] using hc
    subst ha_eq
    rcases hc_cases with rfl | rfl
    · rw [(atomicSubsethood_eq_one_iff i {0, 1} {0}).mpr (by decide)]
      exact zero_lt_one
    · exact absurd hne (by decide)
  have hH'B : conditionalFinenessEntropy i partialGranuleAFin3 partialGranuleZeroFin3 = 0 := by
    rw [conditionalFinenessEntropy_def, partialGranuleZeroFin3_parts, partialGranuleAFin3_parts,
      Finset.sum_singleton, Finset.sum_singleton,
      (atomicSubsethood_eq_one_iff i {0, 1} {0}).mpr (by decide), Real.log_one, mul_zero, neg_zero]
  have hH'C : conditionalFinenessEntropy i partialGranuleAFin3 partialGranuleZeroTwoFin3 = 0 := by
    rw [conditionalFinenessEntropy_def, partialGranuleZeroTwoFin3_parts, partialGranuleAFin3_parts,
      Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton,
      (atomicSubsethood_eq_one_iff i {0, 1} {0}).mpr (by decide), Real.log_one, mul_zero,
      interProb_eq_zero_iff.mpr (by decide : ({2} : Finset (Fin 3)) ∩ {0, 1} = ∅),
      zero_mul, add_zero, neg_zero]
  have hminBA : minSuppRatio partialGranuleZeroFin3 partialGranuleAFin3 = 1 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hB : partialGranuleZeroFin3.supp.card = 1 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hB, Fintype.card_fin]
    norm_num
  have hminCA : minSuppRatio partialGranuleZeroTwoFin3 partialGranuleAFin3 = 2 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hC : partialGranuleZeroTwoFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hC, Fintype.card_fin]
    norm_num
  have hlog_pos : 0 < Real.log (Fintype.card (Fin 3) : ℝ) := by
    rw [Fintype.card_fin]
    exact Real.log_pos (by norm_num)
  refine ⟨hBC, hnotSupp, hposB, hposC, ?_⟩
  rw [conditionalGranularityEntropy_def, conditionalGranularityEntropy_def,
    hminBA, hminCA, hH'B, hH'C]
  nlinarith

/-- Partial granule `{{0}, {1}}` on `Fin 5` for the strict-subset Lemma 3.14 counterexample. -/
def partialGranule01Fin5 : EquivGranule (Fin 5) where
  parts := {{0}, {1}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton.mp ha]
      exact ⟨1, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb _
    change Disjoint a b
    revert a b
    decide

/-- Partial granule `{{0, 1, 2}}` on `Fin 5` for the strict-subset Lemma 3.14 counterexample. -/
def partialGranule012Fin5 : EquivGranule (Fin 5) where
  parts := {{0, 1, 2}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨0, by decide⟩
  pairwiseDisjoint := by simp [Set.PairwiseDisjoint, Set.Pairwise]

/-- Partial granule `{{2, 3}}` on `Fin 5` for the strict-subset Lemma 3.14 counterexample. -/
def partialGranule23Fin5 : EquivGranule (Fin 5) where
  parts := {{2, 3}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨2, by decide⟩
  pairwiseDisjoint := by simp [Set.PairwiseDisjoint, Set.Pairwise]

/-- Literal two-block merge counterexample for Lemma 3.14 when $b_l \cup b_{l+1} \subsetneq c_l$
($\mathrm{supp}(C) \not\subseteq \mathrm{supp}(B)$), holding for all $i \in \{1, \dots, 5\}$ with
zero $\log 0$ singularities:
1. On `Fin 3`, $B = \{\{0\}, \{1\}\}$, $C = \{\{0, 1, 2\}\}$, and $A = \{X\}$ satisfy
   `IsTwoBlockMerge B C {0} {1} Finset.univ` yet $H_i(A|B) < H_i(A|C)$.
2. On `Fin 5`, $B = \{\{0\}, \{1\}\}$, $C = \{\{0, 1, 2\}\}$, and $A = \{\{2, 3\}\}$ satisfy
   `IsTwoBlockMerge B C {0} {1} {0, 1, 2}` and $0 < sh_i(\{0, 1, 2\}, \{2, 3\}) < 1$, yet
   $H'_i(B|A) = 0 < H'_i(C|A)$ and $H_i(C|A) < H_i(B|A)$. -/
theorem counterexample_lem3_14_strict_subset (i : Fin 5) :
    (IsTwoBlockMerge partialGranuleZeroOneFin3 EquivGranule.univ {0} {1} Finset.univ ∧
      conditionalGranularityEntropy i EquivGranule.univ partialGranuleZeroOneFin3 <
        conditionalGranularityEntropy i (EquivGranule.univ (X := Fin 3)) EquivGranule.univ) ∧
    (IsTwoBlockMerge partialGranule01Fin5 partialGranule012Fin5 {0} {1} {0, 1, 2} ∧
      0 < atomicSubsethood i ({0, 1, 2} : Finset (Fin 5)) {2, 3} ∧
      conditionalFinenessEntropy i partialGranule01Fin5 partialGranule23Fin5 <
        conditionalFinenessEntropy i partialGranule012Fin5 partialGranule23Fin5 ∧
      conditionalGranularityEntropy i partialGranule012Fin5 partialGranule23Fin5 <
        conditionalGranularityEntropy i partialGranule01Fin5 partialGranule23Fin5) := by
  have hm3 : IsTwoBlockMerge partialGranuleZeroOneFin3 EquivGranule.univ {0} {1} Finset.univ := by
    refine ⟨by simp [partialGranuleZeroOneFin3_parts], by simp [partialGranuleZeroOneFin3_parts],
      by decide, by simp [EquivGranule.univ_parts], Finset.subset_univ _, ?_⟩
    intro b hb hb0 hb1
    have hb_cases : b = ({0} : Finset (Fin 3)) ∨ b = {1} := by
      simpa [partialGranuleZeroOneFin3_parts] using hb
    rcases hb_cases with rfl | rfl
    · exact (hb0 rfl).elim
    · exact (hb1 rfl).elim
  have hRight :
      conditionalGranularityEntropy i EquivGranule.univ partialGranuleZeroOneFin3 <
        conditionalGranularityEntropy i (EquivGranule.univ (X := Fin 3)) EquivGranule.univ := by
    have hH'B : conditionalFinenessEntropy i EquivGranule.univ partialGranuleZeroOneFin3 = 0 :=
      conditionalFinenessEntropy_eq_zero_of_isFiner i (EquivGranule.isFiner_univ _)
    have hH'C : conditionalFinenessEntropy i (EquivGranule.univ (X := Fin 3)) EquivGranule.univ =
        0 := conditionalFinenessEntropy_eq_zero_of_isFiner i (EquivGranule.IsFiner.refl _)
    have hminB : minSuppRatio partialGranuleZeroOneFin3 EquivGranule.univ = 2 / 3 := by
      rw [minSuppRatio_def]
      have hB : partialGranuleZeroOneFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
      have hU : (EquivGranule.univ (X := Fin 3)).supp.card = 3 := by
        rw [EquivGranule.univ_supp, Finset.card_univ, Fintype.card_fin]
      rw [hB, hU, Fintype.card_fin]
      norm_num
    have hminC : minSuppRatio (EquivGranule.univ (X := Fin 3)) EquivGranule.univ = 1 :=
      minSuppRatio_eq_one_of_isQuotient EquivGranule.univ_isQuotient EquivGranule.univ_isQuotient
    have hlog_pos : 0 < Real.log (Fintype.card (Fin 3) : ℝ) := by
      rw [Fintype.card_fin]
      exact Real.log_pos (by norm_num)
    rw [conditionalGranularityEntropy_def, conditionalGranularityEntropy_def,
      hminB, hminC, hH'B, hH'C]
    nlinarith
  have hm5 : IsTwoBlockMerge partialGranule01Fin5 partialGranule012Fin5 {0} {1} {0, 1, 2} := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro b hb hb0 hb1
    revert b
    decide
  have hsh_pos : 0 < atomicSubsethood i ({0, 1, 2} : Finset (Fin 5)) {2, 3} := by
    fin_cases i
    · exact sh1_pos_of_inter_nonempty (by decide)
    · exact sh2_pos_of_inter_nonempty (by decide)
    · exact sh3_pos_of_inter_nonempty (by decide)
    · exact sh4_pos_of_ne_univ (by decide)
    · exact sh5_pos_of_inter_compl_nonempty (by decide)
  have hsh_lt1 : atomicSubsethood i ({0, 1, 2} : Finset (Fin 5)) {2, 3} < 1 := by
    refine lt_of_le_of_ne (atomicSubsethood_le_one i _ _) fun hEq ↦ ?_
    have hsub := (atomicSubsethood_eq_one_iff i ({0, 1, 2} : Finset (Fin 5)) {2, 3}).mp hEq
    revert hsub
    decide
  have hH'B5 : conditionalFinenessEntropy i partialGranule01Fin5 partialGranule23Fin5 = 0 := by
    rw [conditionalFinenessEntropy_def]
    have hA : partialGranule23Fin5.parts = {{2, 3}} := rfl
    have hB : partialGranule01Fin5.parts = {{0}, {1}} := rfl
    rw [hA, hB, Finset.sum_singleton, Finset.sum_pair (by decide),
      interProb_eq_zero_iff.mpr (by decide : ({2, 3} : Finset (Fin 5)) ∩ {0} = ∅),
      interProb_eq_zero_iff.mpr (by decide : ({2, 3} : Finset (Fin 5)) ∩ {1} = ∅)]
    norm_num
  have hH'C5_pos :
      0 < conditionalFinenessEntropy i partialGranule012Fin5 partialGranule23Fin5 := by
    rw [conditionalFinenessEntropy_def]
    have hA : partialGranule23Fin5.parts = {{2, 3}} := rfl
    have hC : partialGranule012Fin5.parts = {{0, 1, 2}} := rfl
    rw [hA, hC, Finset.sum_singleton, Finset.sum_singleton]
    have hp : 0 < interProb ({2, 3} : Finset (Fin 5)) {0, 1, 2} :=
      interProb_pos_iff.mpr (by decide)
    have hneg : interProb ({2, 3} : Finset (Fin 5)) {0, 1, 2} *
        Real.log (atomicSubsethood i ({0, 1, 2} : Finset (Fin 5)) {2, 3}) < 0 :=
      mul_neg_of_pos_of_neg hp (Real.log_neg hsh_pos hsh_lt1)
    linarith
  have hmin5B : minSuppRatio partialGranule23Fin5 partialGranule01Fin5 = 2 / 5 := by
    rw [minSuppRatio_def]
    have hA : partialGranule23Fin5.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hB : partialGranule01Fin5.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hB, Fintype.card_fin]
    norm_num
  have hmin5C : minSuppRatio partialGranule23Fin5 partialGranule012Fin5 = 2 / 5 := by
    rw [minSuppRatio_def]
    have hA : partialGranule23Fin5.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hC : partialGranule012Fin5.supp.card = 3 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hC, Fintype.card_fin]
    norm_num
  refine ⟨⟨hm3, hRight⟩, ⟨hm5, hsh_pos, hH'B5.symm ▸ hH'C5_pos, ?_⟩⟩
  rw [conditionalGranularityEntropy_def, conditionalGranularityEntropy_def,
    hmin5B, hmin5C, hH'B5]
  linarith

/-! ### Joint Intended-Domain Non-Vacuity Verification -/

/-- Joint intended-domain non-vacuity theorem on `Fin 5`: witnesses three distinct quotient
equivalence granules `granuleBFin5 ≺ granuleCFin5 ≺ EquivGranule.univ` on $X = \mathrm{Fin}\ 5$
together with `granuleAFin5` on which the coarse-fine order, conditional granularity $G_i$,
conditional fineness $F_i$, conditional fineness entropy $H'_i$, and conditional granularity
entropy $H_i$ simultaneously satisfy their non-degenerate strict bounds, coarse-fine determination
characterizations, and coarse-fine monotonicity inequalities. -/
theorem intended_domain_nonvacuity (i : Fin 5) (hi : i.val < 3) :
    granuleAFin5.IsQuotient ∧
      granuleBFin5.IsQuotient ∧
      granuleCFin5.IsQuotient ∧
      granuleBFin5.IsStrictlyFiner granuleCFin5 ∧
      ¬granuleCFin5.IsFiner granuleBFin5 ∧
      conditionalGranularity i granuleCFin5 granuleBFin5 = 1 ∧
      conditionalFineness i granuleCFin5 granuleBFin5 = 0 ∧
      conditionalGranularity i granuleBFin5 granuleCFin5 < 1 ∧
      0 < conditionalFineness i granuleBFin5 granuleCFin5 ∧
      conditionalFinenessEntropy i granuleCFin5 granuleBFin5 = 0 ∧
      conditionalGranularityEntropy i granuleCFin5 granuleBFin5 =
        Real.log (Fintype.card (Fin 5) : ℝ) ∧
      0 < conditionalFinenessEntropy i granuleBFin5 granuleCFin5 ∧
      conditionalGranularity i granuleBFin5 granuleAFin5 ≤
        conditionalGranularity i granuleCFin5 granuleAFin5 ∧
      conditionalFinenessEntropy i granuleCFin5 granuleAFin5 ≤
        conditionalFinenessEntropy i granuleBFin5 granuleAFin5 ∧
      conditionalGranularityEntropy i granuleBFin5 granuleAFin5 ≤
        conditionalGranularityEntropy i granuleCFin5 granuleAFin5 := by
  have hBC : granuleBFin5.IsFiner granuleCFin5 :=
    granuleBFin5_isTwoBlockMerge_granuleCFin5.isFiner
  have hnotCB : ¬granuleCFin5.IsFiner granuleBFin5 := by
    intro hCB
    have heq : granuleBFin5 = granuleCFin5 := hBC.antisymm hCB
    have hcard := congrArg (fun G : EquivGranule (Fin 5) ↦ G.parts.card) heq
    revert hcard
    decide
  have hstrict : granuleBFin5.IsStrictlyFiner granuleCFin5 :=
    ⟨hBC, hnotCB⟩
  have hG_CB_lt : conditionalGranularity i granuleBFin5 granuleCFin5 < 1 := by
    have hle := (conditionalGranularity_bounds i granuleBFin5 granuleCFin5).2
    refine lt_of_le_of_ne hle fun hEq ↦ hnotCB ?_
    exact (isFiner_iff_conditionalGranularity_eq_one_of_isQuotient i
      granuleCFin5_isQuotient granuleBFin5_isQuotient).mpr hEq
  have hF_CB_pos : 0 < conditionalFineness i granuleBFin5 granuleCFin5 := by
    rw [conditionalFineness_def,
      minSuppRatio_eq_one_of_isQuotient granuleCFin5_isQuotient granuleBFin5_isQuotient]
    linarith
  have hH'_CB_pos : 0 < conditionalFinenessEntropy i granuleBFin5 granuleCFin5 := by
    have hle := conditionalFinenessEntropy_nonneg_of_lt_three hi granuleBFin5 granuleCFin5
    refine lt_of_le_of_ne hle fun hEq ↦ hnotCB ?_
    exact (isFiner_iff_conditionalFinenessEntropy_eq_zero_of_isQuotient hi
      granuleCFin5_isQuotient granuleBFin5_isQuotient).mpr hEq.symm
  have hsupp_CB : granuleCFin5.supp ⊆ granuleBFin5.supp := by
    rw [granuleCFin5_isQuotient, granuleBFin5_isQuotient]
  have hi4 : i.val < 4 := Nat.lt_trans hi (by decide)
  refine ⟨granuleAFin5_isQuotient, granuleBFin5_isQuotient, granuleCFin5_isQuotient,
    hstrict, hnotCB,
    (isFiner_iff_conditionalGranularity_eq_one_of_isQuotient i
      granuleBFin5_isQuotient granuleCFin5_isQuotient).mp hBC,
    (isFiner_iff_conditionalFineness_eq_zero_of_isQuotient i
      granuleBFin5_isQuotient granuleCFin5_isQuotient).mp hBC,
    hG_CB_lt, hF_CB_pos,
    (isFiner_iff_conditionalFinenessEntropy_eq_zero_of_isQuotient hi
      granuleBFin5_isQuotient granuleCFin5_isQuotient).mp hBC,
    (isFiner_iff_conditionalGranularityEntropy_eq_of_isQuotient hi
      granuleBFin5_isQuotient granuleCFin5_isQuotient).mp hBC,
    hH'_CB_pos,
    conditionalGranularity_mono_left_of_lt_four hi4 granuleAFin5 hBC,
    conditionalFinenessEntropy_anti_left_of_lt_three hi granuleAFin5 hBC hsupp_CB,
    conditionalGranularityEntropy_mono_left_of_lt_three hi granuleAFin5 hBC hsupp_CB⟩

end Papers.arxiv_2309_02662
