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

public import Papers.arxiv_2309_02662.AtomicSubsethood
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subsethood Measures of Two Equivalence Granules (`Papers.arxiv_2309_02662.SubsethoodMeasures`)

Formalizes Subsection III-B (Part 1) and Appendix A of Zhao and Yao,
*Subsethood Measures of Spatial Granules* (`arXiv:2309.02662v1`):

- **Normalized conditional granularity and conditional fineness axioms** (`GranuleAxiomA1`,
  `GranuleAxiomA2`, `IsNormalizedConditionalGranularity`, `GranuleAxiomA1'`, `GranuleAxiomA2'`,
  `IsNormalizedConditionalFineness`): Definition 3.4.
- **Monotonically increasing and decreasing granule subsethood axioms**
  (`GranuleAxiomA3`–`GranuleAxiomA12`, `IsMonotoneIncreasingGranuleSubsethood`,
  `GranuleAxiomA3'`–`GranuleAxiomA12'`, `IsMonotoneDecreasingGranuleSubsethood`): Definition 3.5,
  implications among the twelve axioms (`GranuleAxiomA5.imp_A9`–`GranuleAxiomA8.imp_A12`), and
  independence witnesses (`not_granuleAxiomA3_imp_A4`, `not_granuleAxiomA4_imp_A3`).
- **Meet probability distribution $P_{A \wedge B}$ and sum bound** (`interProb`,
  `sum_interProb_le_minSuppRatio`): Equation (3) and Theorem 3.1.
- **Conditional granularity $G_i(B|A)$ and conditional fineness $F_i(B|A)$**
  (`conditionalGranularity`, `supsethoodExpectation`, `conditionalFineness`, `granularity`,
  `fineness`): Definition 3.6 and Definition 3.7, together with the Miao–Fan/Yao–Zhao interaction
  granularity identification `granularity_eq_sum_sq_of_lt_three`.
- **Boundary, range, unconditional-reduction, independence, and coarse-fine determination
  theorems**: Theorems 3.2–3.6 and Corollary 1.

## Main declarations

- `Papers.arxiv_2309_02662.minSuppRatio`: the ratio $m / n = \min(|A|, |B|) / |X|$.
- `Papers.arxiv_2309_02662.interProb`: $p(a_i \cap b_j) = |a_i \cap b_j| / |X|$.
- `Papers.arxiv_2309_02662.sum_interProb_le_minSuppRatio`: Theorem 3.1
  ($\sum_{i, j} p(a_i \cap b_j) \le m / n$).
- `Papers.arxiv_2309_02662.conditionalGranularity`, `conditionalFineness`: $G_i(B|A)$
  (Definition 3.6) and $F_i(B|A) = m / n - G_i(B|A)$ (Definition 3.7).
- `Papers.arxiv_2309_02662.conditionalGranularity_eq_zero_iff_of_lt_three`,
  `conditionalFineness_eq_minSuppRatio_iff_of_lt_three`: Theorem 3.2.
- `Papers.arxiv_2309_02662.conditionalGranularity_bounds`, `conditionalFineness_bounds`:
  Theorem 3.3 ($0 \le G_i(B|A) \le 1$ and $0 \le F_i(B|A) \le 1$).
- `Papers.arxiv_2309_02662.conditionalGranularity_univ_right`,
  `conditionalFineness_univ_right`, `granularity_eq_sum_sq_of_lt_three`: Theorem 3.4
  ($G_i(A|\{X\}) = G_i(A)$ and $F_i(A|\{X\}) = F_i(A)$).
- `Papers.arxiv_2309_02662.EquivGranule.AreIndependent`,
  `areIndependent_iff_conditionalGranularity_eq_zero_of_lt_four`,
  `areIndependent_iff_conditionalGranularity_eq_zero_of_isQuotient`: Definition 3.8 and Theorem 3.5.
- `Papers.arxiv_2309_02662.isFiner_iff_conditionalGranularity_eq_supp_div`,
  `isFiner_iff_conditionalGranularity_eq_minSuppRatio`,
  `isFiner_iff_conditionalFineness_eq_zero`,
  `isFiner_iff_conditionalGranularity_eq_one_of_isQuotient`: Theorem 3.6 and Corollary 1.

## Source correspondence

- `Subsethood_Measures_of_Spatial_Granules.tex`
  (`arXiv:2309.02662v1`):
  Subsection III-B (lines 212–389), `\label{def_subsethood-granules}` (Definition 3.4),
  Definition 3.5 (lines 236–275), `\label{prob-distribution}` and Theorem 3.1 (lines 277–301),
  `\label{def_conditional-granularity-subsethood}` (Definition 3.6),
  `\label{def_conditional-fineness-subsethood}` (Definition 3.7),
  Theorems 3.2–3.4 (lines 330–352), Definition 3.8 and `\label{thm_independent}` (Theorem 3.5),
  `\label{thm_axiom1}` (Theorem 3.6), `\label{corollory_axiom1}` (Corollary 1), and
  Appendix `\label{appendix:axiom1}` (lines 569–597).

## Formalization Notes

See `README.md#formalization-notes` Items 2–5 for the prose claims on lines 252 and 275
(`not_granuleAxiomA3_imp_A4`, `not_granuleAxiomA4_imp_A3`, `GranuleAxiomA5.imp_A9`–`A8.imp_A12`),
and the boundary and partial-granule discrepancies in Theorems 3.2, 3.5, and 3.6 (with compiling
counterexamples in `Papers/arxiv_2309_02662/GranuleMonotonicity.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2309_02662

open Finset

variable {X : Type*}

/-! ### Definitions 3.4 & 3.5: Axioms for Conditional Granularity and Conditional Fineness -/

/-- The normalized support ratio $\frac{m}{n} = \frac{\min(|A|, |B|)}{|X|}$ of two equivalence
granules $A$ and $B$ on $X$. -/
noncomputable def minSuppRatio [Fintype X] (A B : EquivGranule X) : ℝ :=
  ((min A.supp.card B.supp.card : ℕ) : ℝ) / (Fintype.card X : ℝ)

lemma minSuppRatio_def [Fintype X] (A B : EquivGranule X) :
    minSuppRatio A B = ((min A.supp.card B.supp.card : ℕ) : ℝ) / (Fintype.card X : ℝ) := rfl

lemma minSuppRatio_comm [Fintype X] (A B : EquivGranule X) :
    minSuppRatio A B = minSuppRatio B A := by
  simp [minSuppRatio, Nat.min_comm]

lemma minSuppRatio_nonneg [Fintype X] (A B : EquivGranule X) :
    0 ≤ minSuppRatio A B := by
  unfold minSuppRatio
  positivity

lemma minSuppRatio_le_one [Fintype X] (A B : EquivGranule X) :
    minSuppRatio A B ≤ 1 := by
  unfold minSuppRatio
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr ((Nat.min_le_left _ _).trans (Finset.card_le_univ _))

lemma minSuppRatio_eq_supp_div_of_le [Fintype X] {A B : EquivGranule X}
    (h : A.supp.card ≤ B.supp.card) :
    minSuppRatio A B = (A.supp.card : ℝ) / (Fintype.card X : ℝ) := by
  simp [minSuppRatio, Nat.min_eq_left h]

lemma minSuppRatio_eq_supp_div_of_isFiner [Fintype X] {A B : EquivGranule X}
    (h : A.IsFiner B) :
    minSuppRatio A B = (A.supp.card : ℝ) / (Fintype.card X : ℝ) :=
  minSuppRatio_eq_supp_div_of_le h.card_supp_le

lemma minSuppRatio_eq_one_of_isQuotient [Fintype X] [Nonempty X] {A B : EquivGranule X}
    (hA : A.IsQuotient) (hB : B.IsQuotient) :
    minSuppRatio A B = 1 := by
  unfold minSuppRatio
  rw [hA.card_supp, hB.card_supp, min_self, div_self]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Axiom (A1) for equivalence granules: $sh(B, A) = \frac{m}{n} \iff B \succeq A$. -/
def GranuleAxiomA1 [Fintype X] (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B : EquivGranule X, sh B A = minSuppRatio A B ↔ A.IsFiner B

/-- Axiom (A2) for equivalence granules: $sh(B, A) = 0 \iff A \wedge B = \emptyset$. -/
def GranuleAxiomA2 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B : EquivGranule X, sh B A = 0 ↔ A.meet B = EquivGranule.empty

/-- A function $sh(B, A) \to [0, 1]$ is a normalized measure of conditional granularity or
subsethood if it satisfies (A1) and (A2). -/
def IsNormalizedConditionalGranularity [Fintype X]
    (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  (∀ A B : EquivGranule X, 0 ≤ sh B A ∧ sh B A ≤ 1) ∧
    GranuleAxiomA1 sh ∧ GranuleAxiomA2 sh

/-- Axiom (A1$'$) for equivalence granules: $sh(B, A) = 0 \iff B \succeq A$. -/
def GranuleAxiomA1' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B : EquivGranule X, sh B A = 0 ↔ A.IsFiner B

/-- Axiom (A2$'$) for equivalence granules: $sh(B, A) = \frac{m}{n} \iff A \wedge B = \emptyset$. -/
def GranuleAxiomA2' [Fintype X] (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B : EquivGranule X, sh B A = minSuppRatio A B ↔ A.meet B = EquivGranule.empty

/-- A function $sh(B, A) \to [0, 1]$ is a normalized measure of conditional fineness or subsethood
if it satisfies (A1$'$) and (A2$'$). -/
def IsNormalizedConditionalFineness [Fintype X]
    (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  (∀ A B : EquivGranule X, 0 ≤ sh B A ∧ sh B A ≤ 1) ∧
    GranuleAxiomA1' sh ∧ GranuleAxiomA2' sh

/-- Axiom (A3) for equivalence granules: $C \succeq B \implies sh(B, A) \le sh(C, A)$. -/
def GranuleAxiomA3 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → sh B A ≤ sh C A

/-- Axiom (A4) for equivalence granules: $C \succeq B \implies sh(A, C) \le sh(A, B)$. -/
def GranuleAxiomA4 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → sh A C ≤ sh A B

/-- A measure $sh$ on equivalence granules is monotonically increasing if it satisfies (A3) and
(A4). -/
def IsMonotoneIncreasingGranuleSubsethood (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  GranuleAxiomA3 sh ∧ GranuleAxiomA4 sh

/-- Axiom (A3$'$) for equivalence granules: $C \succeq B \implies sh(C, A) \le sh(B, A)$. -/
def GranuleAxiomA3' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → sh C A ≤ sh B A

/-- Axiom (A4$'$) for equivalence granules: $C \succeq B \implies sh(A, B) \le sh(A, C)$. -/
def GranuleAxiomA4' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → sh A B ≤ sh A C

/-- A measure $sh$ on equivalence granules is monotonically decreasing if it satisfies (A3$'$) and
(A4$'$). -/
def IsMonotoneDecreasingGranuleSubsethood (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  GranuleAxiomA3' sh ∧ GranuleAxiomA4' sh

/-- Axiom (A5): $C \succeq B \wedge (B \wedge A = C \wedge A) \implies sh(B, A) \le sh(C, A)$. -/
def GranuleAxiomA5 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.meet A = C.meet A → sh B A ≤ sh C A

/-- Axiom (A6): $C \succeq B \wedge (B \wedge A = C \wedge A) \implies sh(A, C) \le sh(A, B)$. -/
def GranuleAxiomA6 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.meet A = C.meet A → sh A C ≤ sh A B

/-- Axiom (A7): $C \succeq B \wedge (B \vee_t A = C \vee_t A) \implies sh(B, A) \le sh(C, A)$. -/
def GranuleAxiomA7 [Fintype X] (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.quotientJoin A = C.quotientJoin A → sh B A ≤ sh C A

/-- Axiom (A8): $C \succeq B \wedge (B \vee_t A = C \vee_t A) \implies sh(A, C) \le sh(A, B)$. -/
def GranuleAxiomA8 [Fintype X] (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.quotientJoin A = C.quotientJoin A → sh A C ≤ sh A B

/-- Axiom (A9): $C \succeq B \succeq A \implies sh(B, A) \le sh(C, A)$. -/
def GranuleAxiomA9 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, A.IsFiner B → B.IsFiner C → sh B A ≤ sh C A

/-- Axiom (A10): $C \succeq B \succeq A \implies sh(A, C) \le sh(A, B)$. -/
def GranuleAxiomA10 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, A.IsFiner B → B.IsFiner C → sh A C ≤ sh A B

/-- Axiom (A11): $A \succeq C \succeq B \implies sh(B, A) \le sh(C, A)$. -/
def GranuleAxiomA11 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → C.IsFiner A → sh B A ≤ sh C A

/-- Axiom (A12): $A \succeq C \succeq B \implies sh(A, C) \le sh(A, B)$. -/
def GranuleAxiomA12 (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → C.IsFiner A → sh A C ≤ sh A B

/-- Axiom (A5$'$): $C \succeq B \wedge (B \wedge A = C \wedge A) \implies sh(C, A) \le sh(B, A)$. -/
def GranuleAxiomA5' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.meet A = C.meet A → sh C A ≤ sh B A

/-- Axiom (A6$'$): $C \succeq B \wedge (B \wedge A = C \wedge A) \implies sh(A, B) \le sh(A, C)$. -/
def GranuleAxiomA6' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.meet A = C.meet A → sh A B ≤ sh A C

/-- Axiom (A7$'$):
$C \succeq B \wedge (B \vee_t A = C \vee_t A) \implies sh(C, A) \le sh(B, A)$. -/
def GranuleAxiomA7' [Fintype X] (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.quotientJoin A = C.quotientJoin A → sh C A ≤ sh B A

/-- Axiom (A8$'$):
$C \succeq B \wedge (B \vee_t A = C \vee_t A) \implies sh(A, B) \le sh(A, C)$. -/
def GranuleAxiomA8' [Fintype X] (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → B.quotientJoin A = C.quotientJoin A → sh A B ≤ sh A C

/-- Axiom (A9$'$): $C \succeq B \succeq A \implies sh(C, A) \le sh(B, A)$. -/
def GranuleAxiomA9' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, A.IsFiner B → B.IsFiner C → sh C A ≤ sh B A

/-- Axiom (A10$'$): $C \succeq B \succeq A \implies sh(A, B) \le sh(A, C)$. -/
def GranuleAxiomA10' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, A.IsFiner B → B.IsFiner C → sh A B ≤ sh A C

/-- Axiom (A11$'$): $A \succeq C \succeq B \implies sh(C, A) \le sh(B, A)$. -/
def GranuleAxiomA11' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → C.IsFiner A → sh C A ≤ sh B A

/-- Axiom (A12$'$): $A \succeq C \succeq B \implies sh(A, B) \le sh(A, C)$. -/
def GranuleAxiomA12' (sh : EquivGranule X → EquivGranule X → ℝ) : Prop :=
  ∀ A B C : EquivGranule X, B.IsFiner C → C.IsFiner A → sh A B ≤ sh A C

theorem GranuleAxiomA3.imp_A5_A7_A9_A11 [Fintype X] {sh : EquivGranule X → EquivGranule X → ℝ}
    (h : GranuleAxiomA3 sh) :
    GranuleAxiomA5 sh ∧ GranuleAxiomA7 sh ∧ GranuleAxiomA9 sh ∧ GranuleAxiomA11 sh :=
  ⟨fun A B C hBC _ ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC,
   fun A B C _ hBC ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC⟩

theorem GranuleAxiomA4.imp_A6_A8_A10_A12 [Fintype X] {sh : EquivGranule X → EquivGranule X → ℝ}
    (h : GranuleAxiomA4 sh) :
    GranuleAxiomA6 sh ∧ GranuleAxiomA8 sh ∧ GranuleAxiomA10 sh ∧ GranuleAxiomA12 sh :=
  ⟨fun A B C hBC _ ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC,
   fun A B C _ hBC ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC⟩

theorem GranuleAxiomA3'.imp_A5'_A7'_A9'_A11' [Fintype X]
    {sh : EquivGranule X → EquivGranule X → ℝ} (h : GranuleAxiomA3' sh) :
    GranuleAxiomA5' sh ∧ GranuleAxiomA7' sh ∧ GranuleAxiomA9' sh ∧ GranuleAxiomA11' sh :=
  ⟨fun A B C hBC _ ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC,
   fun A B C _ hBC ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC⟩

theorem GranuleAxiomA4'.imp_A6'_A8'_A10'_A12' [Fintype X]
    {sh : EquivGranule X → EquivGranule X → ℝ} (h : GranuleAxiomA4' sh) :
    GranuleAxiomA6' sh ∧ GranuleAxiomA8' sh ∧ GranuleAxiomA10' sh ∧ GranuleAxiomA12' sh :=
  ⟨fun A B C hBC _ ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC,
   fun A B C _ hBC ↦ h A B C hBC,
   fun A B C hBC _ ↦ h A B C hBC⟩

/-- Axioms (A9)–(A12) are special cases of (A5)–(A8) respectively (correcting the reversed
phrasing on line 275 of `arXiv:2309.02662v1`). -/
theorem GranuleAxiomA5.imp_A9 {sh : EquivGranule X → EquivGranule X → ℝ} (h : GranuleAxiomA5 sh) :
    GranuleAxiomA9 sh := fun A B C hAB hBC ↦
  h A B C hBC (by
    have hBA : B.meet A = A := EquivGranule.IsFiner.antisymm (EquivGranule.meet_isFiner_right B A)
      (EquivGranule.isFiner_meet_iff.mpr ⟨hAB, EquivGranule.IsFiner.refl A⟩)
    have hCA : C.meet A = A := EquivGranule.IsFiner.antisymm (EquivGranule.meet_isFiner_right C A)
      (EquivGranule.isFiner_meet_iff.mpr ⟨hAB.trans hBC, EquivGranule.IsFiner.refl A⟩)
    rw [hBA, hCA])

theorem GranuleAxiomA6.imp_A10 {sh : EquivGranule X → EquivGranule X → ℝ} (h : GranuleAxiomA6 sh) :
    GranuleAxiomA10 sh := fun A B C hAB hBC ↦
  h A B C hBC (by
    have hBA : B.meet A = A := EquivGranule.IsFiner.antisymm (EquivGranule.meet_isFiner_right B A)
      (EquivGranule.isFiner_meet_iff.mpr ⟨hAB, EquivGranule.IsFiner.refl A⟩)
    have hCA : C.meet A = A := EquivGranule.IsFiner.antisymm (EquivGranule.meet_isFiner_right C A)
      (EquivGranule.isFiner_meet_iff.mpr ⟨hAB.trans hBC, EquivGranule.IsFiner.refl A⟩)
    rw [hBA, hCA])

theorem GranuleAxiomA7.imp_A11 [Fintype X] {sh : EquivGranule X → EquivGranule X → ℝ}
    (h : GranuleAxiomA7 sh) : GranuleAxiomA11 sh := fun A B C hBC hCA ↦
  h A B C hBC (by
    have hBA : B.quotientJoin A = A := EquivGranule.IsFiner.antisymm
      (EquivGranule.quotientJoin_isFiner_iff.mpr ⟨hBC.trans hCA, EquivGranule.IsFiner.refl A⟩)
      (EquivGranule.isFiner_quotientJoin_right B A)
    have hCA' : C.quotientJoin A = A := EquivGranule.IsFiner.antisymm
      (EquivGranule.quotientJoin_isFiner_iff.mpr ⟨hCA, EquivGranule.IsFiner.refl A⟩)
      (EquivGranule.isFiner_quotientJoin_right C A)
    rw [hBA, hCA'])

theorem GranuleAxiomA8.imp_A12 [Fintype X] {sh : EquivGranule X → EquivGranule X → ℝ}
    (h : GranuleAxiomA8 sh) : GranuleAxiomA12 sh := fun A B C hBC hCA ↦
  h A B C hBC (by
    have hBA : B.quotientJoin A = A := EquivGranule.IsFiner.antisymm
      (EquivGranule.quotientJoin_isFiner_iff.mpr ⟨hBC.trans hCA, EquivGranule.IsFiner.refl A⟩)
      (EquivGranule.isFiner_quotientJoin_right B A)
    have hCA' : C.quotientJoin A = A := EquivGranule.IsFiner.antisymm
      (EquivGranule.quotientJoin_isFiner_iff.mpr ⟨hCA, EquivGranule.IsFiner.refl A⟩)
      (EquivGranule.isFiner_quotientJoin_right C A)
    rw [hBA, hCA'])

/-- Counterexample refuting the prose claim `(A3) ⇒ (A4)` for equivalence granules on line 252
of `arXiv:2309.02662v1`: the measure $sh(B, A) = \frac{|B| + |A|}{2|X|}$ satisfies `(A3)` on
`EquivGranule (Fin 2)` (with values in $[0, 1]$) yet fails `(A4)`. -/
theorem not_granuleAxiomA3_imp_A4 :
    ∃ sh : EquivGranule (Fin 2) → EquivGranule (Fin 2) → ℝ,
      (∀ A B, 0 ≤ sh B A ∧ sh B A ≤ 1) ∧ GranuleAxiomA3 sh ∧ ¬GranuleAxiomA4 sh := by
  let sh : EquivGranule (Fin 2) → EquivGranule (Fin 2) → ℝ :=
    fun B A ↦ ((B.supp.card : ℝ) + (A.supp.card : ℝ)) / 4
  refine ⟨sh, ?_, ?_, ?_⟩
  · intro A B
    have hB : (B.supp.card : ℝ) ≤ 2 := Nat.cast_le.mpr (Finset.card_le_univ B.supp)
    have hA : (A.supp.card : ℝ) ≤ 2 := Nat.cast_le.mpr (Finset.card_le_univ A.supp)
    constructor
    · unfold sh; positivity
    · unfold sh; linarith
  · intro A B C hBC
    have hle : (B.supp.card : ℝ) ≤ (C.supp.card : ℝ) := Nat.cast_le.mpr hBC.card_supp_le
    unfold sh
    linarith
  · intro hA4
    have hle := hA4 EquivGranule.empty EquivGranule.empty EquivGranule.univ
      (EquivGranule.empty_isFiner _)
    unfold sh at hle
    simp only [EquivGranule.empty_supp, EquivGranule.univ_supp, Finset.card_empty,
      Finset.card_univ, Fintype.card_fin] at hle
    norm_num at hle

/-- Counterexample refuting the prose claim `(A4) ⇒ (A3)` for equivalence granules on line 252
of `arXiv:2309.02662v1`: the measure $sh(B, A) = 1 - \frac{|B| + |A|}{2|X|}$ satisfies `(A4)` on
`EquivGranule (Fin 2)` (with values in $[0, 1]$) yet fails `(A3)`. -/
theorem not_granuleAxiomA4_imp_A3 :
    ∃ sh : EquivGranule (Fin 2) → EquivGranule (Fin 2) → ℝ,
      (∀ A B, 0 ≤ sh B A ∧ sh B A ≤ 1) ∧ GranuleAxiomA4 sh ∧ ¬GranuleAxiomA3 sh := by
  let sh : EquivGranule (Fin 2) → EquivGranule (Fin 2) → ℝ :=
    fun B A ↦ 1 - ((B.supp.card : ℝ) + (A.supp.card : ℝ)) / 4
  refine ⟨sh, ?_, ?_, ?_⟩
  · intro A B
    have hB : (B.supp.card : ℝ) ≤ 2 := Nat.cast_le.mpr (Finset.card_le_univ B.supp)
    have hA : (A.supp.card : ℝ) ≤ 2 := Nat.cast_le.mpr (Finset.card_le_univ A.supp)
    have hB0 : (0 : ℝ) ≤ B.supp.card := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ A.supp.card := Nat.cast_nonneg _
    unfold sh
    constructor <;> linarith
  · intro A B C hBC
    have hle : (B.supp.card : ℝ) ≤ (C.supp.card : ℝ) := Nat.cast_le.mpr hBC.card_supp_le
    unfold sh
    linarith
  · intro hA3
    have hle := hA3 EquivGranule.empty EquivGranule.empty EquivGranule.univ
      (EquivGranule.empty_isFiner _)
    unfold sh at hle
    simp only [EquivGranule.empty_supp, EquivGranule.univ_supp, Finset.card_empty,
      Finset.card_univ, Fintype.card_fin] at hle
    norm_num at hle

/-! ### Meet Probability Distribution $P_{A \wedge B}$ and Theorem 3.1 -/

/-- The intersection probability $p(a \cap b) = \frac{|a \cap b|}{|X|}$ in the probability
distribution $P_{A \wedge B}$ of the meet $A \wedge B$. -/
noncomputable def interProb [Fintype X] (a b : Finset X) : ℝ := by
  classical
  exact ((a ∩ b).card : ℝ) / (Fintype.card X : ℝ)

lemma interProb_def [Fintype X] [DecidableEq X] (a b : Finset X) :
    interProb a b = ((a ∩ b).card : ℝ) / (Fintype.card X : ℝ) := by
  unfold interProb
  congr!

lemma interProb_comm [Fintype X] (a b : Finset X) :
    interProb a b = interProb b a := by
  classical
  rw [interProb_def, interProb_def, Finset.inter_comm]

lemma interProb_nonneg [Fintype X] (a b : Finset X) :
    0 ≤ interProb a b := by
  classical
  rw [interProb_def]
  positivity

lemma interProb_eq_zero_iff [Fintype X] [Nonempty X] [DecidableEq X] {a b : Finset X} :
    interProb a b = 0 ↔ a ∩ b = ∅ := by
  rw [interProb_def, div_eq_zero_iff]
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hX]

lemma interProb_pos_iff [Fintype X] [Nonempty X] [DecidableEq X] {a b : Finset X} :
    0 < interProb a b ↔ (a ∩ b).Nonempty := by
  rw [interProb_def]
  have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_pos_iff_of_pos_right hX, Nat.cast_pos, Finset.card_pos]

lemma sum_card_inter_parts_eq [DecidableEq X] (a : Finset X) (B : EquivGranule X) :
    ∑ b ∈ B.parts, (a ∩ b).card = (a ∩ B.supp).card := by
  rw [B.supp_def, Finset.inter_biUnion, Finset.card_biUnion]
  · rfl
  · intro b₁ hb₁ b₂ hb₂ hbne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (B.pairwiseDisjoint hb₁ hb₂ hbne)

lemma sum_sum_card_inter_parts_eq [DecidableEq X] (A B : EquivGranule X) :
    ∑ a ∈ A.parts, ∑ b ∈ B.parts, (a ∩ b).card = (A.supp ∩ B.supp).card := by
  simp_rw [sum_card_inter_parts_eq]
  rw [A.supp_def, Finset.biUnion_inter, Finset.card_biUnion]
  · rfl
  · intro a₁ ha₁ a₂ ha₂ hane
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (A.pairwiseDisjoint ha₁ ha₂ hane)

lemma sum_interProb_eq [Fintype X] [DecidableEq X] (A B : EquivGranule X) :
    ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b =
      ((A.supp ∩ B.supp).card : ℝ) / (Fintype.card X : ℝ) := by
  simp_rw [interProb_def, ← Finset.sum_div, ← Nat.cast_sum, sum_sum_card_inter_parts_eq]

/-- For any two equivalence granules $A = \{a_1, \dots, a_k\}$ and $B = \{b_1, \dots, b_l\}$ on $X$,
$$\sum_{i=1}^k \sum_{j=1}^l p(a_i \cap b_j) \le \frac{m}{n},$$
where $n = |X|$ and $m = \min(|A|, |B|)$. -/
theorem sum_interProb_le_minSuppRatio [Fintype X] (A B : EquivGranule X) :
    ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b ≤ minSuppRatio A B := by
  classical
  rw [sum_interProb_eq, minSuppRatio]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_le, le_min_iff]
  exact ⟨Finset.card_le_card Finset.inter_subset_left,
    Finset.card_le_card Finset.inter_subset_right⟩

/-! ### Definitions 3.6 & 3.7: Conditional Granularity $G_i(B|A)$ and Fineness $F_i(B|A)$ -/

/-- The conditional granularity $G_i(B|A) = sh_i(B, A)$ of equivalence granule $B$ with respect to
$A$, defined as the expectation $\sum_{a \in A} \sum_{b \in B} p(a \cap b) sh_i(b, a)$. -/
noncomputable def conditionalGranularity [Fintype X] (i : Fin 5) (B A : EquivGranule X) : ℝ :=
  ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * atomicSubsethood i b a

lemma conditionalGranularity_def [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    conditionalGranularity i B A =
      ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * atomicSubsethood i b a := rfl

/-- The expectation
$E_{P_{A \wedge B}}(sh'_i) = \sum_{a \in A} \sum_{b \in B} p(a \cap b) (1 - sh_i(b, a))$
of supsethood $sh'_i$ with respect to $P_{A \wedge B}$. -/
noncomputable def supsethoodExpectation [Fintype X] (i : Fin 5) (B A : EquivGranule X) : ℝ :=
  ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b * atomicSupsethood i b a

/-- The conditional fineness $F_i(B|A) = \frac{m}{n} - G_i(B|A)$ of equivalence granule $B$ with
respect to $A$. -/
noncomputable def conditionalFineness [Fintype X] (i : Fin 5) (B A : EquivGranule X) : ℝ :=
  minSuppRatio A B - conditionalGranularity i B A

lemma conditionalFineness_def [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    conditionalFineness i B A = minSuppRatio A B - conditionalGranularity i B A := rfl

lemma supsethoodExpectation_eq [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    supsethoodExpectation i B A =
      (∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b) - conditionalGranularity i B A := by
  unfold supsethoodExpectation conditionalGranularity
  simp_rw [atomicSupsethood_def, mul_sub, mul_one, Finset.sum_sub_distrib]

/-- The expectation $E_{P_{A \wedge B}}(sh'_i)$ is bounded above by the conditional fineness:
$E_{P_{A \wedge B}}(sh'_i) \le \frac{m}{n} - G_i(B|A) = F_i(B|A)$. -/
theorem supsethoodExpectation_le_conditionalFineness [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) :
    supsethoodExpectation i B A ≤ conditionalFineness i B A := by
  rw [supsethoodExpectation_eq, conditionalFineness]
  exact sub_le_sub_right (sum_interProb_le_minSuppRatio A B) _

/-! ### Theorems 3.2, 3.3, and 3.4: Boundary (A2)/(A2$'$), Range Bounds, and Unconditional Case -/

/-- Nonnegativity of conditional granularity: $0 \le G_i(B|A)$ for all $i = 1, \dots, 5$. -/
theorem conditionalGranularity_nonneg [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    0 ≤ conditionalGranularity i B A := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg (interProb_nonneg a b) (atomicSubsethood_nonneg i b a)

theorem conditionalGranularity_le_sum_interProb [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    conditionalGranularity i B A ≤ ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b := by
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_of_le_one_right (interProb_nonneg a b) (atomicSubsethood_le_one i b a)

theorem conditionalGranularity_le_minSuppRatio [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    conditionalGranularity i B A ≤ minSuppRatio A B :=
  (conditionalGranularity_le_sum_interProb i B A).trans (sum_interProb_le_minSuppRatio A B)

theorem conditionalGranularity_le_one [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    conditionalGranularity i B A ≤ 1 :=
  (conditionalGranularity_le_minSuppRatio i B A).trans (minSuppRatio_le_one A B)

/-- Range bounds for conditional granularity: $0 \le G_i(B|A) \le 1$ for all $i = 1, \dots, 5$. -/
theorem conditionalGranularity_bounds [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    0 ≤ conditionalGranularity i B A ∧ conditionalGranularity i B A ≤ 1 :=
  ⟨conditionalGranularity_nonneg i B A, conditionalGranularity_le_one i B A⟩

/-- Nonnegativity of conditional fineness: $0 \le F_i(B|A)$ for all $i = 1, \dots, 5$. -/
theorem conditionalFineness_nonneg [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    0 ≤ conditionalFineness i B A :=
  sub_nonneg.mpr (conditionalGranularity_le_minSuppRatio i B A)

theorem conditionalFineness_le_minSuppRatio [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    conditionalFineness i B A ≤ minSuppRatio A B :=
  sub_le_self _ (conditionalGranularity_nonneg i B A)

theorem conditionalFineness_le_one [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    conditionalFineness i B A ≤ 1 :=
  (conditionalFineness_le_minSuppRatio i B A).trans (minSuppRatio_le_one A B)

/-- Range bounds for conditional fineness: $0 \le F_i(B|A) \le 1$ for all $i = 1, \dots, 5$. -/
theorem conditionalFineness_bounds [Fintype X] (i : Fin 5) (B A : EquivGranule X) :
    0 ≤ conditionalFineness i B A ∧ conditionalFineness i B A ≤ 1 :=
  ⟨conditionalFineness_nonneg i B A, conditionalFineness_le_one i B A⟩

lemma meet_eq_empty_iff_forall_disjoint [DecidableEq X] {A B : EquivGranule X} :
    A.meet B = EquivGranule.empty ↔ ∀ a ∈ A.parts, ∀ b ∈ B.parts, a ∩ b = ∅ := by
  rw [← EquivGranule.parts_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h a ha b hb
    by_contra hne
    exact h (a ∩ b) (EquivGranule.mem_meet_parts.mpr
      ⟨a, ha, b, hb, Finset.nonempty_iff_ne_empty.mpr hne, rfl⟩)
  · intro h c hc
    rcases EquivGranule.mem_meet_parts.mp hc with ⟨a, ha, b, hb, hne, _⟩
    exact hne.ne_empty (h a ha b hb)

theorem conditionalGranularity_eq_zero_iff_forall [Fintype X] [Nonempty X] [DecidableEq X]
    (i : Fin 5) (B A : EquivGranule X) :
    conditionalGranularity i B A = 0 ↔
      ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → atomicSubsethood i b a = 0 := by
  unfold conditionalGranularity
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg
    (fun b _ ↦ mul_nonneg (interProb_nonneg a b) (atomicSubsethood_nonneg i b a)))]
  constructor
  · intro h a ha b hb hne
    have hsum := h a ha
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ mul_nonneg (interProb_nonneg a b) (atomicSubsethood_nonneg i b a))] at hsum
    have hmul := hsum b hb
    rcases mul_eq_zero.mp hmul with hp | hsh
    · exact ((interProb_pos_iff.mpr hne).ne' hp).elim
    · exact hsh
  · intro h a ha
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ mul_nonneg (interProb_nonneg a b) (atomicSubsethood_nonneg i b a))]
    intro b hb
    rcases (a ∩ b).eq_empty_or_nonempty with hemp | hne
    · rw [interProb_eq_zero_iff.mpr hemp, zero_mul]
    · rw [h a ha b hb hne, mul_zero]

theorem conditionalGranularity_eq_zero_of_meet_eq_empty [Fintype X] (i : Fin 5)
    {B A : EquivGranule X} (h : A.meet B = EquivGranule.empty) :
    conditionalGranularity i B A = 0 := by
  classical
  unfold conditionalGranularity
  refine Finset.sum_eq_zero (fun a ha ↦ Finset.sum_eq_zero (fun b hb ↦ ?_))
  have hemp : a ∩ b = ∅ := meet_eq_empty_iff_forall_disjoint.mp h a ha b hb
  rw [interProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]

theorem conditionalFineness_eq_minSuppRatio_iff [Fintype X] (i : Fin 5)
    (B A : EquivGranule X) :
    conditionalFineness i B A = minSuppRatio A B ↔ conditionalGranularity i B A = 0 :=
  sub_eq_self

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), $G_i(B|A) = 0 \iff A \wedge B = \emptyset$. -/
theorem conditionalGranularity_eq_zero_iff_of_lt_three [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) (B A : EquivGranule X) :
    conditionalGranularity i B A = 0 ↔ A.meet B = EquivGranule.empty := by
  classical
  rw [conditionalGranularity_eq_zero_iff_forall, meet_eq_empty_iff_forall_disjoint]
  constructor
  · intro h a ha b hb
    by_contra hne
    have hne' : (a ∩ b).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    exact (atomicSubsethood_pos_of_inter_nonempty_of_lt_three hi hne').ne' (h a ha b hb hne')
  · intro h a ha b hb hne
    exact (hne.ne_empty (h a ha b hb)).elim

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), $F_i(B|A) = \frac{m}{n} \iff A \wedge B = \emptyset$. -/
theorem conditionalFineness_eq_minSuppRatio_iff_of_lt_three [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 3) (B A : EquivGranule X) :
    conditionalFineness i B A = minSuppRatio A B ↔ A.meet B = EquivGranule.empty := by
  rw [conditionalFineness_eq_minSuppRatio_iff,
    conditionalGranularity_eq_zero_iff_of_lt_three hi B A]

/-- Characterization of $G_i(B|A) = 0 \iff A \wedge B = \emptyset$ for all $i \in \{1, \dots, 5\}$
under positivity of $sh_i(b, a)$ on intersecting blocks (which holds automatically for
$i \in \{1, 2, 3\}$, for $i = 4$ when $X \notin A$, and for $i = 5$ when $a \cup b \neq X$ or
$b = X$ on intersecting blocks). -/
theorem conditionalGranularity_eq_zero_iff_of_pos_on_inter [Fintype X] [Nonempty X]
    [DecidableEq X] (i : Fin 5) {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalGranularity i B A = 0 ↔ A.meet B = EquivGranule.empty := by
  rw [conditionalGranularity_eq_zero_iff_forall, meet_eq_empty_iff_forall_disjoint]
  constructor
  · intro h a ha b hb
    by_contra hne
    have hne' : (a ∩ b).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    exact (hpos a ha b hb hne').ne' (h a ha b hb hne')
  · intro h a ha b hb hne
    exact (hne.ne_empty (h a ha b hb)).elim

/-- Characterization of $F_i(B|A) = \frac{m}{n} \iff A \wedge B = \emptyset$ for all
$i \in \{1, \dots, 5\}$ under positivity of $sh_i(b, a)$ on intersecting blocks. -/
theorem conditionalFineness_eq_minSuppRatio_iff_of_pos_on_inter [Fintype X] [Nonempty X]
    [DecidableEq X] (i : Fin 5) {B A : EquivGranule X}
    (hpos : ∀ a ∈ A.parts, ∀ b ∈ B.parts, (a ∩ b).Nonempty → 0 < atomicSubsethood i b a) :
    conditionalFineness i B A = minSuppRatio A B ↔ A.meet B = EquivGranule.empty := by
  rw [conditionalFineness_eq_minSuppRatio_iff,
    conditionalGranularity_eq_zero_iff_of_pos_on_inter i hpos]

/-- Unconditional granularity $G_i(A)$ of an equivalence granule $A$ on $X$. -/
noncomputable def granularity [Fintype X] (i : Fin 5) (A : EquivGranule X) : ℝ :=
  ∑ b ∈ A.parts, ((b.card : ℝ) / (Fintype.card X : ℝ)) * atomicSubsethood i b Finset.univ

/-- Unconditional fineness $F_i(A)$ of an equivalence granule $A$ on $X$. -/
noncomputable def fineness [Fintype X] (i : Fin 5) (A : EquivGranule X) : ℝ :=
  ((A.supp.card : ℝ) / (Fintype.card X : ℝ)) - granularity i A

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`), unconditional granularity coincides with the classical
Miao–Fan / Yao–Zhao interaction granularity
$G_i(A) = \sum_{b \in A} \left(\frac{|b|}{|X|}\right)^2$. -/
theorem granularity_eq_sum_sq_of_lt_three [Fintype X] [Nonempty X] {i : Fin 5} (hi : i.val < 3)
    (A : EquivGranule X) :
    granularity i A = ∑ b ∈ A.parts, ((b.card : ℝ) / (Fintype.card X : ℝ)) ^ 2 := by
  unfold granularity
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [atomicSubsethood_univ_right_of_lt_three hi b, sq]

/-- For $i \in \{4, 5\}$ (`i = 3 ∨ i = 4`), whenever `Finset.univ ∉ A.parts`,
$G_i(A) = G_i(A|\{X\}) = 0$. -/
theorem granularity_eq_zero_of_three_four [Fintype X] {i : Fin 5} (hi : i = 3 ∨ i = 4)
    {A : EquivGranule X} (hA : Finset.univ ∉ A.parts) :
    granularity i A = 0 := by
  classical
  unfold granularity
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hbc : bᶜ ≠ ∅ := by
    intro h
    apply hA
    have hb_eq : b = Finset.univ := by rw [← compl_compl b, h, Finset.compl_empty]
    rwa [← hb_eq]
  rcases hi with rfl | rfl
  · change _ * sh4 b Finset.univ = 0
    rw [sh4_def, Finset.compl_univ, Finset.empty_union]
    simp [hbc]
  · change _ * sh5 b Finset.univ = 0
    rw [sh5_def, Finset.compl_univ, Finset.empty_inter]
    simp [hbc]

/-- Conditional granularity with respect to the indiscrete granule $\{X\}$ equals unconditional
granularity: $G_i(A | \{X\}) = G_i(A)$ for all $i = 1, \dots, 5$. -/
theorem conditionalGranularity_univ_right [Fintype X] [Nonempty X] (i : Fin 5)
    (A : EquivGranule X) :
    conditionalGranularity i A EquivGranule.univ = granularity i A := by
  classical
  unfold conditionalGranularity granularity
  rw [EquivGranule.univ_parts, Finset.sum_singleton]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [interProb_def, Finset.univ_inter]

/-- Conditional fineness with respect to the indiscrete granule $\{X\}$ equals unconditional
fineness: $F_i(A | \{X\}) = F_i(A)$ for all $i = 1, \dots, 5$. -/
theorem conditionalFineness_univ_right [Fintype X] [Nonempty X] (i : Fin 5)
    (A : EquivGranule X) :
    conditionalFineness i A EquivGranule.univ = fineness i A := by
  unfold conditionalFineness fineness
  rw [conditionalGranularity_univ_right, minSuppRatio_comm,
    minSuppRatio_eq_supp_div_of_isFiner (EquivGranule.isFiner_univ A)]

/-! ### Definition 3.8 & Theorem 3.5: Independence of Equivalence Granules -/

/-- Two equivalence granules $A$ and $B$ on $X$ are independent if
$p(a \cap b) = 0$ for all $a \in A$ and $b \in B$. -/
def EquivGranule.AreIndependent [Fintype X] (A B : EquivGranule X) : Prop :=
  ∀ a ∈ A.parts, ∀ b ∈ B.parts, interProb a b = 0

lemma EquivGranule.areIndependent_def [Fintype X] (A B : EquivGranule X) :
    A.AreIndependent B ↔ ∀ a ∈ A.parts, ∀ b ∈ B.parts, interProb a b = 0 := Iff.rfl

/-- Granule $B$ is a quotient complement of $A$ if $A$ and $B$ are independent and $B$ has only one
atomic granule. -/
def EquivGranule.IsQuotientComplement [Fintype X] (B A : EquivGranule X) : Prop :=
  A.AreIndependent B ∧ B.parts.card = 1

lemma EquivGranule.areIndependent_comm [Fintype X] {A B : EquivGranule X} :
    A.AreIndependent B ↔ B.AreIndependent A := by
  constructor
  · intro h b hb a ha
    rw [interProb_comm, h a ha b hb]
  · intro h a ha b hb
    rw [interProb_comm, h b hb a ha]

lemma EquivGranule.areIndependent_iff_meet_eq_empty [Fintype X] [Nonempty X]
    {A B : EquivGranule X} :
    A.AreIndependent B ↔ A.meet B = EquivGranule.empty := by
  classical
  rw [meet_eq_empty_iff_forall_disjoint]
  simp only [AreIndependent, interProb_eq_zero_iff]

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), $A$ and $B$ are independent if and only if
$G_i(B|A) = 0$ and $G_i(A|B) = 0$. -/
theorem areIndependent_iff_conditionalGranularity_eq_zero_of_lt_four [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 4) (A B : EquivGranule X) :
    A.AreIndependent B ↔
      conditionalGranularity i B A = 0 ∧ conditionalGranularity i A B = 0 := by
  classical
  rw [EquivGranule.areIndependent_iff_meet_eq_empty]
  constructor
  · intro h
    have hBA : B.meet A = EquivGranule.empty := by
      rw [meet_eq_empty_iff_forall_disjoint] at h ⊢
      intro b hb a ha
      rw [Finset.inter_comm, h a ha b hb]
    exact ⟨conditionalGranularity_eq_zero_of_meet_eq_empty i h,
      conditionalGranularity_eq_zero_of_meet_eq_empty i hBA⟩
  · rintro ⟨hBA, hAB⟩
    rw [conditionalGranularity_eq_zero_iff_forall] at hBA hAB
    rw [meet_eq_empty_iff_forall_disjoint]
    intro a ha b hb
    by_contra hne
    have hne_ab : (a ∩ b).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hne_ba : (b ∩ a).Nonempty := by rwa [Finset.inter_comm]
    fin_cases i
    · exact (sh1_pos_of_inter_nonempty hne_ab).ne' (hBA a ha b hb hne_ab)
    · exact (sh2_pos_of_inter_nonempty hne_ab).ne' (hBA a ha b hb hne_ab)
    · exact (sh3_pos_of_inter_nonempty hne_ab).ne' (hBA a ha b hb hne_ab)
    · have hsh4_ba : sh4 b a = 0 := hBA a ha b hb hne_ab
      have hsh4_ab : sh4 a b = 0 := hAB b hb a ha hne_ba
      rw [sh4_def] at hsh4_ba hsh4_ab
      split_ifs at hsh4_ba with hc
      · exact one_ne_zero hsh4_ba
      · have hden : ((aᶜ ∪ bᶜ).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hc))
        have hac0 : aᶜ = ∅ := by
          rcases div_eq_zero_iff.mp hsh4_ba with hnum | hden'
          · exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hnum)
          · exact (hden hden').elim
        rw [Finset.union_comm] at hc
        split_ifs at hsh4_ab
        have hden_ba : ((bᶜ ∪ aᶜ).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hc))
        have hbc0 : bᶜ = ∅ := by
          rcases div_eq_zero_iff.mp hsh4_ab with hnum | hden'
          · exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hnum)
          · exact (hden_ba hden').elim
        exact hc (by simp [hac0, hbc0])
    · simp at hi

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), $A$ and $B$ are independent if and only if
$F_i(B|A) = \frac{m}{n}$ and $F_i(A|B) = \frac{m}{n}$. -/
theorem areIndependent_iff_conditionalFineness_eq_minSuppRatio_of_lt_four [Fintype X] [Nonempty X]
    {i : Fin 5} (hi : i.val < 4) (A B : EquivGranule X) :
    A.AreIndependent B ↔
      conditionalFineness i B A = minSuppRatio A B ∧
        conditionalFineness i A B = minSuppRatio A B := by
  rw [minSuppRatio_comm A B, conditionalFineness_eq_minSuppRatio_iff,
    ← minSuppRatio_comm A B, conditionalFineness_eq_minSuppRatio_iff,
    areIndependent_iff_conditionalGranularity_eq_zero_of_lt_four hi A B]

private lemma not_areIndependent_imp_sh5_pos_of_isQuotient [Fintype X] [Nonempty X]
    {A B : EquivGranule X} (hA : A.IsQuotient) (hnot : ¬A.AreIndependent B) :
    0 < conditionalGranularity 4 B A ∨ 0 < conditionalGranularity 4 A B := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  have hBA : conditionalGranularity 4 B A = 0 :=
    le_antisymm (not_lt.mp hcon.1) (conditionalGranularity_nonneg 4 B A)
  have hAB : conditionalGranularity 4 A B = 0 :=
    le_antisymm (not_lt.mp hcon.2) (conditionalGranularity_nonneg 4 A B)
  rw [conditionalGranularity_eq_zero_iff_forall] at hBA hAB
  rw [EquivGranule.areIndependent_iff_meet_eq_empty, meet_eq_empty_iff_forall_disjoint] at hnot
  push Not at hnot
  rcases hnot with ⟨a₀, ha₀, b₀, hb₀, hne_ab⟩
  have hne_ba : (b₀ ∩ a₀).Nonempty := by rwa [Finset.inter_comm]
  have hsh5_ba : sh5 b₀ a₀ = 0 := hBA a₀ ha₀ b₀ hb₀ hne_ab
  have hsh5_ab : sh5 a₀ b₀ = 0 := hAB b₀ hb₀ a₀ ha₀ hne_ba
  rw [sh5_def] at hsh5_ba hsh5_ab
  split_ifs at hsh5_ba with hb₀c
  · exact one_ne_zero hsh5_ba
  · split_ifs at hsh5_ab with ha₀c
    · exact one_ne_zero hsh5_ab
    · have hb₀_den : (b₀ᶜ.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hb₀c))
      have hinter_empty : a₀ᶜ ∩ b₀ᶜ = ∅ := by
        rcases div_eq_zero_iff.mp hsh5_ba with hnum | hden
        · exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hnum)
        · exact (hb₀_den hden).elim
      rcases Finset.nonempty_iff_ne_empty.mpr ha₀c with ⟨x, hxa₀c⟩
      have hx_univ : x ∈ (Finset.univ : Finset X) := Finset.mem_univ x
      rw [← hA.supp_eq_univ, EquivGranule.mem_supp] at hx_univ
      rcases hx_univ with ⟨a₁, ha₁, hxa₁⟩
      have ha₁_sub_compl : a₁ ⊆ a₀ᶜ := by
        intro y hya₁
        rw [Finset.mem_compl]
        intro hya₀
        have heq := A.eq_of_mem_parts_of_mem ha₁ ha₀ hya₁ hya₀
        subst heq
        exact (Finset.mem_compl.mp hxa₀c) hxa₁
      have ha₁_sub_b₀ : a₁ ⊆ b₀ := by
        intro y hya₁
        by_contra hyb₀
        have hy_inter : y ∈ a₀ᶜ ∩ b₀ᶜ :=
          Finset.mem_inter.mpr ⟨ha₁_sub_compl hya₁, Finset.mem_compl.mpr hyb₀⟩
        rw [hinter_empty] at hy_inter
        exact Finset.notMem_empty y hy_inter
      have hne₁ : (a₁ ∩ b₀).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxa₁, ha₁_sub_b₀ hxa₁⟩⟩
      have hsh5_a₁b₀ : sh5 b₀ a₁ = 0 := hBA a₁ ha₁ b₀ hb₀ hne₁
      rw [sh5_def] at hsh5_a₁b₀
      split_ifs at hsh5_a₁b₀
      have hinter₁ : a₁ᶜ ∩ b₀ᶜ = ∅ := by
        rcases div_eq_zero_iff.mp hsh5_a₁b₀ with hnum | hden
        · exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hnum)
        · exact (hb₀_den hden).elim
      rcases Finset.nonempty_iff_ne_empty.mpr hb₀c with ⟨z, hzb₀c⟩
      have hza₁ : z ∈ a₁ := by
        by_contra hza₁'
        have hz_inter : z ∈ a₁ᶜ ∩ b₀ᶜ :=
          Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hza₁', hzb₀c⟩
        rw [hinter₁] at hz_inter
        exact Finset.notMem_empty z hz_inter
      exact (Finset.mem_compl.mp hzb₀c) (ha₁_sub_b₀ hza₁)

/-- For all $i \in \{1, \dots, 5\}$, whenever at least one of $A, B$ is a quotient granule on $X$,
$A$ and $B$ are independent if and only if $G_i(B|A) = 0$ and $G_i(A|B) = 0$. -/
theorem areIndependent_iff_conditionalGranularity_eq_zero_of_isQuotient [Fintype X] [Nonempty X]
    (i : Fin 5) {A B : EquivGranule X} (hQ : A.IsQuotient ∨ B.IsQuotient) :
    A.AreIndependent B ↔
      conditionalGranularity i B A = 0 ∧ conditionalGranularity i A B = 0 := by
  by_cases hi : i.val < 4
  · exact areIndependent_iff_conditionalGranularity_eq_zero_of_lt_four hi A B
  · have hi4 : i = 4 := by ext; omega
    subst hi4
    constructor
    · intro h
      have hAB := (EquivGranule.areIndependent_iff_meet_eq_empty).mp h
      have hBA := (EquivGranule.areIndependent_iff_meet_eq_empty).mp
        (EquivGranule.areIndependent_comm.mp h)
      exact ⟨conditionalGranularity_eq_zero_of_meet_eq_empty 4 hAB,
        conditionalGranularity_eq_zero_of_meet_eq_empty 4 hBA⟩
    · rintro ⟨hBA, hAB⟩
      by_contra hnot
      rcases hQ with hAQ | hBQ
      · rcases not_areIndependent_imp_sh5_pos_of_isQuotient hAQ hnot with hpos | hpos
        · exact hpos.ne' hBA
        · exact hpos.ne' hAB
      · have hnot' : ¬B.AreIndependent A :=
          fun h ↦ hnot (EquivGranule.areIndependent_comm.mp h)
        rcases not_areIndependent_imp_sh5_pos_of_isQuotient hBQ hnot' with hpos | hpos
        · exact hpos.ne' hAB
        · exact hpos.ne' hBA

/-- For all $i \in \{1, \dots, 5\}$, whenever at least one of $A, B$ is a quotient granule on $X$,
$A$ and $B$ are independent if and only if $F_i(B|A) = \frac{m}{n}$ and
$F_i(A|B) = \frac{m}{n}$. -/
theorem areIndependent_iff_conditionalFineness_eq_minSuppRatio_of_isQuotient [Fintype X]
    [Nonempty X] (i : Fin 5) {A B : EquivGranule X} (hQ : A.IsQuotient ∨ B.IsQuotient) :
    A.AreIndependent B ↔
      conditionalFineness i B A = minSuppRatio A B ∧
        conditionalFineness i A B = minSuppRatio A B := by
  rw [minSuppRatio_comm A B, conditionalFineness_eq_minSuppRatio_iff,
    ← minSuppRatio_comm A B, conditionalFineness_eq_minSuppRatio_iff,
    areIndependent_iff_conditionalGranularity_eq_zero_of_isQuotient i hQ]

/-! ### Theorem 3.6 & Corollary 1: Coarse-Fine Determination by $G_i(B|A)$ and $F_i(B|A)$ -/

/-- For all $i = 1, \dots, 5$, if $A$ is finer than $B$ ($B \succeq A$), then
$G_i(B|A) = \frac{m}{n}$. -/
theorem conditionalGranularity_eq_minSuppRatio_of_isFiner [Fintype X] [Nonempty X]
    (i : Fin 5) {A B : EquivGranule X} (h : A.IsFiner B) :
    conditionalGranularity i B A = minSuppRatio A B := by
  classical
  rw [minSuppRatio_eq_supp_div_of_isFiner h, A.card_supp, Nat.cast_sum, Finset.sum_div]
  unfold conditionalGranularity
  refine Finset.sum_congr rfl (fun a ha ↦ ?_)
  rcases EquivGranule.isFiner_iff_parts.mp h a ha with ⟨b₀, hb₀, hab₀⟩
  rw [Finset.sum_eq_single b₀]
  · rw [(atomicSubsethood_eq_one_iff i b₀ a).mpr hab₀, mul_one, interProb_def,
      Finset.inter_eq_left.mpr hab₀]
  · intro b hb hbne
    have hdisj : Disjoint a b := Disjoint.mono_left hab₀ (B.pairwiseDisjoint hb₀ hb hbne.symm)
    rw [interProb_def, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty,
      Nat.cast_zero, zero_div, zero_mul]
  · intro hb₀'
    exact (hb₀' hb₀).elim

/-- For all $i = 1, \dots, 5$, if $A$ is finer than $B$ ($B \succeq A$), then $F_i(B|A) = 0$. -/
theorem conditionalFineness_eq_zero_of_isFiner [Fintype X] [Nonempty X]
    (i : Fin 5) {A B : EquivGranule X} (h : A.IsFiner B) :
    conditionalFineness i B A = 0 := by
  rw [conditionalFineness, conditionalGranularity_eq_minSuppRatio_of_isFiner i h, sub_self]

/-- Exact characterization of $A \preceq B$ via $G_i(B|A) = \frac{|A|}{n}$ for all
$i = 1, \dots, 5$ and all equivalence granules $A, B$ on $X$. -/
theorem isFiner_iff_conditionalGranularity_eq_supp_div [Fintype X] [Nonempty X]
    (i : Fin 5) (A B : EquivGranule X) :
    A.IsFiner B ↔
      conditionalGranularity i B A = (A.supp.card : ℝ) / (Fintype.card X : ℝ) := by
  classical
  constructor
  · intro h
    rw [conditionalGranularity_eq_minSuppRatio_of_isFiner i h,
      minSuppRatio_eq_supp_div_of_isFiner h]
  · intro hEq
    have h1 : conditionalGranularity i B A ≤ ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b :=
      conditionalGranularity_le_sum_interProb i B A
    have h2 : ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b ≤
        (A.supp.card : ℝ) / (Fintype.card X : ℝ) := by
      rw [sum_interProb_eq]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Nat.cast_nonneg _)
    have hsum_eq : conditionalGranularity i B A =
        ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b :=
      le_antisymm h1 (hEq ▸ h2)
    have hinter_eq : ∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b =
        (A.supp.card : ℝ) / (Fintype.card X : ℝ) :=
      le_antisymm h2 (hEq ▸ h1)
    have hXne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sum_interProb_eq, div_eq_div_iff hXne hXne, mul_eq_mul_right_iff] at hinter_eq
    have hcard_inter : (A.supp ∩ B.supp).card = A.supp.card :=
      Nat.cast_inj.mp (hinter_eq.resolve_right hXne)
    have hsupp_sub : A.supp ⊆ B.supp := by
      have heq : A.supp ∩ B.supp = A.supp :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_inter.ge
      rw [← heq]
      exact Finset.inter_subset_right
    have hterm_eq : ∀ a ∈ A.parts, ∀ b ∈ B.parts,
        interProb a b * atomicSubsethood i b a = interProb a b := by
      have hdiff : ∑ a ∈ A.parts, ∑ b ∈ B.parts,
          (interProb a b - interProb a b * atomicSubsethood i b a) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        change (∑ a ∈ A.parts, ∑ b ∈ B.parts, interProb a b) -
          conditionalGranularity i B A = 0
        rw [hsum_eq, sub_self]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg (fun b _ ↦
        sub_nonneg.mpr (mul_le_of_le_one_right (interProb_nonneg a b)
          (atomicSubsethood_le_one i b a))))] at hdiff
      intro a ha b hb
      have hdiff_a := hdiff a ha
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
        sub_nonneg.mpr (mul_le_of_le_one_right (interProb_nonneg a b)
          (atomicSubsethood_le_one i b a)))] at hdiff_a
      exact (sub_eq_zero.mp (hdiff_a b hb)).symm
    rw [EquivGranule.isFiner_iff_parts]
    intro a ha
    rcases A.nonempty_of_mem ha with ⟨x, hxa⟩
    have hxB : x ∈ B.supp := hsupp_sub (A.subset_supp_of_mem_parts ha hxa)
    rcases EquivGranule.mem_supp.mp hxB with ⟨b, hb, hxb⟩
    have hne : (a ∩ b).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
    have hp_pos : (interProb a b) ≠ 0 := (interProb_pos_iff.mpr hne).ne'
    have hsh1 : atomicSubsethood i b a = 1 :=
      mul_left_cancel₀ hp_pos ((hterm_eq a ha b hb).trans (mul_one _).symm)
    exact ⟨b, hb, (atomicSubsethood_eq_one_iff i b a).mp hsh1⟩

/-- Under $|A| \le |B|$ (`A.supp.card ≤ B.supp.card`), $A$ is finer than $B$ if and only if
$G_i(B|A) = \frac{m}{n}$ ($i = 1, \dots, 5$). -/
theorem isFiner_iff_conditionalGranularity_eq_minSuppRatio [Fintype X] [Nonempty X]
    (i : Fin 5) {A B : EquivGranule X} (hcard : A.supp.card ≤ B.supp.card) :
    A.IsFiner B ↔ conditionalGranularity i B A = minSuppRatio A B := by
  rw [minSuppRatio_eq_supp_div_of_le hcard, isFiner_iff_conditionalGranularity_eq_supp_div]

/-- Under $|A| \le |B|$ (`A.supp.card ≤ B.supp.card`), $A$ is finer than $B$ if and only if
$F_i(B|A) = 0$ ($i = 1, \dots, 5$). -/
theorem isFiner_iff_conditionalFineness_eq_zero [Fintype X] [Nonempty X]
    (i : Fin 5) {A B : EquivGranule X} (hcard : A.supp.card ≤ B.supp.card) :
    A.IsFiner B ↔ conditionalFineness i B A = 0 := by
  rw [conditionalFineness, sub_eq_zero, eq_comm,
    isFiner_iff_conditionalGranularity_eq_minSuppRatio i hcard]

/-- For any two quotient granules $A$ and $B$ on $X$, $A$ is finer than $B$ if and only if
$G_i(B|A) = 1$ ($i = 1, \dots, 5$). -/
theorem isFiner_iff_conditionalGranularity_eq_one_of_isQuotient [Fintype X] [Nonempty X]
    (i : Fin 5) {A B : EquivGranule X} (hA : A.IsQuotient) (hB : B.IsQuotient) :
    A.IsFiner B ↔ conditionalGranularity i B A = 1 := by
  have hcard : A.supp.card ≤ B.supp.card := by rw [hA.card_supp, hB.card_supp]
  rw [isFiner_iff_conditionalGranularity_eq_minSuppRatio i hcard,
    minSuppRatio_eq_one_of_isQuotient hA hB]

/-- For any two quotient granules $A$ and $B$ on $X$, $A$ is finer than $B$ if and only if
$F_i(B|A) = 0$ ($i = 1, \dots, 5$). -/
theorem isFiner_iff_conditionalFineness_eq_zero_of_isQuotient [Fintype X] [Nonempty X]
    (i : Fin 5) {A B : EquivGranule X} (hA : A.IsQuotient) (hB : B.IsQuotient) :
    A.IsFiner B ↔ conditionalFineness i B A = 0 := by
  have hcard : A.supp.card ≤ B.supp.card := by rw [hA.card_supp, hB.card_supp]
  exact isFiner_iff_conditionalFineness_eq_zero i hcard

end Papers.arxiv_2309_02662
