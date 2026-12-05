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

public import Papers.arxiv_2309_02662.SubsethoodMeasures
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse-Fine Monotonicity of Granule Subsethood (`Papers.arxiv_2309_02662.GranuleMonotonicity`)

Formalizes the two-block merge lemmas, general coarse-fine monotonicity theorems, and boundary /
monotonicity counterexamples of Subsection III-B and Appendix B of
Zhao and Yao, *Subsethood Measures of Spatial Granules* (`arXiv:2309.02662v1`):

- **Coarse-fine monotonicity of conditional granularity $G_i$ and conditional fineness $F_i$**:
  Theorems 3.9 and 3.10,
  including the `sh5` dual-refinement laws (A11) and (A11$'$).
- **Two-block merge lemmas**: `IsTwoBlockMerge`, Lemma 3.7,
  and Lemma 3.8.
- **Section III-B counterexamples**: `counterexample_thm3_2_sh4_sh5`, `counterexample_thm3_5_sh5`,
  `counterexample_thm3_6`, `counterexample_thm3_9_sh5_A3`, `counterexample_lem3_8_typo`,
  `counterexample_lem3_8_part1`, `counterexample_partial_supp_A4`,
  `counterexample_partial_supp_A3'`, and `counterexample_lem3_7_strict_subset`.

## Main declarations

- `Papers.arxiv_2309_02662.conditionalGranularity_mono_left_of_lt_four`,
  `conditionalGranularity_sh5_mono_left_of_isFiner`, `conditionalGranularity_anti_right`:
  Theorem 3.9.
- `Papers.arxiv_2309_02662.conditionalFineness_anti_left_of_lt_four`,
  `conditionalFineness_sh5_anti_left_of_isFiner`, `conditionalFineness_mono_right`:
  Theorem 3.10.
- `Papers.arxiv_2309_02662.IsTwoBlockMerge`, `lemma_subsethood_granularity_left`,
  `lemma_subsethood_granularity_right`, `lemma_subsethood_fineness_right`,
  `lemma_subsethood_fineness_sh5_left`, `lemma_subsethood_fineness`: Lemmas 3.7 and 3.8.
- `Papers.arxiv_2309_02662.counterexample_thm3_2_sh4_sh5`, `counterexample_thm3_5_sh5`,
  `counterexample_thm3_6`, `counterexample_thm3_9_sh5_A3`, `counterexample_lem3_8_typo`,
  `counterexample_lem3_8_part1`, `counterexample_partial_supp_A4`,
  `counterexample_partial_supp_A3'`, `counterexample_lem3_7_strict_subset`: compiling
  counterexamples for Section III-B statement discrepancies.

## Source correspondence

- `Subsethood_Measures_of_Spatial_Granules.tex`
  (`arXiv:2309.02662v1`):
  `\label{lem_subsethood-granularity}` (Lemma 3.7, lines 391–398),
  `\label{lem_subsethood-fineness}` (Lemma 3.8, lines 402–409),
  `\label{thm_subsethood-axiom3&4}` (Theorem 3.9, lines 413–420),
  `\label{thm_subsethood-axiom3'&4'}` (Theorem 3.10, lines 422–429), and
  Appendix `\label{appendix:lemma}` (lines 598–634).

## Formalization Notes

See `README.md#formalization-notes` Items 3–6 for full details on `sh4`/`sh5` boundary and
left-monotonicity behavior, partial-granule support hypotheses ($\mathrm{supp}(C) \subseteq
\mathrm{supp}(B)$), and both printed inequalities in Lemma 3.8(1)–(2).
-/

@[expose] public section

namespace Papers.arxiv_2309_02662

open Finset

variable {X : Type*}

/-! ### Lemmas 3.7 & 3.8 and Theorems 3.9 & 3.10: Coarse-Fine Monotonicity -/

private lemma sq_add_div_add_le {u₁ u₂ v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (u₁ + u₂) ^ 2 / (v₁ + v₂) ≤ u₁ ^ 2 / v₁ + u₂ ^ 2 / v₂ := by
  rw [div_add_div _ _ hv₁.ne' hv₂.ne', div_le_div_iff₀ (add_pos hv₁ hv₂) (mul_pos hv₁ hv₂)]
  nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]

private lemma sq_sum_div_sum_le {α : Type*} (s : Finset α) (u v : α → ℝ)
    (hv : ∀ x ∈ s, 0 < v x) :
    (∑ x ∈ s, u x) ^ 2 / (∑ x ∈ s, v x) ≤ ∑ x ∈ s, (u x) ^ 2 / v x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hva : 0 < v a := hv a (Finset.mem_insert_self a s)
    have hvs : ∀ x ∈ s, 0 < v x := fun x hx ↦ hv x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hsum_pos : 0 < ∑ x ∈ s, v x := Finset.sum_pos hvs hne
      calc (u a + ∑ x ∈ s, u x) ^ 2 / (v a + ∑ x ∈ s, v x)
          ≤ (u a) ^ 2 / v a + (∑ x ∈ s, u x) ^ 2 / (∑ x ∈ s, v x) :=
            sq_add_div_add_le hva hsum_pos
        _ ≤ (u a) ^ 2 / v a + ∑ x ∈ s, (u x) ^ 2 / v x :=
            add_le_add le_rfl (ih hvs)

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), if $C \succeq B$ (`B.IsFiner C`), then
$G_i(B|A) \le G_i(C|A)$. -/
theorem conditionalGranularity_mono_left_of_lt_four [Fintype X] {i : Fin 5} (hi : i.val < 4)
    (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C) :
    conditionalGranularity i B A ≤ conditionalGranularity i C A := by
  classical
  rw [conditionalGranularity_def, conditionalGranularity_def]
  refine Finset.sum_le_sum (fun a _ ↦ ?_)
  rw [B.sum_parts_eq_sum_filter_subset hBC]
  refine Finset.sum_le_sum (fun c _ ↦ ?_)
  calc ∑ b ∈ B.parts with b ⊆ c, interProb a b * atomicSubsethood i b a
      ≤ ∑ b ∈ B.parts with b ⊆ c, interProb a b * atomicSubsethood i c a := by
        refine Finset.sum_le_sum (fun b hb ↦ ?_)
        exact mul_le_mul_of_nonneg_left
          (atomicSubsethood_mono_left_of_lt_four hi (Finset.mem_filter.mp hb).2)
          (interProb_nonneg a b)
    _ = (∑ b ∈ B.parts with b ⊆ c, interProb a b) * atomicSubsethood i c a := by
        rw [← Finset.sum_mul]
    _ ≤ interProb a c * atomicSubsethood i c a := by
        refine mul_le_mul_of_nonneg_right ?_ (atomicSubsethood_nonneg i c a)
        simp_rw [interProb_def, ← Finset.sum_div, ← Nat.cast_sum]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (B.sum_card_inter_filter_subset_le a c)) (Nat.cast_nonneg _)

/-- For $i = 5$ (`i = 4`), when $A \succeq C \succeq B$ (`B.IsFiner C` and `C.IsFiner A`),
$G_5(B|A) \le G_5(C|A)$. -/
theorem conditionalGranularity_sh5_mono_left_of_isFiner [Fintype X]
    {A B C : EquivGranule X} (hBC : B.IsFiner C) (hCA : C.IsFiner A) :
    conditionalGranularity 4 B A ≤ conditionalGranularity 4 C A := by
  classical
  rw [conditionalGranularity_def, conditionalGranularity_def]
  refine Finset.sum_le_sum (fun a ha ↦ ?_)
  rw [B.sum_parts_eq_sum_filter_subset hBC]
  refine Finset.sum_le_sum (fun c hc ↦ ?_)
  calc ∑ b ∈ B.parts with b ⊆ c, interProb a b * atomicSubsethood 4 b a
      ≤ ∑ b ∈ B.parts with b ⊆ c, interProb a b * atomicSubsethood 4 c a := by
        refine Finset.sum_le_sum (fun b hb ↦ ?_)
        have hbc : b ⊆ c := (Finset.mem_filter.mp hb).2
        rcases (a ∩ b).eq_empty_or_nonempty with hemp | ⟨x, hxab⟩
        · rw [interProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, zero_mul]
        · rcases Finset.mem_inter.mp hxab with ⟨hxa, hxb⟩
          rcases EquivGranule.isFiner_iff_parts.mp hCA c hc with ⟨a', ha', hca'⟩
          have haa' : a = a' := A.eq_of_mem_parts_of_mem ha ha' hxa (hca' (hbc hxb))
          subst haa'
          exact mul_le_mul_of_nonneg_left (sh5_axiomA11 a b c hbc hca') (interProb_nonneg a b)
    _ = (∑ b ∈ B.parts with b ⊆ c, interProb a b) * atomicSubsethood 4 c a := by
        rw [← Finset.sum_mul]
    _ ≤ interProb a c * atomicSubsethood 4 c a := by
        refine mul_le_mul_of_nonneg_right ?_ (atomicSubsethood_nonneg 4 c a)
        simp_rw [interProb_def, ← Finset.sum_div, ← Nat.cast_sum]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (B.sum_card_inter_filter_subset_le a c)) (Nat.cast_nonneg _)

/-- For all $i = 1, \dots, 5$, if $C \succeq B$ (`B.IsFiner C`) and every block of $C$ is a union of
blocks of $B$ (`C.supp ⊆ B.supp`, which holds automatically for quotient granules), then
$G_i(A|C) \le G_i(A|B)$. -/
theorem conditionalGranularity_anti_right [Fintype X] (i : Fin 5) (A : EquivGranule X)
    {B C : EquivGranule X} (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularity i A C ≤ conditionalGranularity i A B := by
  classical
  rw [conditionalGranularity_def, conditionalGranularity_def]
  rw [Finset.sum_comm (s := C.parts), Finset.sum_comm (s := B.parts)]
  refine Finset.sum_le_sum (fun a _ ↦ ?_)
  rw [B.sum_parts_eq_sum_filter_subset hBC]
  refine Finset.sum_le_sum (fun c hc ↦ ?_)
  by_cases hi : i = 1
  · subst hi
    simp only [atomicSubsethood_one, interProb_def]
    have hc_ne : c.Nonempty := C.nonempty_of_mem hc
    rw [sh2_of_nonempty hc_ne]
    have hsum_b : ∑ b ∈ B.parts with b ⊆ c,
        ((b ∩ a).card : ℝ) / (Fintype.card X : ℝ) * sh2 a b =
        (1 / (Fintype.card X : ℝ)) *
          ∑ b ∈ B.parts with b ⊆ c, ((a ∩ b).card : ℝ) ^ 2 / (b.card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb ↦ ?_)
      have hb_ne : b.Nonempty := B.nonempty_of_mem (Finset.mem_filter.mp hb).1
      rw [sh2_of_nonempty hb_ne, Finset.inter_comm b a]
      ring
    have h_c : ((c ∩ a).card : ℝ) / (Fintype.card X : ℝ) *
        (((c ∩ a).card : ℝ) / (c.card : ℝ)) =
        (1 / (Fintype.card X : ℝ)) * (((a ∩ c).card : ℝ) ^ 2 / (c.card : ℝ)) := by
      rw [Finset.inter_comm c a]
      ring
    rw [hsum_b, h_c]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnum : ((a ∩ c).card : ℝ) = ∑ b ∈ B.parts with b ⊆ c, ((a ∩ b).card : ℝ) := by
      rw [← Nat.cast_sum, B.sum_card_inter_filter_subset_eq hBC hsupp a hc]
    have hden : (c.card : ℝ) = ∑ b ∈ B.parts with b ⊆ c, (b.card : ℝ) := by
      rw [← Nat.cast_sum, B.sum_card_filter_subset_eq hBC hsupp hc]
    rw [hnum, hden]
    refine sq_sum_div_sum_le _ (fun b ↦ ((a ∩ b).card : ℝ)) (fun b ↦ (b.card : ℝ)) ?_
    intro b hb
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (B.nonempty_of_mem (Finset.mem_filter.mp hb).1))
  · have hnum : interProb c a = ∑ b ∈ B.parts with b ⊆ c, interProb b a := by
      simp_rw [interProb_comm _ a, interProb_def, ← Finset.sum_div, ← Nat.cast_sum,
        B.sum_card_inter_filter_subset_eq hBC hsupp a hc]
    rw [hnum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun b hb ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      (atomicSubsethood_mono_right_of_ne_one hi (Finset.mem_filter.mp hb).2)
      (interProb_nonneg b a)

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), if $C \succeq B$ (`B.IsFiner C`) and
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, then $F_i(C|A) \le F_i(B|A)$. -/
theorem conditionalFineness_anti_left_of_lt_four [Fintype X] {i : Fin 5} (hi : i.val < 4)
    (A : EquivGranule X) {B C : EquivGranule X} (hBC : B.IsFiner C)
    (hsupp : C.supp ⊆ B.supp) :
    conditionalFineness i C A ≤ conditionalFineness i B A := by
  have hsupp_eq : B.supp = C.supp := Finset.Subset.antisymm hBC.supp_subset hsupp
  rw [conditionalFineness_def, conditionalFineness_def, minSuppRatio_def, minSuppRatio_def,
    hsupp_eq]
  exact sub_le_sub_left (conditionalGranularity_mono_left_of_lt_four hi A hBC) _

/-- For $i = 5$ (`i = 4`), when $A \succeq C \succeq B$ (`B.IsFiner C` and `C.IsFiner A`) and
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, $F_5(C|A) \le F_5(B|A)$ (Axiom A11$'$). -/
theorem conditionalFineness_sh5_anti_left_of_isFiner [Fintype X]
    {A B C : EquivGranule X} (hBC : B.IsFiner C) (hCA : C.IsFiner A)
    (hsupp : C.supp ⊆ B.supp) :
    conditionalFineness 4 C A ≤ conditionalFineness 4 B A := by
  have hsupp_eq : B.supp = C.supp := Finset.Subset.antisymm hBC.supp_subset hsupp
  rw [conditionalFineness_def, conditionalFineness_def, minSuppRatio_def, minSuppRatio_def,
    hsupp_eq]
  exact sub_le_sub_left (conditionalGranularity_sh5_mono_left_of_isFiner hBC hCA) _

/-- For all $i = 1, \dots, 5$, if $C \succeq B$ (`B.IsFiner C`) and
$\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, then $F_i(A|B) \le F_i(A|C)$. -/
theorem conditionalFineness_mono_right [Fintype X] (i : Fin 5) (A : EquivGranule X)
    {B C : EquivGranule X} (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) :
    conditionalFineness i A B ≤ conditionalFineness i A C := by
  have hsupp_eq : B.supp = C.supp := Finset.Subset.antisymm hBC.supp_subset hsupp
  rw [conditionalFineness_def, conditionalFineness_def, minSuppRatio_def, minSuppRatio_def,
    hsupp_eq]
  exact sub_le_sub_left (conditionalGranularity_anti_right i A hBC hsupp) _

/-- Hypothesis predicate for a two-block merge from $B$ to $C$: two distinct blocks $b_1, b_2 \in B$
 satisfy $b_1 \cup b_2 \subseteq c$ for some $c \in C$ and every other block of $B$ belongs to $C$,
so $B$ is finer than $C$. -/
def IsTwoBlockMerge [DecidableEq X] (B C : EquivGranule X) (b₁ b₂ c : Finset X) : Prop :=
  b₁ ∈ B.parts ∧ b₂ ∈ B.parts ∧ b₁ ≠ b₂ ∧ c ∈ C.parts ∧ b₁ ∪ b₂ ⊆ c ∧
    ∀ b ∈ B.parts, b ≠ b₁ → b ≠ b₂ → b ∈ C.parts

lemma IsTwoBlockMerge.isFiner [DecidableEq X] {B C : EquivGranule X} {b₁ b₂ c : Finset X}
    (h : IsTwoBlockMerge B C b₁ b₂ c) : B.IsFiner C := by
  rcases h with ⟨_, _, _, hc, hb₁₂c, hrest⟩
  rw [EquivGranule.isFiner_iff_parts]
  intro b hb
  by_cases hb₁ : b = b₁
  · subst hb₁
    exact ⟨c, hc, Finset.subset_union_left.trans hb₁₂c⟩
  · by_cases hb₂ : b = b₂
    · subst hb₂
      exact ⟨c, hc, Finset.subset_union_right.trans hb₁₂c⟩
    · exact ⟨b, hrest b hb hb₁ hb₂, Finset.Subset.refl b⟩

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), under a two-block merge $b_1 \cup b_2 \subseteq c$,
$G_i(B|A) \le G_i(C|A)$. -/
theorem lemma_subsethood_granularity_left [Fintype X] [DecidableEq X] {i : Fin 5}
    (hi : i.val < 4) (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c) :
    conditionalGranularity i B A ≤ conditionalGranularity i C A :=
  conditionalGranularity_mono_left_of_lt_four hi A hm.isFiner

/-- Under a two-block merge with $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$,
$G_i(A|C) \le G_i(A|B)$ for all $i = 1, \dots, 5$. -/
theorem lemma_subsethood_granularity_right [Fintype X] [DecidableEq X] (i : Fin 5)
    (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c) (hsupp : C.supp ⊆ B.supp) :
    conditionalGranularity i A C ≤ conditionalGranularity i A B :=
  conditionalGranularity_anti_right i A hm.isFiner hsupp

/-- Under a two-block merge with $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$,
$F_i(A|B) \le F_i(A|C)$ holds for all $i = 1, \dots, 5$. -/
theorem lemma_subsethood_fineness_right [Fintype X] [DecidableEq X] (i : Fin 5)
    (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c) (hsupp : C.supp ⊆ B.supp) :
    conditionalFineness i A B ≤ conditionalFineness i A C :=
  conditionalFineness_mono_right i A hm.isFiner hsupp

/-- Under a two-block merge with $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$ and
$C \preceq A$, $F_5(C|A) \le F_5(B|A)$. -/
theorem lemma_subsethood_fineness_sh5_left [Fintype X] [DecidableEq X]
    {A B C : EquivGranule X} {b₁ b₂ c : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c) (hCA : C.IsFiner A) (hsupp : C.supp ⊆ B.supp) :
    conditionalFineness 4 C A ≤ conditionalFineness 4 B A :=
  conditionalFineness_sh5_anti_left_of_isFiner hm.isFiner hCA hsupp

/-- Under a two-block merge with $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$,
$F_i(A|B) \le F_i(A|C)$ and $F_i(C|A) \le F_i(B|A)$ for $i \in \{1, 2, 3, 4\}$. -/
theorem lemma_subsethood_fineness [Fintype X] [DecidableEq X] {i : Fin 5} (hi : i.val < 4)
    (A : EquivGranule X) {B C : EquivGranule X} {b₁ b₂ c : Finset X}
    (hm : IsTwoBlockMerge B C b₁ b₂ c) (hsupp : C.supp ⊆ B.supp) :
    conditionalFineness i A B ≤ conditionalFineness i A C ∧
      conditionalFineness i C A ≤ conditionalFineness i B A :=
  ⟨conditionalFineness_mono_right i A hm.isFiner hsupp,
   conditionalFineness_anti_left_of_lt_four hi A hm.isFiner hsupp⟩

/-! ### Counterexamples for Section III-B Errata Documentation -/

/-- Discrete quotient granule $\{\{0\}, \{1\}\}$ on `Fin 2`. -/
def discreteGranuleFin2 : EquivGranule (Fin 2) where
  parts := {{0}, {1}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Finset.singleton_nonempty 0
    · rw [Finset.mem_singleton.mp ha']
      exact Finset.singleton_nonempty 1
  pairwiseDisjoint := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · rw [Finset.mem_singleton.mp hb']
      decide
    · rw [Finset.mem_singleton.mp ha']
      decide
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
      exact (hab rfl).elim

@[simp]
lemma discreteGranuleFin2_parts : discreteGranuleFin2.parts = {{0}, {1}} := rfl

lemma discreteGranuleFin2_isQuotient : discreteGranuleFin2.IsQuotient := by
  rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
  decide

/-- Partial granule $\{\{0\}\}$ on `Fin 2`. -/
def singleZeroGranuleFin2 : EquivGranule (Fin 2) where
  parts := {{0}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact Finset.singleton_nonempty 0
  pairwiseDisjoint := by
    simp [Set.PairwiseDisjoint, Set.Pairwise]

@[simp]
lemma singleZeroGranuleFin2_parts : singleZeroGranuleFin2.parts = {{0}} := rfl

/-- Counterexample for $i = 4$ (`sh4`) and $i = 5$ (`sh5`) in Theorem 3.2(1)–(2): on
$X = \mathrm{Fin}\ 2$, both $A = \{X\}$ (`EquivGranule.univ`) and $B = \{\{0\}, \{1\}\}$
(`discreteGranuleFin2`) are quotient granules on $X$ with $A \wedge B = B \neq \emptyset$, yet
$G_4(B|A) = G_5(B|A) = 0$ and $F_4(B|A) = F_5(B|A) = \frac{m}{n} = 1$. -/
theorem counterexample_thm3_2_sh4_sh5 :
    (EquivGranule.univ : EquivGranule (Fin 2)).IsQuotient ∧
      discreteGranuleFin2.IsQuotient ∧
      (EquivGranule.univ.meet discreteGranuleFin2) ≠ EquivGranule.empty ∧
      conditionalGranularity 3 discreteGranuleFin2 EquivGranule.univ = 0 ∧
      conditionalGranularity 4 discreteGranuleFin2 EquivGranule.univ = 0 ∧
      conditionalFineness 3 discreteGranuleFin2 EquivGranule.univ =
        minSuppRatio EquivGranule.univ discreteGranuleFin2 ∧
      conditionalFineness 4 discreteGranuleFin2 EquivGranule.univ =
        minSuppRatio EquivGranule.univ discreteGranuleFin2 := by
  have hG3 : conditionalGranularity 3 discreteGranuleFin2 EquivGranule.univ = 0 := by
    rw [conditionalGranularity_def, EquivGranule.univ_parts, Finset.sum_singleton]
    refine Finset.sum_eq_zero (fun b hb ↦ ?_)
    have hbc : bᶜ ≠ ∅ := by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · decide
      · rw [Finset.mem_singleton.mp hb']
        decide
    have hsh : atomicSubsethood 3 b (Finset.univ : Finset (Fin 2)) = 0 := by
      change sh4 b Finset.univ = 0
      rw [sh4_def, Finset.compl_univ, Finset.empty_union]
      split_ifs with h
      · exact (hbc h).elim
      · simp
    rw [hsh, mul_zero]
  have hG4 : conditionalGranularity 4 discreteGranuleFin2 EquivGranule.univ = 0 := by
    rw [conditionalGranularity_def, EquivGranule.univ_parts, Finset.sum_singleton]
    refine Finset.sum_eq_zero (fun b hb ↦ ?_)
    have hbc : bᶜ ≠ ∅ := by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · decide
      · rw [Finset.mem_singleton.mp hb']
        decide
    have hsh : atomicSubsethood 4 b (Finset.univ : Finset (Fin 2)) = 0 := by
      change sh5 b Finset.univ = 0
      rw [sh5_def, Finset.compl_univ, Finset.empty_inter]
      split_ifs with h
      · exact (hbc h).elim
      · simp
    rw [hsh, mul_zero]
  refine ⟨EquivGranule.univ_isQuotient, discreteGranuleFin2_isQuotient, ?_, hG3, hG4,
    (conditionalFineness_eq_minSuppRatio_iff 3 _ _).mpr hG3,
    (conditionalFineness_eq_minSuppRatio_iff 4 _ _).mpr hG4⟩
  intro h
  have h0 := meet_eq_empty_iff_forall_disjoint.mp h Finset.univ
    (by simp [EquivGranule.univ_parts]) {0} (by simp)
  simp at h0

/-- Partial granule $A = \{\{0, 1\}\}$ on `Fin 3`. -/
def partialGranuleAFin3 : EquivGranule (Fin 3) where
  parts := {{0, 1}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨0, by decide⟩
  pairwiseDisjoint := by simp [Set.PairwiseDisjoint, Set.Pairwise]

/-- Partial granule $B = \{\{1, 2\}\}$ on `Fin 3`. -/
def partialGranuleBFin3 : EquivGranule (Fin 3) where
  parts := {{1, 2}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨1, by decide⟩
  pairwiseDisjoint := by simp [Set.PairwiseDisjoint, Set.Pairwise]

/-- Counterexample for $i = 5$ (`sh5`) on partial granules: on $X = \mathrm{Fin}\ 3$,
$A = \{\{0, 1\}\}$ and $B = \{\{1, 2\}\}$ are not independent ($p(a_1 \cap b_1) = 1/3 > 0$), yet
$a_1 \cup b_1 = X$ implies $a_1^c \cap b_1^c = \emptyset$ and hence $G_5(B|A) = G_5(A|B) = 0$. -/
theorem counterexample_thm3_5_sh5 :
    ¬partialGranuleAFin3.AreIndependent partialGranuleBFin3 ∧
      conditionalGranularity 4 partialGranuleBFin3 partialGranuleAFin3 = 0 ∧
      conditionalGranularity 4 partialGranuleAFin3 partialGranuleBFin3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hind
    have h0 := hind {0, 1} (by simp [partialGranuleAFin3]) {1, 2} (by simp [partialGranuleBFin3])
    rw [interProb_eq_zero_iff] at h0
    revert h0
    decide
  · rw [conditionalGranularity_def]
    simp only [partialGranuleAFin3, partialGranuleBFin3, Finset.sum_singleton,
      atomicSubsethood_four, sh5_def]
    have h1 : (({1, 2} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
    have h2 : (({0, 1} : Finset (Fin 3))ᶜ ∩ ({1, 2} : Finset (Fin 3))ᶜ) = ∅ := by decide
    split_ifs with h
    · exact (h1 h).elim
    · rw [h2, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
  · rw [conditionalGranularity_def]
    simp only [partialGranuleAFin3, partialGranuleBFin3, Finset.sum_singleton,
      atomicSubsethood_four, sh5_def]
    have h1 : (({0, 1} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
    have h2 : (({1, 2} : Finset (Fin 3))ᶜ ∩ ({0, 1} : Finset (Fin 3))ᶜ) = ∅ := by decide
    split_ifs with h
    · exact (h1 h).elim
    · rw [h2, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]

/-- Counterexample showing that $G_i(B|A) = \frac{m}{n}$ does not imply $A \preceq B$ when
$|B| < |A|$ and that $F_i(B|A) \neq 1 - \frac{m}{n}$ when $A \preceq B$ has $m < n$: on
$X = \mathrm{Fin}\ 2$, $A = \{\{0\}, \{1\}\}$ (`discreteGranuleFin2`, $|A| = 2$) and
$B = \{\{0\}\}$ (`singleZeroGranuleFin2`, $|B| = 1$) satisfy $G_i(B|A) = \frac{m}{n} = \frac{1}{2}$
for all $i = 1, \dots, 5$ even though $A$ is not finer than $B$; and $B \preceq B$ satisfies
$F_i(B|B) = 0 \neq \frac{1}{2} = 1 - \frac{m}{n}$. -/
theorem counterexample_thm3_6 (i : Fin 5) :
    (conditionalGranularity i singleZeroGranuleFin2 discreteGranuleFin2 =
        minSuppRatio discreteGranuleFin2 singleZeroGranuleFin2 ∧
      ¬discreteGranuleFin2.IsFiner singleZeroGranuleFin2) ∧
    (singleZeroGranuleFin2.IsFiner singleZeroGranuleFin2 ∧
      conditionalFineness i singleZeroGranuleFin2 singleZeroGranuleFin2 ≠
        1 - minSuppRatio singleZeroGranuleFin2 singleZeroGranuleFin2) := by
  have hmin : minSuppRatio discreteGranuleFin2 singleZeroGranuleFin2 = 1 / 2 := by
    rw [minSuppRatio_def]
    have hA : discreteGranuleFin2.supp.card = 2 := by
      rw [EquivGranule.card_supp]; decide
    have hB : singleZeroGranuleFin2.supp.card = 1 := by
      rw [EquivGranule.card_supp]; decide
    rw [hA, hB, Fintype.card_fin]
    norm_num
  have hminB : minSuppRatio singleZeroGranuleFin2 singleZeroGranuleFin2 = 1 / 2 := by
    rw [minSuppRatio_def]
    have hB : singleZeroGranuleFin2.supp.card = 1 := by
      rw [EquivGranule.card_supp]; decide
    rw [hB, Fintype.card_fin]
    norm_num
  refine ⟨⟨?_, ?_⟩, ⟨EquivGranule.IsFiner.refl _, ?_⟩⟩
  · rw [conditionalGranularity_def]
    have hpartsA : discreteGranuleFin2.parts = {{0}, {1}} := rfl
    have hpartsB : singleZeroGranuleFin2.parts = {{0}} := rfl
    rw [hpartsA, hpartsB, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
    have hsh0 : atomicSubsethood i ({0} : Finset (Fin 2)) {0} = 1 :=
      (atomicSubsethood_eq_one_iff i {0} {0}).mpr (Finset.Subset.refl _)
    have hp0 : interProb ({0} : Finset (Fin 2)) {0} = 1 / 2 := by
      rw [interProb_def, Finset.inter_self, Finset.card_singleton, Fintype.card_fin]
      norm_num
    have hp1 : interProb ({1} : Finset (Fin 2)) {0} = 0 := by
      rw [interProb_eq_zero_iff]
      decide
    rw [hsh0, hp0, hp1, hmin]
    ring
  · intro hfin
    rcases EquivGranule.isFiner_iff_parts.mp hfin {1} (by simp [discreteGranuleFin2]) with
      ⟨b, hb, hsub⟩
    rw [show singleZeroGranuleFin2.parts = {{0}} from rfl, Finset.mem_singleton] at hb
    subst hb
    have h10 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hsub (Finset.mem_singleton_self 1)
    revert h10
    decide
  · rw [conditionalFineness_eq_zero_of_isFiner i (EquivGranule.IsFiner.refl _), hminB]
    norm_num

/-- Quotient granule $A = \{\{0, 2, 3\}, \{1\}, \{4\}\}$ on `Fin 5` for the $i = 5$ monotonicity
counterexample. -/
def granuleAFin5 : EquivGranule (Fin 5) where
  parts := {{0, 2, 3}, {1}, {4}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨0, by decide⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨1, by decide⟩
      · rw [Finset.mem_singleton.mp ha]
        exact ⟨4, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb hab
    change Disjoint a b
    revert a b
    decide

/-- Quotient granule $B = \{\{2, 3\}, \{4\}, \{0\}, \{1\}\}$ on `Fin 5`. -/
def granuleBFin5 : EquivGranule (Fin 5) where
  parts := {{2, 3}, {4}, {0}, {1}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨2, by decide⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨4, by decide⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ⟨0, by decide⟩
        · rw [Finset.mem_singleton.mp ha]
          exact ⟨1, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb hab
    change Disjoint a b
    revert a b
    decide

/-- Quotient granule $C = \{\{2, 3\}, \{4\}, \{0, 1\}\}$ on `Fin 5`, obtained from `granuleBFin5`
by merging $\{0\}$ and $\{1\}$ into $\{0, 1\}$. -/
def granuleCFin5 : EquivGranule (Fin 5) where
  parts := {{2, 3}, {4}, {0, 1}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨2, by decide⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨4, by decide⟩
      · rw [Finset.mem_singleton.mp ha]
        exact ⟨0, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb hab
    change Disjoint a b
    revert a b
    decide

@[simp]
lemma granuleAFin5_parts : granuleAFin5.parts = {{0, 2, 3}, {1}, {4}} := rfl

@[simp]
lemma granuleBFin5_parts : granuleBFin5.parts = {{2, 3}, {4}, {0}, {1}} := rfl

@[simp]
lemma granuleCFin5_parts : granuleCFin5.parts = {{2, 3}, {4}, {0, 1}} := rfl

lemma granuleAFin5_isQuotient : granuleAFin5.IsQuotient := by
  rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
  decide

lemma granuleBFin5_isQuotient : granuleBFin5.IsQuotient := by
  rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
  decide

lemma granuleCFin5_isQuotient : granuleCFin5.IsQuotient := by
  rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
  decide

lemma granuleBFin5_isTwoBlockMerge_granuleCFin5 :
    IsTwoBlockMerge granuleBFin5 granuleCFin5 {0} {1} {0, 1} := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro b hb hb0 hb1
  revert b
  decide

private def sh5TermNat60Fin5 (b a : Finset (Fin 5)) : ℕ :=
  (a ∩ b).card * (aᶜ ∩ bᶜ).card * (if bᶜ.card = 3 then 4 else 3)

private lemma cast_sh5TermNat60Fin5 {b a : Finset (Fin 5)} (hbc : bᶜ.card = 3 ∨ bᶜ.card = 4) :
    (sh5TermNat60Fin5 b a : ℝ) / 60 = interProb a b * atomicSubsethood 4 b a := by
  unfold sh5TermNat60Fin5
  rw [interProb_def, atomicSubsethood_four, sh5_def, Fintype.card_fin]
  rcases hbc with h3 | h4
  · have hne : bᶜ ≠ ∅ := by intro h; simp [h] at h3
    simp only [h3, hne, ↓reduceIte]
    push_cast
    ring
  · have hne : bᶜ ≠ ∅ := by intro h; simp [h] at h4
    simp only [h4, hne, ↓reduceIte, Nat.reduceEqDiff]
    push_cast
    ring

private lemma conditionalGranularity_sh5_eq_nat_sum_div60 (B A : EquivGranule (Fin 5))
    (hB : ∀ b ∈ B.parts, bᶜ.card = 3 ∨ bᶜ.card = 4) :
    conditionalGranularity 4 B A =
      ((∑ a ∈ A.parts, ∑ b ∈ B.parts, sh5TermNat60Fin5 b a : ℕ) : ℝ) / 60 := by
  rw [conditionalGranularity_def, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  exact (cast_sh5TermNat60Fin5 (hB b hb)).symm

lemma conditionalGranularity_sh5_granuleBFin5 :
    conditionalGranularity 4 granuleBFin5 granuleAFin5 = 23 / 30 := by
  rw [conditionalGranularity_sh5_eq_nat_sum_div60 _ _ (by decide)]
  have h : (∑ a ∈ granuleAFin5.parts, ∑ b ∈ granuleBFin5.parts, sh5TermNat60Fin5 b a : ℕ) =
      46 := by decide
  rw [h]
  norm_num

lemma conditionalGranularity_sh5_granuleCFin5 :
    conditionalGranularity 4 granuleCFin5 granuleAFin5 = 11 / 15 := by
  rw [conditionalGranularity_sh5_eq_nat_sum_div60 _ _ (by decide)]
  have h : (∑ a ∈ granuleAFin5.parts, ∑ b ∈ granuleCFin5.parts, sh5TermNat60Fin5 b a : ℕ) =
      44 := by decide
  rw [h]
  norm_num

/-- Counterexample for $i = 5$ (`sh5`) under arbitrary coarsening $B \preceq C$: although $A, B, C$
are quotient granules on `Fin 5` and $B \preceq C$ via a single two-block merge
(`granuleBFin5_isTwoBlockMerge_granuleCFin5`), $G_5(B|A) = 23/30 > 22/30 = 11/15 = G_5(C|A)$ and
$F_5(C|A) = 4/15 > 7/30 = F_5(B|A)$, violating (A3) for $G_5$ and (A3$'$) for $F_5$ when
$C \preceq A$ does not hold. -/
theorem counterexample_thm3_9_sh5_A3 :
    granuleAFin5.IsQuotient ∧ granuleBFin5.IsQuotient ∧ granuleCFin5.IsQuotient ∧
      granuleBFin5.IsFiner granuleCFin5 ∧
      conditionalGranularity 4 granuleCFin5 granuleAFin5 <
        conditionalGranularity 4 granuleBFin5 granuleAFin5 ∧
      conditionalFineness 4 granuleBFin5 granuleAFin5 <
        conditionalFineness 4 granuleCFin5 granuleAFin5 := by
  refine ⟨granuleAFin5_isQuotient, granuleBFin5_isQuotient, granuleCFin5_isQuotient,
    granuleBFin5_isTwoBlockMerge_granuleCFin5.isFiner, ?_, ?_⟩
  · rw [conditionalGranularity_sh5_granuleBFin5, conditionalGranularity_sh5_granuleCFin5]
    norm_num
  · rw [conditionalFineness_def, conditionalFineness_def,
      minSuppRatio_eq_one_of_isQuotient granuleAFin5_isQuotient granuleBFin5_isQuotient,
      minSuppRatio_eq_one_of_isQuotient granuleAFin5_isQuotient granuleCFin5_isQuotient,
      conditionalGranularity_sh5_granuleBFin5, conditionalGranularity_sh5_granuleCFin5]
    norm_num

/-- Discrete quotient granule `{{0}, {1}, {2}}` on `Fin 3`. -/
def discreteGranuleFin3 : EquivGranule (Fin 3) where
  parts := {{0}, {1}, {2}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨0, by decide⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨1, by decide⟩
      · rw [Finset.mem_singleton.mp ha]
        exact ⟨2, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb _
    change Disjoint a b
    revert a b
    decide

/-- Two-block merged quotient granule `{{0, 1}, {2}}` on `Fin 3`. -/
def mergedGranuleFin3 : EquivGranule (Fin 3) where
  parts := {{0, 1}, {2}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton.mp ha]
      exact ⟨2, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb _
    change Disjoint a b
    revert a b
    decide

/-- Counterexample to the literal inequality $F_i(B|A) \le F_i(A|C)$ printed in Lemma 3.8(2)
(in place of $F_i(C|A) \le F_i(B|A)$): on `Fin 3`, merging $\{0\}, \{1\}$ of
$B = \{\{0\}, \{1\}, \{2\}\}$ into $\{0, 1\}$ gives $C = \{\{0, 1\}, \{2\}\}$, and for
$A = \{\{0, 1\}\}$ we have $F_i(A|C) = 0 < F_i(B|A)$ for all $i = 1, \dots, 5$. -/
theorem counterexample_lem3_8_typo (i : Fin 5) :
    IsTwoBlockMerge discreteGranuleFin3 mergedGranuleFin3 {0} {1} {0, 1} ∧
      conditionalFineness i partialGranuleAFin3 mergedGranuleFin3 <
        conditionalFineness i discreteGranuleFin3 partialGranuleAFin3 := by
  have hm : IsTwoBlockMerge discreteGranuleFin3 mergedGranuleFin3 {0} {1} {0, 1} := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro b hb hb0 hb1
    revert b
    decide
  have hnotAB : ¬partialGranuleAFin3.IsFiner discreteGranuleFin3 := by
    intro h
    rcases EquivGranule.isFiner_iff_parts.mp h {0, 1} (by decide) with ⟨b, hb, hsub⟩
    revert b
    decide
  have hcard : partialGranuleAFin3.supp.card ≤ discreteGranuleFin3.supp.card := by
    rw [EquivGranule.card_supp, EquivGranule.card_supp]
    decide
  have hF_AC : conditionalFineness i partialGranuleAFin3 mergedGranuleFin3 = 0 := by
    rw [conditionalFineness_def, minSuppRatio_def, conditionalGranularity_def]
    have hC : mergedGranuleFin3.supp.card = 3 := by rw [EquivGranule.card_supp]; decide
    have hA : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    rw [hC, hA]
    have hsum : (∑ c ∈ mergedGranuleFin3.parts, ∑ a ∈ partialGranuleAFin3.parts,
        interProb c a * atomicSubsethood i a c) = 2 / 3 := by
      have hpartsC : mergedGranuleFin3.parts = insert ({0, 1} : Finset (Fin 3)) {{2}} := rfl
      have hpartsA : partialGranuleAFin3.parts = {{0, 1}} := rfl
      rw [hpartsC, Finset.sum_insert (by decide), Finset.sum_singleton, hpartsA,
        Finset.sum_singleton, Finset.sum_singleton]
      rw [(atomicSubsethood_eq_one_iff i {0, 1} {0, 1}).mpr Finset.Subset.rfl, mul_one]
      have hp0 : interProb ({2} : Finset (Fin 3)) {0, 1} = 0 :=
        interProb_eq_zero_iff.mpr (by decide)
      have hp1 : interProb ({0, 1} : Finset (Fin 3)) {0, 1} = 2 / 3 := by
        rw [interProb_def, Fintype.card_fin]
        norm_num
      rw [hp0, zero_mul, add_zero, hp1]
    rw [hsum, Fintype.card_fin]
    norm_num
  have hF_BA_pos : 0 < conditionalFineness i discreteGranuleFin3 partialGranuleAFin3 := by
    refine lt_of_le_of_ne (conditionalFineness_nonneg i _ _) fun h0 ↦ hnotAB ?_
    exact (isFiner_iff_conditionalFineness_eq_zero i hcard).mpr h0.symm
  exact ⟨hm, hF_AC.symm ▸ hF_BA_pos⟩

/-- Quotient granule `{{0, 2}, {1}}` on `Fin 3`. -/
def granuleA02_1Fin3 : EquivGranule (Fin 3) where
  parts := {{0, 2}, {1}}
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

/-- Counterexample to Lemma 3.8(1) (`Subsethood_Measures_of_Spatial_Granules.tex`, line 406),
which prints $F_i(A|C) \le F_i(A|B)$ instead of $F_i(A|B) \le F_i(A|C)$: on `Fin 3`, merging
$\{0\}, \{1\}$ of $B = \{\{0\}, \{1\}, \{2\}\}$ into $\{0, 1\}$ gives $C = \{\{0, 1\}, \{2\}\}$,
and for $A = \{\{0, 2\}, \{1\}\}$ we have $C \not\preceq A$ while $B \preceq A$, so
$F_i(A|B) = 0 < F_i(A|C)$ for all $i = 1, \dots, 5$. -/
theorem counterexample_lem3_8_part1 (i : Fin 5) :
    IsTwoBlockMerge discreteGranuleFin3 mergedGranuleFin3 {0} {1} {0, 1} ∧
      conditionalFineness i granuleA02_1Fin3 discreteGranuleFin3 <
        conditionalFineness i granuleA02_1Fin3 mergedGranuleFin3 := by
  have hm : IsTwoBlockMerge discreteGranuleFin3 mergedGranuleFin3 {0} {1} {0, 1} := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro b hb hb0 hb1
    revert b
    decide
  have hAQ : granuleA02_1Fin3.IsQuotient := by
    rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
    decide
  have hBQ : discreteGranuleFin3.IsQuotient := by
    rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
    decide
  have hCQ : mergedGranuleFin3.IsQuotient := by
    rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
    decide
  have hBA : discreteGranuleFin3.IsFiner granuleA02_1Fin3 := by
    rw [EquivGranule.isFiner_iff_parts]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨{0, 2}, by decide, by decide⟩
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨{1}, by decide, by decide⟩
      · rw [Finset.mem_singleton.mp hb]
        exact ⟨{0, 2}, by decide, by decide⟩
  have hnotCA : ¬mergedGranuleFin3.IsFiner granuleA02_1Fin3 := by
    intro h
    rcases EquivGranule.isFiner_iff_parts.mp h {0, 1} (by decide) with ⟨a, ha, hsub⟩
    revert a
    decide
  have hF_AB : conditionalFineness i granuleA02_1Fin3 discreteGranuleFin3 = 0 :=
    (isFiner_iff_conditionalFineness_eq_zero_of_isQuotient i hBQ hAQ).mp hBA
  have hF_AC_pos : 0 < conditionalFineness i granuleA02_1Fin3 mergedGranuleFin3 := by
    refine lt_of_le_of_ne (conditionalFineness_nonneg i _ _) fun h0 ↦ hnotCA ?_
    exact (isFiner_iff_conditionalFineness_eq_zero_of_isQuotient i hCQ hAQ).mpr h0.symm
  exact ⟨hm, hF_AB.symm ▸ hF_AC_pos⟩

/-- Partial granule `{{0}}` on `Fin 3`. -/
def partialGranuleZeroFin3 : EquivGranule (Fin 3) where
  parts := {{0}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨0, by decide⟩
  pairwiseDisjoint := by simp [Set.PairwiseDisjoint, Set.Pairwise]

/-- Partial granule `{{1}}` on `Fin 3`. -/
def partialGranuleOneFin3 : EquivGranule (Fin 3) where
  parts := {{1}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨1, by decide⟩
  pairwiseDisjoint := by simp [Set.PairwiseDisjoint, Set.Pairwise]

/-- Partial granule `{{0}, {2}}` on `Fin 3`. -/
def partialGranuleZeroTwoFin3 : EquivGranule (Fin 3) where
  parts := {{0}, {2}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton.mp ha]
      exact ⟨2, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb _
    change Disjoint a b
    revert a b
    decide

/-- Counterexample showing why $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$
($b_l \cup b_{l+1} = c_l$) is required on partial granules in Lemma 3.7(2), Lemma 3.8(1),
Theorem 3.9(A4), and Theorem 3.10(A4$'$): on `Fin 3`, $B = \{\{0\}\}$ (`partialGranuleZeroFin3`)
is finer than $C = \{\{0, 1\}\}$ (`partialGranuleAFin3`) with
$\mathrm{supp}(B) = \{0\} \subsetneq \{0, 1\} = \mathrm{supp}(C)$, and for $A = \{\{1\}\}$
(`partialGranuleOneFin3`) we have $G_i(A|B) = 0 < G_i(A|C)$ and
$F_i(A|C) < \frac{1}{3} = F_i(A|B)$ for all $i \in \{1, \dots, 5\}$. -/
theorem counterexample_partial_supp_A4 (i : Fin 5) :
    partialGranuleZeroFin3.IsFiner partialGranuleAFin3 ∧
      ¬partialGranuleAFin3.supp ⊆ partialGranuleZeroFin3.supp ∧
      conditionalGranularity i partialGranuleOneFin3 partialGranuleZeroFin3 <
        conditionalGranularity i partialGranuleOneFin3 partialGranuleAFin3 ∧
      conditionalFineness i partialGranuleOneFin3 partialGranuleAFin3 <
        conditionalFineness i partialGranuleOneFin3 partialGranuleZeroFin3 := by
  have hBC : partialGranuleZeroFin3.IsFiner partialGranuleAFin3 := by
    rw [EquivGranule.isFiner_iff_parts]
    intro b hb
    rw [show partialGranuleZeroFin3.parts = {{0}} from rfl, Finset.mem_singleton] at hb
    subst hb
    exact ⟨{0, 1}, by simp [partialGranuleAFin3], by decide⟩
  have hnotSupp : ¬partialGranuleAFin3.supp ⊆ partialGranuleZeroFin3.supp := by
    intro h
    have h1 : (1 : Fin 3) ∈ partialGranuleAFin3.supp := by
      rw [EquivGranule.mem_supp]
      exact ⟨{0, 1}, by simp [partialGranuleAFin3], by decide⟩
    have h1' := h h1
    rw [EquivGranule.mem_supp] at h1'
    rcases h1' with ⟨b, hb, h1b⟩
    rw [show partialGranuleZeroFin3.parts = {{0}} from rfl, Finset.mem_singleton] at hb
    subst hb
    revert h1b
    decide
  have hG_AB : conditionalGranularity i partialGranuleOneFin3 partialGranuleZeroFin3 = 0 := by
    rw [conditionalGranularity_def]
    have hB : partialGranuleZeroFin3.parts = {{0}} := rfl
    have hA : partialGranuleOneFin3.parts = {{1}} := rfl
    rw [hB, hA, Finset.sum_singleton, Finset.sum_singleton]
    have hp0 : interProb ({0} : Finset (Fin 3)) {1} = 0 :=
      interProb_eq_zero_iff.mpr (by decide)
    rw [hp0, zero_mul]
  have hsh_pos : 0 < atomicSubsethood i ({1} : Finset (Fin 3)) {0, 1} := by
    fin_cases i <;> dsimp
    · rw [sh1_def, Fintype.card_fin]
      positivity
    · rw [sh2_def]
      have hne : ({0, 1} : Finset (Fin 3)) ≠ ∅ := by decide
      have hc1 : (({0, 1} : Finset (Fin 3)) ∩ {1}).card = 1 := by decide
      have hc2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      simp only [hne, ↓reduceIte, hc1, hc2]
      norm_num
    · rw [sh3_def]
      have hne : (({0, 1} : Finset (Fin 3)) ∪ {1}) ≠ ∅ := by decide
      simp only [hne, ↓reduceIte]
      positivity
    · rw [sh4_def]
      have hne : (({0, 1} : Finset (Fin 3))ᶜ ∪ ({1} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
      have hc1 : (({0, 1} : Finset (Fin 3))ᶜ).card = 1 := by decide
      have hc2 : (({0, 1} : Finset (Fin 3))ᶜ ∪ ({1} : Finset (Fin 3))ᶜ).card = 2 := by decide
      simp only [hne, ↓reduceIte, hc1, hc2]
      norm_num
    · rw [sh5_def]
      have hne : (({1} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
      have hc1 : (({0, 1} : Finset (Fin 3))ᶜ ∩ ({1} : Finset (Fin 3))ᶜ).card = 1 := by decide
      have hc2 : (({1} : Finset (Fin 3))ᶜ).card = 2 := by decide
      simp only [hne, ↓reduceIte, hc1, hc2]
      norm_num
  have hG_AC_pos : 0 < conditionalGranularity i partialGranuleOneFin3 partialGranuleAFin3 := by
    rw [conditionalGranularity_def]
    have hC : partialGranuleAFin3.parts = {{0, 1}} := rfl
    have hA : partialGranuleOneFin3.parts = {{1}} := rfl
    rw [hC, hA, Finset.sum_singleton, Finset.sum_singleton]
    have hp : interProb ({0, 1} : Finset (Fin 3)) {1} = 1 / 3 := by
      rw [interProb_def, Fintype.card_fin]
      norm_num
    rw [hp]
    exact mul_pos (by norm_num) hsh_pos
  have hminAB : minSuppRatio partialGranuleZeroFin3 partialGranuleOneFin3 = 1 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleOneFin3.supp.card = 1 := by rw [EquivGranule.card_supp]; decide
    have hB : partialGranuleZeroFin3.supp.card = 1 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hB, Fintype.card_fin]
    norm_num
  have hminAC : minSuppRatio partialGranuleAFin3 partialGranuleOneFin3 = 1 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleOneFin3.supp.card = 1 := by rw [EquivGranule.card_supp]; decide
    have hC : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hC, Fintype.card_fin]
    norm_num
  have hF_lt : conditionalFineness i partialGranuleOneFin3 partialGranuleAFin3 <
      conditionalFineness i partialGranuleOneFin3 partialGranuleZeroFin3 := by
    rw [conditionalFineness_def, conditionalFineness_def, hminAB, hminAC, hG_AB]
    linarith
  exact ⟨hBC, hnotSupp, hG_AB.symm ▸ hG_AC_pos, hF_lt⟩

/-- Counterexample showing why $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$ is required for
left-antitonicity (A3$'$) of $F_i(\cdot|A)$ on partial granules (Theorem 3.10): on `Fin 3`,
$B = \{\{0\}\} \preceq C = \{\{0\}, \{2\}\}$ with $A = \{\{0, 1\}\}$ satisfies
$G_i(B|A) = G_i(C|A)$ yet $\frac{m_{A,B}}{n} = \frac{1}{3} < \frac{2}{3} = \frac{m_{A,C}}{n}$,
so $F_i(B|A) < F_i(C|A)$ for all $i \in \{1, \dots, 5\}$. -/
theorem counterexample_partial_supp_A3' (i : Fin 5) :
    partialGranuleZeroFin3.IsFiner partialGranuleZeroTwoFin3 ∧
      ¬partialGranuleZeroTwoFin3.supp ⊆ partialGranuleZeroFin3.supp ∧
      conditionalFineness i partialGranuleZeroFin3 partialGranuleAFin3 <
        conditionalFineness i partialGranuleZeroTwoFin3 partialGranuleAFin3 := by
  have hBC : partialGranuleZeroFin3.IsFiner partialGranuleZeroTwoFin3 := by
    rw [EquivGranule.isFiner_iff_parts]
    intro b hb
    rw [show partialGranuleZeroFin3.parts = {{0}} from rfl, Finset.mem_singleton] at hb
    subst hb
    exact ⟨{0}, by decide, Finset.Subset.refl _⟩
  have hnotSupp : ¬partialGranuleZeroTwoFin3.supp ⊆ partialGranuleZeroFin3.supp := by
    intro h
    have h2 : (2 : Fin 3) ∈ partialGranuleZeroTwoFin3.supp := by
      rw [EquivGranule.mem_supp]
      exact ⟨{2}, by decide, by decide⟩
    have h2' := h h2
    rw [EquivGranule.mem_supp] at h2'
    rcases h2' with ⟨b, hb, h2b⟩
    rw [show partialGranuleZeroFin3.parts = {{0}} from rfl, Finset.mem_singleton] at hb
    subst hb
    revert h2b
    decide
  have hG_eq : conditionalGranularity i partialGranuleZeroTwoFin3 partialGranuleAFin3 =
      conditionalGranularity i partialGranuleZeroFin3 partialGranuleAFin3 := by
    rw [conditionalGranularity_def, conditionalGranularity_def]
    have hA : partialGranuleAFin3.parts = {{0, 1}} := rfl
    have hC : partialGranuleZeroTwoFin3.parts = insert ({0} : Finset (Fin 3)) {{2}} := rfl
    have hB : partialGranuleZeroFin3.parts = {{0}} := rfl
    rw [hA, hC, hB, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hp2 : interProb ({0, 1} : Finset (Fin 3)) {2} = 0 :=
      interProb_eq_zero_iff.mpr (by decide)
    rw [hp2, zero_mul, add_zero]
  have hminAB : minSuppRatio partialGranuleAFin3 partialGranuleZeroFin3 = 1 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hB : partialGranuleZeroFin3.supp.card = 1 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hB, Fintype.card_fin]
    norm_num
  have hminAC : minSuppRatio partialGranuleAFin3 partialGranuleZeroTwoFin3 = 2 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleAFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    have hC : partialGranuleZeroTwoFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hC, Fintype.card_fin]
    norm_num
  refine ⟨hBC, hnotSupp, ?_⟩
  rw [conditionalFineness_def, conditionalFineness_def, hminAB, hminAC, hG_eq]
  norm_num

/-- Partial granule `{{0}, {1}}` on `Fin 3`. -/
def partialGranuleZeroOneFin3 : EquivGranule (Fin 3) where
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

/-- Partial granule `{{2}}` on `Fin 3`. -/
def partialGranuleTwoFin3 : EquivGranule (Fin 3) where
  parts := {{2}}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨2, by decide⟩
  pairwiseDisjoint := by simp [Set.PairwiseDisjoint, Set.Pairwise]

@[simp]
lemma partialGranuleAFin3_parts : partialGranuleAFin3.parts = {{0, 1}} := rfl

@[simp]
lemma discreteGranuleFin3_parts : discreteGranuleFin3.parts = {{0}, {1}, {2}} := rfl

@[simp]
lemma partialGranuleZeroFin3_parts : partialGranuleZeroFin3.parts = {{0}} := rfl

@[simp]
lemma partialGranuleZeroTwoFin3_parts : partialGranuleZeroTwoFin3.parts = {{0}, {2}} := rfl

@[simp]
lemma partialGranuleZeroOneFin3_parts : partialGranuleZeroOneFin3.parts = {{0}, {1}} := rfl

/-- Literal two-block merge counterexample for Lemma 3.7(2) and repaired Lemma 3.8(1) when
$b_l \cup b_{l+1} \subsetneq c_l$: on `Fin 3`, $B = \{\{0\}, \{1\}\}$ and $C = \{\{0, 1, 2\}\}$
satisfy `IsTwoBlockMerge B C {0} {1} Finset.univ` with $\{0\} \cup \{1\} \subsetneq \{0, 1, 2\}$,
yet for $A = \{\{2\}\}$ we have $G_i(A|B) = 0 < G_i(A|C)$ and $F_i(A|C) < F_i(A|B)$ for
$i \in \{1, 2, 3\}$. -/
theorem counterexample_lem3_7_strict_subset {i : Fin 5} (hi : i.val < 3) :
    IsTwoBlockMerge partialGranuleZeroOneFin3 EquivGranule.univ {0} {1} Finset.univ ∧
      conditionalGranularity i partialGranuleTwoFin3 partialGranuleZeroOneFin3 <
        conditionalGranularity i partialGranuleTwoFin3 EquivGranule.univ ∧
      conditionalFineness i partialGranuleTwoFin3 EquivGranule.univ <
        conditionalFineness i partialGranuleTwoFin3 partialGranuleZeroOneFin3 := by
  have hm : IsTwoBlockMerge partialGranuleZeroOneFin3 EquivGranule.univ {0} {1} Finset.univ := by
    refine ⟨by decide, by decide, by decide, by simp [EquivGranule.univ_parts],
      Finset.subset_univ _, ?_⟩
    intro b hb hb0 hb1
    revert b
    decide
  have hG_AB : conditionalGranularity i partialGranuleTwoFin3 partialGranuleZeroOneFin3 = 0 := by
    rw [conditionalGranularity_def]
    have hB : partialGranuleZeroOneFin3.parts = insert ({0} : Finset (Fin 3)) {{1}} := rfl
    have hA : partialGranuleTwoFin3.parts = {{2}} := rfl
    rw [hB, hA, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton]
    have hp0 : interProb ({0} : Finset (Fin 3)) {2} = 0 := interProb_eq_zero_iff.mpr (by decide)
    have hp1 : interProb ({1} : Finset (Fin 3)) {2} = 0 := interProb_eq_zero_iff.mpr (by decide)
    rw [hp0, hp1, zero_mul, zero_mul, add_zero]
  have hG_AC_pos : 0 < conditionalGranularity i partialGranuleTwoFin3 EquivGranule.univ := by
    rw [conditionalGranularity_univ_right, granularity_eq_sum_sq_of_lt_three hi]
    have hA : partialGranuleTwoFin3.parts = {{2}} := rfl
    rw [hA, Finset.sum_singleton, Finset.card_singleton, Fintype.card_fin]
    norm_num
  have hminAB : minSuppRatio partialGranuleZeroOneFin3 partialGranuleTwoFin3 = 1 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleTwoFin3.supp.card = 1 := by rw [EquivGranule.card_supp]; decide
    have hB : partialGranuleZeroOneFin3.supp.card = 2 := by rw [EquivGranule.card_supp]; decide
    rw [hA, hB, Fintype.card_fin]
    norm_num
  have hminAC : minSuppRatio (EquivGranule.univ : EquivGranule (Fin 3))
      partialGranuleTwoFin3 = 1 / 3 := by
    rw [minSuppRatio_def]
    have hA : partialGranuleTwoFin3.supp.card = 1 := by rw [EquivGranule.card_supp]; decide
    have hC : (EquivGranule.univ : EquivGranule (Fin 3)).supp.card = 3 := by
      rw [EquivGranule.univ_supp, Finset.card_univ, Fintype.card_fin]
    rw [hA, hC, Fintype.card_fin]
    norm_num
  refine ⟨hm, hG_AB.symm ▸ hG_AC_pos, ?_⟩
  rw [conditionalFineness_def, conditionalFineness_def, hminAB, hminAC, hG_AB]
  linarith

end Papers.arxiv_2309_02662
