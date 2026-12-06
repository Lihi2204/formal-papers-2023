module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, "Some new results concerning the valences
of (super) edge-magic graphs", arXiv:2306.15986 (v1), https://arxiv.org/abs/2306.15986v1. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2306_15986.Defs
public import Papers.arxiv_2306_15986.StarsIsomorphic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type Partition, Super Edge-Magic Valences, and Perfect Deficiencies of Stars

Formalization under standard Lean axioms of the second half of Section 3 (lines 544–721) of
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, *Some new results concerning the valences of
(super) edge-magic graphs* (`arXiv:2306.15986v1`):
- the label intervals $S_1^f, S_2^f, S_3^f$, the type-1 / type-2 partition $T_1 \sqcup T_2$ of
  super edge-magic labelings of $K_{1, n} \sqcup lK_1$, and the complementation bijection
  $T_1 \simeq T_2$;
- preservation of consecutive valences under complementation;
- consecutiveness and exact interval formulas for $S(T_1)$, $S(T_2)$, $\sigma_G$, and $I_G$;
- the perfection criterion $n \le 2l + 2$ ($2l + 3 \ge n + 1$, whereas line 720 wrote
  $2l + 3 \ge n + 2$; see `README.md#formalization-notes`) and exact closed-form evaluations of both
  $\mu_p^s(K_{1, n}) = \lfloor (n - 1) / 2 \rfloor$ and $\widetilde{\mu}_p^s(K_{1, n})$.

## Main declarations

- **Sets $S_1^f, S_2^f, S_3^f$ and partition $T_1 \sqcup T_2$**:
  `Papers.arxiv_2306_15986.starSetOne`,
  `Papers.arxiv_2306_15986.starSetTwo`,
  `Papers.arxiv_2306_15986.starSetThree`,
  `Papers.arxiv_2306_15986.typeOneLabelings`,
  `Papers.arxiv_2306_15986.typeTwoLabelings`,
  `Papers.arxiv_2306_15986.typeOne_typeTwo_partition`,
  `Papers.arxiv_2306_15986.typeOneEquivTypeTwo`,
  `Papers.arxiv_2306_15986.exists_bijective_typeOne_typeTwo`,
  `Papers.arxiv_2306_15986.compl_valences_consecutive_starUnion`,
  `Papers.arxiv_2306_15986.compl_valences_consecutive_symm_starUnion`.
- **Valence sets $S(T_1)$, $S(T_2)$, interval $I_G$, and perfect super edge-magic deficiencies**:
  `Papers.arxiv_2306_15986.typeOneValences`,
  `Papers.arxiv_2306_15986.typeTwoValences`,
  `Papers.arxiv_2306_15986.typeOneValences_eq_Icc`,
  `Papers.arxiv_2306_15986.typeTwoValences_eq_Icc`,
  `Papers.arxiv_2306_15986.superEdgeMagicValences_starUnion_eq_union`,
  `Papers.arxiv_2306_15986.superEdgeMagicInterval_starUnion_eq_Icc`,
  `Papers.arxiv_2306_15986.isPerfectSuperEdgeMagic_starUnion_iff`,
  `Papers.arxiv_2306_15986.counterexample_starUnion_two_zero_perfectSuperEdgeMagic`,
  `Papers.arxiv_2306_15986.perfectSuperEdgeMagicDeficiency_star_eq`,
  `Papers.arxiv_2306_15986.strongPerfectSuperEdgeMagicDeficiency_star_eq`.

## Source correspondence

Corresponds to Section 3 (lines 544–721) of
`valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`):
- Sets $S_1^f, S_2^f, S_3^f$, partition $T_1 \cup T_2$, and bijection $T_1 \to T_2$
  (lines 544–644).
- Complementary consecutive valences, consecutiveness of $S(T_1)$ and $S(T_2)$, and perfection
  criterion for $K_{1, n} \cup lK_1$ (lines 646–720).

## Formalization Notes

1. **Definitions of $S_1^f$ and $S_3^f$ (Section 3, lines 548–549)**: Line 548 of
   `arXiv:2306.15986v1` writes $S_1^f = [1, f(y_1)]$ and
   $S_3^f = [1, n + l + 1] \setminus (S_1^f \cup S_1^f)$, whereas the partition statement (lines
   554–559) and line 572 ($f(x) < f(y_1)$ for $f \in T_1$) use the strict lower interval
   $S_1^f = [1, f(y_1) - 1]$ and $S_3^f = [1, n + l + 1] \setminus (S_1^f \cup S_2^f) =
   [f(y_n) + 1, n + l + 1]$.
2. **Adjacent-interval boundary in the perfection criterion (Section 3, line 720)**: From
   $\max \gamma(T_1) = 2l + 3$ and $\min \gamma(T_2) = n + 2$ (lines 714–719), the integer
   intervals $[3, 2l + 3]$ and $[n + 2, n + 2l + 2]$ form a single consecutive integer interval
   $[3, n + 2l + 2]$ (without a gap between $2l + 3$ and $n + 2$) if and only if
   $(2l + 3) + 1 \ge n + 2$, i.e., $n \le 2l + 2$ (`2l + 3 ≥ n + 1`), rather than $2l + 3 \ge n + 2$
   ($n \le 2l + 1$). For instance, at $n = 2, l = 0$ ($K_{1, 2}$), $I_G = \sigma_G = [8, 9]$ is
   perfect super edge-magic while $2l + 3 = 3 < 4 = n + 2$
   (`counterexample_starUnion_two_zero_perfectSuperEdgeMagic`; at $n = 4, l = 1$,
   $K_{1, 4} \cup K_1$ likewise has $I_G = \sigma_G = [13, 18]$). See
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_15986

open SimpleGraph

section TypePartitionAndValences

/-- Lower label interval $S_1^f = [1, y_{\min}(f) - 1]$ strictly below the leaf block. -/
@[nolint defsWithUnderscore]
noncomputable def starSetOne {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) : Set ℕ :=
  Set.Icc 1 (leafMin f - 1)

lemma starSetOne_def {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :
    starSetOne f = Set.Icc 1 (leafMin f - 1) := by
  rfl

@[simp, grind =]
lemma mem_starSetOne_iff {n l : ℕ}
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {y : ℕ} :
    y ∈ starSetOne f ↔ 1 ≤ y ∧ y ≤ leafMin f - 1 :=
  Set.mem_Icc

/-- Leaf label set $S_2^f = \{f(y_i) : i \in [1, n]\}$. -/
@[nolint defsWithUnderscore]
def starSetTwo {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) : Set ℕ :=
  leafLabels f

lemma starSetTwo_def {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :
    starSetTwo f = leafLabels f := by
  rfl

@[simp, grind =]
lemma mem_starSetTwo_iff {n l : ℕ}
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {y : ℕ} :
    y ∈ starSetTwo f ↔ y ∈ leafLabels f :=
  Iff.rfl

/-- Upper label interval $S_3^f = [1, n + l + 1] \setminus (S_1^f \cup S_2^f)$ above the leaf
block. -/
@[nolint defsWithUnderscore]
noncomputable def starSetThree {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) : Set ℕ :=
  Set.Icc 1 (n + l + 1) \ (starSetOne f ∪ starSetTwo f)

lemma starSetThree_def {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :
    starSetThree f = Set.Icc 1 (n + l + 1) \ (starSetOne f ∪ starSetTwo f) := by
  rfl

@[simp, grind =]
lemma mem_starSetThree_iff {n l : ℕ}
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {y : ℕ} :
    y ∈ starSetThree f ↔
      y ∈ Set.Icc 1 (n + l + 1) ∧ y ∉ starSetOne f ∪ starSetTwo f :=
  Iff.rfl

/-- **Type-1 super edge-magic labelings** $T_1$ of `starUnion n l`: super edge-magic labelings
whose center label lies in $S_1^f$ (equivalently, $f(x) < y_{\min}(f)$). -/
@[nolint defsWithUnderscore]
noncomputable def typeOneLabelings (n l : ℕ) :
    Set (((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :=
  {f | (∃ k, (starUnion n l).IsSuperEdgeMagicLabeling f k) ∧
    f (.inl (.inl (.inl ()))) ∈ starSetOne f}

lemma typeOneLabelings_def (n l : ℕ) :
    typeOneLabelings n l =
      {f | (∃ k, (starUnion n l).IsSuperEdgeMagicLabeling f k) ∧
        f (.inl (.inl (.inl ()))) ∈ starSetOne f} := by
  rfl

@[simp, grind =]
lemma mem_typeOneLabelings_iff {n l : ℕ}
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} :
    f ∈ typeOneLabelings n l ↔
      (∃ k, (starUnion n l).IsSuperEdgeMagicLabeling f k) ∧
        f (.inl (.inl (.inl ()))) ∈ starSetOne f :=
  Iff.rfl

/-- **Type-2 super edge-magic labelings** $T_2$ of `starUnion n l`: super edge-magic labelings
whose center label lies in $S_3^f$ (equivalently, $y_{\max}(f) < f(x)$). -/
@[nolint defsWithUnderscore]
noncomputable def typeTwoLabelings (n l : ℕ) :
    Set (((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :=
  {f | (∃ k, (starUnion n l).IsSuperEdgeMagicLabeling f k) ∧
    f (.inl (.inl (.inl ()))) ∈ starSetThree f}

lemma typeTwoLabelings_def (n l : ℕ) :
    typeTwoLabelings n l =
      {f | (∃ k, (starUnion n l).IsSuperEdgeMagicLabeling f k) ∧
        f (.inl (.inl (.inl ()))) ∈ starSetThree f} := by
  rfl

@[simp, grind =]
lemma mem_typeTwoLabelings_iff {n l : ℕ}
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} :
    f ∈ typeTwoLabelings n l ↔
      (∃ k, (starUnion n l).IsSuperEdgeMagicLabeling f k) ∧
        f (.inl (.inl (.inl ()))) ∈ starSetThree f :=
  Iff.rfl

private lemma starSetThree_eq_Icc {n l : ℕ} (hn : 1 ≤ n)
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k : ℕ}
    (hf : (starUnion n l).IsSuperEdgeMagicLabeling f k) :
    starSetThree f = Set.Icc (leafMax f + 1) (n + l + 1) := by
  obtain ⟨hIcc, hmax, hm1, hm2, -⟩ := leafLabels_eq_Icc hn hf
  ext x
  simp only [starSetThree_def, starSetOne_def, starSetTwo_def, hIcc, hmax, Set.mem_sdiff,
    Set.mem_Icc, Set.mem_union]
  omega

/-- For `1 ≤ n`, `typeOneLabelings n l` and `typeTwoLabelings n l` are disjoint and their union is
the set of all super edge-magic labelings of `starUnion n l`. -/
theorem typeOne_typeTwo_partition {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    Disjoint (typeOneLabelings n l) (typeTwoLabelings n l) ∧
    typeOneLabelings n l ∪ typeTwoLabelings n l =
      {f | ∃ k, (starUnion n l).IsSuperEdgeMagicLabeling f k} := by
  refine ⟨Set.disjoint_left.mpr fun f hf1 hf2 ↦ hf2.2.2 (Or.inl hf1.2), ?_⟩
  ext f; simp only [Set.mem_union, mem_typeOneLabelings_iff, mem_typeTwoLabelings_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · rintro ⟨k, hf⟩
    obtain ⟨-, -, -, -, hnot⟩ := leafLabels_eq_Icc hn hf
    have hc1 := hf.one_le_vertex (.inl (.inl ()))
    have hc2 := hf.vertex_le_card (.inl (.inl ()))
    rw [card_starUnion] at hc2
    by_cases hlt : f (.inl (.inl (.inl ()))) ∈ starSetOne f
    · exact Or.inl ⟨⟨k, hf⟩, hlt⟩
    · exact Or.inr ⟨⟨k, hf⟩, ⟨⟨hc1, hc2⟩, fun hu ↦ hu.elim hlt hnot⟩⟩

private lemma leafMin_compl_starUnion {n l : ℕ} (hn : 1 ≤ n)
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k : ℕ}
    (hf : (starUnion n l).IsSuperEdgeMagicLabeling f k) :
    leafMin ((starUnion n l).complSuperEdgeMagicLabeling f) = n + l + 2 - leafMax f ∧
    leafMax ((starUnion n l).complSuperEdgeMagicLabeling f) = n + l + 2 - leafMin f := by
  have hne := nonempty_edgeSet_starUnion hn l
  have hfc := hf.compl hne
  obtain ⟨hIcc, hmax, hm1, hm2, -⟩ := leafLabels_eq_Icc hn hf
  obtain ⟨-, hmax_c, -, -, -⟩ := leafLabels_eq_Icc hn hfc
  have hleaf_c : leafLabels ((starUnion n l).complSuperEdgeMagicLabeling f) =
      Set.Icc (n + l + 2 - leafMax f) (n + l + 2 - leafMin f) := by
    ext y
    simp only [mem_leafLabels_iff, complSuperEdgeMagicLabeling_inl, card_starUnion, Set.mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : f (.inl (.inl (.inr i))) ∈ Set.Icc (leafMin f) (leafMin f + n - 1) := by
        rw [← hIcc]; exact mem_leafLabels_iff.mpr ⟨i, rfl⟩
      rw [Set.mem_Icc] at hi; omega
    · rintro ⟨hy1, hy2⟩
      have hmem : n + l + 1 + 1 - y ∈ leafLabels f := by
        rw [hIcc, Set.mem_Icc]; omega
      obtain ⟨i, hi⟩ := mem_leafLabels_iff.mp hmem
      exact ⟨i, by omega⟩
  have hmin_eq : leafMin ((starUnion n l).complSuperEdgeMagicLabeling f) =
      n + l + 2 - leafMax f := by
    rw [leafMin_def, hleaf_c]
    exact le_antisymm (Nat.sInf_le ⟨le_rfl, by omega⟩)
      (le_csInf ⟨_, ⟨le_rfl, by omega⟩⟩ fun _ hx ↦ hx.1)
  exact ⟨hmin_eq, by rw [hmax_c, hmin_eq]; omega⟩

/-- Complementation bijection $T_1 \simeq T_2$: for `1 ≤ n`, complementary super edge-magic
labeling restricts to an explicit equivalence between `typeOneLabelings n l` and
`typeTwoLabelings n l`. -/
@[nolint defsWithUnderscore]
noncomputable def typeOneEquivTypeTwo {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    typeOneLabelings n l ≃ typeTwoLabelings n l where
  toFun a :=
    ⟨(starUnion n l).complSuperEdgeMagicLabeling a.1, by
      obtain ⟨⟨k, ha⟩, ha1⟩ := a.2
      have hne := nonempty_edgeSet_starUnion hn l
      have hfc := ha.compl hne
      refine ⟨⟨_, hfc⟩, ?_⟩
      rw [starSetThree_eq_Icc hn hfc, Set.mem_Icc]
      obtain ⟨-, hmax_c⟩ := leafMin_compl_starUnion hn ha
      obtain ⟨-, -, hm1, hm2, -⟩ := leafLabels_eq_Icc hn ha
      rw [mem_starSetOne_iff] at ha1
      have hc2 := ha.vertex_le_card (.inl (.inl ()))
      rw [card_starUnion] at hc2
      simp only [complSuperEdgeMagicLabeling_inl, card_starUnion, hmax_c]
      omega⟩
  invFun b :=
    ⟨(starUnion n l).complSuperEdgeMagicLabeling b.1, by
      obtain ⟨⟨k, hb⟩, hb2⟩ := b.2
      have hne := nonempty_edgeSet_starUnion hn l
      have hfc := hb.compl hne
      refine ⟨⟨_, hfc⟩, ?_⟩
      rw [starSetThree_eq_Icc hn hb, Set.mem_Icc] at hb2
      obtain ⟨hmin_c, -⟩ := leafMin_compl_starUnion hn hb
      obtain ⟨-, hmax_b, hm1, hm2, -⟩ := leafLabels_eq_Icc hn hb
      rw [mem_starSetOne_iff, hmin_c]
      simp only [complSuperEdgeMagicLabeling_inl, card_starUnion]
      omega⟩
  left_inv a := by
    obtain ⟨⟨k, ha⟩, -⟩ := a.2
    exact Subtype.ext ha.compl_compl
  right_inv b := by
    obtain ⟨⟨k, hb⟩, -⟩ := b.2
    exact Subtype.ext hb.compl_compl

@[simp, grind =]
lemma typeOneEquivTypeTwo_apply_coe {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (a : typeOneLabelings n l) :
    ((typeOneEquivTypeTwo hn l a : typeTwoLabelings n l) :
      ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) =
      (starUnion n l).complSuperEdgeMagicLabeling a.1 := by
  rfl

@[simp, grind =]
lemma typeOneEquivTypeTwo_symm_apply_coe {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (b : typeTwoLabelings n l) :
    (((typeOneEquivTypeTwo hn l).symm b : typeOneLabelings n l) :
      ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) =
      (starUnion n l).complSuperEdgeMagicLabeling b.1 := by
  rfl

/-- For `1 ≤ n`, there exists a bijective function from `typeOneLabelings n l` to
`typeTwoLabelings n l`. -/
theorem exists_bijective_typeOne_typeTwo {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    ∃ φ : typeOneLabelings n l → typeTwoLabelings n l, Function.Bijective φ :=
  ⟨typeOneEquivTypeTwo hn l, (typeOneEquivTypeTwo hn l).bijective⟩

/-- If `f₁` and `f₂` are super edge-magic labelings of `starUnion n l` (`1 ≤ n`) with consecutive
valences `k₁ + 1 = k₂`, then their complementary super edge-magic labelings `f̄₁` and `f̄₂` have
consecutive valences `k̄₂ + 1 = k̄₁`. -/
theorem compl_valences_consecutive_starUnion {n l : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf₁ : (starUnion n l).IsSuperEdgeMagicLabeling f₁ k₁)
    (hf₂ : (starUnion n l).IsSuperEdgeMagicLabeling f₂ k₂)
    (hcons : k₁ + 1 = k₂) :
    ∃ k₁' k₂' : ℕ,
      (starUnion n l).IsSuperEdgeMagicLabeling
        ((starUnion n l).complSuperEdgeMagicLabeling f₁) k₁' ∧
      (starUnion n l).IsSuperEdgeMagicLabeling
        ((starUnion n l).complSuperEdgeMagicLabeling f₂) k₂' ∧
      k₂' + 1 = k₁' := by
  have hne := nonempty_edgeSet_starUnion hn l
  exact ⟨_, _, hf₁.compl hne, hf₂.compl hne, hf₁.compl_valence_consecutive hne hf₂ hcons⟩

/-- Symmetric form of consecutive-valence preservation under complementation on `starUnion n l`
(`1 ≤ n`): if `k₁ + 1 = k₂ ∨ k₂ + 1 = k₁`, then the complementary valences `k₁', k₂'` also satisfy
`k₁' + 1 = k₂' ∨ k₂' + 1 = k₁'`. -/
theorem compl_valences_consecutive_symm_starUnion {n l : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf₁ : (starUnion n l).IsSuperEdgeMagicLabeling f₁ k₁)
    (hf₂ : (starUnion n l).IsSuperEdgeMagicLabeling f₂ k₂)
    (hcons : k₁ + 1 = k₂ ∨ k₂ + 1 = k₁) :
    ∃ k₁' k₂' : ℕ,
      (starUnion n l).IsSuperEdgeMagicLabeling
        ((starUnion n l).complSuperEdgeMagicLabeling f₁) k₁' ∧
      (starUnion n l).IsSuperEdgeMagicLabeling
        ((starUnion n l).complSuperEdgeMagicLabeling f₂) k₂' ∧
      (k₁' + 1 = k₂' ∨ k₂' + 1 = k₁') := by
  rcases hcons with h12 | h21
  · obtain ⟨k₁', k₂', hc₁, hc₂, h⟩ := compl_valences_consecutive_starUnion hn hf₁ hf₂ h12
    exact ⟨k₁', k₂', hc₁, hc₂, Or.inr h⟩
  · obtain ⟨k₂', k₁', hc₂, hc₁, h⟩ := compl_valences_consecutive_starUnion hn hf₂ hf₁ h21
    exact ⟨k₁', k₂', hc₁, hc₂, Or.inl h⟩

/-- Realized valences $S(T_1)$ of type-1 super edge-magic labelings of `starUnion n l`. -/
@[nolint defsWithUnderscore]
noncomputable def typeOneValences (n l : ℕ) : Set ℕ :=
  {k : ℕ | ∃ f ∈ typeOneLabelings n l, (starUnion n l).IsSuperEdgeMagicLabeling f k}

lemma typeOneValences_def (n l : ℕ) :
    typeOneValences n l =
      {k : ℕ | ∃ f ∈ typeOneLabelings n l, (starUnion n l).IsSuperEdgeMagicLabeling f k} := by
  rfl

@[simp, grind =]
lemma mem_typeOneValences_iff {n l k : ℕ} :
    k ∈ typeOneValences n l ↔
      ∃ f ∈ typeOneLabelings n l, (starUnion n l).IsSuperEdgeMagicLabeling f k :=
  Iff.rfl

/-- Realized valences $S(T_2)$ of type-2 super edge-magic labelings of `starUnion n l`. -/
@[nolint defsWithUnderscore]
noncomputable def typeTwoValences (n l : ℕ) : Set ℕ :=
  {k : ℕ | ∃ f ∈ typeTwoLabelings n l, (starUnion n l).IsSuperEdgeMagicLabeling f k}

lemma typeTwoValences_def (n l : ℕ) :
    typeTwoValences n l =
      {k : ℕ | ∃ f ∈ typeTwoLabelings n l, (starUnion n l).IsSuperEdgeMagicLabeling f k} := by
  rfl

@[simp, grind =]
lemma mem_typeTwoValences_iff {n l k : ℕ} :
    k ∈ typeTwoValences n l ↔
      ∃ f ∈ typeTwoLabelings n l, (starUnion n l).IsSuperEdgeMagicLabeling f k :=
  Iff.rfl

/-- For `1 ≤ n`, the set $S(T_1)$ of valences of type-1 super edge-magic labelings of
`starUnion n l` is the consecutive integer interval `[2n + l + 4, 2n + 3l + 4]`. -/
theorem typeOneValences_eq_Icc {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    typeOneValences n l = Set.Icc (2 * n + l + 4) (2 * n + 3 * l + 4) := by
  ext k
  simp only [mem_typeOneValences_iff, Set.mem_Icc]
  constructor
  · rintro ⟨f, hf_mem, hf⟩
    have hf_t1 := (mem_typeOneLabelings_iff.mp hf_mem).2
    rw [mem_starSetOne_iff] at hf_t1
    obtain ⟨-, -, hm1, hm2, -⟩ := leafLabels_eq_Icc hn hf
    have hval := valence_eq_center_add_leafMin hn hf
    omega
  · rintro ⟨hk1, hk2⟩
    let s := k - (2 * n + l + 1)
    let m := s / 2 + 1
    let c := s - m
    have hm1 : 1 ≤ m := by dsimp [m, s]; omega
    have hm2 : m ≤ l + 2 := by dsimp [m, s]; omega
    have hc1 : 1 ≤ c := by dsimp [c, m, s]; omega
    have hc_lt : c < m := by dsimp [c, m, s]; omega
    have hc2 : c ≤ n + l + 1 := by omega
    have hc_out : c ∉ Set.Icc m (m + n - 1) := by rw [Set.mem_Icc]; omega
    obtain ⟨f, hf, hfc, -, hlmin⟩ :=
      exists_superEdgeMagicLabeling_starUnion_of_params hn hm1 hm2 hc1 hc2 hc_out
    have hk_eq : c + m + 2 * n + l + 1 = k := by dsimp [c, m, s]; omega
    rw [hk_eq] at hf
    refine ⟨f, mem_typeOneLabelings_iff.mpr ⟨⟨k, hf⟩, ?_⟩, hf⟩
    rw [mem_starSetOne_iff, hfc, hlmin]
    omega

/-- For `1 ≤ n`, the set $S(T_2)$ of valences of type-2 super edge-magic labelings of
`starUnion n l` is the consecutive integer interval `[3n + l + 3, 3n + 3l + 3]`. -/
theorem typeTwoValences_eq_Icc {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    typeTwoValences n l = Set.Icc (3 * n + l + 3) (3 * n + 3 * l + 3) := by
  have hne := nonempty_edgeSet_starUnion hn l
  have h1 := typeOneValences_eq_Icc hn l
  ext k
  simp only [mem_typeTwoValences_iff, Set.mem_Icc]
  constructor
  · rintro ⟨f, hf2, hf⟩
    have hfc := hf.compl hne
    rw [card_starUnion, ncard_edgeSet_starUnion] at hfc
    have h_in1 : (starUnion n l).complSuperEdgeMagicLabeling f ∈ typeOneLabelings n l :=
      ((typeOneEquivTypeTwo hn l).symm ⟨f, hf2⟩).2
    have hmem : 4 * (n + l + 1) + n + 3 - k ∈ typeOneValences n l :=
      mem_typeOneValences_iff.mpr ⟨_, h_in1, hfc⟩
    rw [h1, Set.mem_Icc] at hmem
    have hk_hi := hf.valence_le_four_mul hne
    rw [card_starUnion, ncard_edgeSet_starUnion] at hk_hi
    omega
  · rintro ⟨hk1, hk2⟩
    let k' := 5 * n + 4 * l + 7 - k
    have hk'_mem : k' ∈ typeOneValences n l := by
      rw [h1, Set.mem_Icc]; dsimp [k']; omega
    obtain ⟨f', hf'1, hf'⟩ := mem_typeOneValences_iff.mp hk'_mem
    have hfc := hf'.compl hne
    rw [card_starUnion, ncard_edgeSet_starUnion] at hfc
    have h_in2 : (starUnion n l).complSuperEdgeMagicLabeling f' ∈ typeTwoLabelings n l :=
      (typeOneEquivTypeTwo hn l ⟨f', hf'1⟩).2
    refine ⟨(starUnion n l).complSuperEdgeMagicLabeling f', h_in2, ?_⟩
    convert hfc using 1; dsimp [k']; omega

/-- For `1 ≤ n`, the realized super edge-magic valence set $\sigma_{K_{1, n} \cup lK_1}$ is
$S(T_1) \cup S(T_2) = [2n + l + 4, 2n + 3l + 4] \cup [3n + l + 3, 3n + 3l + 3]$. -/
theorem superEdgeMagicValences_starUnion_eq_union {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (starUnion n l).superEdgeMagicValences =
      Set.Icc (2 * n + l + 4) (2 * n + 3 * l + 4) ∪
        Set.Icc (3 * n + l + 3) (3 * n + 3 * l + 3) := by
  have hne := nonempty_edgeSet_starUnion hn l
  rw [← typeOneValences_eq_Icc hn l, ← typeTwoValences_eq_Icc hn l]
  have hpart := (typeOne_typeTwo_partition hn l).2
  ext k
  rw [(starUnion n l).mem_superEdgeMagicValences_iff_exists hne]
  simp only [Set.mem_union, mem_typeOneValences_iff, mem_typeTwoValences_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hmem : f ∈ typeOneLabelings n l ∪ typeTwoLabelings n l := by
      rw [hpart]; exact ⟨k, hf⟩
    rcases hmem with h1 | h2
    · exact Or.inl ⟨f, h1, hf⟩
    · exact Or.inr ⟨f, h2, hf⟩
  · rintro (⟨f, _, hf⟩ | ⟨f, _, hf⟩) <;> exact ⟨f, hf⟩

private lemma sum_Icc_edge_starUnion (n l : ℕ) :
    2 * ∑ i ∈ Finset.Icc (n + l + 1 + 1) (n + l + 1 + n), i = n * (3 * n + 2 * l + 3) := by
  have hshift : ∀ m a : ℕ, 2 * ∑ i ∈ Finset.Icc (a + 1) (a + m), i = m * (2 * a + m + 1) := by
    intro m a
    induction m with
    | zero => simp
    | succ m' ih =>
      have hsplit : Finset.Icc (a + 1) (a + (m' + 1)) =
          insert (a + m' + 1) (Finset.Icc (a + 1) (a + m')) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a + m' + 1 ∉ Finset.Icc (a + 1) (a + m') := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
      ring
  calc 2 * ∑ i ∈ Finset.Icc (n + l + 1 + 1) (n + l + 1 + n), i
      = n * (2 * (n + l + 1) + n + 1) := hshift n (n + l + 1)
    _ = n * (3 * n + 2 * l + 3) := by ring

private lemma sum_starComponent_lower {n l : ℕ} {g : (Unit ⊕ Fin n) ⊕ Fin l → ℕ}
    (hg : Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card ((Unit ⊕ Fin n) ⊕ Fin l)))) :
    (n + 1) * (n + 2) ≤ 2 * (g (.inl (.inl ())) + ∑ i : Fin n, g (.inl (.inr i))) := by
  classical
  have hlow : ∀ T : Finset ℕ, (∀ y ∈ T, 1 ≤ y) → T.card * (T.card + 1) ≤ 2 * ∑ y ∈ T, y := by
    intro T
    refine Finset.induction_on_max T (by simp) ?_
    intro a s hmax ih hs_all
    have ha_not : a ∉ s := fun hm ↦ lt_irrefl a (hmax a hm)
    have hs_pos : ∀ y ∈ s, 1 ≤ y := fun y hy ↦ hs_all y (Finset.mem_insert_of_mem hy)
    have hih := ih hs_pos
    have hsub_s : s ⊆ Finset.Icc 1 (a - 1) := fun y hy ↦ by
      have := hmax y hy; have := hs_pos y hy; rw [Finset.mem_Icc]; omega
    have hcard_le : s.card ≤ a - 1 :=
      (Finset.card_le_card hsub_s).trans (by rw [Nat.card_Icc]; omega)
    have ha1 : 1 ≤ a := hs_all a (Finset.mem_insert_self a s)
    have hcard_a : s.card + 1 ≤ a := by omega
    rw [Finset.card_insert_of_notMem ha_not, Finset.sum_insert ha_not]
    nlinarith
  have h_inj_inl : Function.Injective (fun x : Unit ⊕ Fin n ↦ g (.inl x)) :=
    fun x y h ↦ Sum.inl_injective ((Set.injOn_univ.mp hg.injOn) h)
  have hb := hlow (Finset.univ.image fun x : Unit ⊕ Fin n ↦ g (.inl x)) (fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact (hg.mapsTo (Set.mem_univ (.inl x))).1)
  rw [Finset.card_image_of_injective _ h_inj_inl, Finset.card_univ, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin, Nat.add_comm,
    Finset.sum_image fun _ _ _ _ h ↦ h_inj_inl h] at hb
  have hunit : (default : Unit) = () := rfl
  rw [Fintype.sum_sum_type, Fintype.sum_unique, hunit] at hb
  exact hb

/-- Super edge-magic interval of `starUnion n l` (`1 ≤ n`):
$I_{K_{1, n} \cup lK_1} = [2n + l + 4, 3n + 3l + 3]$. -/
theorem superEdgeMagicInterval_starUnion_eq_Icc {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (starUnion n l).superEdgeMagicInterval = Set.Icc (2 * n + l + 4) (3 * n + 3 * l + 3) := by
  let G := starUnion n l
  have hsig_sub : G.superEdgeMagicValences ⊆ G.superEdgeMagicInterval :=
    G.superEdgeMagicValences_subset_superEdgeMagicInterval
  rw [superEdgeMagicValences_starUnion_eq_union hn l] at hsig_sub
  have hlo_mem : 2 * n + l + 4 ∈ G.superEdgeMagicInterval :=
    hsig_sub (Or.inl ⟨le_rfl, by omega⟩)
  have hhi_mem : 3 * n + 3 * l + 3 ∈ G.superEdgeMagicInterval :=
    hsig_sub (Or.inr ⟨by omega, le_rfl⟩)
  have hcand_lo : ∀ r ∈ G.superEdgeMagicValenceCandidates, (2 * n + l + 4 : ℚ) ≤ r := by
    intro r hr
    rcases (G.mem_superEdgeMagicValenceCandidates_iff r).mp hr with ⟨-, g, hg, rfl⟩
    rw [card_starUnion, ncard_edgeSet_starUnion]
    have hdeg_sum : ∑ u : (Unit ⊕ Fin n) ⊕ Fin l, (G.neighborSet u).ncard * g u =
        n * g (.inl (.inl ())) + ∑ i : Fin n, g (.inl (.inr i)) := by
      have hunit : (default : Unit) = () := rfl
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, hunit,
        degree_center_starUnion]
      have hl : ∑ i : Fin n, (G.neighborSet (.inl (.inr i))).ncard * g (.inl (.inr i)) =
          ∑ i : Fin n, g (.inl (.inr i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [degree_leaf_starUnion, one_mul]
      have hz : ∑ j : Fin l, (G.neighborSet (.inr j)).ncard * g (.inr j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [degree_isolated_starUnion, zero_mul]
      rw [hl, hz, add_zero]
    have hb := sum_starComponent_lower hg
    have hc1 : 1 ≤ g (.inl (.inl ())) := (hg.mapsTo (Set.mem_univ (.inl (.inl ())))).1
    have hesum := sum_Icc_edge_starUnion n l
    have hnum_lo : 2 * (n * (2 * n + l + 4)) ≤
        2 * (∑ u : (Unit ⊕ Fin n) ⊕ Fin l, (G.neighborSet u).ncard * g u +
          ∑ i ∈ Finset.Icc (n + l + 1 + 1) (n + l + 1 + n), i) := by
      rw [hdeg_sum]; nlinarith
    have hnum_lo' : n * (2 * n + l + 4) ≤
        ∑ u : (Unit ⊕ Fin n) ⊕ Fin l, (G.neighborSet u).ncard * g u +
          ∑ i ∈ Finset.Icc (n + l + 1 + 1) (n + l + 1 + n), i :=
      Nat.le_of_mul_le_mul_left hnum_lo (by decide)
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos]
    have hq : ((n * (2 * n + l + 4) : ℕ) : ℚ) ≤
        ((∑ u : (Unit ⊕ Fin n) ⊕ Fin l, (G.neighborSet u).ncard * g u +
          ∑ i ∈ Finset.Icc (n + l + 1 + 1) (n + l + 1 + n), i : ℕ) : ℚ) :=
      Nat.cast_le.mpr hnum_lo'
    push_cast at hq ⊢; linarith
  refine Set.Subset.antisymm ?_ fun k ⟨hk1, hk2⟩ ↦ ?_
  · intro k hk
    rcases (G.mem_superEdgeMagicInterval_iff k).mp hk with ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
    have hk_lo : 2 * n + l + 4 ≤ k := by
      have hq : (2 * n + l + 4 : ℚ) ≤ k := (hcand_lo r₁ hr₁).trans h₁
      exact_mod_cast hq
    have hr₂_refl := G.sub_mem_superEdgeMagicValenceCandidates hr₂
    rw [card_starUnion, ncard_edgeSet_starUnion] at hr₂_refl
    have hrefl_lo := hcand_lo _ hr₂_refl
    have hk_hi_q : (k : ℚ) ≤ 3 * n + 3 * l + 3 := by
      push_cast at hrefl_lo ⊢; linarith
    exact ⟨hk_lo, by exact_mod_cast hk_hi_q⟩
  · obtain ⟨⟨r₁, hr₁, h₁⟩, -⟩ := (G.mem_superEdgeMagicInterval_iff _).mp hlo_mem
    obtain ⟨-, ⟨r₂, hr₂, h₂⟩⟩ := (G.mem_superEdgeMagicInterval_iff _).mp hhi_mem
    exact (G.mem_superEdgeMagicInterval_iff k).mpr
      ⟨⟨r₁, hr₁, h₁.trans (Nat.cast_le.mpr hk1)⟩, ⟨r₂, hr₂, (Nat.cast_le.mpr hk2).trans h₂⟩⟩

/-- Perfection criterion for $K_{1, n} \cup lK_1$: for `1 ≤ n`, `starUnion n l` is perfect super
edge-magic if and only if `n ≤ 2 * l + 2` (equivalently `2 * l + 3 + 1 ≥ n + 2`, so the integer
intervals `S(T_1) = [2n + l + 4, 2n + 3l + 4]` and `S(T_2) = [3n + l + 3, 3n + 3l + 3]` leave no
integer gap). -/
theorem isPerfectSuperEdgeMagic_starUnion_iff {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (starUnion n l).IsPerfectSuperEdgeMagic ↔ n ≤ 2 * l + 2 := by
  have hne := nonempty_edgeSet_starUnion hn l
  have hI := superEdgeMagicInterval_starUnion_eq_Icc hn l
  have hsig := superEdgeMagicValences_starUnion_eq_union hn l
  constructor
  · intro hp
    by_contra hlt
    have hgt : 2 * l + 3 ≤ n := by omega
    have hk_in : 2 * n + 3 * l + 5 ∈ (starUnion n l).superEdgeMagicInterval := by
      rw [hI, Set.mem_Icc]; omega
    rw [← hp.valences_eq_interval, hsig, Set.mem_union] at hk_in
    rcases hk_in with ⟨-, hk1b⟩ | ⟨hk2a, -⟩ <;> linarith
  · intro hle
    have heq : (starUnion n l).superEdgeMagicValences =
        (starUnion n l).superEdgeMagicInterval := by
      rw [hsig, hI]
      ext k; simp only [Set.mem_union, Set.mem_Icc]; omega
    have hmem : 2 * n + l + 4 ∈ (starUnion n l).superEdgeMagicValences := by
      rw [hsig]; exact Or.inl (Set.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    obtain ⟨-, f, hf⟩ := ((starUnion n l).mem_superEdgeMagicValences_iff _).mp hmem
    exact (starUnion n l).isPerfectSuperEdgeMagic_iff.mpr
      ⟨hne, (starUnion n l).isSuperEdgeMagic_iff.mpr ⟨f, _, hf⟩, heq⟩

/-- Concrete adjacent-interval boundary witnesses: both `starUnion 2 0` ($K_{1, 2}$, with
$I_G = \sigma_G = [8, 9]$) and `starUnion 4 1` ($K_{1, 4} \cup K_1$, with
$I_G = \sigma_G = [13, 18]$) are perfect super edge-magic even though `2 * l + 3 < n + 2`. -/
theorem counterexample_starUnion_two_zero_perfectSuperEdgeMagic :
    (starUnion 2 0).IsPerfectSuperEdgeMagic ∧
    ¬ (2 + 2 ≤ 2 * 0 + 3) ∧
    (starUnion 4 1).IsPerfectSuperEdgeMagic ∧
    ¬ (4 + 2 ≤ 2 * 1 + 3) :=
  ⟨(isPerfectSuperEdgeMagic_starUnion_iff (by omega) 0).mpr (by omega), by decide,
   (isPerfectSuperEdgeMagic_starUnion_iff (by omega) 1).mpr (by omega), by decide⟩

/-- Exact perfect super edge-magic deficiency of stars: for `1 ≤ n`,
$\mu_p^s(K_{1, n}) = \lfloor (n - 1) / 2 \rfloor = (n - 1) / 2$. -/
theorem perfectSuperEdgeMagicDeficiency_star_eq {n : ℕ} (hn : 1 ≤ n) :
    perfectSuperEdgeMagicDeficiency (completeBipartiteGraph Unit (Fin n)) =
      ((n - 1) / 2 : ℕ) := by
  let S := completeBipartiteGraph Unit (Fin n)
  refine le_antisymm ?_ ?_
  · apply perfectSuperEdgeMagicDeficiency_le_of_isPerfectSuperEdgeMagic (G := S)
    exact (isPerfectSuperEdgeMagic_starUnion_iff hn ((n - 1) / 2)).mpr (by omega)
  · refine le_perfectSuperEdgeMagicDeficiency_iff.mpr fun l hl ↦ ?_
    have hle := (isPerfectSuperEdgeMagic_starUnion_iff hn l).mp hl
    exact Nat.cast_le.mpr (by omega)

/-- Exact strong perfect super edge-magic deficiency of stars: for `1 ≤ n`,
$\widetilde{\mu}_p^s(K_{1, n}) = \mu_p^s(K_{1, n}) = (n - 1) / 2$. -/
theorem strongPerfectSuperEdgeMagicDeficiency_star_eq {n : ℕ} (hn : 1 ≤ n) :
    strongPerfectSuperEdgeMagicDeficiency (completeBipartiteGraph Unit (Fin n)) =
      ((n - 1) / 2 : ℕ) := by
  let S := completeBipartiteGraph Unit (Fin n)
  refine le_antisymm ?_ ?_
  · apply strongPerfectSuperEdgeMagicDeficiency_le_of_forall (G := S)
    intro l hl
    exact (isPerfectSuperEdgeMagic_starUnion_iff hn l).mpr (by omega)
  · calc (((n - 1) / 2 : ℕ) : ℕ∞)
        = perfectSuperEdgeMagicDeficiency S := (perfectSuperEdgeMagicDeficiency_star_eq hn).symm
      _ ≤ strongPerfectSuperEdgeMagicDeficiency S :=
          perfectSuperEdgeMagicDeficiency_le_strong S

end TypePartitionAndValences

end Papers.arxiv_2306_15986
