module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03531.Defs

/-!
# Concrete Counterexamples for Statement and Proof Discrepancies

This module formalizes concrete `Finset` counterexamples for every verified discrepancy in
`main.tex` (arXiv:2307.03531), together with $m(3) = 3$.

## Main declarations

* `Papers.arxiv_2307_03531.maxInterCard_three`: exact value $m(3) = 3$.
* `Papers.arxiv_2307_03531.theorem1_2_counterexample_n1`,
  `Papers.arxiv_2307_03531.theorem1_2_counterexample_ordered_sizes_n3`: counterexamples to
  Theorem 1.2 at $n = 1$ and to ordered sizes at $n = 3$.
* `Papers.arxiv_2307_03531.lemma2_1_counterexample_n1`,
  `lemma2_1_proof_bound_counterexample_n4`: counterexamples to Lemma 2.1 at $n = 1$ and to
  $|\mathcal{I}(\mathcal{F}, \mathcal{G})| \le 2^{n-3}$
  at $n = 4$.
* `corollary2_2_counterexample_n1`: counterexample to Corollary 2.2 at $n = 1$.
* `lemma2_3_counterexample_no_disjoint_n3`: counterexample to Lemma 2.3 without $X \cap Y =
  \emptyset$ at $n = 3$.
* `Papers.arxiv_2307_03531.lemma2_4_counterexample_n1`,
  `Papers.arxiv_2307_03531.lemma2_4_proof_inclusion_counterexample_n5`,
  `lemma2_4_proof_factor_counterexample_n3`: counterexamples to Lemma 2.4 at $n = 1$, to the
  intermediate inclusion at $n = 5$, and to the
  $(2^{n-m} - 1)$ factor bound at $n = 3, m = 2$.

## Source correspondence

* Theorem 1.2 (`main.tex`, lines 164--166): `theorem1_2_counterexample_n1`,
  `theorem1_2_counterexample_ordered_sizes_n3`.
* Lemma 2.1 (`main.tex`, lines 177--180): `lemma2_1_counterexample_n1`,
  `lemma2_1_proof_bound_counterexample_n4`.
* Corollary 2.2 (`main.tex`, lines 184--187): `corollary2_2_counterexample_n1`.
* Lemma 2.3 (`main.tex`, lines 191--194): `lemma2_3_counterexample_no_disjoint_n3`.
* Lemma 2.4 (`main.tex`, lines 200--206): `lemma2_4_counterexample_n1`,
  `lemma2_4_proof_inclusion_counterexample_n5`, `lemma2_4_proof_factor_counterexample_n3`.
-/

public section

namespace Papers.arxiv_2307_03531

open Finset

section MaxInterCardThree

/-- For any nonempty Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ of $[n]$, the families
$\mathcal{F}$, $\mathcal{G}$, and $\mathcal{I}(\mathcal{F}, \mathcal{G})$ are pairwise
disjoint subsets of $2^{[n]} \setminus \{[n]\}$, yielding
$|\mathcal{F}| + |\mathcal{G}| + |\mathcal{I}(\mathcal{F}, \mathcal{G})| + 1 \le 2^n$. -/
private theorem card_add_card_add_card_interFamily_add_one_le {n : ℕ}
    {ℱ 𝒢 : Finset (Finset ℕ)} (h : IsCrossSpernerPair n ℱ 𝒢)
    (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty) :
    #ℱ + #𝒢 + #(interFamily ℱ 𝒢) + 1 ≤ 2 ^ n := by
  rw [isCrossSpernerPair_iff] at h
  rcases h with ⟨hℱ, h𝒢, hcs⟩
  have hcs' := isCrossSperner_iff.1 hcs
  obtain ⟨A₀, hA₀⟩ := hℱne
  obtain ⟨B₀, hB₀⟩ := h𝒢ne
  have hD₂ : Disjoint ℱ (interFamily ℱ 𝒢) := disjoint_left.2 fun _ hC hCI ↦ by
    rcases mem_interFamily.1 hCI with ⟨_, _, B, hB, rfl⟩
    exact (hcs' _ hC B hB).1 inter_subset_right
  have hD₃ : Disjoint 𝒢 (interFamily ℱ 𝒢) := disjoint_left.2 fun _ hC hCI ↦ by
    rcases mem_interFamily.1 hCI with ⟨A, hA, _, _, rfl⟩
    exact (hcs' A hA _ hC).2 inter_subset_left
  have hUℱ : groundSet n ∉ ℱ := fun hU ↦
    (hcs' (groundSet n) hU B₀ hB₀).2 (mem_powerset.1 (h𝒢 hB₀))
  have hU𝒢 : groundSet n ∉ 𝒢 := fun hU ↦
    (hcs' A₀ hA₀ (groundSet n) hU).1 (mem_powerset.1 (hℱ hA₀))
  have hUI : groundSet n ∉ interFamily ℱ 𝒢 := fun hU ↦ by
    rcases mem_interFamily.1 hU with ⟨A, hA, _, _, hAB⟩
    exact hUℱ (Subset.antisymm (mem_powerset.1 (hℱ hA)) (hAB ▸ inter_subset_left) ▸ hA)
  let S := ℱ ∪ 𝒢 ∪ interFamily ℱ 𝒢
  have hcardS : #S = #ℱ + #𝒢 + #(interFamily ℱ 𝒢) := by
    dsimp [S]
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hD₂, hD₃⟩),
      card_union_of_disjoint hcs.disjoint]
  have hUS : groundSet n ∉ S := by
    simp only [S, mem_union, not_or]; exact ⟨⟨hUℱ, hU𝒢⟩, hUI⟩
  have hsub : insert (groundSet n) S ⊆ (groundSet n).powerset := fun C hC ↦ by
    rcases mem_insert.1 hC with rfl | hCS
    · exact mem_powerset_self _
    · rcases mem_union.1 hCS with hFG | hI
      · rcases mem_union.1 hFG with hF | hG
        · exact hℱ hF
        · exact h𝒢 hG
      · rcases mem_interFamily.1 hI with ⟨A, hA, _, _, rfl⟩
        exact mem_powerset.2 (inter_subset_left.trans (mem_powerset.1 (hℱ hA)))
  calc
    #ℱ + #𝒢 + #(interFamily ℱ 𝒢) + 1 = #S + 1 := by rw [hcardS]
    _ = #(insert (groundSet n) S) := (card_insert_of_notMem hUS).symm
    _ ≤ #((groundSet n).powerset) := card_le_card hsub
    _ = 2 ^ n := by rw [card_powerset, card_groundSet]

/-- Exact value $m(3) = 3$ of the extremal pairwise intersection cardinality for $n = 3$. -/
theorem maxInterCard_three : maxInterCard 3 = 3 := by
  apply le_antisymm
  · rw [maxInterCard_le_iff]
    intro ℱ 𝒢 h
    by_cases hℱe : ℱ = ∅
    · simp [hℱe]
    by_cases h𝒢e : 𝒢 = ∅
    · simp [h𝒢e]
    have hℱne : ℱ.Nonempty := nonempty_iff_ne_empty.2 hℱe
    have h𝒢ne : 𝒢.Nonempty := nonempty_iff_ne_empty.2 h𝒢e
    have hsum : #ℱ + #𝒢 + #(interFamily ℱ 𝒢) + 1 ≤ 8 := by
      simpa using card_add_card_add_card_interFamily_add_one_le h hℱne h𝒢ne
    have hmul : #(interFamily ℱ 𝒢) ≤ #ℱ * #𝒢 := card_interFamily_le_mul ℱ 𝒢
    have hℱpos : 1 ≤ #ℱ := hℱne.card_pos
    have h𝒢pos : 1 ≤ #𝒢 := h𝒢ne.card_pos
    by_cases ha : #ℱ ≤ 1
    · have h1 : #ℱ * #𝒢 ≤ #𝒢 := by simpa using Nat.mul_le_mul_right #𝒢 ha
      omega
    · by_cases hb : #𝒢 ≤ 1
      · have h2 : #ℱ * #𝒢 ≤ #ℱ := by simpa using Nat.mul_le_mul_left #ℱ hb
        omega
      · omega
  · simpa using balanced_mul_le_maxInterCard 3

end MaxInterCardThree

section Theorem1_2Errata

/-- Counterexample at $n = 1$ to the first sentence of Theorem 1.2:
$(\emptyset, \emptyset)$ attains $m(1) = 0$ without being of type $(X, Y)$ for any
$X, Y \subseteq [1]$. -/
theorem theorem1_2_counterexample_n1 :
    IsCrossSpernerPair 1 ∅ ∅ ∧
      #(interFamily (∅ : Finset (Finset ℕ)) ∅) = maxInterCard 1 ∧
      (¬ ∃ X Y, IsOfType 1 X Y ∅ ∅) ∧
      (¬ ∃ X Y, #X = 1 / 2 ∧ #Y = (1 + 1) / 2 ∧ IsOfType 1 X Y ∅ ∅) := by
  have hno : ¬ ∃ X Y, IsOfType 1 X Y ∅ ∅ := by
    rintro ⟨X, Y, hT⟩
    rw [isOfType_iff] at hT
    rcases hT with ⟨hU, _, hF, hG⟩
    have h1 : 1 ∈ X ∪ Y := hU ▸ (by simp)
    rcases mem_union.1 h1 with h1X | h1Y
    · have hmem : ∅ ∪ Y ∈ typeLeft X Y := mem_typeLeft.2 ⟨∅, empty_ssubset.2 ⟨1, h1X⟩, rfl⟩
      simp [← hF] at hmem
    · have hmem : ∅ ∪ X ∈ typeRight X Y := mem_typeRight.2 ⟨∅, empty_ssubset.2 ⟨1, h1Y⟩, rfl⟩
      simp [← hG] at hmem
  refine ⟨isCrossSpernerPair_empty_left (empty_subset _), by simp, hno, ?_⟩
  rintro ⟨X, Y, _, _, h⟩
  exact hno ⟨X, Y, h⟩

/-- Counterexample at $n = 3$ showing Theorem 1.2 requires unordered sizes
$\{|X|, |Y|\} = \{\lfloor n/2 \rfloor, \lceil n/2 \rceil\}$: taking $X = \{1, 2\}$ and
$Y = \{3\}$ attains $m(3) = 3$, whereas no $(X', Y')$ with $|X'| = 1$ and $|Y'| = 2$ yields
the same pair. -/
theorem theorem1_2_counterexample_ordered_sizes_n3 :
    let X : Finset ℕ := {1, 2}
    let Y : Finset ℕ := {3}
    let ℱ := typeLeft X Y
    let 𝒢 := typeRight X Y
    IsCrossSpernerPair 3 ℱ 𝒢 ∧
      #(interFamily ℱ 𝒢) = maxInterCard 3 ∧
      ∀ X' Y', #X' = 3 / 2 → #Y' = (3 + 1) / 2 → ¬ IsOfType 3 X' Y' ℱ 𝒢 := by
  intro X Y ℱ 𝒢
  have hD : Disjoint X Y := by simp [X, Y]
  have hU : X ∪ Y = groundSet 3 := by
    ext x; simp only [X, Y, mem_union, mem_insert, mem_singleton, mem_groundSet]; omega
  have hType : IsOfType 3 X Y ℱ 𝒢 := isOfType_iff.2 ⟨hU, hD, rfl, rfl⟩
  refine ⟨isCrossSpernerPair_of_isOfType hType, ?_, ?_⟩
  · have hXc : #X = 2 := by simp [X]
    have hYc : #Y = 1 := by simp [Y]
    rw [card_interFamily_of_isOfType hType, maxInterCard_three, hXc, hYc]; decide
  · intro X' Y' hX' _ hT'
    rw [isOfType_iff] at hT'
    rcases hT' with ⟨_, hD', hF', _⟩
    have hF1 : #ℱ = 3 := by
      have hXc : #X = 2 := by simp [X]
      change #(typeLeft X Y) = 3; rw [card_typeLeft hD, hXc]; decide
    have hF2 : #ℱ = 1 := by rw [hF', card_typeLeft hD', hX']; decide
    omega

end Theorem1_2Errata

section Lemma2_1AndCorollary2_2Errata

/-- Counterexample at $n = 1$ to Lemma 2.1: $(\emptyset, \emptyset)$ attains
$m(1) = 0$, yet $\mathcal{F} \cap \binom{[1]}{0}$ is empty. -/
theorem lemma2_1_counterexample_n1 :
    IsCrossSpernerPair 1 ∅ ∅ ∧
      #(interFamily (∅ : Finset (Finset ℕ)) ∅) = maxInterCard 1 ∧
      ¬ ((∅ : Finset (Finset ℕ)) ∩ (groundSet 1).powersetCard (1 - 1)).Nonempty := by
  refine ⟨isCrossSpernerPair_empty_left (empty_subset _), by simp, by simp⟩

/-- Counterexample at $n = 4$ refuting $|\mathcal{I}(\mathcal{F}, \mathcal{G})| \le 2^{n-3}$
in the proof of Lemma 2.1 (`main.tex`, line 180): $\mathcal{F} = \{\{1, 2\}, \{1, 3\}, \{1, 4\}\}$
and $\mathcal{G} = \{\{2, 3\}, \{2, 4\}, \{3, 4\}\}$ avoid all $3$-subsets and have intersection
sets of size at most $1$, yet $|\mathcal{I}(\mathcal{F}, \mathcal{G})| = 4 > 2^{4 - 3}$. -/
theorem lemma2_1_proof_bound_counterexample_n4 :
    let ℱ : Finset (Finset ℕ) := {{1, 2}, {1, 3}, {1, 4}}
    let 𝒢 : Finset (Finset ℕ) := {{2, 3}, {2, 4}, {3, 4}}
    IsCrossSpernerPair 4 ℱ 𝒢 ∧
      ℱ ∩ (groundSet 4).powersetCard 3 = ∅ ∧
      𝒢 ∩ (groundSet 4).powersetCard 3 = ∅ ∧
      (∀ C ∈ interFamily ℱ 𝒢, #C ≤ 4 - 3) ∧
      2 ^ (4 - 3) < #(interFamily ℱ 𝒢) := by
  intro ℱ 𝒢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [isCrossSpernerPair_iff, isCrossSperner_iff, ℱ, 𝒢, mem_powerset, subset_iff,
      mem_groundSet]
  · ext A; simp [ℱ, mem_powersetCard]
  · ext B; simp [𝒢, mem_powersetCard]
  · intro C hC; rcases mem_interFamily.1 hC with ⟨A, hA, B, hB, rfl⟩
    simp only [ℱ, mem_insert, mem_singleton] at hA
    simp only [𝒢, mem_insert, mem_singleton] at hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> simp
  · have hsub : ({∅, {2}, {3}, {4}} : Finset (Finset ℕ)) ⊆ interFamily ℱ 𝒢 := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact mem_interFamily.2 ⟨{1, 2}, by simp [ℱ], {3, 4}, by simp [𝒢], by ext x; simp⟩
      · exact mem_interFamily.2 ⟨{1, 2}, by simp [ℱ], {2, 3}, by simp [𝒢], by ext x; simp⟩
      · exact mem_interFamily.2 ⟨{1, 3}, by simp [ℱ], {2, 3}, by simp [𝒢], by ext x; simp⟩
      · exact mem_interFamily.2 ⟨{1, 4}, by simp [ℱ], {2, 4}, by simp [𝒢], by ext x; simp⟩
    have hcard : 4 ≤ #(interFamily ℱ 𝒢) := by simpa using card_le_card hsub
    omega

/-- Counterexample at $n = 1$ to Corollary 2.2: $(\{\emptyset\}, \emptyset)$
attains $m(1) = 0$, yet $\bigcap_{A \in \{\emptyset\}} A$ is empty. -/
theorem corollary2_2_counterexample_n1 :
    IsCrossSpernerPair 1 {∅} ∅ ∧
      #(interFamily ({∅} : Finset (Finset ℕ)) ∅) = maxInterCard 1 ∧
      ¬ (familyInter 1 {∅}).Nonempty := by
  refine ⟨isCrossSpernerPair_empty_right (by simp), by simp, by simp⟩

end Lemma2_1AndCorollary2_2Errata

section Lemma2_3AndLemma2_4Errata

/-- Counterexample at $n = 3$ showing Lemma 2.3 requires $X \cap Y = \emptyset$:
for $\mathcal{F} = \{\{1, 2\}\}$ and $\mathcal{G} = \{\{2, 3\}\}$, $X \cup Y = [3]$, yet
$(\mathrm{typeLeft}(X, Y), \mathrm{typeRight}(X, Y))$ fails to be Cross-Sperner. -/
theorem lemma2_3_counterexample_no_disjoint_n3 :
    let ℱ : Finset (Finset ℕ) := {{1, 2}}
    let 𝒢 : Finset (Finset ℕ) := {{2, 3}}
    IsCrossSpernerPair 3 ℱ 𝒢 ∧
      familyInter 3 ℱ ∪ familyInter 3 𝒢 = groundSet 3 ∧
      ¬ IsCrossSperner (typeLeft (familyInter 3 ℱ) (familyInter 3 𝒢))
        (typeRight (familyInter 3 ℱ) (familyInter 3 𝒢)) := by
  intro ℱ 𝒢
  have hX : familyInter 3 ℱ = {1, 2} := by
    ext x; simp only [mem_familyInter, ℱ, mem_singleton, forall_eq, mem_groundSet, mem_insert]
    omega
  have hY : familyInter 3 𝒢 = {2, 3} := by
    ext x; simp only [mem_familyInter, 𝒢, mem_singleton, forall_eq, mem_groundSet, mem_insert]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp [isCrossSpernerPair_iff, isCrossSperner_iff, ℱ, 𝒢, mem_powerset, subset_iff,
      mem_groundSet]
  · rw [hX, hY]; ext x; simp only [mem_union, mem_insert, mem_singleton, mem_groundSet]; omega
  · rw [hX, hY, isCrossSperner_iff]
    have hA : ({2, 3} : Finset ℕ) ∈ typeLeft {1, 2} {2, 3} :=
      mem_typeLeft.2 ⟨∅, by simp, by simp⟩
    have hB : ({1, 2, 3} : Finset ℕ) ∈ typeRight {1, 2} {2, 3} := by
      refine mem_typeRight.2 ⟨{3}, ?_, ?_⟩
      · rw [Finset.ssubset_iff_subset_ne]; exact ⟨by simp [subset_iff], by decide⟩
      · ext x; simp only [mem_union, mem_insert, mem_singleton]; omega
    exact fun h ↦ (h {2, 3} hA {1, 2, 3} hB).1 (by simp [subset_iff])

/-- Counterexample at $n = 1$ to Lemma 2.4: $(\emptyset, \emptyset)$ attains
$m(1) = 0$, yet $X = Y = [1]$ are not disjoint. -/
theorem lemma2_4_counterexample_n1 :
    IsCrossSpernerPair 1 ∅ ∅ ∧
      #(interFamily (∅ : Finset (Finset ℕ)) ∅) = maxInterCard 1 ∧
      ¬ Disjoint (familyInter 1 ∅) (familyInter 1 ∅) := by
  refine ⟨isCrossSpernerPair_empty_left (empty_subset _), by simp, ?_⟩
  rw [disjoint_left]; push Not
  exact ⟨1, by simp [mem_familyInter], by simp [mem_familyInter]⟩

/-- Counterexample at $n = 5$ refuting
$\mathcal{I}(\mathcal{F}^{\Delta_1}, \mathcal{G}^{\Delta_2}) \subseteq
\mathcal{I}(\mathcal{H}_{\Delta_1 \cap \Delta_2}, \mathcal{K}_{\Delta_1 \cap \Delta_2})$
in the proof of Lemma 2.4 (`main.tex`, line 206): $\{1, 2\}$ lies in
$\mathcal{I}(\mathcal{F}^{\Delta_1}, \mathcal{G}^{\Delta_2})$ but not in
$\mathcal{I}(\mathcal{H}_\emptyset, \mathcal{K}_\emptyset) = \{\emptyset\}$. -/
theorem lemma2_4_proof_inclusion_counterexample_n5 :
    let ℱ : Finset (Finset ℕ) := {{1, 2, 3}, {1, 5}}
    let 𝒢 : Finset (Finset ℕ) := {{1, 2, 4}, {2, 5}}
    let X := familyInter 5 ℱ
    let Y := familyInter 5 𝒢
    let Δ₁ : Finset ℕ := {3}
    let Δ₂ : Finset ℕ := {4}
    let ℱ₁ := ℱ.filter fun A ↦ Δ₁ ⊆ A ∧ A ⊆ X ∪ Y ∪ Δ₁
    let 𝒢₂ := 𝒢.filter fun B ↦ Δ₂ ⊆ B ∧ B ⊆ X ∪ Y ∪ Δ₂
    let ℋ := typeLeft X Y
    let 𝒦 := typeRight X Y
    let ℋ₀ := ℋ.image (· ∪ (Δ₁ ∩ Δ₂))
    let 𝒦₀ := 𝒦.image (· ∪ (Δ₁ ∩ Δ₂))
    IsCrossSpernerPair 5 ℱ 𝒢 ∧
      X = {1} ∧
      Y = {2} ∧
      Disjoint X Y ∧
      Δ₁ ⊆ groundSet 5 \ (X ∪ Y) ∧
      Δ₂ ⊆ groundSet 5 \ (X ∪ Y) ∧
      ({1, 2} : Finset ℕ) ∈ interFamily ℱ₁ 𝒢₂ ∧
      ({1, 2} : Finset ℕ) ∉ interFamily ℋ₀ 𝒦₀ ∧
      ¬ interFamily ℱ₁ 𝒢₂ ⊆ interFamily ℋ₀ 𝒦₀ := by
  intro ℱ 𝒢 X Y Δ₁ Δ₂ ℱ₁ 𝒢₂ ℋ 𝒦 ℋ₀ 𝒦₀
  have hX : X = {1} := by
    ext x; simp only [X, mem_familyInter, ℱ, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, mem_groundSet]; omega
  have hY : Y = {2} := by
    ext x; simp only [Y, mem_familyInter, 𝒢, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, mem_groundSet]; omega
  have hcs : IsCrossSpernerPair 5 ℱ 𝒢 := by
    simp [isCrossSpernerPair_iff, isCrossSperner_iff, ℱ, 𝒢, mem_powerset, subset_iff,
      mem_groundSet]
  have hD : Disjoint X Y := by rw [hX, hY]; simp
  have hΔ₁ : Δ₁ ⊆ groundSet 5 \ (X ∪ Y) := by
    rw [hX, hY]; simp [Δ₁, subset_iff, mem_sdiff, mem_groundSet]
  have hΔ₂ : Δ₂ ⊆ groundSet 5 \ (X ∪ Y) := by
    rw [hX, hY]; simp [Δ₂, subset_iff, mem_sdiff, mem_groundSet]
  have hmem12 : ({1, 2} : Finset ℕ) ∈ interFamily ℱ₁ 𝒢₂ := by
    have h123 : ({1, 2, 3} : Finset ℕ) ∈ ℱ₁ := by
      simp [ℱ₁, ℱ, hX, hY, Δ₁, subset_iff]
    have h124 : ({1, 2, 4} : Finset ℕ) ∈ 𝒢₂ := by
      simp [𝒢₂, 𝒢, hX, hY, Δ₂, subset_iff]
    have hinter : ({1, 2, 3} : Finset ℕ) ∩ {1, 2, 4} = {1, 2} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; omega
    exact hinter ▸ inter_mem_interFamily h123 h124
  have hnot12 : ({1, 2} : Finset ℕ) ∉ interFamily ℋ₀ 𝒦₀ := by
    intro hmem
    rcases mem_interFamily.1 hmem with ⟨A', hA', B', _, hAB⟩
    have h1 : 1 ∈ A' := (mem_inter.1 (hAB ▸ by simp : 1 ∈ A' ∩ B')).1
    have hΔ : Δ₁ ∩ Δ₂ = ∅ := by ext x; simp [Δ₁, Δ₂]
    simp only [ℋ₀, hΔ, union_empty, mem_image, ℋ, mem_typeLeft, hX, hY] at hA'
    rcases hA' with ⟨_, ⟨A, hAX, rfl⟩, rfl⟩
    rw [Finset.ssubset_iff_subset_ne] at hAX
    exact hAX.2 (Subset.antisymm hAX.1 (singleton_subset_iff.2 (by simpa using h1)))
  refine ⟨hcs, hX, hY, hD, hΔ₁, hΔ₂, hmem12, hnot12, fun hsub ↦ hnot12 (hsub hmem12)⟩

/-- Counterexample at $n = 3, m = 2$ refuting both the $(2^{n-m} - 1)|\mathcal{I}(\mathcal{H},
\mathcal{K})|$ sum equality and the intermediate upper bound in the proof of Lemma 2.4 (`main.tex`,
line 206): for $\mathcal{F} = \{\{1\}, \{1, 3\}\}$ and $\mathcal{G} = \{\{2\}, \{2, 3\}\}$ on
$[3]$ with $X = \{1\}$ and $Y = \{2\}$, $(2^{3-2} - 1)|\mathcal{I}(\mathcal{H}, \mathcal{K})| = 1
< 2 = |\mathcal{I}(\mathcal{F}, \mathcal{G})|$, the sum over $\Delta \subseteq [3] \setminus (X
\cup Y)$ equals $2 \neq 1$, and the proper-subset sum over $\Delta \subsetneq [3] \setminus (X
\cup Y)$ equals $1 < 2$. -/
theorem lemma2_4_proof_factor_counterexample_n3 :
    let ℱ : Finset (Finset ℕ) := {{1}, {1, 3}}
    let 𝒢 : Finset (Finset ℕ) := {{2}, {2, 3}}
    let X := familyInter 3 ℱ
    let Y := familyInter 3 𝒢
    let ℋ := typeLeft X Y
    let 𝒦 := typeRight X Y
    IsCrossSpernerPair 3 ℱ 𝒢 ∧
      X = {1} ∧ Y = {2} ∧ Disjoint X Y ∧ X ∪ Y ≠ groundSet 3 ∧
      (2 ^ (3 - #(X ∪ Y)) - 1) * #(interFamily ℋ 𝒦) < #(interFamily ℱ 𝒢) ∧
      (∑ Δ ∈ (groundSet 3 \ (X ∪ Y)).powerset,
        #(interFamily (ℋ.image (· ∪ Δ)) (𝒦.image (· ∪ Δ)))) ≠
        (2 ^ (3 - #(X ∪ Y)) - 1) * #(interFamily ℋ 𝒦) ∧
      (∑ Δ ∈ ((groundSet 3 \ (X ∪ Y)).powerset.erase (groundSet 3 \ (X ∪ Y))),
        #(interFamily (ℋ.image (· ∪ Δ)) (𝒦.image (· ∪ Δ)))) < #(interFamily ℱ 𝒢) := by
  intro ℱ 𝒢 X Y ℋ 𝒦
  have hX : X = {1} := by
    ext x; simp only [X, mem_familyInter, ℱ, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, mem_groundSet]; omega
  have hY : Y = {2} := by
    ext x; simp only [Y, mem_familyInter, 𝒢, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, mem_groundSet]; omega
  have hcs : IsCrossSpernerPair 3 ℱ 𝒢 := by
    simp [isCrossSpernerPair_iff, isCrossSperner_iff, ℱ, 𝒢, mem_powerset, subset_iff,
      mem_groundSet]
  have hD : Disjoint X Y := by rw [hX, hY]; simp
  have hne : X ∪ Y ≠ groundSet 3 := fun hEq ↦ by
    have h3 : 3 ∈ X ∪ Y := hEq ▸ (by simp [mem_groundSet])
    simp [hX, hY] at h3
  have hℋ : ℋ = {{2}} := by
    ext F
    simp only [ℋ, hX, hY, mem_typeLeft, mem_singleton]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [Finset.ssubset_iff_subset_ne, subset_singleton_iff] at hA
      rcases hA with ⟨rfl | rfl, hneA⟩
      · simp
      · exact False.elim (hneA rfl)
    · intro hF
      rw [hF]
      exact ⟨∅, by decide, by simp⟩
  have h𝒦 : 𝒦 = {{1}} := by
    ext G
    simp only [𝒦, hX, hY, mem_typeRight, mem_singleton]
    constructor
    · rintro ⟨B, hB, rfl⟩
      rw [Finset.ssubset_iff_subset_ne, subset_singleton_iff] at hB
      rcases hB with ⟨rfl | rfl, hneB⟩
      · simp
      · exact False.elim (hneB rfl)
    · intro hG
      rw [hG]
      exact ⟨∅, by decide, by simp⟩
  have hI_sing : ∀ A B : Finset ℕ,
      interFamily ({A} : Finset (Finset ℕ)) {B} = {A ∩ B} := fun A B ↦ by
    ext C
    simp [mem_interFamily, eq_comm]
  have hinter_HK : #(interFamily ℋ 𝒦) = 1 := by
    rw [hℋ, h𝒦, hI_sing, card_singleton]
  have hI_FG : interFamily ℱ 𝒢 = {∅, {3}} := by
    ext C
    simp only [mem_interFamily, ℱ, 𝒢, mem_insert, mem_singleton]
    constructor
    · rintro ⟨A, rfl | rfl, B, rfl | rfl, rfl⟩
      · left; decide
      · left; decide
      · left; decide
      · right; decide
    · rintro (rfl | rfl)
      · exact ⟨{1}, Or.inl rfl, {2}, Or.inl rfl, by decide⟩
      · exact ⟨{1, 3}, Or.inr rfl, {2, 3}, Or.inr rfl, by decide⟩
  have hinter_FG : #(interFamily ℱ 𝒢) = 2 := by
    rw [hI_FG, card_pair (by decide)]
  have hcardXY : #(X ∪ Y) = 2 := by rw [hX, hY]; decide
  have hdiff : groundSet 3 \ (X ∪ Y) = {3} := by
    ext x
    simp only [mem_sdiff, mem_groundSet, hX, hY, mem_union, mem_singleton]
    omega
  have hsum_all :
      (∑ Δ ∈ (groundSet 3 \ (X ∪ Y)).powerset,
        #(interFamily (ℋ.image (· ∪ Δ)) (𝒦.image (· ∪ Δ)))) = 2 := by
    have hsum1 : ∀ Δ ∈ (groundSet 3 \ (X ∪ Y)).powerset,
        #(interFamily (ℋ.image (· ∪ Δ)) (𝒦.image (· ∪ Δ))) = 1 := fun Δ _ ↦ by
      rw [hℋ, h𝒦, image_singleton, image_singleton, hI_sing, card_singleton]
    rw [Finset.sum_congr rfl hsum1, Finset.sum_const, hdiff, card_powerset, card_singleton]
    decide
  have hsum_strict :
      (∑ Δ ∈ ((groundSet 3 \ (X ∪ Y)).powerset.erase (groundSet 3 \ (X ∪ Y))),
        #(interFamily (ℋ.image (· ∪ Δ)) (𝒦.image (· ∪ Δ)))) = 1 := by
    have hsum1 : ∀ Δ ∈ (groundSet 3 \ (X ∪ Y)).powerset.erase (groundSet 3 \ (X ∪ Y)),
        #(interFamily (ℋ.image (· ∪ Δ)) (𝒦.image (· ∪ Δ))) = 1 := fun Δ _ ↦ by
      rw [hℋ, h𝒦, image_singleton, image_singleton, hI_sing, card_singleton]
    rw [Finset.sum_congr rfl hsum1, Finset.sum_const,
      card_erase_of_mem (mem_powerset_self _), hdiff, card_powerset, card_singleton]
    decide
  refine ⟨hcs, hX, hY, hD, hne, ?_, ?_, ?_⟩
  · rw [hcardXY, hinter_HK, hinter_FG]
    decide
  · rw [hsum_all, hcardXY, hinter_HK]
    decide
  · rw [hsum_strict, hinter_FG]
    decide

end Lemma2_3AndLemma2_4Errata

end Papers.arxiv_2307_03531
