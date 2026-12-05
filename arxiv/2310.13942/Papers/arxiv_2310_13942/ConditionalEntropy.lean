module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication for
   Probabilistic Graphical Models", arXiv:2310.13942 (v1), https://arxiv.org/abs/2310.13942v1,
   DOI: https://doi.org/10.1613/jair.1.16467. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13942.Defs

import PaperLib.Probability.GraphicalModel.MarkovRandomField

/-!
# Conditional Mutual Independence, Chain Rules, and Information Inequalities (`arXiv:2310.13942v1`)

Formalization of Section 2.1 and Section 2.2 of Batya Kenig, *Approximate Implication for
Probabilistic Graphical Models* (`arXiv:2310.13942v1`), under standard Lean axioms:
- Elemental decomposition of conditional independence triples and the $|B| \cdot |C| \le n^2 / 4$
  bound (`Preliminaries.tex`, lines 65–68).
- Polymatroid conditional entropy $h(X \mid Z) = h(X \cup Z) - h(Z)$, telescoping conditional
  entropy chain rule, and polymatroid semi-graphoid information
  inequalities (`Preliminaries.tex`, lines 55–121).
- Discrete probability-mass conditional mutual independence (`IsCondMutuallyIndepPMF`) and
  marginal mutual independence (`IsMutuallyIndepPMF`, `Preliminaries.tex`, line 20), proving that
  conditional mutual independence implies conditional entropy additivity
  $h(X_1 \cdots X_k \mid Z) = \sum_{i=1}^k h(X_i \mid Z)$ in
  both nats (`pmfSubsetEntropyReal`) and bits (`pmfSubsetEntropyBase`), together with a non-vacuity
  witness where variables are conditionally independent given $Z$ yet marginally dependent.

## Main declarations

- Elemental decomposition and cardinality bound:
  `Papers.arxiv_2310_13942.exists_elemental_list_sum_eq_ciEval`,
  `Papers.arxiv_2310_13942.card_mul_card_le_quarter_sq`,
  `Papers.arxiv_2310_13942.exists_elemental_list_sum_eq_ciEval_of_disjoint`.
- Polymatroid conditional entropy and semi-graphoid information inequalities:
  `Papers.arxiv_2310_13942.polyCondEntropy`,
  `Papers.arxiv_2310_13942.polyCondEntropy_eq_ciEval_self`,
  `Papers.arxiv_2310_13942.polyCondEntropy_nonneg`,
  `Papers.arxiv_2310_13942.polyCondEntropy_biUnion_fin`,
  `Papers.arxiv_2310_13942.polyCondEntropy_biUnion_le_sum`,
  `Papers.arxiv_2310_13942.polyCondEntropy_biUnion_eq_sum_of_ciEval_eq_zero`,
  `Papers.arxiv_2310_13942.polyCondEntropy_biUnion_eq_sum_iff`,
  `Papers.arxiv_2310_13942.ciEval_decomp_le`,
  `Papers.arxiv_2310_13942.ciEval_weak_union_le`,
  `Papers.arxiv_2310_13942.ciEval_contraction_eq`,
  `Papers.arxiv_2310_13942.polymatroid_semigraphoid_info_inequalities`.
- Discrete PMF conditional mutual independence and conditional entropy additivity:
  `Papers.arxiv_2310_13942.pmfMarginalProb`,
  `Papers.arxiv_2310_13942.pmfPairProb`,
  `Papers.arxiv_2310_13942.pmfJointBlocksProb`,
  `Papers.arxiv_2310_13942.IsCondMutuallyIndepPMF`,
  `Papers.arxiv_2310_13942.IsMutuallyIndepPMF`,
  `Papers.arxiv_2310_13942.isCondMutuallyIndepPMF_empty_iff`,
  `Papers.arxiv_2310_13942.polyCondEntropy_pmfSubsetEntropyReal_eq_sum_of_isCondMutuallyIndepPMF`,
  `Papers.arxiv_2310_13942.polyCondEntropy_pmfSubsetEntropyBase_eq_sum_of_isCondMutuallyIndepPMF`,
  `Papers.arxiv_2310_13942.polyCondEntropy_singletons_eq_sum_of_isCondMutuallyIndepPMF`,
  `Papers.arxiv_2310_13942.exists_condMutuallyIndepPMF_not_mutuallyIndepPMF`.

## Source correspondence

From Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`), `Preliminaries.tex`:
- Section 2.1 (line 20): `pmfMarginalProb`, `pmfPairProb`, `pmfJointBlocksProb`,
  `IsCondMutuallyIndepPMF`, `IsMutuallyIndepPMF`, `isCondMutuallyIndepPMF_empty_iff`.
- Section 2.2 (`\label{eq:h:cond}`, lines 55–121):
  `exists_elemental_list_sum_eq_ciEval`, `card_mul_card_le_quarter_sq`,
  `exists_elemental_list_sum_eq_ciEval_of_disjoint`, `polyCondEntropy`,
  `polyCondEntropy_eq_ciEval_self`, `polyCondEntropy_nonneg`, `polyCondEntropy_biUnion_fin`,
  `polyCondEntropy_biUnion_le_sum`, `polyCondEntropy_biUnion_eq_sum_of_ciEval_eq_zero`,
  `polyCondEntropy_biUnion_eq_sum_iff`,
  `polyCondEntropy_pmfSubsetEntropyReal_eq_sum_of_isCondMutuallyIndepPMF`,
  `polyCondEntropy_pmfSubsetEntropyBase_eq_sum_of_isCondMutuallyIndepPMF`,
  `polyCondEntropy_singletons_eq_sum_of_isCondMutuallyIndepPMF`,
  `exists_condMutuallyIndepPMF_not_mutuallyIndepPMF`, `ciEval_decomp_le`, `ciEval_weak_union_le`,
  `ciEval_contraction_eq`, `polymatroid_semigraphoid_info_inequalities`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2310_13942

/-! ### Elemental CI decomposition, conditional entropy chain rule, and information inequalities -/

section ElementalAndChainRule

variable {V : Type*}

private lemma exists_elemental_list_singleton_left [DecidableEq V] (b : V) (C A : Finset V) :
    ∃ L : List (CITriple V), (∀ σ ∈ L, IsElementalCI σ) ∧ L.length = C.card ∧
      ∀ h : Finset V → ℝ, ciEval h ({b}, C, A) = (L.map (ciEval h)).sum := by
  induction C using Finset.induction_on generalizing A with
  | empty => exact ⟨[], by simp, by simp, fun _ ↦ by simp⟩
  | @insert c C hc ih =>
    obtain ⟨L, hL_el, hL_len, hL_sum⟩ := ih (insert c A)
    refine ⟨({b}, {c}, A) :: L, ?_, by simp [Finset.card_insert_of_notMem hc, hL_len], fun h ↦ ?_⟩
    · intro σ hσ; rcases List.mem_cons.mp hσ with rfl | hmem
      · simp [isElementalCI_iff]
      · exact hL_el σ hmem
    · rw [List.map_cons, List.sum_cons, ← hL_sum h, ciEval_insert_right]

/-- Every conditional independence triple `(B, C, A)` decomposes via the chain rule into a list
of at most `B.card * C.card` elemental conditional independence triples whose evaluations sum to
`ciEval h (B, C, A)` for every set function `h : Finset V → ℝ`. -/
theorem exists_elemental_list_sum_eq_ciEval [DecidableEq V] (B C A : Finset V) :
    ∃ L : List (CITriple V), (∀ σ ∈ L, IsElementalCI σ) ∧ L.length ≤ B.card * C.card ∧
      ∀ h : Finset V → ℝ, ciEval h (B, C, A) = (L.map (ciEval h)).sum := by
  suffices hexact : ∃ L : List (CITriple V),
      (∀ σ ∈ L, IsElementalCI σ) ∧ L.length = B.card * C.card ∧
      ∀ h : Finset V → ℝ, ciEval h (B, C, A) = (L.map (ciEval h)).sum by
    obtain ⟨L, h1, h2, h3⟩ := hexact; exact ⟨L, h1, h2.le, h3⟩
  induction B using Finset.induction_on generalizing A with
  | empty => exact ⟨[], by simp, by simp, fun _ ↦ by simp⟩
  | @insert b B hb ih =>
    obtain ⟨L₁, hL₁_el, hL₁_len, hL₁_sum⟩ := exists_elemental_list_singleton_left b C A
    obtain ⟨L₂, hL₂_el, hL₂_len, hL₂_sum⟩ := ih (insert b A)
    refine ⟨L₁ ++ L₂, ?_, ?_, fun h ↦ ?_⟩
    · intro σ hσ; exact (List.mem_append.mp hσ).elim (hL₁_el σ) (hL₂_el σ)
    · rw [List.length_append, hL₁_len, hL₂_len, Finset.card_insert_of_notMem hb]; ring
    · rw [List.map_append, List.sum_append, ← hL₁_sum h, ← hL₂_sum h, ciEval_insert_left]

/-- For disjoint subsets `B, C ⊆ V` of a finite variable set `V`, the product of their
cardinalities satisfies `|B| · |C| ≤ |V|^2 / 4`. -/
theorem card_mul_card_le_quarter_sq [Fintype V] {B C : Finset V} (hBC : Disjoint B C) :
    (B.card : ℝ) * (C.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
  classical
  have hsum_nat : B.card + C.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hBC]; exact Finset.card_le_univ (B ∪ C)
  have hsum : (B.card : ℝ) + (C.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hsum_nat
  have hnn : 0 ≤ (B.card : ℝ) + (C.card : ℝ) := by positivity
  nlinarith [sq_nonneg ((B.card : ℝ) - (C.card : ℝ))]

/-- For disjoint `B, C : Finset V` on a finite variable type `V`, `(B, C, A)` decomposes into at
most `|B| · |C| ≤ |V|^2 / 4` elemental CI triples. -/
theorem exists_elemental_list_sum_eq_ciEval_of_disjoint [Fintype V] [DecidableEq V]
    {B C : Finset V} (hBC : Disjoint B C) (A : Finset V) :
    ∃ L : List (CITriple V), (∀ σ ∈ L, IsElementalCI σ) ∧
      (L.length : ℝ) ≤ (B.card : ℝ) * (C.card : ℝ) ∧
      (B.card : ℝ) * (C.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 ∧
      ∀ h : Finset V → ℝ, ciEval h (B, C, A) = (L.map (ciEval h)).sum := by
  obtain ⟨L, hel, hlen, hsum⟩ := exists_elemental_list_sum_eq_ciEval B C A
  exact ⟨L, hel, by exact_mod_cast hlen, card_mul_card_le_quarter_sq hBC, hsum⟩

/-- Polymatroid conditional entropy $h(X \mid Z) = h(X \cup Z) - h(Z)$ of a set function
`h : Finset V → ℝ`. -/
def polyCondEntropy [DecidableEq V] (h : Finset V → ℝ) (X Z : Finset V) : ℝ :=
  h (X ∪ Z) - h Z

/-- Definitional unfolding of `polyCondEntropy`. -/
lemma polyCondEntropy_def [DecidableEq V] (h : Finset V → ℝ) (X Z : Finset V) :
    polyCondEntropy h X Z = h (X ∪ Z) - h Z := by rfl

/-- Pointwise evaluation formula for `polyCondEntropy`. -/
@[simp, grind =]
lemma polyCondEntropy_apply [DecidableEq V] (h : Finset V → ℝ) (X Z : Finset V) :
    polyCondEntropy h X Z = h (X ∪ Z) - h Z := by rfl

/-- Conditional entropy $h(X \mid Z)$ coincides with self-conditional mutual information
$I_h(X; X \mid Z)$. -/
theorem polyCondEntropy_eq_ciEval_self [DecidableEq V] (h : Finset V → ℝ) (X Z : Finset V) :
    polyCondEntropy h X Z = ciEval h (X, X, Z) := by
  rw [polyCondEntropy_apply, ciEval_self_eq]

/-- Conditional entropy is nonnegative for every polymatroid `h ∈ polymatroidCone V`. -/
theorem polyCondEntropy_nonneg [DecidableEq V] {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (X Z : Finset V) : 0 ≤ polyCondEntropy h X Z := by
  rw [polyCondEntropy_eq_ciEval_self]; exact ciEval_nonneg hh (X, X, Z)

/-- Conditional entropy of the empty set given any conditioning set vanishes. -/
@[simp 1100, grind =]
theorem polyCondEntropy_empty_left [DecidableEq V] (h : Finset V → ℝ) (Z : Finset V) :
    polyCondEntropy h ∅ Z = 0 := by simp [polyCondEntropy_apply]

/-- Two-term chain rule for `polyCondEntropy`:
$h(X_1 \cup X_2 \mid Z) = h(X_1 \mid Z) + h(X_2 \mid X_1 \cup Z)$. -/
theorem polyCondEntropy_union_left [DecidableEq V] (h : Finset V → ℝ) (X₁ X₂ Z : Finset V) :
    polyCondEntropy h (X₁ ∪ X₂) Z = polyCondEntropy h X₁ Z + polyCondEntropy h X₂ (X₁ ∪ Z) := by
  simp only [polyCondEntropy_apply]
  rw [show X₂ ∪ (X₁ ∪ Z) = X₁ ∪ X₂ ∪ Z by rw [← Finset.union_assoc, Finset.union_comm X₂ X₁]]
  ring

/-- Conditional mutual information equals the reduction in conditional entropy upon additional
conditioning: $I_h(X; Y \mid Z) = h(X \mid Z) - h(X \mid Y \cup Z)$. -/
theorem ciEval_eq_polyCondEntropy_sub [DecidableEq V] (h : Finset V → ℝ) (X Y Z : Finset V) :
    ciEval h (X, Y, Z) = polyCondEntropy h X Z - polyCondEntropy h X (Y ∪ Z) := by
  simp only [ciEval_apply, polyCondEntropy_apply, Finset.union_assoc]; ring

/-- Telescoping chain rule for conditional entropy across a finite tuple `X : Fin k → Finset V`:
$h(X_0 \cup \cdots \cup X_{k-1} \mid Z) = \sum_{i=0}^{k-1} h(X_i \mid X_0 \cup \cdots \cup
X_{i-1} \cup Z)$. -/
theorem polyCondEntropy_biUnion_fin [DecidableEq V] (h : Finset V → ℝ) {k : ℕ}
    (X : Fin k → Finset V) (Z : Finset V) :
    polyCondEntropy h (Finset.univ.biUnion X) Z =
      ∑ i : Fin k, polyCondEntropy h (X i) ((Finset.univ.filter (· < i)).biUnion X ∪ Z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (Finset.univ : Finset (Fin (k + 1))).biUnion X =
        Finset.univ.biUnion (fun j : Fin k ↦ X j.castSucc) ∪ X (Fin.last k) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      exact Fin.exists_fin_succ'
    have hlast : (Finset.univ.filter (· < Fin.last k)).biUnion X =
        Finset.univ.biUnion (fun j : Fin k ↦ X j.castSucc) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hv⟩ ↦ ?_, fun ⟨j, hv⟩ ↦ ⟨j.castSucc, Fin.castSucc_lt_last j, hv⟩⟩
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne; exact ⟨j, hv⟩
    have hcast : ∀ j : Fin k, (Finset.univ.filter (· < j.castSucc)).biUnion X =
        (Finset.univ.filter (· < j)).biUnion (fun m : Fin k ↦ X m.castSucc) := fun j ↦ by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hv⟩ ↦ ?_,
        fun ⟨m, hm, hv⟩ ↦ ⟨m.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hm, hv⟩⟩
      obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last (hi.trans (Fin.castSucc_lt_last j)).ne
      exact ⟨m, Fin.castSucc_lt_castSucc_iff.mp hi, hv⟩
    rw [hsplit, polyCondEntropy_union_left, ih (fun j ↦ X j.castSucc), Fin.sum_univ_castSucc,
      hlast]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by rw [hcast j])

/-- Exact difference between the sum of individual conditional entropies and the joint conditional
entropy across `X : Fin k → Finset V`. -/
theorem sum_polyCondEntropy_sub_biUnion [DecidableEq V] (h : Finset V → ℝ) {k : ℕ}
    (X : Fin k → Finset V) (Z : Finset V) :
    (∑ i : Fin k, polyCondEntropy h (X i) Z) - polyCondEntropy h (Finset.univ.biUnion X) Z =
      ∑ i : Fin k, ciEval h (X i, (Finset.univ.filter (· < i)).biUnion X, Z) := by
  rw [polyCondEntropy_biUnion_fin, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (ciEval_eq_polyCondEntropy_sub h (X i) _ Z).symm

/-- Subadditivity of polymatroid conditional entropy across a finite family of subsets:
$h(\bigcup_i X_i \mid Z) \le \sum_i h(X_i \mid Z)$ for any `h ∈ polymatroidCone V`. -/
theorem polyCondEntropy_biUnion_le_sum [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) {k : ℕ} (X : Fin k → Finset V) (Z : Finset V) :
    polyCondEntropy h (Finset.univ.biUnion X) Z ≤ ∑ i : Fin k, polyCondEntropy h (X i) Z := by
  linarith [sum_polyCondEntropy_sub_biUnion h X Z,
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      ciEval_nonneg hh (X i, (Finset.univ.filter (· < i)).biUnion X, Z)]

/-- Additivity of conditional entropy under sequential conditional independence: when each `X i`
has zero conditional mutual information with the preceding blocks given `Z`,
$h(X_0 \cup \cdots \cup X_{k-1} \mid Z) = \sum_{i=0}^{k-1} h(X_i \mid Z)$. -/
theorem polyCondEntropy_biUnion_eq_sum_of_ciEval_eq_zero [DecidableEq V] (h : Finset V → ℝ)
    {k : ℕ} (X : Fin k → Finset V) (Z : Finset V)
    (hind : ∀ i : Fin k, ciEval h (X i, (Finset.univ.filter (· < i)).biUnion X, Z) = 0) :
    polyCondEntropy h (Finset.univ.biUnion X) Z = ∑ i : Fin k, polyCondEntropy h (X i) Z := by
  have hdiff := sum_polyCondEntropy_sub_biUnion h X Z
  rw [Finset.sum_eq_zero fun i _ ↦ hind i] at hdiff; linarith

/-- For any polymatroid `h ∈ polymatroidCone V`, conditional entropy is additive across `X` given
`Z` if and only if each `X i` is conditionally independent of its prefix union given `Z`. -/
theorem polyCondEntropy_biUnion_eq_sum_iff [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) {k : ℕ} (X : Fin k → Finset V) (Z : Finset V) :
    polyCondEntropy h (Finset.univ.biUnion X) Z = ∑ i : Fin k, polyCondEntropy h (X i) Z ↔
      ∀ i : Fin k, ciEval h (X i, (Finset.univ.filter (· < i)).biUnion X, Z) = 0 := by
  refine ⟨fun heq ↦ ?_, polyCondEntropy_biUnion_eq_sum_of_ciEval_eq_zero h X Z⟩
  have hdiff := sum_polyCondEntropy_sub_biUnion h X Z
  have hsum_zero : ∑ i : Fin k, ciEval h (X i, (Finset.univ.filter (· < i)).biUnion X, Z) = 0 := by
    linarith
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ciEval_nonneg hh _).mp hsum_zero i
    (Finset.mem_univ i)

/-- Decomposition information inequality for polymatroids:
$I_h(X; Y \mid Z) \le I_h(X; Y \cup W \mid Z)$ for all `h ∈ polymatroidCone V`. -/
theorem ciEval_decomp_le [DecidableEq V] {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (X Y W Z : Finset V) : ciEval h (X, Y, Z) ≤ ciEval h (X, Y ∪ W, Z) := by
  rw [ciEval_union_right]; linarith [ciEval_nonneg hh (X, W, Y ∪ Z)]

/-- Weak-union information inequality for polymatroids:
$I_h(X; Y \mid W \cup Z) \le I_h(X; Y \cup W \mid Z)$ for all `h ∈ polymatroidCone V`. -/
theorem ciEval_weak_union_le [DecidableEq V] {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (X Y W Z : Finset V) : ciEval h (X, Y, W ∪ Z) ≤ ciEval h (X, Y ∪ W, Z) := by
  rw [Finset.union_comm Y W, ciEval_union_right]; linarith [ciEval_nonneg hh (X, W, Z)]

/-- Contraction identity for conditional mutual information:
$I_h(X; Y \mid Z) + I_h(X; W \mid Y \cup Z) = I_h(X; Y \cup W \mid Z)$. -/
theorem ciEval_contraction_eq [DecidableEq V] (h : Finset V → ℝ) (X Y W Z : Finset V) :
    ciEval h (X, Y, Z) + ciEval h (X, W, Y ∪ Z) = ciEval h (X, Y ∪ W, Z) :=
  (ciEval_union_right h X Y W Z).symm

/-- Combined semi-graphoid information inequalities (symmetry, decomposition, weak union, and
contraction) for any polymatroid `h ∈ polymatroidCone V`. -/
theorem polymatroid_semigraphoid_info_inequalities [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) (X Y W Z : Finset V) :
    ciEval h (X, Y, Z) = ciEval h (Y, X, Z) ∧
      ciEval h (X, Y, Z) ≤ ciEval h (X, Y ∪ W, Z) ∧
      ciEval h (X, Y, W ∪ Z) ≤ ciEval h (X, Y ∪ W, Z) ∧
      ciEval h (X, Y, Z) + ciEval h (X, W, Y ∪ Z) = ciEval h (X, Y ∪ W, Z) :=
  ⟨ciEval_comm h X Y Z, ciEval_decomp_le hh X Y W Z, ciEval_weak_union_le hh X Y W Z,
    ciEval_contraction_eq h X Y W Z⟩

end ElementalAndChainRule

/-! ### Discrete PMF conditional mutual independence and conditional entropy additivity -/

section ConditionalMutualIndependence

variable {V : Type*}

/-- Marginal probability $\mathbb{P}_p(X_S = s)$ assigned by a discrete joint distribution
`p : PMF (∀ v, α v)` to a configuration `s : ∀ u : S, α u.1` on `S : Finset V`. -/
def pmfMarginalProb [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) (S : Finset V) (s : ∀ u : S, α u.1) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω ↦ S.restrict ω = s), (p ω).toReal

/-- Definitional unfolding of `pmfMarginalProb`. -/
lemma pmfMarginalProb_def [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) (S : Finset V) (s : ∀ u : S, α u.1) :
    pmfMarginalProb p S s =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ S.restrict ω = s), (p ω).toReal := by rfl

/-- Joint probability $\mathbb{P}_p(X_S = s, X_Z = z)$ assigned by `p : PMF (∀ v, α v)` to
configurations `s : ∀ u : S, α u.1` and `z : ∀ w : Z, α w.1`. -/
def pmfPairProb [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) (S Z : Finset V)
    (s : ∀ u : S, α u.1) (z : ∀ w : Z, α w.1) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω ↦ S.restrict ω = s ∧ Z.restrict ω = z), (p ω).toReal

/-- Definitional unfolding of `pmfPairProb`. -/
lemma pmfPairProb_def [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) (S Z : Finset V)
    (s : ∀ u : S, α u.1) (z : ∀ w : Z, α w.1) :
    pmfPairProb p S Z s z =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ S.restrict ω = s ∧ Z.restrict ω = z), (p ω).toReal := by
  rfl

/-- Joint probability $\mathbb{P}_p(X_0 = x_0, \dots, X_{k-1} = x_{k-1}, Z = z)$ assigned by
`p : PMF (∀ v, α v)` to block configurations `x : ∀ i : Fin k, ∀ u : X i, α u.1` and conditioning
configuration `z : ∀ w : Z, α w.1`. -/
def pmfJointBlocksProb [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ} (X : Fin k → Finset V) (Z : Finset V)
    (x : ∀ i : Fin k, ∀ u : X i, α u.1) (z : ∀ w : Z, α w.1) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω ↦ (∀ i : Fin k, (X i).restrict ω = x i) ∧
      Z.restrict ω = z), (p ω).toReal

/-- Definitional unfolding of `pmfJointBlocksProb`. -/
lemma pmfJointBlocksProb_def [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ} (X : Fin k → Finset V) (Z : Finset V)
    (x : ∀ i : Fin k, ∀ u : X i, α u.1) (z : ∀ w : Z, α w.1) :
    pmfJointBlocksProb p X Z x z =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ (∀ i : Fin k, (X i).restrict ω = x i) ∧
        Z.restrict ω = z), (p ω).toReal := by rfl

/-- A finite family of variable subsets `X : Fin k → Finset V` is *mutually independent given `Z`*
under `p : PMF (∀ v, α v)` (`Preliminaries.tex`, Section 2.1) if for every conditioning outcome
`z` with `0 < pmfMarginalProb p Z z` and every tuple of block outcomes `x`,
$p(X_0 = x_0, \dots, X_{k-1} = x_{k-1} \mid Z = z) = \prod_{i=0}^{k-1} p(X_i = x_i \mid Z = z)$. -/
def IsCondMutuallyIndepPMF [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ} (X : Fin k → Finset V)
    (Z : Finset V) : Prop :=
  ∀ (z : ∀ w : Z, α w.1), 0 < pmfMarginalProb p Z z →
    ∀ (x : ∀ i : Fin k, ∀ u : X i, α u.1),
      pmfJointBlocksProb p X Z x z / pmfMarginalProb p Z z =
        ∏ i : Fin k, (pmfPairProb p (X i) Z (x i) z / pmfMarginalProb p Z z)

/-- Definitional unfolding of `IsCondMutuallyIndepPMF`. -/
lemma isCondMutuallyIndepPMF_def [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ} (X : Fin k → Finset V) (Z : Finset V) :
    IsCondMutuallyIndepPMF p X Z =
      (∀ (z : ∀ w : Z, α w.1), 0 < pmfMarginalProb p Z z →
        ∀ (x : ∀ i : Fin k, ∀ u : X i, α u.1),
          pmfJointBlocksProb p X Z x z / pmfMarginalProb p Z z =
            ∏ i : Fin k, (pmfPairProb p (X i) Z (x i) z / pmfMarginalProb p Z z)) := by rfl

/-- Equivalence characterization of `IsCondMutuallyIndepPMF`. -/
@[simp, grind =]
lemma isCondMutuallyIndepPMF_iff [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] {p : PMF (∀ v, α v)} {k : ℕ} {X : Fin k → Finset V} {Z : Finset V} :
    IsCondMutuallyIndepPMF p X Z ↔
      ∀ (z : ∀ w : Z, α w.1), 0 < pmfMarginalProb p Z z →
        ∀ (x : ∀ i : Fin k, ∀ u : X i, α u.1),
          pmfJointBlocksProb p X Z x z / pmfMarginalProb p Z z =
            ∏ i : Fin k, (pmfPairProb p (X i) Z (x i) z / pmfMarginalProb p Z z) := by rfl

/-- A finite family of variable subsets `X : Fin k → Finset V` is *mutually independent* under
`p : PMF (∀ v, α v)` (`Preliminaries.tex`, Section 2.1) if for every tuple of block outcomes `x`,
$\mathbb{P}_p(X_0 = x_0, \dots, X_{k-1} = x_{k-1}) = \prod_{i=0}^{k-1} \mathbb{P}_p(X_i = x_i)$. -/
def IsMutuallyIndepPMF [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ} (X : Fin k → Finset V) : Prop :=
  ∀ (x : ∀ i : Fin k, ∀ u : X i, α u.1),
    (∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ i : Fin k, (X i).restrict ω = x i), (p ω).toReal) =
      ∏ i : Fin k, pmfMarginalProb p (X i) (x i)

/-- Definitional unfolding of `IsMutuallyIndepPMF`. -/
lemma isMutuallyIndepPMF_def [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ} (X : Fin k → Finset V) :
    IsMutuallyIndepPMF p X =
      (∀ (x : ∀ i : Fin k, ∀ u : X i, α u.1),
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ i : Fin k, (X i).restrict ω = x i), (p ω).toReal) =
          ∏ i : Fin k, pmfMarginalProb p (X i) (x i)) := by rfl

/-- Equivalence characterization of `IsMutuallyIndepPMF`. -/
@[simp, grind =]
lemma isMutuallyIndepPMF_iff [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] {p : PMF (∀ v, α v)} {k : ℕ} {X : Fin k → Finset V} :
    IsMutuallyIndepPMF p X ↔
      ∀ (x : ∀ i : Fin k, ∀ u : X i, α u.1),
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ i : Fin k, (X i).restrict ω = x i), (p ω).toReal) =
          ∏ i : Fin k, pmfMarginalProb p (X i) (x i) := by rfl

private lemma sum_pmf_toReal_univ {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    ∑ ω : Ω, (p ω).toReal = 1 := by
  have htsum : ∑ ω : Ω, p ω = 1 := by rw [← tsum_fintype (L := .unconditional _), p.tsum_coe]
  have hnt : ∀ ω ∈ (Finset.univ : Finset Ω), p ω ≠ ⊤ := fun ω _ ↦ p.apply_ne_top ω
  have := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum hnt, ENNReal.toReal_one] at this

private lemma restrict_empty_eq {α : V → Type*} (ω : ∀ v, α v)
    (z : ∀ w : (∅ : Finset V), α w.1) : (∅ : Finset V).restrict ω = z := by
  ext ⟨w, hw⟩; exact (Finset.notMem_empty w hw).elim

/-- Conditional mutual independence given `Z = ∅` coincides with marginal mutual independence
(`Preliminaries.tex`, Section 2.1: "If $Z = \emptyset$, then we say that $\{X_1, \dots, X_k\}$ are
mutually independent"). -/
theorem isCondMutuallyIndepPMF_empty_iff [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ}
    (X : Fin k → Finset V) :
    IsCondMutuallyIndepPMF p X ∅ ↔ IsMutuallyIndepPMF p X := by
  have hm_one : ∀ z : ∀ w : (∅ : Finset V), α w.1, pmfMarginalProb p ∅ z = 1 := fun z ↦ by
    rw [pmfMarginalProb_def]
    have hf : Finset.univ.filter (fun ω : ∀ v, α v ↦ (∅ : Finset V).restrict ω = z) =
        Finset.univ := by ext ω; simp [restrict_empty_eq ω z]
    rw [hf, sum_pmf_toReal_univ]
  have hp_eq : ∀ (S : Finset V) (s : ∀ u : S, α u.1) (z : ∀ w : (∅ : Finset V), α w.1),
      pmfPairProb p S ∅ s z = pmfMarginalProb p S s := fun S s z ↦ by
    rw [pmfPairProb_def, pmfMarginalProb_def]
    congr 1; ext ω; simp [restrict_empty_eq ω z]
  have hj_eq : ∀ (x : ∀ i : Fin k, ∀ u : X i, α u.1) (z : ∀ w : (∅ : Finset V), α w.1),
      pmfJointBlocksProb p X ∅ x z =
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ i : Fin k, (X i).restrict ω = x i), (p ω).toReal :=
    fun x z ↦ by
      rw [pmfJointBlocksProb_def]
      congr 1; ext ω; simp [restrict_empty_eq ω z]
  rw [isCondMutuallyIndepPMF_iff, isMutuallyIndepPMF_iff]
  let z₀ : ∀ w : (∅ : Finset V), α w.1 := fun ⟨w, hw⟩ ↦ (Finset.notMem_empty w hw).elim
  refine ⟨fun h x ↦ ?_, fun h z _ x ↦ ?_⟩
  · have h₀ := h z₀ (by rw [hm_one]; norm_num) x
    simpa [hm_one, hp_eq, hj_eq] using h₀
  · simpa [hm_one, hp_eq, hj_eq] using h x

private lemma sum_pmfPairProb_eq_marginal [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) (S Z : Finset V)
    (z : ∀ w : Z, α w.1) :
    ∑ s : (∀ u : S, α u.1), pmfPairProb p S Z s z = pmfMarginalProb p Z z := by
  simp_rw [pmfPairProb_def, pmfMarginalProb_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hz : Z.restrict ω = z
  · simp [hz]
  · simp [hz]

private lemma sum_pmfJointBlocksProb_snoc [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (p : PMF (∀ v, α v)) {k : ℕ}
    (X : Fin (k + 1) → Finset V) (Z : Finset V)
    (x' : ∀ j : Fin k, ∀ u : X j.castSucc, α u.1) (z : ∀ w : Z, α w.1) :
    ∑ y : (∀ u : X (Fin.last k), α u.1),
      pmfJointBlocksProb p X Z (Fin.snoc x' y (α := fun i ↦ ∀ u : X i, α u.1)) z =
        pmfJointBlocksProb p (fun j : Fin k ↦ X j.castSucc) Z x' z := by
  simp_rw [pmfJointBlocksProb_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hiff : ∀ y : (∀ u : X (Fin.last k), α u.1),
      (∀ i : Fin (k + 1), (X i).restrict ω = Fin.snoc x' y (α := fun i ↦ ∀ u : X i, α u.1) i) ↔
        (∀ j : Fin k, (X j.castSucc).restrict ω = x' j) ∧
          (X (Fin.last k)).restrict ω = y := fun y ↦ by
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hiff]
  by_cases hx : (∀ j : Fin k, (X j.castSucc).restrict ω = x' j) ∧ Z.restrict ω = z
  · obtain ⟨hx', hz⟩ := hx; simp [hx', hz]
  · have hfalse : ∀ y, ¬ (((∀ j : Fin k, (X j.castSucc).restrict ω = x' j) ∧
        (X (Fin.last k)).restrict ω = y) ∧ Z.restrict ω = z) :=
      fun y ⟨⟨h1, _⟩, h3⟩ ↦ hx ⟨h1, h3⟩
    simp [hx, hfalse]

private lemma isCondMutuallyIndepPMF_castSucc [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] {p : PMF (∀ v, α v)} {k : ℕ}
    {X : Fin (k + 1) → Finset V} {Z : Finset V} (h : IsCondMutuallyIndepPMF p X Z) :
    IsCondMutuallyIndepPMF p (fun j : Fin k ↦ X j.castSucc) Z := by
  rw [isCondMutuallyIndepPMF_iff] at h ⊢
  intro z hz x'
  have hsum : ∑ y : (∀ u : X (Fin.last k), α u.1),
      pmfJointBlocksProb p X Z (Fin.snoc x' y (α := fun i ↦ ∀ u : X i, α u.1)) z /
        pmfMarginalProb p Z z =
      pmfJointBlocksProb p (fun j : Fin k ↦ X j.castSucc) Z x' z / pmfMarginalProb p Z z := by
    rw [← Finset.sum_div, sum_pmfJointBlocksProb_snoc]
  rw [← hsum]
  simp_rw [h z hz, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum,
    ← Finset.sum_div, sum_pmfPairProb_eq_marginal, div_self hz.ne', mul_one]

private lemma isCondMutuallyIndepPMF_take [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] {p : PMF (∀ v, α v)} {k : ℕ}
    {X : Fin k → Finset V} {Z : Finset V} (h : IsCondMutuallyIndepPMF p X Z) {m : ℕ}
    (hm : m ≤ k) :
    IsCondMutuallyIndepPMF p (fun j : Fin m ↦ X ⟨j.val, j.isLt.trans_le hm⟩) Z := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact h
  | succ k ih =>
    rcases Nat.of_le_succ hm with hlt | rfl
    · exact ih (isCondMutuallyIndepPMF_castSucc h) hlt
    · exact h

private lemma toMeasure_real_eq_sum_cond [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    (p : PMF (∀ v, α v)) (P : (∀ v, α v) → Prop) [DecidablePred P] :
    p.toMeasure.real {ω : ∀ v, α v | P ω} =
      ∑ ω ∈ Finset.univ.filter P, (p ω).toReal := by
  have _ : DiscreteMeasurableSpace (∀ v, α v) := inferInstance
  have hsum : p.toMeasure {ω : ∀ v, α v | P ω} =
      ∑ ω : (∀ v, α v), if P ω then p ω else 0 := by
    rw [p.toMeasure_apply_fintype]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      by_cases hω : P ω <;> simp [Set.indicator, hω]
  have hnt : ∀ ω ∈ (Finset.univ : Finset (∀ v, α v)),
      (if P ω then p ω else 0) ≠ ⊤ := fun ω _ ↦ by
    by_cases hω : P ω <;> [simpa [hω] using p.apply_ne_top ω; simp [hω]]
  rw [Measure.real, hsum, ENNReal.toReal_sum hnt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : P ω <;> simp [hω]

private lemma ciEval_prefix_eq_zero_of_isCondMutuallyIndepPMF [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] {p : PMF (∀ v, α v)} {k : ℕ}
    {X : Fin k → Finset V} {Z : Finset V} (hind : IsCondMutuallyIndepPMF p X Z) (i : Fin k) :
    ciEval (pmfSubsetEntropyReal p) (X i, (Finset.univ.filter (· < i)).biUnion X, Z) = 0 := by
  let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : ∀ v, MeasurableSingletonClass (α v) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have _ : ∀ v, DiscreteMeasurableSpace (α v) := fun _ ↦ inferInstance
  let P : Finset V := (Finset.univ.filter (· < i)).biUnion X
  change ciEval (pmfSubsetEntropyReal p) (X i, P, Z) = 0
  rw [← pmfCondMutualInfoReal_eq_ciEval, pmfCondMutualInfoReal_eq_condMutualInfoRVReal]
  have hmXi : AEMeasurable (fun ω : ∀ v, α v ↦ (X i).restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1).aemeasurable
  have hmP : AEMeasurable (fun ω : ∀ v, α v ↦ P.restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1).aemeasurable
  have hmZ : AEMeasurable (fun ω : ∀ v, α v ↦ Z.restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1).aemeasurable
  change condMutualInfoRVReal (X i).restrict P.restrict Z.restrict p.toMeasure = 0
  rw [condMutualInfoRVReal_eq_zero_iff hmXi hmP hmZ]
  intro a b z
  have hMZ : p.toMeasure.real (Z.restrict ⁻¹' {z}) = pmfMarginalProb p Z z := by
    change p.toMeasure.real {ω | Z.restrict ω = z} = _
    rw [toMeasure_real_eq_sum_cond, pmfMarginalProb_def]
  have hMA : p.toMeasure.real ((X i).restrict ⁻¹' {a} ∩ Z.restrict ⁻¹' {z}) =
      pmfPairProb p (X i) Z a z := by
    change p.toMeasure.real {ω | (X i).restrict ω = a ∧ Z.restrict ω = z} = _
    rw [toMeasure_real_eq_sum_cond, pmfPairProb_def]
  have hMB : p.toMeasure.real (P.restrict ⁻¹' {b} ∩ Z.restrict ⁻¹' {z}) =
      pmfPairProb p P Z b z := by
    change p.toMeasure.real {ω | P.restrict ω = b ∧ Z.restrict ω = z} = _
    rw [toMeasure_real_eq_sum_cond, pmfPairProb_def]
  have hMAB : p.toMeasure.real
      ((X i).restrict ⁻¹' {a} ∩ (P.restrict ⁻¹' {b} ∩ Z.restrict ⁻¹' {z})) =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ (X i).restrict ω = a ∧ P.restrict ω = b ∧
        Z.restrict ω = z), (p ω).toReal := by
    change p.toMeasure.real {ω | (X i).restrict ω = a ∧ P.restrict ω = b ∧ Z.restrict ω = z} = _
    rw [toMeasure_real_eq_sum_cond]
  rw [hMZ, hMA, hMB, hMAB]
  have hMZ_nn : 0 ≤ pmfMarginalProb p Z z := by
    rw [pmfMarginalProb_def]; exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rcases hMZ_nn.eq_or_lt with hMZ0 | hMZ_pos
  · have hMA0 : pmfPairProb p (X i) Z a z = 0 := by
      refine le_antisymm ?_ (by rw [pmfPairProb_def]; exact Finset.sum_nonneg fun _ _ ↦
        ENNReal.toReal_nonneg)
      rw [hMZ0, pmfPairProb_def, pmfMarginalProb_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hω).2.2⟩)
        fun _ _ _ ↦ ENNReal.toReal_nonneg
    rw [← hMZ0, hMA0, mul_zero, zero_mul]
  · let Xprev : Fin i.val → Finset V := fun j ↦ X ⟨j.val, j.isLt.trans i.isLt⟩
    let Xcurr : Fin (i.val + 1) → Finset V := fun j ↦ X ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
    have hj_sub : ∀ j : Fin i.val, Xprev j ⊆ P := fun j u hu ↦
      Finset.mem_biUnion.mpr ⟨⟨j.val, j.isLt.trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, hu⟩
    let xprev : ∀ j : Fin i.val, ∀ u : Xprev j, α u.1 :=
      fun j u ↦ b ⟨u.1, hj_sub j u.2⟩
    have hP_iff : ∀ ω : ∀ v, α v,
        P.restrict ω = b ↔ ∀ j : Fin i.val, (Xprev j).restrict ω = xprev j := fun ω ↦ by
      constructor
      · intro hPb j; ext ⟨u, hu⟩
        simpa [Finset.restrict, xprev] using congrFun hPb ⟨u, hj_sub j hu⟩
      · intro hall; ext ⟨u, huP⟩
        obtain ⟨m, hm_filt, hum⟩ := Finset.mem_biUnion.mp huP
        have hmlt : m.val < i.val := (Finset.mem_filter.mp hm_filt).2
        simpa [Finset.restrict, xprev] using congrFun (hall ⟨m.val, hmlt⟩) ⟨u, hum⟩
    have hMB_eq : pmfPairProb p P Z b z = pmfJointBlocksProb p Xprev Z xprev z := by
      rw [pmfPairProb_def, pmfJointBlocksProb_def]
      congr 1; ext ω; simp [hP_iff]
    let xcurr : ∀ j : Fin (i.val + 1), ∀ u : Xcurr j, α u.1 :=
      Fin.snoc xprev a (α := fun j ↦ ∀ u : Xcurr j, α u.1)
    have hMAB_eq : (∑ ω ∈ Finset.univ.filter (fun ω ↦ (X i).restrict ω = a ∧ P.restrict ω = b ∧
          Z.restrict ω = z), (p ω).toReal) = pmfJointBlocksProb p Xcurr Z xcurr z := by
      rw [pmfJointBlocksProb_def]
      congr 1; ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_iff]
      rw [Fin.forall_fin_succ']
      simp only [xcurr, Fin.snoc_castSucc, Fin.snoc_last]
      change ((X i).restrict ω = a ∧ (∀ j : Fin i.val, (Xprev j).restrict ω = xprev j) ∧
          Z.restrict ω = z) ↔
        ((∀ j : Fin i.val, (Xprev j).restrict ω = xprev j) ∧ (X i).restrict ω = a) ∧
          Z.restrict ω = z
      tauto
    have hind_prev := isCondMutuallyIndepPMF_take hind i.isLt.le z hMZ_pos xprev
    have hind_curr := isCondMutuallyIndepPMF_take hind i.isLt z hMZ_pos xcurr
    change pmfJointBlocksProb p Xprev Z xprev z / pmfMarginalProb p Z z = _ at hind_prev
    change pmfJointBlocksProb p Xcurr Z xcurr z / pmfMarginalProb p Z z = _ at hind_curr
    rw [Fin.prod_univ_castSucc] at hind_curr
    simp only [xcurr, Fin.snoc_castSucc, Fin.snoc_last] at hind_curr
    change pmfJointBlocksProb p Xcurr Z xcurr z / pmfMarginalProb p Z z =
      (∏ j : Fin i.val, (pmfPairProb p (Xprev j) Z (xprev j) z / pmfMarginalProb p Z z)) *
        (pmfPairProb p (X i) Z a z / pmfMarginalProb p Z z) at hind_curr
    rw [← hind_prev] at hind_curr
    rw [hMAB_eq, hMB_eq]
    have hne : pmfMarginalProb p Z z ≠ 0 := hMZ_pos.ne'
    field_simp [hne] at hind_curr ⊢
    linarith

/-- **Conditional entropy additivity under conditional mutual independence (nats)**
(`Preliminaries.tex`): if `X : Fin k → Finset V` are
mutually independent given `Z` under `p : PMF (∀ v, α v)`, then
$h(X_0 \cup \cdots \cup X_{k-1} \mid Z) = \sum_{i=0}^{k-1} h(X_i \mid Z)$ for
`h = pmfSubsetEntropyReal p`. -/
theorem polyCondEntropy_pmfSubsetEntropyReal_eq_sum_of_isCondMutuallyIndepPMF
    [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {p : PMF (∀ v, α v)} {k : ℕ} {X : Fin k → Finset V} {Z : Finset V}
    (hind : IsCondMutuallyIndepPMF p X Z) :
    polyCondEntropy (pmfSubsetEntropyReal p) (Finset.univ.biUnion X) Z =
      ∑ i : Fin k, polyCondEntropy (pmfSubsetEntropyReal p) (X i) Z :=
  polyCondEntropy_biUnion_eq_sum_of_ciEval_eq_zero (pmfSubsetEntropyReal p) X Z
    (ciEval_prefix_eq_zero_of_isCondMutuallyIndepPMF hind)

/-- **Conditional entropy additivity under conditional mutual independence (bits)**
(`Preliminaries.tex`): if `X : Fin k → Finset V` are
mutually independent given `Z` under `p : PMF (∀ v, α v)`, then
$h(X_0 \cup \cdots \cup X_{k-1} \mid Z) = \sum_{i=0}^{k-1} h(X_i \mid Z)$ for
`h = pmfSubsetEntropyBase p`. -/
theorem polyCondEntropy_pmfSubsetEntropyBase_eq_sum_of_isCondMutuallyIndepPMF
    [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {p : PMF (∀ v, α v)} {k : ℕ} {X : Fin k → Finset V} {Z : Finset V}
    (hind : IsCondMutuallyIndepPMF p X Z) :
    polyCondEntropy (pmfSubsetEntropyBase p) (Finset.univ.biUnion X) Z =
      ∑ i : Fin k, polyCondEntropy (pmfSubsetEntropyBase p) (X i) Z := by
  refine polyCondEntropy_biUnion_eq_sum_of_ciEval_eq_zero _ X Z fun i ↦ ?_
  have hzero := ciEval_prefix_eq_zero_of_isCondMutuallyIndepPMF hind i
  rw [ciEval_mk, InformationTheory.condMutualInfo_apply] at hzero ⊢
  simp only [pmfSubsetEntropyBase_def]
  rw [← add_div, ← sub_div, ← sub_div, hzero, zero_div]

/-- Single-variable specialization of `\label{eq:sumMutuallyIndependent}`: if random variables
`x : Fin k → V` (`X_i = {x_i}`) are mutually independent given `Z` under `p`, then
$h(\{x_0, \dots, x_{k-1}\} \mid Z) = \sum_{i=0}^{k-1} h(\{x_i\} \mid Z)$. -/
theorem polyCondEntropy_singletons_eq_sum_of_isCondMutuallyIndepPMF
    [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {p : PMF (∀ v, α v)} {k : ℕ} {x : Fin k → V} {Z : Finset V}
    (hind : IsCondMutuallyIndepPMF p (fun i ↦ ({x i} : Finset V)) Z) :
    polyCondEntropy (pmfSubsetEntropyReal p) (Finset.univ.image x) Z =
      ∑ i : Fin k, polyCondEntropy (pmfSubsetEntropyReal p) {x i} Z := by
  have himg : Finset.univ.image x = Finset.univ.biUnion (fun i ↦ ({x i} : Finset V)) := by
    ext v; simp [eq_comm]
  rw [himg]
  exact polyCondEntropy_pmfSubsetEntropyReal_eq_sum_of_isCondMutuallyIndepPMF hind

/-- **Non-vacuity witness for `IsCondMutuallyIndepPMF`**: on `Fin 3 → Bool`, there exists a
strictly positive joint distribution `p` under which `{0}` and `{1}` are conditionally mutually
independent given `{2}` (with strictly positive conditional entropy `polyCondEntropy > 0`), yet
`{0}` and `{1}` are *not* marginally mutually independent. -/
theorem exists_condMutuallyIndepPMF_not_mutuallyIndepPMF :
    ∃ p : PMF (Fin 3 → Bool),
      let X : Fin 2 → Finset (Fin 3) := ![{0}, {1}]
      (∀ ω, 0 < p ω) ∧
      IsCondMutuallyIndepPMF p X {2} ∧
      ¬ IsMutuallyIndepPMF p X ∧
      0 < polyCondEntropy (pmfSubsetEntropyReal p) (Finset.univ.biUnion X) {2} ∧
      polyCondEntropy (pmfSubsetEntropyReal p) (Finset.univ.biUnion X) {2} =
        ∑ i : Fin 2, polyCondEntropy (pmfSubsetEntropyReal p) (X i) {2} := by
  let w : (Fin 3 → Bool) → ℝ := fun ω ↦
    if ω 2 = false then
      (if ω 0 = false then 3 / 4 else 1 / 4) * (if ω 1 = false then 3 / 4 else 1 / 4) * (1 / 2)
    else
      (if ω 0 = false then 1 / 4 else 3 / 4) * (if ω 1 = false then 1 / 4 else 3 / 4) * (1 / 2)
  have hw_pos : ∀ ω, 0 < w ω := fun ω ↦ by
    dsimp only [w]; cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> norm_num
  have hw_dist : ProbabilityTheory.IsProbDist w := by
    rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun ω ↦ (hw_pos ω).le, ?_⟩
    rw [ProbabilityTheory.sum_fin_three_bool]
    dsimp only [w]
    simp_rw [Fintype.sum_bool, ProbabilityTheory.finThreeBoolEquiv_apply]
    norm_num
  let p : PMF (Fin 3 → Bool) := hw_dist.toPMF
  have hp_pos : ∀ ω, 0 < p ω := fun ω ↦ by
    rw [ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.ofReal_pos]; exact hw_pos ω
  have hp_toReal : ∀ ω, (p ω).toReal = w ω := fun ω ↦ by
    rw [ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hw_pos ω).le]
  let X : Fin 2 → Finset (Fin 3) := ![{0}, {1}]
  have hres : ∀ (ω : Fin 3 → Bool) (j : Fin 3) (u : ∀ _ : ({j} : Finset (Fin 3)), Bool),
      (({j} : Finset (Fin 3)).restrict ω = u) ↔ ω j = u ⟨j, Finset.mem_singleton_self j⟩ :=
    fun ω j u ↦ ⟨fun h ↦ congrFun h ⟨j, Finset.mem_singleton_self j⟩,
      fun h ↦ by ext ⟨q, hq⟩; obtain rfl := Finset.mem_singleton.mp hq; exact h⟩
  have hcond : IsCondMutuallyIndepPMF p X {2} := by
    rw [isCondMutuallyIndepPMF_iff]
    intro z _ x
    let x0 : ∀ _ : ({0} : Finset (Fin 3)), Bool := x 0
    let x1 : ∀ _ : ({1} : Finset (Fin 3)), Bool := x 1
    simp only [pmfJointBlocksProb_def, pmfPairProb_def, pmfMarginalProb_def, Fin.prod_univ_two,
      Fin.forall_fin_two, Finset.sum_filter]
    change (∑ ω : Fin 3 → Bool,
        if (({0} : Finset (Fin 3)).restrict ω = x0 ∧ ({1} : Finset (Fin 3)).restrict ω = x1) ∧
            ({2} : Finset (Fin 3)).restrict ω = z then (p ω).toReal else 0) /
        (∑ ω : Fin 3 → Bool, if ({2} : Finset (Fin 3)).restrict ω = z then (p ω).toReal else 0) =
      ((∑ ω : Fin 3 → Bool,
          if ({0} : Finset (Fin 3)).restrict ω = x0 ∧ ({2} : Finset (Fin 3)).restrict ω = z then
            (p ω).toReal else 0) /
        (∑ ω : Fin 3 → Bool, if ({2} : Finset (Fin 3)).restrict ω = z then (p ω).toReal else 0)) *
      ((∑ ω : Fin 3 → Bool,
          if ({1} : Finset (Fin 3)).restrict ω = x1 ∧ ({2} : Finset (Fin 3)).restrict ω = z then
            (p ω).toReal else 0) /
        (∑ ω : Fin 3 → Bool, if ({2} : Finset (Fin 3)).restrict ω = z then (p ω).toReal else 0))
    simp_rw [hres, hp_toReal, ProbabilityTheory.sum_fin_three_bool]
    dsimp only [w]
    simp_rw [Fintype.sum_bool, ProbabilityTheory.finThreeBoolEquiv_apply]
    cases z ⟨2, Finset.mem_singleton_self 2⟩ <;>
      cases x0 ⟨0, Finset.mem_singleton_self 0⟩ <;>
      cases x1 ⟨1, Finset.mem_singleton_self 1⟩ <;> norm_num
  have hnot_mut : ¬ IsMutuallyIndepPMF p X := by
    rw [isMutuallyIndepPMF_iff]; push Not
    refine ⟨fun _ _ ↦ false, ?_⟩
    let f0 : ∀ _ : ({0} : Finset (Fin 3)), Bool := fun _ ↦ false
    let f1 : ∀ _ : ({1} : Finset (Fin 3)), Bool := fun _ ↦ false
    simp only [pmfMarginalProb_def, Fin.prod_univ_two, Fin.forall_fin_two, Finset.sum_filter]
    change (∑ ω : Fin 3 → Bool,
        if ({0} : Finset (Fin 3)).restrict ω = f0 ∧ ({1} : Finset (Fin 3)).restrict ω = f1 then
          (p ω).toReal else 0) ≠
      (∑ ω : Fin 3 → Bool, if ({0} : Finset (Fin 3)).restrict ω = f0 then (p ω).toReal else 0) *
      (∑ ω : Fin 3 → Bool, if ({1} : Finset (Fin 3)).restrict ω = f1 then (p ω).toReal else 0)
    simp_rw [hres, hp_toReal, ProbabilityTheory.sum_fin_three_bool]
    dsimp only [w, f0, f1]
    simp_rw [Fintype.sum_bool, ProbabilityTheory.finThreeBoolEquiv_apply]
    norm_num
  have hpos_ent : 0 < polyCondEntropy (pmfSubsetEntropyReal p) (Finset.univ.biUnion X) {2} := by
    by_contra hle; push Not at hle
    have hzero := le_antisymm hle
      (polyCondEntropy_nonneg (pmfSubsetEntropyReal_mem_polymatroidCone p) _ _)
    have hsum := polyCondEntropy_pmfSubsetEntropyReal_eq_sum_of_isCondMutuallyIndepPMF hcond
    rw [hzero, Fin.sum_univ_two] at hsum
    have h0_nn := polyCondEntropy_nonneg (pmfSubsetEntropyReal_mem_polymatroidCone p) (X 0) {2}
    have h1_nn := polyCondEntropy_nonneg (pmfSubsetEntropyReal_mem_polymatroidCone p) (X 1) {2}
    have hX0_zero : ciEval (pmfSubsetEntropyReal p) ({0}, {0}, {2}) = 0 := by
      rw [← polyCondEntropy_eq_ciEval_self]; change polyCondEntropy _ (X 0) {2} = 0; linarith
    let _ : ∀ _ : Fin 3, MeasurableSpace Bool := fun _ ↦ ⊤
    have _ : ∀ _ : Fin 3, MeasurableSingletonClass Bool := fun _ ↦ ⟨fun _ ↦ trivial⟩
    have _ : ∀ _ : Fin 3, DiscreteMeasurableSpace Bool := fun _ ↦ inferInstance
    have _ : DiscreteMeasurableSpace (Fin 3 → Bool) := inferInstance
    rw [← pmfCondMutualInfoReal_eq_ciEval,
      pmfCondMutualInfoReal_eq_condMutualInfoRVReal] at hX0_zero
    let r0 : (Fin 3 → Bool) → (∀ _ : ({0} : Finset (Fin 3)), Bool) :=
      ({0} : Finset (Fin 3)).restrict
    let r2 : (Fin 3 → Bool) → (∀ _ : ({2} : Finset (Fin 3)), Bool) :=
      ({2} : Finset (Fin 3)).restrict
    have hm0 : AEMeasurable r0 p.toMeasure :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
    have hm2 : AEMeasurable r2 p.toMeasure :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
    change condMutualInfoRVReal r0 r0 r2 p.toMeasure = 0 at hX0_zero
    let f0 : ∀ _ : ({0} : Finset (Fin 3)), Bool := fun _ ↦ false
    let t0 : ∀ _ : ({0} : Finset (Fin 3)), Bool := fun _ ↦ true
    let f2 : ∀ _ : ({2} : Finset (Fin 3)), Bool := fun _ ↦ false
    have heq := (condMutualInfoRVReal_eq_zero_iff hm0 hm0 hm2).mp hX0_zero f0 t0 f2
    have hempty : (r0 ⁻¹' {f0} ∩ (r0 ⁻¹' {t0} ∩ r2 ⁻¹' {f2})) = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hf ht _
      have := (congrFun hf ⟨0, Finset.mem_singleton_self 0⟩).symm.trans
        (congrFun ht ⟨0, Finset.mem_singleton_self 0⟩)
      exact Bool.false_ne_true this
    rw [hempty, Measure.real, measure_empty, ENNReal.toReal_zero, zero_mul] at heq
    have hp1 : 0 < p.toMeasure.real (r0 ⁻¹' {f0} ∩ r2 ⁻¹' {f2}) := by
      change 0 < p.toMeasure.real {ω | r0 ω = f0 ∧ r2 ω = f2}
      rw [toMeasure_real_eq_sum_cond]
      let ω₀ : Fin 3 → Bool := fun _ ↦ false
      have hω₀ : 0 < (p ω₀).toReal := by rw [hp_toReal ω₀]; dsimp only [w, ω₀]; norm_num
      exact hω₀.trans_le (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, ⟨rfl, rfl⟩⟩))
    have hp2 : 0 < p.toMeasure.real (r0 ⁻¹' {t0} ∩ r2 ⁻¹' {f2}) := by
      change 0 < p.toMeasure.real {ω | r0 ω = t0 ∧ r2 ω = f2}
      rw [toMeasure_real_eq_sum_cond]
      let ω₁ : Fin 3 → Bool := ![true, false, false]
      have hω₁ : 0 < (p ω₁).toReal := by rw [hp_toReal ω₁]; dsimp only [w, ω₁]; norm_num
      refine hω₁.trans_le (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₁, ⟨?_, ?_⟩⟩))
      · ext ⟨q, hq⟩; obtain rfl := Finset.mem_singleton.mp hq; rfl
      · ext ⟨q, hq⟩; obtain rfl := Finset.mem_singleton.mp hq; rfl
    linarith [mul_pos hp1 hp2]
  exact ⟨p, hp_pos, hcond, hnot_mut, hpos_ent,
    polyCondEntropy_pmfSubsetEntropyReal_eq_sum_of_isCondMutuallyIndepPMF hcond⟩

end ConditionalMutualIndependence

end Papers.arxiv_2310_13942

end
