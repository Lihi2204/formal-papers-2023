module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keenan J. A. Down, Pedro A. M. Mediano, "A
   Logarithmic Decomposition for Information", arXiv:2305.07554 (v1),
   https://arxiv.org/abs/2305.07554v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Simplicial Outcome Complex, Total Entropy Loss, and Partition Merging Calculus

Formalizes Section II and the total-loss portion of Section III of *A Logarithmic Decomposition for
Information* (`arXiv:2305.07554v1`): the simplicial complex $\Delta(\Omega) =
\mathcal{P}(\Omega) \setminus \{\varnothing\}$ on a finite outcome space $\Omega$, open and closed
simplices $\Bint(S)$ and $B(S)$, the 4-outcome example $\Delta(\{1,2,3,4\})$, the total entropy
loss $L$ under event merging, equality $H(X) = L(p_1, \dots, p_n)$ for probability distributions,
and the pairwise and multi-block partition merging laws for $L$.

## Main declarations

- `Papers.arxiv_2305_07554.outcomeSubsetsOfCard`, `Papers.arxiv_2305_07554.outcomeComplex`,
  `Papers.arxiv_2305_07554.openSimplex`, `Papers.arxiv_2305_07554.closedSimplex`:
  the $k$-skeleton $\Omega_k$, the outcome complex $\Delta(\Omega)$, open simplices $\Bint(S)$,
  and closed simplices $B(S)$.
- `Papers.arxiv_2305_07554.example_fin4_card_outcomeComplex`,
  `Papers.arxiv_2305_07554.example_fin4_closedSimplex_124`:
  the 4-outcome simplicial complex $|\Delta(\{1,2,3,4\})| = 15$ and the 7-element closed triangle
  $B(1, 2, 4)$.
- `Papers.arxiv_2305_07554.totalLoss`, `Papers.arxiv_2305_07554.mergedVar`,
  `Papers.arxiv_2305_07554.shannonEntropy_sub_mergedVar_eq_totalLoss`,
  `Papers.arxiv_2305_07554.totalLoss_univ_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2305_07554.totalLoss_pair_merge`,
  `Papers.arxiv_2305_07554.totalLoss_partition_law`:
  total entropy loss $L(p_1, \dots, p_n)$, its equivalence with the entropy drop $H(X) - H(X')$
  under partition merging, equality $H(X) = L(p_1, \dots, p_n)$ for probability distributions,
  nonnegativity, and the partition law $L(\sum_{\omega \in P_1} p_\omega, \dots,
  \sum_{\omega \in P_k} p_\omega) = L(\Omega) - \sum_{i=1}^k L(P_i)$.

## Source correspondence

In `main.tex` (`arXiv:2305.07554v1`):
- Definition 1 (lines 203–213, eq. 1): `outcomeSubsetsOfCard`, `outcomeComplex`,
  `mem_outcomeComplex_iff`, `outcomeComplex_eq_biUnion_powersetCard`, `card_outcomeComplex`,
  `openSimplex`, `closedSimplex`, `closedSimplex_empty`, `openSimplex_empty`.
- Example 2 & Figure 1 (lines 216–250): `example_fin4_card_outcomeComplex`,
  `example_fin4_closedSimplex_124`, `card_example_fin4_closedSimplex_124`.
- Definition 4 (`\label{DEFINITIONTotalLoss}`, lines 265–300, eqs. 3–6):
  `totalLoss`, `totalLoss_def`, `totalLoss_eq_sum_negMulLog`, `totalLoss_eq_log_div_prod_rpow`,
  `totalLoss_singleton`, `totalLoss_nonneg`, `mergedVar`,
  `shannonEntropy_sub_mergedVar_eq_totalLoss`, `totalLoss_univ_eq_pmfShannonEntropyReal`.
- Lemma 22 (`\label{LEMMA_partition_law}`, lines 1041–1066, eqs. 38–40):
  `totalLoss_pair_merge`, `totalLoss_partition_law`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_07554

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

/-! ### Section II: Simplicial Complex on an Outcome Space -/

section OutcomeComplex

variable {Ω : Type*}

/-- The family $\Omega_k$ of subsets $S \subseteq \Omega$ of cardinality $k$. -/
def outcomeSubsetsOfCard (Ω : Type*) [Fintype Ω] (k : ℕ) : Finset (Finset Ω) :=
  (Finset.univ : Finset Ω).powersetCard k

/-- Definitional unfolding of `outcomeSubsetsOfCard`. -/
lemma outcomeSubsetsOfCard_def (Ω : Type*) [Fintype Ω] (k : ℕ) :
    outcomeSubsetsOfCard Ω k = (Finset.univ : Finset Ω).powersetCard k := rfl

/-- Membership in `outcomeSubsetsOfCard Ω k` holds iff `S.card = k`. -/
@[simp, grind =]
lemma mem_outcomeSubsetsOfCard_iff [Fintype Ω] {k : ℕ} {S : Finset Ω} :
    S ∈ outcomeSubsetsOfCard Ω k ↔ S.card = k := by
  simp [outcomeSubsetsOfCard]

/-- The simplicial complex $\Delta(\Omega) = \mathcal{P}(\Omega) \setminus \{\varnothing\}$ of all
nonempty subsets of a finite outcome space $\Omega$. -/
def outcomeComplex (Ω : Type*) [Fintype Ω] [DecidableEq Ω] : Finset (Finset Ω) :=
  (Finset.univ : Finset Ω).powerset.erase ∅

/-- Definitional unfolding of `outcomeComplex`. -/
lemma outcomeComplex_def (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    outcomeComplex Ω = (Finset.univ : Finset Ω).powerset.erase ∅ := rfl

/-- A subset $S \subseteq \Omega$ belongs to $\Delta(\Omega)$ if and only if $S$ is nonempty. -/
@[simp, grind =]
lemma mem_outcomeComplex_iff [Fintype Ω] [DecidableEq Ω] {S : Finset Ω} :
    S ∈ outcomeComplex Ω ↔ S.Nonempty := by
  rw [outcomeComplex_def, Finset.mem_erase, Finset.mem_powerset]
  simp [Finset.nonempty_iff_ne_empty]

/-- The empty subset does not belong to $\Delta(\Omega)$. -/
lemma empty_notMem_outcomeComplex [Fintype Ω] [DecidableEq Ω] :
    (∅ : Finset Ω) ∉ outcomeComplex Ω := by
  simp

/-- Graded decomposition $\Delta(\Omega) = \bigcup_{k=1}^{|\Omega|} \Omega_k$ into $k$-element
subsets. -/
theorem outcomeComplex_eq_biUnion_powersetCard [Fintype Ω] [DecidableEq Ω] :
    outcomeComplex Ω =
      (Finset.Icc 1 (Fintype.card Ω)).biUnion (outcomeSubsetsOfCard Ω) := by
  ext S
  rw [mem_outcomeComplex_iff, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, mem_outcomeSubsetsOfCard_iff]
  constructor
  · intro hS
    exact ⟨S.card, ⟨Finset.card_pos.mpr hS, S.card_le_univ⟩, rfl⟩
  · rintro ⟨k, ⟨hk, _⟩, rfl⟩
    exact Finset.card_pos.mp hk

/-- The cardinality of $\Delta(\Omega)$ is $2^{|\Omega|} - 1$. -/
@[simp]
theorem card_outcomeComplex [Fintype Ω] [DecidableEq Ω] :
    (outcomeComplex Ω).card = 2 ^ Fintype.card Ω - 1 := by
  rw [outcomeComplex_def, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset, Finset.card_univ]

/-- The open (interior) simplex $\Bint(S) \subseteq \Delta(\Omega)$ represented as a singleton
$\{S\}$ when $S$ is nonempty and $\varnothing$ when $S = \varnothing$. -/
def openSimplex (S : Finset Ω) : Finset (Finset Ω) :=
  if S.Nonempty then {S} else ∅

/-- Definitional unfolding of `openSimplex`. -/
lemma openSimplex_def (S : Finset Ω) :
    openSimplex S = if S.Nonempty then {S} else ∅ := rfl

/-- Consistency convention $\Bint(\varnothing) = \varnothing$. -/
@[simp, grind =]
lemma openSimplex_empty : openSimplex (∅ : Finset Ω) = ∅ := by
  simp [openSimplex]

/-- For a nonempty subset $S$, $\Bint(S) = \{S\}$. -/
lemma openSimplex_of_nonempty {S : Finset Ω} (hS : S.Nonempty) :
    openSimplex S = {S} := by
  simp [openSimplex, hS]

/-- The closed simplex $B(S) = \{T \in \Delta(\Omega) : T \subseteq S\} =
\mathcal{P}(S) \setminus \{\varnothing\}$ consisting of $S$ together with all of its nonempty
boundary faces. -/
def closedSimplex [DecidableEq Ω] (S : Finset Ω) : Finset (Finset Ω) :=
  S.powerset.erase ∅

/-- Definitional unfolding of `closedSimplex`. -/
lemma closedSimplex_def [DecidableEq Ω] (S : Finset Ω) :
    closedSimplex S = S.powerset.erase ∅ := rfl

/-- Membership in $B(S)$ holds iff $T$ is nonempty and $T \subseteq S$. -/
@[simp, grind =]
lemma mem_closedSimplex_iff [DecidableEq Ω] {S T : Finset Ω} :
    T ∈ closedSimplex S ↔ T.Nonempty ∧ T ⊆ S := by
  rw [closedSimplex_def, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]

/-- Consistency convention $B(\varnothing) = \varnothing$. -/
@[simp, grind =]
lemma closedSimplex_empty [DecidableEq Ω] : closedSimplex (∅ : Finset Ω) = ∅ := by
  simp [closedSimplex_def]

/-- For a singleton $\{\omega\}$, the closed simplex $B(\{\omega\})$ and open simplex
$\Bint(\{\omega\})$ both equal $\{\{\omega\}\}$. -/
@[simp]
lemma closedSimplex_singleton [DecidableEq Ω] (ω : Ω) :
    closedSimplex ({ω} : Finset Ω) = {{ω}} := by
  ext T
  rw [mem_closedSimplex_iff, Finset.mem_singleton, Finset.subset_singleton_iff]
  constructor
  · rintro ⟨hT, rfl | rfl⟩
    · exact (Finset.not_nonempty_empty hT).elim
    · rfl
  · rintro rfl
    exact ⟨Finset.singleton_nonempty ω, Or.inr rfl⟩

/-- The closed simplex on the full space $\Omega$ is the entire complex $\Delta(\Omega)$. -/
@[simp]
lemma closedSimplex_univ [Fintype Ω] [DecidableEq Ω] :
    closedSimplex (Finset.univ : Finset Ω) = outcomeComplex Ω := rfl

/-- Every closed simplex $B(S)$ is a subset of $\Delta(\Omega)$. -/
lemma closedSimplex_subset_outcomeComplex [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) :
    closedSimplex S ⊆ outcomeComplex Ω := by
  intro T hT
  rw [mem_closedSimplex_iff] at hT
  exact mem_outcomeComplex_iff.mpr hT.1

/-- The closed simplex $B(S)$ decomposes as the disjoint union of open simplices $\Bint(T)$ over all
subsets $T \subseteq S$. -/
theorem closedSimplex_eq_biUnion_openSimplex [DecidableEq Ω] (S : Finset Ω) :
    closedSimplex S = S.powerset.biUnion openSimplex := by
  ext T
  rw [mem_closedSimplex_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hT, hTS⟩
    exact ⟨T, Finset.mem_powerset.mpr hTS, by simp [openSimplex_of_nonempty hT]⟩
  · rintro ⟨U, hUS, hTU⟩
    by_cases hU : U.Nonempty
    · rw [openSimplex_of_nonempty hU, Finset.mem_singleton] at hTU
      subst hTU
      exact ⟨hU, Finset.mem_powerset.mp hUS⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, openSimplex_empty] at hTU
      exact (Finset.notMem_empty T hTU).elim

/-- The cardinality of the closed simplex $B(S)$ is $2^{|S|} - 1$. -/
@[simp]
theorem card_closedSimplex [DecidableEq Ω] (S : Finset Ω) :
    (closedSimplex S).card = 2 ^ S.card - 1 := by
  rw [closedSimplex_def, Finset.card_erase_of_mem (Finset.empty_mem_powerset S),
    Finset.card_powerset]

/-- Disjoint subsets $S_1, S_2 \subseteq \Omega$ have disjoint closed simplices $B(S_1)$ and
$B(S_2)$ in $\Delta(\Omega)$. -/
theorem disjoint_closedSimplex [DecidableEq Ω] {S₁ S₂ : Finset Ω} (h : Disjoint S₁ S₂) :
    Disjoint (closedSimplex S₁) (closedSimplex S₂) := by
  rw [Finset.disjoint_left]
  intro T hT₁ hT₂
  rw [mem_closedSimplex_iff] at hT₁ hT₂
  obtain ⟨⟨ω, hωT⟩, hTS₁⟩ := hT₁
  exact Finset.disjoint_left.mp h (hTS₁ hωT) (hT₂.2 hωT)

/-- On the 4-element outcome space $\Omega = \mathrm{Fin}\,4$, the complex $\Delta(\Omega)$ has
$2^4 - 1 = 15$ elements. -/
theorem example_fin4_card_outcomeComplex :
    (outcomeComplex (Fin 4)).card = 15 := by
  rw [card_outcomeComplex, Fintype.card_fin]
  rfl

/-- In $\Omega = \mathrm{Fin}\,4$ (identifying $\{1, 2, 3, 4\}$ with $\{0, 1, 2, 3\}$), the closed
triangle $B(1, 2, 4)$ corresponding to $\{0, 1, 3\}$ consists of the 3 vertices, 3 edges, and 1
interior triangle face. -/
theorem example_fin4_closedSimplex_124 :
    closedSimplex ({0, 1, 3} : Finset (Fin 4)) =
      {{0}, {1}, {3}, {0, 1}, {0, 3}, {1, 3}, {0, 1, 3}} := by
  decide

/-- The closed triangle $B(1, 2, 4)$ in $\Delta(\mathrm{Fin}\,4)$ contains exactly $7$ elements. -/
theorem card_example_fin4_closedSimplex_124 :
    (closedSimplex ({0, 1, 3} : Finset (Fin 4))).card = 7 := by
  decide

end OutcomeComplex

/-! ### Section III (Part 1): Total Entropy Loss and the Partition Law -/

section TotalLoss

variable {ι Ω α : Type*}

/-- The **total entropy loss** $L(S; p) = \left(\sum_{i \in S} p_i\right)
\log\left(\sum_{i \in S} p_i\right) - \sum_{i \in S} p_i \log p_i$ associated with merging a
finite collection $S$ of events with weights $p : \iota \to \mathbb{R}$. -/
def totalLoss (p : ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, p i) * Real.log (∑ i ∈ S, p i) - ∑ i ∈ S, p i * Real.log (p i)

/-- Definitional unfolding of `totalLoss`. -/
lemma totalLoss_def (p : ι → ℝ) (S : Finset ι) :
    totalLoss p S = (∑ i ∈ S, p i) * Real.log (∑ i ∈ S, p i) - ∑ i ∈ S, p i * Real.log (p i) :=
  rfl

/-- Reformulation of `totalLoss` in terms of `Real.negMulLog`:
$L(p_1, \dots, p_n) = \sum_{i \in S} (-p_i \log p_i) -
\left(-\left(\sum_{i \in S} p_i\right)\log\left(\sum_{i \in S} p_i\right)\right)$. -/
theorem totalLoss_eq_sum_negMulLog (p : ι → ℝ) (S : Finset ι) :
    totalLoss p S = ∑ i ∈ S, Real.negMulLog (p i) - Real.negMulLog (∑ i ∈ S, p i) := by
  simp only [totalLoss_def, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Single-logarithm power-ratio representation of the total loss: for a nonempty set $S$ of
strictly positive weights $p_i > 0$,
$L(S; p) = \log\left[\frac{(\sum_{i \in S} p_i)^{(\sum_{i \in S} p_i)}}{\prod_{i \in S}
p_i^{p_i}}\right]$. -/
theorem totalLoss_eq_log_div_prod_rpow {p : ι → ℝ} {S : Finset ι} (hS : S.Nonempty)
    (hp : ∀ i ∈ S, 0 < p i) :
    totalLoss p S =
      Real.log (((∑ i ∈ S, p i) ^ (∑ i ∈ S, p i)) / ∏ i ∈ S, (p i) ^ (p i)) := by
  have hsum_pos : 0 < ∑ i ∈ S, p i := Finset.sum_pos hp hS
  have hprod_pos : 0 < ∏ i ∈ S, (p i) ^ (p i) :=
    Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hp i hi) _
  rw [Real.log_div (Real.rpow_pos_of_pos hsum_pos _).ne' hprod_pos.ne',
    Real.log_rpow hsum_pos, Real.log_prod fun i hi ↦ (Real.rpow_pos_of_pos (hp i hi) _).ne',
    totalLoss_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (Real.log_rpow (hp i hi) (p i)).symm

/-- The total loss on the empty set is zero. -/
@[simp, grind =]
theorem totalLoss_empty (p : ι → ℝ) : totalLoss p ∅ = 0 := by
  simp [totalLoss_def]

/-- The total loss on a singleton is zero: $L(p) = 0$. -/
@[simp, grind =]
theorem totalLoss_singleton (p : ι → ℝ) (a : ι) : totalLoss p {a} = 0 := by
  simp [totalLoss_def]

/-- The total loss vanishes on any subset of cardinality at most $1$. -/
theorem totalLoss_eq_zero_of_card_le_one {p : ι → ℝ} {S : Finset ι} (hS : S.card ≤ 1) :
    totalLoss p S = 0 := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · exact totalLoss_empty p
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr hne))
    exact totalLoss_singleton p a

/-- Congruence of `totalLoss` when two weight functions agree on $S$. -/
lemma totalLoss_congr {p q : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, p i = q i) :
    totalLoss p S = totalLoss q S := by
  have h1 : ∑ i ∈ S, p i = ∑ i ∈ S, q i := Finset.sum_congr rfl h
  have h2 : ∑ i ∈ S, p i * Real.log (p i) = ∑ i ∈ S, q i * Real.log (q i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]
  rw [totalLoss_def, totalLoss_def, h1, h2]

/-- Dropping zero-weight elements from $S$ does not change `totalLoss`. -/
lemma totalLoss_filter_ne_zero (p : ι → ℝ) (S : Finset ι) :
    totalLoss p {i ∈ S | p i ≠ 0} = totalLoss p S := by
  have h1 : ∑ i ∈ S with p i ≠ 0, p i = ∑ i ∈ S, p i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · push Not at hi
      exact hi.symm
  have h2 : ∑ i ∈ S with p i ≠ 0, p i * Real.log (p i) = ∑ i ∈ S, p i * Real.log (p i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · push Not at hi
      simp [hi]
  rw [totalLoss_def, totalLoss_def, h1, h2]

/-- **Nonnegativity of total entropy loss**: for any collection of nonnegative weights $p_i \ge 0$,
$L(S; p) \ge 0$. -/
theorem totalLoss_nonneg {p : ι → ℝ} {S : Finset ι} (hp : ∀ i ∈ S, 0 ≤ p i) :
    0 ≤ totalLoss p S := by
  rw [totalLoss_def]
  by_cases hsum : ∑ i ∈ S, p i = 0
  · have hall : ∀ i ∈ S, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hp).mp hsum
    rw [hsum, zero_mul, Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi], sub_self]
  · have hsum_pos : 0 < ∑ i ∈ S, p i :=
      lt_of_le_of_ne (Finset.sum_nonneg hp) (Ne.symm hsum)
    have hle : ∑ i ∈ S, p i * Real.log (p i) ≤
        ∑ i ∈ S, p i * Real.log (∑ j ∈ S, p j) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rcases eq_or_lt_of_le (hp i hi) with hi0 | hi_pos
      · simp [← hi0]
      · refine mul_le_mul_of_nonneg_left (Real.log_le_log hi_pos ?_) hi_pos.le
        exact Finset.single_le_sum hp hi
    rw [← Finset.sum_mul] at hle
    linarith

/-- When $\sum_{i \in S} p_i = 1$, the total loss $L(S; p)$ equals the Shannon entropy expression
$\sum_{i \in S} -p_i \log p_i$. -/
theorem totalLoss_eq_sum_negMulLog_of_sum_eq_one {p : ι → ℝ} {S : Finset ι}
    (hsum : ∑ i ∈ S, p i = 1) :
    totalLoss p S = ∑ i ∈ S, Real.negMulLog (p i) := by
  rw [totalLoss_eq_sum_negMulLog, hsum, Real.negMulLog_one, sub_zero]

/-- For a probability mass function $p$ on a finite outcome space $\Omega$, the total loss over
$\Omega$ equals the real-valued Shannon entropy $H(p) = L(p_1, \dots, p_n)$. -/
theorem totalLoss_univ_eq_pmfShannonEntropyReal [Fintype Ω] (p : PMF Ω) :
    totalLoss (fun ω ↦ (p ω).toReal) Finset.univ = pmfShannonEntropyReal p := by
  rw [totalLoss_eq_sum_negMulLog_of_sum_eq_one p.sum_toReal_eq_one, pmfShannonEntropyReal_def]

/-- Coarsened random variable $X'$ obtained from $X : \Omega \to \alpha$ by merging all events
(values) in $A \subseteq \alpha$ into a single representative value $a_0 \in A$. -/
def mergedVar [DecidableEq α] (X : Ω → α) (A : Finset α) (a₀ : α) (ω : Ω) : α :=
  if X ω ∈ A then a₀ else X ω

/-- Definitional unfolding of `mergedVar`. -/
lemma mergedVar_def [DecidableEq α] (X : Ω → α) (A : Finset α) (a₀ : α) (ω : Ω) :
    mergedVar X A a₀ ω = if X ω ∈ A then a₀ else X ω := rfl

/-- **Pairwise merging law for total loss**: for distinct indices $a, b \notin R$, merging $p_a$ and
$p_b$ into $p_a + p_b$ reduces total loss by $L(p_a, p_b)$, i.e.,
$L(p_a + p_b, p_3, \dots, p_n) = L(p_a, p_b, p_3, \dots, p_n) - L(p_a, p_b)$. -/
theorem totalLoss_pair_merge [DecidableEq ι] (p : ι → ℝ) {R : Finset ι} {a b : ι}
    (ha : a ∉ R) (hb : b ∉ R) (hab : a ≠ b) :
    totalLoss (Function.update p a (p a + p b)) (insert a R) =
      totalLoss p (insert a (insert b R)) - totalLoss p {a, b} := by
  have ha_ins : a ∉ insert b R := by simp [hab, ha]
  have hR_sum : ∑ i ∈ R, Function.update p a (p a + p b) i = ∑ i ∈ R, p i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun hia ↦ ha (hia ▸ hi)
    rw [Function.update_of_ne hne]
  have hsum_upd : ∑ i ∈ insert a R, Function.update p a (p a + p b) i =
      ∑ i ∈ insert a (insert b R), p i := by
    rw [Finset.sum_insert ha, Function.update_self, hR_sum,
      Finset.sum_insert ha_ins, Finset.sum_insert hb, add_assoc]
  have hlog_upd : ∑ i ∈ insert a R,
      Function.update p a (p a + p b) i * Real.log (Function.update p a (p a + p b) i) =
      (p a + p b) * Real.log (p a + p b) + ∑ i ∈ R, p i * Real.log (p i) := by
    rw [Finset.sum_insert ha, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun hia ↦ ha (hia ▸ hi)
    rw [Function.update_of_ne hne]
  have hlog_ins : ∑ i ∈ insert a (insert b R), p i * Real.log (p i) =
      p a * Real.log (p a) + (p b * Real.log (p b) + ∑ i ∈ R, p i * Real.log (p i)) := by
    rw [Finset.sum_insert ha_ins, Finset.sum_insert hb]
  rw [totalLoss_def, totalLoss_def, totalLoss_def, hsum_upd, hlog_upd, hlog_ins,
    Finset.sum_insert ha_ins, Finset.sum_insert hb,
    Finset.sum_pair hab, Finset.sum_pair hab]
  ring

/-- **Partition law for total entropy loss**: if $P_1, \dots, P_k$ (indexed by $i \in I$) are
pairwise disjoint subsets partitioning $U \subseteq \Omega$, then
$L\left(\sum_{\omega \in P_1} p_\omega, \dots, \sum_{\omega \in P_k} p_\omega\right) =
L(U) - \sum_{i \in I} L(P_i)$. -/
theorem totalLoss_partition_law [DecidableEq Ω] (p : Ω → ℝ) {I : Finset α}
    (P : α → Finset Ω) (hdisj : (I : Set α).PairwiseDisjoint P) :
    totalLoss (fun i ↦ ∑ ω ∈ P i, p ω) I =
      totalLoss p (I.biUnion P) - ∑ i ∈ I, totalLoss p (P i) := by
  rw [totalLoss_def, totalLoss_def, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
  simp only [totalLoss_def, Finset.sum_sub_distrib]
  ring

/-- **Entropy change under event merging**: for a discrete random variable $X : \Omega \to \alpha$
on a probability space $(\Omega, p)$ and a nonempty subset $A \subseteq \alpha$ of outcomes
merged into $a_0 \in A$ to form $X' = \mathrm{mergedVar}\,X\,A\,a_0$, the Shannon entropy loss is
$H(X) - H(X') = L(A; q)$, where $q(y) = (X_\# p)(y) = \sum_{\omega : X(\omega) = y} p(\omega)$. -/
theorem shannonEntropy_sub_mergedVar_eq_totalLoss [Fintype α] [DecidableEq α]
    (p : PMF Ω) (X : Ω → α) {A : Finset α} {a₀ : α} (ha₀ : a₀ ∈ A) :
    pmfShannonEntropyReal (p.map X) - pmfShannonEntropyReal (p.map (mergedVar X A a₀)) =
      totalLoss (fun y ↦ ((p.map X) y).toReal) A := by
  set q : α → ℝ := fun y ↦ ((p.map X) y).toReal
  let g : α → α := fun y ↦ if y ∈ A then a₀ else y
  have hmap : p.map (mergedVar X A a₀) = (p.map X).map g :=
    (PMF.map_comp X p g).symm
  have hg_apply : ∀ z : α, (((p.map X).map g) z).toReal =
      if z = a₀ then ∑ y ∈ A, q y else if z ∈ A then 0 else q z := fun z ↦ by
    rw [PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun y _ ↦ by
      split_ifs
      · exact (p.map X).apply_ne_top y
      · exact ENNReal.zero_ne_top]
    refine (?_ : _ = ∑ y ∈ Finset.univ with g y = z, q y).trans ?_
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hgy : g y = z
      · simp [hgy, q]
      · have hne : z ≠ g y := Ne.symm hgy
        simp [hgy, hne]
    by_cases hz₀ : z = a₀
    · subst hz₀
      simp only [↓reduceIte]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      exact ⟨fun h ↦ by
          by_cases hy : y ∈ A <;> [exact hy; (rw [ite_eq_right hy] at h; exact h ▸ ha₀)],
        fun hy ↦ by simp [hy]⟩
    · simp only [hz₀, ↓reduceIte]
      by_cases hzA : z ∈ A
      · simp only [hzA, ↓reduceIte]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        rw [Finset.mem_filter] at hy
        dsimp [g] at hy
        split_ifs at hy with hyA
        · exact (hz₀ hy.2.symm).elim
        · exact (hyA (hy.2 ▸ hzA)).elim
      · simp only [hzA, ↓reduceIte]
        have hfilt : Finset.univ.filter (fun y ↦ g y = z) = {z} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, g]
          exact ⟨fun h ↦ by split_ifs at h with hyA <;> [exact (hz₀ h.symm).elim; exact h],
            fun h ↦ by subst h; simp [hzA]⟩
        rw [hfilt, Finset.sum_singleton]
  rw [hmap, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
  simp_rw [hg_apply]
  rw [← Finset.sum_add_sum_compl A (f := fun y ↦ Real.negMulLog (q y)),
    ← Finset.sum_add_sum_compl A (f := fun z ↦ Real.negMulLog
      (if z = a₀ then ∑ y ∈ A, q y else if z ∈ A then 0 else q z))]
  have hcompl : ∑ z ∈ Aᶜ, Real.negMulLog
      (if z = a₀ then ∑ y ∈ A, q y else if z ∈ A then 0 else q z) =
      ∑ z ∈ Aᶜ, Real.negMulLog (q z) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_compl] at hz
    have hza₀ : z ≠ a₀ := fun h ↦ hz (h ▸ ha₀)
    simp [hza₀, hz]
  have hA : ∑ z ∈ A, Real.negMulLog
      (if z = a₀ then ∑ y ∈ A, q y else if z ∈ A then 0 else q z) =
      Real.negMulLog (∑ y ∈ A, q y) := by
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro z hz hza₀
      simp [hza₀, hz]
    · intro ha₀'
      exact (ha₀' ha₀).elim
  rw [hcompl, hA, totalLoss_eq_sum_negMulLog]
  change (∑ x ∈ A, Real.negMulLog (q x) + ∑ x ∈ Aᶜ, Real.negMulLog (q x)) -
    (Real.negMulLog (∑ y ∈ A, q y) + ∑ z ∈ Aᶜ, Real.negMulLog (q z)) =
    ∑ i ∈ A, Real.negMulLog (q i) - Real.negMulLog (∑ i ∈ A, q i)
  ring

end TotalLoss

end Papers.arxiv_2305_07554
