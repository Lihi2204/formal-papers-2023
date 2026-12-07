module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite Bernoulli Powerset Expectation Toolkit

This module develops the finite `MeasureTheory`-free independent Bernoulli edge-sampling
expectation identities used in the counting lemmas of Greg Bodwin (`arXiv:2305.18647`):

1. **Subset retention weights (`bernoulliProb`)**: assigns weight
   `p ^ S.card * (1 - p) ^ (E₀.card - S.card)` to each subset `S` of a finite ground set `E₀`,
   proving nonnegativity for `0 ≤ p ≤ 1` and normalization to `1` over `E₀.powerset`.
2. **Survival probabilities and expectation linearity**: proves fixed-subset survival probability
   `p ^ F.card` (`sum_bernoulliProb_powerset_filter_subset`), linearity of expectation for sums
   gated on `req i ⊆ S` (`sum_bernoulliProb_mul_sum_filter_subset`), and expected value of
   additive subset functionals (`sum_bernoulliProb_mul_sum_mem`).

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_18647.bernoulliProb`, `Papers.arxiv_2305_18647.bernoulliProb_def`,
  `Papers.arxiv_2305_18647.bernoulliProb_nonneg`
- `Papers.arxiv_2305_18647.sum_bernoulliProb_powerset`,
  `Papers.arxiv_2305_18647.sum_bernoulliProb_mul_const`
- `Papers.arxiv_2305_18647.sum_bernoulliProb_powerset_filter_subset`,
  `Papers.arxiv_2305_18647.sum_bernoulliProb_mul_sum_filter_subset`,
  `Papers.arxiv_2305_18647.sum_bernoulliProb_mul_sum_mem`

## Source correspondence

Corresponds to the independent random edge-subgraph expectation calculations in
`final-theoretics.tex`:
- Section 2 (`\label{lem:moorefc}`, lines 400–417): unweighted full counting lemma.
- Section 4.3 (`\label{lem:warmupfc}`, lines 1028–1053): warmup full counting lemma.
- Section 5.3 (Full Counting Lemma, lines 1978–2003): bucketed full counting lemma.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18647

open Finset
open scoped BigOperators

section BernoulliBasic

variable {α : Type*}

/-- Independent Bernoulli subset-retention weight $p^{|S|} (1 - p)^{|E_0| - |S|}$ of $S$ relative
to a finite ground set $E_0$ and retention parameter $p \in \mathbb{R}$. -/
noncomputable def bernoulliProb (E₀ : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (E₀.card - S.card)

/-- Definitional unfolding of `bernoulliProb`. -/
theorem bernoulliProb_def (E₀ : Finset α) (p : ℝ) (S : Finset α) :
    bernoulliProb E₀ p S = p ^ S.card * (1 - p) ^ (E₀.card - S.card) := by rfl

/-- Retention weight of the empty subset `∅` relative to `E₀`. -/
@[simp, grind =]
theorem bernoulliProb_empty_right (E₀ : Finset α) (p : ℝ) :
    bernoulliProb E₀ p ∅ = (1 - p) ^ E₀.card := by simp [bernoulliProb]

/-- Retention weight of the full ground set `E₀` relative to itself. -/
@[simp, grind =]
theorem bernoulliProb_self (E₀ : Finset α) (p : ℝ) :
    bernoulliProb E₀ p E₀ = p ^ E₀.card := by simp [bernoulliProb]

/-- For $0 \le p \le 1$, `bernoulliProb E₀ p S` is nonnegative. -/
theorem bernoulliProb_nonneg {E₀ : Finset α} {p : ℝ} {S : Finset α}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ bernoulliProb E₀ p S :=
  mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

/-- The Bernoulli weights `bernoulliProb E₀ p S` sum to `1` over `E₀.powerset`. -/
@[simp, grind =]
theorem sum_bernoulliProb_powerset (E₀ : Finset α) (p : ℝ) :
    ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S = 1 := by
  classical
  induction E₀ using Finset.induction with
  | empty => simp [bernoulliProb]
  | @insert a s ha ih =>
    rw [powerset_insert, sum_union (disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact ha (mem_powerset.mp hS₁ (mem_insert_self a T)))]
    rw [sum_image fun T₁ hT₁ T₂ hT₂ h_eq ↦ by
      have ha₁ : a ∉ T₁ := fun h ↦ ha (mem_powerset.mp hT₁ h)
      have ha₂ : a ∉ T₂ := fun h ↦ ha (mem_powerset.mp hT₂ h)
      simpa [erase_insert ha₁, erase_insert ha₂] using congrArg (erase · a) h_eq]
    have h_left : ∑ S ∈ s.powerset, bernoulliProb (insert a s) p S =
        (1 - p) * ∑ S ∈ s.powerset, bernoulliProb s p S := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS ↦ ?_
      have hcard : S.card ≤ s.card := card_le_card (mem_powerset.mp hS)
      have hsub : (insert a s).card - S.card = s.card - S.card + 1 := by
        rw [card_insert_of_notMem ha]; omega
      rw [bernoulliProb, bernoulliProb, hsub, pow_succ]; ring
    have h_right : ∑ T ∈ s.powerset, bernoulliProb (insert a s) p (insert a T) =
        p * ∑ T ∈ s.powerset, bernoulliProb s p T := by
      rw [mul_sum]
      refine sum_congr rfl fun T hT ↦ ?_
      have haT : a ∉ T := fun h ↦ ha (mem_powerset.mp hT h)
      rw [bernoulliProb, bernoulliProb, card_insert_of_notMem ha, card_insert_of_notMem haT,
        Nat.succ_sub_succ_eq_sub, pow_succ]; ring
    rw [h_left, h_right, ih]; ring

/-- Expectation of a constant `c` under `bernoulliProb E₀ p` equals `c`. -/
@[simp]
theorem sum_bernoulliProb_mul_const (E₀ : Finset α) (p c : ℝ) :
    ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * c = c := by
  rw [← sum_mul, sum_bernoulliProb_powerset, one_mul]

end BernoulliBasic

section BernoulliExpectation

variable {α : Type*} [DecidableEq α]

/-- Summing `bernoulliProb E₀ p S` over all `S ⊆ E₀` containing `F ⊆ E₀` yields `p ^ F.card`. -/
theorem sum_bernoulliProb_powerset_filter_subset {E₀ F : Finset α} (hF : F ⊆ E₀) (p : ℝ) :
    (∑ S ∈ E₀.powerset with F ⊆ S, bernoulliProb E₀ p S) = p ^ F.card := by
  have hbij : (∑ S ∈ E₀.powerset with F ⊆ S, bernoulliProb E₀ p S) =
      ∑ T ∈ (E₀ \ F).powerset, p ^ F.card * bernoulliProb (E₀ \ F) p T := by
    symm
    refine sum_bij (fun T _ ↦ F ∪ T) ?_ ?_ ?_ ?_
    · intro T hT
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset hF ((mem_powerset.mp hT).trans sdiff_subset)), subset_union_left⟩
    · intro T₁ hT₁ T₂ hT₂ h_eq
      have hd₁ : Disjoint F T₁ :=
        disjoint_of_subset_right (mem_powerset.mp hT₁) disjoint_sdiff_self_right
      have hd₂ : Disjoint F T₂ :=
        disjoint_of_subset_right (mem_powerset.mp hT₂) disjoint_sdiff_self_right
      simpa [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] using
        congrArg (· \ F) h_eq
    · intro S hS
      obtain ⟨hSE₀, hFS⟩ := mem_filter.mp hS
      exact ⟨S \ F, mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hSE₀) Subset.rfl),
        union_sdiff_of_subset hFS⟩
    · intro T hT
      have hd : Disjoint F T :=
        disjoint_of_subset_right (mem_powerset.mp hT) disjoint_sdiff_self_right
      have hcard_union : (F ∪ T).card = F.card + T.card := card_union_of_disjoint hd
      have hcard_sub : E₀.card - (F.card + T.card) = (E₀ \ F).card - T.card := by
        rw [card_sdiff_of_subset hF, Nat.sub_add_eq]
      rw [bernoulliProb, bernoulliProb, hcard_union, hcard_sub, pow_add, mul_assoc]
  rw [hbij, ← mul_sum, sum_bernoulliProb_powerset, mul_one]

/-- Linearity of expectation under `bernoulliProb` for sums gated on `req i ⊆ S` with
`req i ⊆ E₀`. -/
theorem sum_bernoulliProb_mul_sum_filter_subset (E₀ : Finset α) (p : ℝ) {ι : Type*}
    (I : Finset ι) (req : ι → Finset α) (val : ι → ℝ) (hreq : ∀ i ∈ I, req i ⊆ E₀) :
    ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (∑ i ∈ I with req i ⊆ S, val i) =
      ∑ i ∈ I, p ^ (req i).card * val i := by
  classical
  calc ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (∑ i ∈ I with req i ⊆ S, val i)
      = ∑ S ∈ E₀.powerset, ∑ i ∈ I,
          if req i ⊆ S then bernoulliProb E₀ p S * val i else 0 := by
        refine sum_congr rfl fun S _ ↦ ?_
        rw [sum_filter, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ i ∈ I, ∑ S ∈ E₀.powerset,
          if req i ⊆ S then bernoulliProb E₀ p S * val i else 0 := sum_comm
    _ = ∑ i ∈ I, (∑ S ∈ E₀.powerset with req i ⊆ S, bernoulliProb E₀ p S) * val i := by
        refine sum_congr rfl fun _ _ ↦ ?_
        rw [sum_filter, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ i ∈ I, p ^ (req i).card * val i :=
        sum_congr rfl fun i hi ↦ by rw [sum_bernoulliProb_powerset_filter_subset (hreq i hi)]

end BernoulliExpectation

section BernoulliSumMem

variable {α : Type*}

/-- Expected value of an additive subset functional `∑ e ∈ S, f e` under independent Bernoulli
retention with parameter `p` on `E₀`. -/
theorem sum_bernoulliProb_mul_sum_mem (E₀ : Finset α) (p : ℝ) (f : α → ℝ) :
    ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (∑ e ∈ S, f e) = p * ∑ e ∈ E₀, f e := by
  classical
  have h_rewrite : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (∑ e ∈ S, f e) =
      ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (∑ e ∈ E₀ with {e} ⊆ S, f e) := by
    refine sum_congr rfl fun S hS ↦ congrArg (bernoulliProb E₀ p S * ·) ?_
    have hSE₀ : S ⊆ E₀ := mem_powerset.mp hS
    have hfilter : ({e ∈ E₀ | {e} ⊆ S} : Finset α) = S := by
      ext e
      simp only [mem_filter, singleton_subset_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSE₀ h, h⟩⟩
    rw [hfilter]
  rw [h_rewrite,
    sum_bernoulliProb_mul_sum_filter_subset E₀ p E₀ (fun e ↦ {e}) f
      (fun _ he ↦ singleton_subset_iff.mpr he),
    mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp

end BernoulliSumMem

end Papers.arxiv_2305_18647
