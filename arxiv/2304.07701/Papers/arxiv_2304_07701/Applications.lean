module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2304_07701.PuncturedNullstellensatz

import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Applications of the Punctured Combinatorial Nullstellensatz (`arXiv:2304.07701`, Section 6)

This module formalizes the hyperplane-covering theorems and the generalized Alon–Füredi theorem
from Section 6 of Yang Xu, Haibin Kan, and Guangyue Han, *A Gröbner Basis Approach to
Combinatorial Nullstellensatz*, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07701.maxWeightedRemainderDegree`,
  `Papers.arxiv_2304_07701.le_maxWeightedRemainderDegree`,
  `Papers.arxiv_2304_07701.maxWeightedRemainderDegree_eq_sup`,
  `Papers.arxiv_2304_07701.maxWeightedRemainderDegree_eq`,
  `Papers.arxiv_2304_07701.maxWeightedRemainderDegree_const_one`: maximum coordinate sum
  `max {∑ i, β i | ∑ i, ⌊β i / m i⌋ ≤ t - 1}` and its closed-form evaluation.
* `Papers.arxiv_2304_07701.hyperplane_covering_general`,
  `Papers.arxiv_2304_07701.hyperplane_covering_general_orderDeg`: `Theorem 6.1`.
* `Papers.arxiv_2304_07701.rHyperplane_covering_domain`,
  `Papers.arxiv_2304_07701.hyperplane_covering_domain`: `Corollary 6.1 (1)–(2)`.
* `Papers.arxiv_2304_07701.bilinear_hyperplane_covering_field`: `Corollary 6.2`.
* `Papers.arxiv_2304_07701.bruen_hyperplane_covering_bound`: `Remark 6.1 (3)`, equation `(6.1)`.
* `Papers.arxiv_2304_07701.generalized_alon_furedi`,
  `Papers.arxiv_2304_07701.generalized_alon_furedi_finset`: `Theorem 6.2`.

## Source correspondence

Corresponds to Section 6.1 (Theorem 6.1, Corollary 6.1, Corollary 6.2, Remark 6.1, lines 904–996)
and Section 6.2 (Theorem 6.2, Remark 6.2, lines 998–1059) of
`main.tex` (`arXiv:2304.07701`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set

/-! ### Shared finite-counting and polynomial support helpers -/

section SharedHelpers

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : ({x : α | p x}).ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter p)]
  congr 1; ext x; simp

private lemma exists_one_le_of_ne_zero {n : ℕ} {γ : Fin n →₀ ℕ} (h : γ ≠ 0) :
    ∃ i : Fin n, 1 ≤ γ i := by
  by_contra! hall0
  exact h (Finsupp.ext fun i ↦ Nat.lt_one_iff.mp (hall0 i))

private lemma exists_one_le_of_sum_ne_zero {n : ℕ} {γ : Fin n →₀ ℕ}
    (h : ∑ i : Fin n, γ i ≠ 0) : ∃ i : Fin n, 1 ≤ γ i :=
  exists_one_le_of_ne_zero fun h0 ↦ h (by simp [h0])

private lemma exists_sum_eq_of_mem_support_prod {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (q : ι → MvPolynomial σ R) {γ : σ →₀ ℕ}
    (hγ : γ ∈ (∏ r ∈ s, q r).support) :
    ∃ θ : ι → (σ →₀ ℕ), (∀ r ∈ s, θ r ∈ (q r).support) ∧ γ = ∑ r ∈ s, θ r := by
  classical
  induction s using Finset.induction_on generalizing γ with
  | empty =>
    rw [Finset.prod_empty, ← C_1, C_apply] at hγ
    have h0 : γ = 0 := Finset.mem_singleton.mp (support_monomial_subset hγ)
    exact ⟨fun _ ↦ 0, fun _ hr ↦ absurd hr (Finset.notMem_empty _), by simp [h0]⟩
  | insert r₀ s hr₀ ih =>
    rw [Finset.prod_insert hr₀] at hγ
    obtain ⟨α, hα, δ, hδ, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hγ)
    obtain ⟨θ', hθ'supp, rfl⟩ := ih hδ
    refine ⟨Function.update θ' r₀ α, fun r hr ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hr with rfl | hrs
      · simpa using hα
      · rw [Function.update_of_ne (by rintro rfl; exact hr₀ hrs)]
        exact hθ'supp r hrs
    · rw [Finset.sum_insert hr₀, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun r hrs ↦ ?_
      rw [Function.update_of_ne (by rintro rfl; exact hr₀ hrs)]

private lemma eq_C_coeff_zero_of_support_eq_zero {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hsupp : ∀ α ∈ f.support, α = 0) :
    f = C (f.coeff 0) := by
  classical
  conv_lhs => rw [f.as_sum]
  have hsub0 : f.support ⊆ {0} := fun α hα ↦ Finset.mem_singleton.mpr (hsupp α hα)
  rw [Finset.sum_subset hsub0 (fun α _ hα ↦ by
    rw [notMem_support_iff.mp hα, monomial_zero]), Finset.sum_singleton, C_apply]

private lemma exists_nat_tuple_sum_eq {ι : Type*} (s : Finset ι) (low high : ι → ℕ)
    (hle : ∀ i ∈ s, low i ≤ high i) {T : ℕ} (hlow : ∑ i ∈ s, low i ≤ T)
    (hhigh : T ≤ ∑ i ∈ s, high i) :
    ∃ μ : ι → ℕ, (∀ i ∈ s, low i ≤ μ i ∧ μ i ≤ high i) ∧ ∑ i ∈ s, μ i = T := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.sum_empty] at hlow hhigh ⊢
    exact ⟨low, fun _ h ↦ absurd h (Finset.notMem_empty _), by omega⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hlow hhigh
    have hs_le : ∀ i ∈ s, low i ≤ high i := fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    have hne : ∀ i ∈ s, i ≠ a := fun i his hia ↦ ha (hia ▸ his)
    have hupd : ∀ (g : ι → ℕ) (v : ℕ), low a ≤ v → v ≤ high a →
        (∀ i ∈ s, low i ≤ g i ∧ g i ≤ high i) → v + ∑ i ∈ s, g i = T →
        (∀ i ∈ insert a s, low i ≤ Function.update g a v i ∧
          Function.update g a v i ≤ high i) ∧
          ∑ i ∈ insert a s, Function.update g a v i = T := by
      intro g v hv1 hv2 hg hsum
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using ⟨hv1, hv2⟩
        · simpa [Function.update_of_ne (hne i his)] using hg i his
      · rw [Finset.sum_insert ha, Function.update_self,
          Finset.sum_congr rfl fun i his ↦ Function.update_of_ne (hne i his) v g, hsum]
    by_cases hcase : T ≤ high a + ∑ i ∈ s, low i
    · exact ⟨_, hupd low (T - ∑ i ∈ s, low i) (by omega) (by omega)
        (fun i hi ↦ ⟨le_rfl, hs_le i hi⟩) (by omega)⟩
    · obtain ⟨μ', hμ'b, hμ'sum⟩ := ih hs_le (T := T - high a) (by omega) (by omega)
      exact ⟨_, hupd μ' (high a) (hle a (Finset.mem_insert_self a s)) le_rfl hμ'b
        (by rw [hμ'sum]; omega)⟩

end SharedHelpers

/-! ### Maximum weighted remainder degree -/

section MaxWeightedRemainderDegree

/-- For coordinate weights `m : Fin n → ℕ` and threshold `t : ℕ`, the maximum coordinate sum
`∑ i, β i` over all exponent tuples `β : Fin n →₀ ℕ` satisfying
`(∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1`. -/
noncomputable def maxWeightedRemainderDegree {n : ℕ} (m : Fin n → ℕ) (t : ℕ) : ℕ :=
  sSup {(∑ i, β i) | (β : Fin n →₀ ℕ) (_ : (∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1)}

/-- Definitional unfolding of `maxWeightedRemainderDegree`. -/
theorem maxWeightedRemainderDegree_def {n : ℕ} (m : Fin n → ℕ) (t : ℕ) :
    maxWeightedRemainderDegree m t =
      sSup {(∑ i, β i) | (β : Fin n →₀ ℕ) (_ : (∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1)} := by
  rw [maxWeightedRemainderDegree]

private lemma sum_le_of_weighted_div_le {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) {t : ℕ}
    {β : Fin n →₀ ℕ} (hβ : (∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1) :
    (∑ i, β i) ≤ (t - 1) * Finset.univ.sup m + ∑ i : Fin n, (m i - 1) := by
  have hsum_div : ∑ i, β i / m i ≤ t - 1 := by
    have hnonneg : (0 : ℤ) ≤ (∑ i : Fin n, β i / m i : ℕ) := Nat.cast_nonneg _
    have hcast : ((∑ i : Fin n, β i / m i : ℕ) : ℤ) = ∑ i : Fin n, (β i / m i : ℤ) :=
      Nat.cast_sum _ _
    omega
  have hcoord : ∀ i : Fin n, β i ≤ (β i / m i) * Finset.univ.sup m + (m i - 1) := fun i ↦ by
    have hda : m i * (β i / m i) + β i % m i = β i := Nat.div_add_mod (β i) (m i)
    have hmod : β i % m i < m i := Nat.mod_lt (β i) (hm i)
    have hmul : m i * (β i / m i) ≤ (β i / m i) * Finset.univ.sup m := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ i))
    omega
  calc
    (∑ i, β i) ≤ ∑ i : Fin n, ((β i / m i) * Finset.univ.sup m + (m i - 1)) :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i, β i / m i) * Finset.univ.sup m + ∑ i : Fin n, (m i - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (t - 1) * Finset.univ.sup m + ∑ i : Fin n, (m i - 1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hsum_div) _

private lemma bddAbove_weightedRemainderSet {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (t : ℕ) :
    BddAbove {(∑ i, β i) | (β : Fin n →₀ ℕ) (_ : (∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1)} :=
  ⟨_, by rintro _ ⟨β, hβ, rfl⟩; exact sum_le_of_weighted_div_le hm hβ⟩

/-- Any exponent tuple `β` satisfying `(∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1` for positive coordinate
weights `m` has coordinate sum at most `maxWeightedRemainderDegree m t`. -/
theorem le_maxWeightedRemainderDegree {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) {t : ℕ}
    {β : Fin n →₀ ℕ} (hβ : (∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1) :
    (∑ i, β i) ≤ maxWeightedRemainderDegree m t := by
  rw [maxWeightedRemainderDegree_def]
  exact le_csSup (bddAbove_weightedRemainderSet hm t) ⟨β, hβ, rfl⟩

/-- Closed-form evaluation of `maxWeightedRemainderDegree m t` via `Finset.univ.sup m` for `0 < t`
and positive coordinate weights `m`. -/
theorem maxWeightedRemainderDegree_eq_sup {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) {t : ℕ}
    (ht : 0 < t) :
    maxWeightedRemainderDegree m t =
      (t - 1) * Finset.univ.sup m + ∑ i : Fin n, (m i - 1) := by
  rw [maxWeightedRemainderDegree_def]
  have hzero_mem :
      0 ∈ {(∑ i, β i) | (β : Fin n →₀ ℕ) (_ : (∑ i, β i / m i : ℤ) ≤ (t : ℤ) - 1)} :=
    ⟨0, by have : (∑ i : Fin n, (0 : Fin n →₀ ℕ) i / m i : ℤ) = 0 := by simp
           omega, by simp⟩
  refine le_antisymm (csSup_le ⟨0, hzero_mem⟩ fun _ ⟨β, hβ, h⟩ ↦
    h ▸ sum_le_of_weighted_div_le hm hβ) ?_
  by_cases hn0 : n = 0
  · subst hn0; exact le_csSup (bddAbove_weightedRemainderSet hm t) hzero_mem
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩) m
    let β₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦
      (if i = i₀ then (t - 1) * m i₀ else 0) + (m i - 1)
    have hdiv : ∀ i : Fin n, β₀ i / m i = if i = i₀ then t - 1 else 0 := fun i ↦ by
      change ((if i = i₀ then (t - 1) * m i₀ else 0) + (m i - 1)) / m i = _
      have hlt : m i - 1 < m i := Nat.sub_lt (hm i) Nat.zero_lt_one
      split_ifs with hi
      · subst hi
        rw [Nat.mul_comm (t - 1) (m i), Nat.mul_add_div (hm i), Nat.div_eq_of_lt hlt, add_zero]
      · rw [zero_add, Nat.div_eq_of_lt hlt]
    have hβ₀_le : (∑ i, β₀ i / m i : ℤ) ≤ (t : ℤ) - 1 := by
      have hsum_nat : ∑ i : Fin n, β₀ i / m i = t - 1 := by simp [hdiv]
      have hcast : (∑ i : Fin n, (β₀ i / m i : ℤ)) = ((∑ i : Fin n, β₀ i / m i : ℕ) : ℤ) :=
        (Nat.cast_sum _ _).symm
      rw [hcast, hsum_nat]; omega
    have hβ₀_sum : (∑ i, β₀ i) = (t - 1) * Finset.univ.sup m + ∑ i : Fin n, (m i - 1) := by
      change ∑ i : Fin n, ((if i = i₀ then (t - 1) * m i₀ else 0) + (m i - 1)) = _
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
      simp [hi₀]
    exact hβ₀_sum ▸ le_csSup (bddAbove_weightedRemainderSet hm t) ⟨β₀, hβ₀_le, rfl⟩

/-- Closed-form evaluation of `maxWeightedRemainderDegree m t` via `Finset.univ.sup'` for
`[NeZero n]`, `0 < t`, and positive coordinate weights `m`. -/
theorem maxWeightedRemainderDegree_eq {n : ℕ} [NeZero n] {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {t : ℕ} (ht : 0 < t) :
    maxWeightedRemainderDegree m t =
      (t - 1) * (Finset.univ.sup' Finset.univ_nonempty m) + ∑ i : Fin n, (m i - 1) := by
  rw [maxWeightedRemainderDegree_eq_sup hm ht, Finset.sup'_eq_sup]

/-- For unit weights `m = fun _ ↦ 1`, `maxWeightedRemainderDegree` equals `t - 1` when `0 < t`
and `[NeZero n]`. -/
@[simp]
theorem maxWeightedRemainderDegree_const_one {n : ℕ} [NeZero n] {t : ℕ} (ht : 0 < t) :
    maxWeightedRemainderDegree (fun _ : Fin n ↦ 1) t = t - 1 := by
  rw [maxWeightedRemainderDegree_eq (fun _ ↦ Nat.zero_lt_one) ht]
  simp

end MaxWeightedRemainderDegree

/-! ### Section 6.1: Hyperplane covering (Theorem 6.1, Corollaries 6.1–6.2, Remark 6.1 (3)) -/

section HyperplaneCoveringRing

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma taylor_prod_coeff_eq_zero_of_covering {S E : Fin n → Finset R}
    {ψ : Fin n → R → ℕ} (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k)) {L : Type*} [Fintype L]
    {H : L → Set (Fin n → R)} {ρ : L → MvPolynomial (Fin n) R}
    (hzero : ∀ r, H r = {u | (ρ r).eval u = 0}) {t : ℕ}
    (hcov : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t + 1 ≤ ({r : L | a ∈ H r}).ncard)
    (a : Fin n → R) (haS : ∀ i, a i ∈ S i) (hnotE : ¬ (∀ i, a i ∈ E i))
    (γ : Fin n →₀ ℕ) (hγ : (∑ i, γ i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1) :
    (taylor a (∏ r : L, ρ r)).coeff γ = 0 := by
  classical
  by_contra hne
  have hmem : γ ∈ (∏ r : L, taylor a (ρ r)).support := by
    rw [← map_prod]; exact mem_support_iff.mpr hne
  obtain ⟨θ, hθsupp, hγeq⟩ := exists_sum_eq_of_mem_support_prod Finset.univ _ hmem
  let Z : Finset L := Finset.univ.filter fun r : L ↦ a ∈ H r
  have hpos_on_Z : ∀ r ∈ Z, 1 ≤ ∑ i : Fin n, θ r i := fun r hr ↦ by
    have haH : a ∈ H r := (Finset.mem_filter.mp hr).2
    have hev0 : (ρ r).eval a = 0 := by rw [hzero r] at haH; exact haH
    have hθne : θ r ≠ 0 := fun h0 ↦ by
      have hcoeff0 : (taylor a (ρ r)).coeff 0 = 0 := by
        rw [← constantCoeff_eq, constantCoeff_taylor, hev0]
      exact mem_support_iff.mp (hθsupp r (Finset.mem_univ r)) (h0 ▸ hcoeff0)
    obtain ⟨i, hi⟩ := exists_one_le_of_ne_zero hθne
    exact hi.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hsum_γ : (∑ i : Fin n, γ i) = ∑ r : L, ∑ i : Fin n, θ r i :=
    hγeq ▸ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_apply' i).trans Finset.sum_comm
  have hncard_le_γ : ({r : L | a ∈ H r}).ncard ≤ ∑ i : Fin n, γ i := by
    rw [ncard_setOf_eq_card_filter, hsum_γ]
    exact (Finset.card_eq_sum_ones Z).trans_le ((Finset.sum_le_sum hpos_on_Z).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _))
  have hγ_le_max : (∑ i : Fin n, γ i) ≤ maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t :=
    le_maxWeightedRemainderDegree (fun i ↦ (isPosMultiset_iff.mp (hψ i)) (a i) (haS i)) hγ
  have := hcov a haS hnotE
  omega

variable [NeZero n]

/-- General `r`-hyperplane covering degree bounds (`totalDegree` form) for punctured multiset
grids over a commutative ring whose coordinate factors satisfy Condition `(D)`. -/
theorem hyperplane_covering_general [DecidableEq R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {L : Type*} [Fintype L] (e : L → ℕ)
    (H : L → Set (Fin n → R)) (ρ : L → MvPolynomial (Fin n) R)
    (hdeg : ∀ r, orderDeg (ρ r) = (e r : WithBot ℕ))
    (hzero : ∀ r, H r = {u | (ρ r).eval u = 0}) {t : ℕ} (ht : 0 < t)
    (hcov : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t + 1 ≤ ({r : L | a ∈ H r}).ncard)
    (hw : ∃ w : Fin n → R, (∀ i, w i ∈ S i) ∧ (∏ r : L, (ρ r).eval w) ≠ 0) (m : Fin n) :
    (t - 1) * (∑ u ∈ S m \ E m, ψ m u) + (∑ k : Fin n, ∑ u ∈ S k \ E k, ψ k u) ≤
      (∏ r : L, ρ r).totalDegree ∧ (∏ r : L, ρ r).totalDegree ≤ ∑ r : L, e r := by
  let f : MvPolynomial (Fin n) R := ∏ r : L, ρ r
  have hf_van := taylor_prod_coeff_eq_zero_of_covering hψ hzero hcov
  obtain ⟨η, hdiff, hrem⟩ :=
    (existsUnique_remainder_punctured_multiset S E hES ψ hψ hSD t hf_van).1.exists
  have hw_f : ∃ w : Fin n → R, (∀ i, w i ∈ S i) ∧ f.eval w ≠ 0 := by
    obtain ⟨w, hwS, hw0⟩ := hw; exact ⟨w, hwS, by rwa [eval_prod]⟩
  obtain ⟨hlow, hηf⟩ :=
    degree_bound_punctured_multiset S E hES ψ hψ hSD ht hf_van hdiff hrem hw_f m
  have hup_ord : orderDeg f ≤ ((∑ r : L, e r : ℕ) : WithBot ℕ) := by
    refine (orderDeg_prod_le Finset.univ ρ).trans ?_
    simp_rw [hdeg]; rw [Nat.cast_sum]
  exact ⟨hlow.trans hηf, orderDeg_le_coe_iff.mp hup_ord⟩

/-- Ordered total degree (`orderDeg`) form of the general `r`-hyperplane covering bounds over a
commutative ring whose coordinate factors satisfy Condition `(D)`. -/
theorem hyperplane_covering_general_orderDeg [DecidableEq R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {L : Type*} [Fintype L] (e : L → ℕ)
    (H : L → Set (Fin n → R)) (ρ : L → MvPolynomial (Fin n) R)
    (hdeg : ∀ r, orderDeg (ρ r) = (e r : WithBot ℕ))
    (hzero : ∀ r, H r = {u | (ρ r).eval u = 0}) {t : ℕ} (ht : 0 < t)
    (hcov : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t + 1 ≤ ({r : L | a ∈ H r}).ncard)
    (hw : ∃ w : Fin n → R, (∀ i, w i ∈ S i) ∧ (∏ r : L, (ρ r).eval w) ≠ 0) (m : Fin n) :
    (((t - 1) * (∑ u ∈ S m \ E m, ψ m u) +
      (∑ k : Fin n, ∑ u ∈ S k \ E k, ψ k u) : ℕ) : WithBot ℕ) ≤ orderDeg (∏ r : L, ρ r) ∧
      orderDeg (∏ r : L, ρ r) ≤ ((∑ r : L, e r : ℕ) : WithBot ℕ) := by
  have hprod_ne : (∏ r : L, ρ r) ≠ 0 := by
    obtain ⟨w, -, hw0⟩ := hw
    exact fun h0 ↦ hw0 (by rw [← eval_prod, h0, map_zero])
  rw [orderDeg_eq_coe hprod_ne, Nat.cast_le, Nat.cast_le]
  exact hyperplane_covering_general S E hES ψ hψ hSD e H ρ hdeg hzero ht hcov hw m

/-- Covering bound for a finite family of `e r`-hyperplanes over an integral domain that covers
`(∏ i, S i) \ (∏ i, E i)` with multiplicity exceeding `maxWeightedRemainderDegree` while leaving
at least one point of `∏ i, S i` uncovered. -/
theorem rHyperplane_covering_domain [IsDomain R] [DecidableEq R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    {L : Type*} [Fintype L] (e : L → ℕ) (H : L → Set (Fin n → R))
    (hnotcov : ¬ ({a : Fin n → R | ∀ i, a i ∈ S i} ⊆ ⋃ r : L, H r))
    (hH : ∀ r, IsRHyperplane (H r) (e r)) {t : ℕ} (ht : 0 < t)
    (hcov : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t + 1 ≤ ({r : L | a ∈ H r}).ncard)
    (m : Fin n) :
    (t - 1) * (∑ u ∈ S m \ E m, ψ m u) + (∑ k : Fin n, ∑ u ∈ S k \ E k, ψ k u) ≤
      ∑ r : L, e r := by
  let ρ : L → MvPolynomial (Fin n) R := fun r ↦ (isRHyperplane_iff.mp (hH r)).choose
  have hzero : ∀ r, H r = {u | (ρ r).eval u = 0} :=
    fun r ↦ (isRHyperplane_iff.mp (hH r)).choose_spec.1
  have hdeg : ∀ r, orderDeg (ρ r) = (e r : WithBot ℕ) :=
    fun r ↦ (isRHyperplane_iff.mp (hH r)).choose_spec.2
  obtain ⟨w, hwS, hwnot⟩ := Set.not_subset.mp hnotcov
  have hw : ∃ w : Fin n → R, (∀ i, w i ∈ S i) ∧ (∏ r : L, (ρ r).eval w) ≠ 0 :=
    ⟨w, hwS, Finset.prod_ne_zero_iff.mpr fun r _ hev0 ↦
      hwnot (Set.mem_iUnion.mpr ⟨r, by rw [hzero r]; exact hev0⟩)⟩
  have hbound := hyperplane_covering_general S E hES ψ hψ
    (fun k ↦ satisfiesConditionD_of_isDomain (S k : Set R)) e H ρ hdeg hzero ht hcov hw m
  exact hbound.1.trans hbound.2

/-- Covering cardinality bound for a finite family of hyperplanes (`1`-hyperplanes) over an
integral domain that covers `(∏ i, S i) \ (∏ i, E i)` with multiplicity exceeding
`maxWeightedRemainderDegree` without covering all of `∏ i, S i`. -/
theorem hyperplane_covering_domain [IsDomain R] [DecidableEq R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    {L : Type*} [Fintype L] (H : L → Set (Fin n → R))
    (hnotcov : ¬ ({a : Fin n → R | ∀ i, a i ∈ S i} ⊆ ⋃ r : L, H r))
    (hH : ∀ r, IsHyperplane (H r)) {t : ℕ} (ht : 0 < t)
    (hcov : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t + 1 ≤ ({r : L | a ∈ H r}).ncard)
    (m : Fin n) :
    (t - 1) * (∑ u ∈ S m \ E m, ψ m u) + (∑ k : Fin n, ∑ u ∈ S k \ E k, ψ k u) ≤
      Fintype.card L := by
  simpa using rHyperplane_covering_domain S E hES ψ hψ (fun _ ↦ 1) H hnotcov
    (fun r ↦ isHyperplane_iff.mp (hH r)) ht hcov m

end HyperplaneCoveringRing

section HyperplaneCoveringField

variable {n : ℕ} {F : Type*} [Field F]

private lemma isHyperplane_bilinear_levelSet {B : LinearMap.BilinForm F (Fin n → F)}
    (hB : B.Nondegenerate) {v : Fin n → F} (hv : v ≠ 0) (c : F) :
    IsHyperplane {u : Fin n → F | B v u = c} := by
  classical
  let d : Fin n → F := fun i ↦ B v (Pi.single i 1)
  have hB_decomp : ∀ u : Fin n → F, B v u = ∑ i : Fin n, d i * u i := fun u ↦ by
    conv_lhs => rw [show u = ∑ i : Fin n, u i • Pi.single i (1 : F) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
  have hd_ne : ∃ i₀ : Fin n, d i₀ ≠ 0 := by
    by_contra! hall0
    have hmem : v ∈ LinearMap.ker B :=
      LinearMap.mem_ker.mpr (LinearMap.ext fun u ↦ by rw [hB_decomp u]; simp [hall0])
    rw [hB.ker_eq_bot, Submodule.mem_bot] at hmem
    exact hv hmem
  obtain ⟨i₀, hi₀⟩ := hd_ne
  let p : MvPolynomial (Fin n) F := (∑ i : Fin n, C (d i) * X i) - C c
  rw [isHyperplane_iff, isRHyperplane_iff]
  refine ⟨p, ?_, ?_⟩
  · ext u
    simp [p, ← hB_decomp u, sub_eq_zero]
  · have hcoeff : p.coeff (Finsupp.single i₀ 1) = d i₀ := by
      have hs0 : (Finsupp.single i₀ 1 : Fin n →₀ ℕ) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      simp [p, coeff_X, hs0.symm, Finsupp.single_left_inj one_ne_zero]
    have hmem : Finsupp.single i₀ 1 ∈ p.support := mem_support_iff.mpr (hcoeff ▸ hi₀)
    have hp_ne : p ≠ 0 := support_nonempty.mp ⟨_, hmem⟩
    have hge1 : 1 ≤ p.totalDegree := by simpa using le_totalDegree hmem
    have hle1 : p.totalDegree ≤ 1 := by
      dsimp only [p]
      rw [← orderDeg_le_coe_iff, sub_eq_add_neg]
      refine (orderDeg_add_le _ _).trans (sup_le ?_ ?_)
      · refine (orderDeg_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
        rw [orderDeg_le_coe_iff]
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
      · rw [orderDeg_neg, orderDeg_le_coe_iff, totalDegree_C]; exact Nat.zero_le 1
    rw [orderDeg_eq_coe hp_ne, le_antisymm hle1 hge1, Nat.cast_one]

private lemma isHyperplane_translate {H : Set (Fin n → F)} (hH : IsHyperplane H)
    (v₀ : Fin n → F) : IsHyperplane {u : Fin n → F | u - v₀ ∈ H} := by
  rw [isHyperplane_iff, isRHyperplane_iff] at hH ⊢
  obtain ⟨p, hpH, hpdeg⟩ := hH
  refine ⟨taylor (-v₀) p, ?_, ?_⟩
  · ext u; rw [hpH]; simp [MvPolynomial.eval_taylor, sub_eq_add_neg]
  · have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hpdeg
    have ht_ne : taylor (-v₀) p ≠ 0 := mt MvPolynomial.taylor_eq_zero.mp hp_ne
    rw [orderDeg_eq_coe ht_ne, MvPolynomial.totalDegree_taylor, ← orderDeg_eq_coe hp_ne, hpdeg]

private def stdDotBilinForm : LinearMap.BilinForm F (Fin n → F) :=
  LinearMap.mk₂ F (fun x y ↦ ∑ i : Fin n, x i * y i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma nondegenerate_stdDotBilinForm :
    (stdDotBilinForm (n := n) (F := F)).Nondegenerate := by
  classical
  have hsep : ∀ x : Fin n → F, (∀ y : Fin n → F, ∑ i : Fin n, x i * y i = 0) → x = 0 :=
    fun x hx ↦ funext fun j ↦ by simpa [Pi.single_apply] using hx (Pi.single j 1)
  exact ⟨fun x hx ↦ hsep x hx, fun y hy ↦ hsep y fun x ↦ by
    simpa [stdDotBilinForm, mul_comm] using hy x⟩

variable [NeZero n]

/-- Non-degenerate bilinear hyperplane covering bound over a field: lower bound on the number of
nonzero normal vectors `η r ≠ 0` when the affine hyperplanes `{u | B (η r) u = c r}` cover
`(∏ i, S i) \ (∏ i, E i)` with high multiplicity while avoiding some point `w ∈ ∏ i, S i`. -/
theorem bilinear_hyperplane_covering_field [DecidableEq F] (S E : Fin n → Finset F)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → F → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set F) (ψ k))
    (B : LinearMap.BilinForm F (Fin n → F)) (hB : B.Nondegenerate) {Y : Type*} [Finite Y]
    (η : Y → (Fin n → F)) (c : Y → F) {t : ℕ} (ht : 0 < t)
    (hcov : ∀ a : Fin n → F, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t + 1 ≤
        ({r : Y | B (η r) a = c r}).ncard)
    (hw : ∃ w : Fin n → F, (∀ i, w i ∈ S i) ∧ ∀ r : Y, B (η r) w ≠ c r) (m : Fin n) :
    (t - 1) * (∑ u ∈ S m \ E m, ψ m u) + (∑ k : Fin n, ∑ u ∈ S k \ E k, ψ k u) ≤
      ({r : Y | η r ≠ 0}).ncard := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let L := {r : Y // η r ≠ 0}
  let H : L → Set (Fin n → F) := fun r ↦ {u : Fin n → F | B (η r.1) u = c r.1}
  obtain ⟨w, hwS, hwnot⟩ := hw
  have hnotcov : ¬ ({a : Fin n → F | ∀ i, a i ∈ S i} ⊆ ⋃ r : L, H r) := fun hsub ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hsub hwS); exact hwnot r.1 hr
  have hH : ∀ r : L, IsHyperplane (H r) :=
    fun r ↦ isHyperplane_bilinear_levelSet hB r.2 (c r.1)
  have hncard_eq : ∀ a : Fin n → F,
      ({r : Y | B (η r) a = c r}).ncard = ({r : L | a ∈ H r}).ncard := fun a ↦ by
    symm
    refine Set.BijOn.ncard_eq (f := Subtype.val) ⟨fun _ hr ↦ hr,
      fun _ _ _ _ hval ↦ Subtype.ext hval, fun r hr ↦ ?_⟩
    have hη_ne : η r ≠ 0 := fun h0 ↦ by
      have hc0 : c r = 0 := by
        have := hr
        simp only [Set.mem_ofPred_eq, h0, LinearMap.BilinForm.zero_left] at this
        exact this.symm
      exact hwnot r (by simp [h0, hc0])
    exact ⟨⟨r, hη_ne⟩, hr, rfl⟩
  have hbound := hyperplane_covering_domain S E hES ψ hψ H hnotcov hH ht
    (fun a haS hnotE ↦ hncard_eq a ▸ hcov a haS hnotE) m
  rwa [Fintype.card_subtype, ← ncard_setOf_eq_card_filter] at hbound

/-- Bruen's bound over a finite field: if `(η r | r ∈ Y)` meets every hyperplane of `Fⁿ` in at
least `t` indices (`0 < t`), then `(n + t - 1) * (Fintype.card F - 1) + 1 ≤ Fintype.card Y`. -/
theorem bruen_hyperplane_covering_bound [Fintype F] {Y : Type*} [Fintype Y]
    (η : Y → (Fin n → F)) {t : ℕ} (ht : 0 < t)
    (hH : ∀ H : Set (Fin n → F), IsHyperplane H → t ≤ ({r : Y | η r ∈ H}).ncard) :
    (n + t - 1) * (Fintype.card F - 1) + 1 ≤ Fintype.card Y := by
  classical
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hH₀ : IsHyperplane {u : Fin n → F | (X i₀ : MvPolynomial (Fin n) F).eval u = 0} :=
    isHyperplane_iff.mpr (isRHyperplane_iff.mpr ⟨X i₀, rfl, by
      rw [orderDeg_eq_coe (X_ne_zero i₀), totalDegree_X, Nat.cast_one]⟩)
  obtain ⟨r₀, -⟩ := (Set.ncard_pos).mp (lt_of_lt_of_le ht (hH _ hH₀))
  let η' : Y → (Fin n → F) := fun r ↦ η r - η r₀
  let B := stdDotBilinForm (n := n) (F := F)
  have hB : B.Nondegenerate := nondegenerate_stdDotBilinForm
  let S : Fin n → Finset F := fun _ ↦ Finset.univ
  let E : Fin n → Finset F := fun _ ↦ {0}
  let ψ : Fin n → F → ℕ := fun _ _ ↦ 1
  have hcov : ∀ a : Fin n → F, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      maxWeightedRemainderDegree (fun i ↦ ψ i (a i)) t + 1 ≤
        ({r : Y | B (η' r) a = 1}).ncard := fun a _ hnotE ↦ by
    have ha_ne : a ≠ 0 := fun ha0 ↦ hnotE fun i ↦ by simp [E, ha0]
    let H_a : Set (Fin n → F) := {u : Fin n → F | B a u = 1}
    have ht_le := hH _ (isHyperplane_translate (isHyperplane_bilinear_levelSet hB ha_ne 1) (η r₀))
    have hset_eq : {r : Y | η r ∈ {v : Fin n → F | v - η r₀ ∈ H_a}} =
        {r : Y | B (η' r) a = 1} := by
      ext r
      simp only [Set.mem_ofPred_eq, H_a, η', B, stdDotBilinForm, LinearMap.mk₂_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) ((η r - η r₀) i)]
    rwa [maxWeightedRemainderDegree_const_one ht, Nat.sub_add_cancel ht, ← hset_eq]
  have hcor := bilinear_hyperplane_covering_field S E (fun _ ↦ Finset.subset_univ _) ψ
    (fun _ ↦ isPosMultiset_iff.mpr fun _ _ ↦ Nat.zero_lt_one) B hB η' (fun _ ↦ 1) ht hcov
    ⟨0, fun _ ↦ Finset.mem_univ _, fun r ↦ by simp [B, stdDotBilinForm]⟩ i₀
  have hsdiff_sum : ∀ k : Fin n, ∑ u ∈ S k \ E k, ψ k u = Fintype.card F - 1 := fun k ↦ by
    simp only [S, E, ψ, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]
  simp_rw [hsdiff_sum] at hcor
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ncard_setOf_eq_card_filter] at hcor
  have hZlt : (Finset.univ.filter fun r : Y ↦ η' r ≠ 0).card < Fintype.card Y := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
    have hr₀Z := hsub (Finset.mem_univ r₀); simp [η'] at hr₀Z
  have hcombine : (n + t - 1) * (Fintype.card F - 1) =
      (t - 1) * (Fintype.card F - 1) + n * (Fintype.card F - 1) := by
    rw [show n + t - 1 = (t - 1) + n by omega, Nat.add_mul]
  omega

end HyperplaneCoveringField

/-! ### Section 6.2: The generalized Alon–Füredi theorem (Theorem 6.2) -/

section GeneralizedAlonFuredi

private noncomputable def truncCoord {n : ℕ} (m : Fin n) (α : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Function.update (α : Fin n → ℕ) m 0)

@[simp]
private lemma truncCoord_apply {n : ℕ} (m : Fin n) (α : Fin n →₀ ℕ) (k : Fin n) :
    truncCoord m α k = if k = m then 0 else α k :=
  Function.update_apply _ _ _ _

private lemma truncCoord_le {n : ℕ} (m : Fin n) (α : Fin n →₀ ℕ) :
    truncCoord m α ≤ α := fun k ↦ by
  simp only [truncCoord_apply]; split_ifs <;> omega

private lemma exists_fiber_card_mul_le {n : ℕ} {R : Type*} [DecidableEq R]
    {Q : Finset (Fin n → R)} (hQne : Q.Nonempty) (m : Fin n) :
    ∃ b ∈ Q.image (fun v ↦ v m),
      (Q.image fun v ↦ v m).card * (Q.filter fun v ↦ v m = b).card ≤ Q.card := by
  let Em := Q.image fun v ↦ v m
  obtain ⟨b, hbE, hb_min⟩ :=
    Finset.exists_mem_eq_inf' (hQne.image fun v ↦ v m) fun u ↦ (Q.filter fun v ↦ v m = u).card
  refine ⟨b, hbE, ?_⟩
  have hbi : Q = Em.biUnion fun u ↦ Q.filter fun v ↦ v m = u := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Em, Finset.mem_image]
    exact ⟨fun hv ↦ ⟨v m, ⟨v, hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
  have hpart : Q.card = ∑ u ∈ Em, (Q.filter fun v ↦ v m = u).card := by
    conv_lhs => rw [hbi]
    exact Finset.card_biUnion fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  rw [hpart]
  calc
    Em.card * (Q.filter fun v ↦ v m = b).card
        = ∑ _u ∈ Em, (Q.filter fun v ↦ v m = b).card := by simp
    _ ≤ ∑ u ∈ Em, (Q.filter fun v ↦ v m = u).card :=
      Finset.sum_le_sum fun u hu ↦ hb_min ▸ Finset.inf'_le _ hu

variable {n : ℕ} {R : Type*} [CommRing R]

private noncomputable def coordSubst (m : Fin n) (b : R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i ↦ if i = m then C b else X i

private lemma eval_coordSubst (m : Fin n) (b : R) (p : MvPolynomial (Fin n) R) (v : Fin n → R) :
    eval v (coordSubst m b p) = eval (Function.update v m b) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [coordSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    by_cases him : i = m
    · subst him; simp [coordSubst]
    · simp [coordSubst, him]

private lemma coordSubst_monomial_eq (m : Fin n) (b : R) (α : Fin n →₀ ℕ) (c : R) :
    coordSubst m b (monomial α c) = monomial (truncCoord m α) (c * b ^ α m) := by
  have hmon1 : monomial α c = C c * ∏ i : Fin n, X i ^ α i := by
    rw [← monomial_one_eq_prod_X_pow, C_mul_monomial, mul_one]
  have hmon2 : monomial (truncCoord m α) (c * b ^ α m) =
      C (c * b ^ α m) * ∏ i : Fin n, X i ^ (truncCoord m α i) := by
    rw [← monomial_one_eq_prod_X_pow, C_mul_monomial, mul_one]
  rw [hmon1, hmon2, map_mul, map_prod, show coordSubst m b (C c) = C c by simp [coordSubst],
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ X i ^ truncCoord m α i) (Finset.mem_univ m)]
  have hm_lhs : coordSubst m b (X m ^ α m) = C (b ^ α m) := by simp [coordSubst, map_pow]
  have herase : (∏ i ∈ Finset.univ.erase m, coordSubst m b (X i ^ α i)) =
      ∏ i ∈ Finset.univ.erase m, (X i : MvPolynomial (Fin n) R) ^ truncCoord m α i :=
    Finset.prod_congr rfl fun i hi ↦ by
      have him := (Finset.mem_erase.mp hi).1
      simp [coordSubst, him]
  rw [hm_lhs, truncCoord_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pow_zero, herase,
    one_mul, ← mul_assoc, ← C_mul]

private lemma support_coordSubst_subset (m : Fin n) (b : R) (p : MvPolynomial (Fin n) R)
    {γ : Fin n →₀ ℕ} (hγ : γ ∈ (coordSubst m b p).support) :
    ∃ α ∈ p.support, γ = truncCoord m α := by
  classical
  conv at hγ => rw [p.as_sum, map_sum]
  obtain ⟨α, hα, hγα⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  rw [coordSubst_monomial_eq] at hγα
  exact ⟨α, hα, Finset.mem_singleton.mp (support_monomial_subset hγα)⟩

private lemma totalDegree_coordSubst_le (m : Fin n) (b : R) (p : MvPolynomial (Fin n) R) :
    (coordSubst m b p).totalDegree ≤ p.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun γ hγ ↦ ?_
  obtain ⟨α, hα, rfl⟩ := support_coordSubst_subset m b p hγ
  exact (Finsupp.sum_le_sum_index (truncCoord_le m α) (fun _ _ ↦ monotone_id)
    (by simp)).trans (le_totalDegree hα)

private lemma card_nonzero_coordSubst_eq [DecidableEq R] (S : Fin n → Finset R)
    (f : MvPolynomial (Fin n) R) (m : Fin n) {b : R} (hbS : b ∈ S m) :
    ((Fintype.piFinset S).filter fun v ↦ (coordSubst m b f).eval v ≠ 0).card =
      (S m).card *
        (((Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0).filter fun v ↦ v m = b).card := by
  let Q_b := ((Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0).filter fun v ↦ v m = b
  rw [← Finset.card_product (S m) Q_b]
  symm
  refine Finset.card_bij (fun p _ ↦ Function.update p.2 m p.1) ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    obtain ⟨huS, hwQb⟩ := Finset.mem_product.mp hp
    obtain ⟨hwQ, hwm⟩ := Finset.mem_filter.mp hwQb
    obtain ⟨hwS, hfw⟩ := Finset.mem_filter.mp hwQ
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases him : i = m
      · subst him; simpa using huS
      · simpa [him] using Fintype.mem_piFinset.mp hwS i
    · rwa [eval_coordSubst, Function.update_idem, ← hwm, Function.update_eq_self]
  · rintro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    have hw₁m : w₁ m = b := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have hw₂m : w₂ m = b := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    refine Prod.ext (by simpa using congrFun heq m) (funext fun i ↦ ?_)
    dsimp only
    by_cases him : i = m
    · subst him; rw [hw₁m, hw₂m]
    · simpa [him] using congrFun heq i
  · intro v hv
    obtain ⟨hvS, hgv⟩ := Finset.mem_filter.mp hv
    refine ⟨(v m, Function.update v m b), Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mp hvS m, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩,
          Function.update_self m b v⟩⟩, by simp⟩
    · by_cases him : i = m
      · subst him; simpa using hbS
      · simpa [him] using Fintype.mem_piFinset.mp hvS i
    · rwa [← eval_coordSubst]

private lemma nonempty_and_prod_sdiff_dvd_of_support_le [NeZero n] [DecidableEq R]
    (S : Fin n → Finset R) (hSne : ∀ k, (S k).Nonempty)
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {β : Fin n →₀ ℕ}
    (hβ : ∀ k, β k ≤ (S k).card - 1) {f : MvPolynomial (Fin n) R} (hf0 : f ≠ 0)
    (hsupp : ∀ α ∈ f.support, α ≤ β) :
    let Q := (Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0
    (∀ k, (Q.image fun v ↦ v k) ⊆ S k) ∧ Q.Nonempty ∧
      (∏ k : Fin n, ∏ u ∈ S k \ (Q.image fun v ↦ v k),
        (X k - C u : MvPolynomial (Fin n) R)) ∣ f := by
  classical
  intro Q
  let E : Fin n → Finset R := fun k ↦ Q.image fun v ↦ v k
  let ψ : Fin n → R → ℕ := fun _ _ ↦ 1
  have hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k) :=
    fun _ ↦ isPosMultiset_iff.mpr fun _ _ ↦ Nat.zero_lt_one
  have hES : ∀ k, E k ⊆ S k := fun k u hu ↦ by
    obtain ⟨v, hvQ, rfl⟩ := Finset.mem_image.mp hu
    exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hvQ).1 k
  have htaylor_zero_of_eval_zero : ∀ a : Fin n → R, f.eval a = 0 → ∀ γ : Fin n →₀ ℕ,
      (∑ i, γ i / ψ i (a i) : ℤ) ≤ (1 : ℤ) - 1 → (taylor a f).coeff γ = 0 := by
    intro a ha0 γ hγ
    simp only [ψ, Nat.cast_one, Int.ediv_one, ← Nat.cast_sum] at hγ
    have hsum_nat : ∑ i : Fin n, γ i = 0 := by omega
    have hγ0 : γ = 0 := Finsupp.ext fun i ↦
      Finset.sum_eq_zero_iff.mp hsum_nat i (Finset.mem_univ i)
    rw [hγ0, ← constantCoeff_eq, constantCoeff_taylor, ha0]
  have hQne : Q.Nonempty := by
    by_contra hQempty
    rw [Finset.not_nonempty_iff_eq_empty] at hQempty
    have hall_zero : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ∀ γ : Fin n →₀ ℕ,
        (∑ i, γ i / ψ i (a i) : ℤ) ≤ (1 : ℤ) - 1 → (taylor a f).coeff γ = 0 :=
      fun a haS ↦ htaylor_zero_of_eval_zero a (by
        by_contra hfa
        exact Finset.notMem_empty a (hQempty ▸
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr haS, hfa⟩))
    obtain ⟨_, -, -, -, hmax⟩ :=
      exists_linearCombination_and_maximal_multiset S ψ hψ hSD 1 hall_zero
    obtain ⟨α₀, hα₀⟩ := support_nonempty.mpr hf0
    obtain ⟨α, -, hαmax⟩ := Set.Finite.exists_le_maximal f.support.finite_toSet hα₀
    obtain ⟨γ, hγsum, hγle⟩ := hmax α hαmax
    obtain ⟨k, hk1⟩ := exists_one_le_of_sum_ne_zero (by omega : ∑ i, γ i ≠ 0)
    have hcard_pos : 0 < (S k).card := (hSne k).card_pos
    have h1 : (S k).card ≤ α k := by
      have hk := hγle k
      simp only [ψ, Finset.sum_const, smul_eq_mul, mul_one] at hk
      exact (Nat.le_mul_of_pos_right _ hk1).trans hk
    have h2 : α k ≤ (S k).card - 1 := (hsupp α hαmax.prop k).trans (hβ k)
    omega
  refine ⟨hES, hQne, ?_⟩
  have hpunc : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ γ : Fin n →₀ ℕ,
      (∑ i, γ i / ψ i (a i) : ℤ) ≤ (1 : ℤ) - 1 → (taylor a f).coeff γ = 0 :=
    fun a haS hnotE ↦ htaylor_zero_of_eval_zero a (by
      by_contra hfa
      have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr haS, hfa⟩
      exact hnotE fun i ↦ Finset.mem_image_of_mem (fun v ↦ v i) haQ)
  have hrem_f : ∀ δ ∈ f.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = 1 →
      ∃ k : Fin n, (δ k : ℤ) ≤ ((∑ u ∈ S k, ψ k u) * α k : ℤ) - 1 := fun δ hδ α hαsum ↦ by
    obtain ⟨k, hk1⟩ := exists_one_le_of_sum_ne_zero (by omega : ∑ i, α i ≠ 0)
    refine ⟨k, ?_⟩
    have hcard_pos : 0 < (S k).card := (hSne k).card_pos
    have hδk : δ k ≤ (S k).card - 1 := (hsupp δ hδ k).trans (hβ k)
    have hmul : (S k).card ≤ (S k).card * α k := Nat.le_mul_of_pos_right _ hk1
    simp only [ψ, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hdvd := ((existsUnique_remainder_punctured_multiset S E hES ψ hψ hSD 1 hpunc).2 f
    (by rw [sub_self]; exact Ideal.zero_mem _) hrem_f).2.2
  simpa [ψ, E] using hdvd

private lemma sdiff_prod_dvd_bounds [Nontrivial R] [DecidableEq R] {S_m E_m : Finset R}
    (hES : E_m ⊆ S_m) (m : Fin n) (b : R) {β : Fin n →₀ ℕ} {f : MvPolynomial (Fin n) R}
    (hf0 : f ≠ 0) (hsupp : ∀ α ∈ f.support, α ≤ β)
    (hdvd : (∏ u ∈ S_m \ E_m, (X m - C u : MvPolynomial (Fin n) R)) ∣ f) :
    S_m.card - E_m.card ≤ β m ∧
      ∃ d : ℕ, f.totalDegree = d + (S_m.card - E_m.card) ∧
        (coordSubst m b f).totalDegree ≤ d := by
  let p_m : MvPolynomial (Fin n) R := ∏ u ∈ S_m \ E_m, (X m - C u : MvPolynomial (Fin n) R)
  obtain ⟨h, hf_eq'⟩ := hdvd
  have hf_eq : f = h * p_m := by rw [hf_eq', mul_comm]
  have hh0 : h ≠ 0 := fun h0 ↦ hf0 (by rw [hf_eq, h0, zero_mul])
  have hpm_dom : IsDomMonic p_m :=
    isDomMonic_prod (S_m \ E_m) _ fun u _ ↦ isDomMonic_X_sub_C m u
  have hpm_lead : domLeadingExp p_m = Finsupp.single m (S_m \ E_m).card := by
    rw [domLeadingExp_prod (S_m \ E_m) _ fun u _ ↦ isDomMonic_X_sub_C m u]
    simp_rw [domLeadingExp_X_sub_C]
    rw [Finset.sum_const]; ext j; simp [Finsupp.single_apply]
  have hsdiff_card : (S_m \ E_m).card = S_m.card - E_m.card :=
    Finset.card_sdiff_of_subset hES
  refine ⟨?_, h.totalDegree, ?_, ?_⟩
  · obtain ⟨δ₀, hδ₀⟩ := support_nonempty.mpr hh0
    obtain ⟨δ, -, hδmax⟩ := Set.Finite.exists_le_maximal h.support.finite_toSet hδ₀
    have hmem_f : δ + domLeadingExp p_m ∈ f.support := by
      rw [hf_eq, mem_support_iff, hpm_dom.coeff_mul_add_domLeadingExp hδmax]
      exact mem_support_iff.mp hδmax.prop
    have hle_β := hsupp _ hmem_f m
    rw [Finsupp.add_apply, hpm_lead, Finsupp.single_eq_same, hsdiff_card] at hle_β
    omega
  · have hord := hpm_dom.orderDeg_mul (f := h)
    rwa [← hf_eq, orderDeg_eq_coe hf0, orderDeg_eq_coe hh0, hpm_dom.orderDeg_eq,
      hpm_lead, Finsupp.sum_single_index (by simp), hsdiff_card,
      ← Nat.cast_add, Nat.cast_inj] at hord
  · have hpm_subst : coordSubst m b p_m = C (∏ u ∈ S_m \ E_m, (b - u)) := by
      simp only [p_m, coordSubst, map_prod, map_sub, aeval_X, ↓reduceIte, aeval_C,
        algebraMap_eq]
    rw [hf_eq, map_mul, hpm_subst]
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, add_zero]; exact totalDegree_coordSubst_le m b h)

private lemma ncard_grid_nonzero_eq [DecidableEq R] (S : Fin n → Finset R)
    (f : MvPolynomial (Fin n) R) :
    ({v : Fin n → R | (∀ i, v i ∈ S i) ∧ f.eval v ≠ 0}).ncard =
      ((Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0).card := by
  rw [← Set.ncard_coe_finset ((Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0)]
  congr 1; ext v; simp [Fintype.mem_piFinset]

private lemma generalized_alon_furedi_neZero [NeZero n] [DecidableEq R]
    (S : Fin n → Finset R) (hSne : ∀ k, (S k).Nonempty)
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (β : Fin n →₀ ℕ)
    (hβ : ∀ k, β k ≤ (S k).card - 1) {f : MvPolynomial (Fin n) R} (hf0 : f ≠ 0)
    (hsupp : ∀ α ∈ f.support, α ≤ β) :
    ∃ μ : Fin n →₀ ℕ,
      (∀ k : Fin n, (S k).card - β k ≤ μ k ∧ μ k ≤ (S k).card) ∧
        (∑ k : Fin n, μ k) = (∑ k : Fin n, (S k).card) - f.totalDegree ∧
        (∏ k : Fin n, μ k) ≤ ((Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0).card := by
  classical
  generalize hBsum : (∑ k, β k) = B
  induction B using Nat.strong_induction_on generalizing β f with
  | ind B ih =>
    obtain ⟨α_wit, hα_wit⟩ := support_nonempty.mpr hf0
    have : Nontrivial R := ⟨⟨f.coeff α_wit, 0, mem_support_iff.mp hα_wit⟩⟩
    let Q := (Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0
    let E : Fin n → Finset R := fun k ↦ Q.image fun v ↦ v k
    obtain ⟨hES, hQne, hdvd_prod⟩ :=
      nonempty_and_prod_sdiff_dvd_of_support_le S hSne hSD hβ hf0 hsupp
    by_cases hB0 : B = 0
    · have hβ0 : ∀ k : Fin n, β k = 0 := fun k ↦
        Finset.sum_eq_zero_iff.mp (hBsum.trans hB0) k (Finset.mem_univ k)
      have hf_eq_C : f = C (f.coeff 0) := eq_C_coeff_zero_of_support_eq_zero fun α hα ↦
        Finsupp.ext fun k ↦ Nat.eq_zero_of_le_zero ((hsupp α hα k).trans_eq (hβ0 k))
      have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf0 (by rw [hf_eq_C, hc, map_zero])
      have hQ_all : Q = Fintype.piFinset S :=
        Finset.filter_true_of_mem fun v _ ↦ by rw [hf_eq_C, eval_C]; exact hc0
      refine ⟨Finsupp.equivFunOnFinite.symm fun k ↦ (S k).card,
        fun k ↦ by simp [hβ0 k], ?_, ?_⟩
      · rw [hf_eq_C, totalDegree_C, Nat.sub_zero]; rfl
      · change ∏ k, (S k).card ≤ Q.card; rw [hQ_all, Fintype.card_piFinset]
    · obtain ⟨m, hβm⟩ := exists_one_le_of_sum_ne_zero (hBsum.symm ▸ hB0)
      obtain ⟨b, hbE, heq_6_3⟩ := exists_fiber_card_mul_le hQne m
      have hbS : b ∈ S m := hES m hbE
      let Q_b := Q.filter fun v ↦ v m = b
      let g := coordSubst m b f
      let Q_g := (Fintype.piFinset S).filter fun v ↦ g.eval v ≠ 0
      have heq_6_4 : Q_g.card = (S m).card * Q_b.card :=
        card_nonzero_coordSubst_eq S f m hbS
      have hg0 : g ≠ 0 := by
        obtain ⟨w, hwQ, hwm⟩ := Finset.mem_image.mp hbE
        have hQb_pos : 0 < Q_b.card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwQ, hwm⟩⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.mp
          (heq_6_4.symm ▸ Nat.mul_pos (hSne m).card_pos hQb_pos)
        exact fun h0 ↦ (Finset.mem_filter.mp hv).2 (by simp [h0])
      let θ := truncCoord m β
      have hθ_sum_lt : (∑ k, θ k) < B := by
        rw [← hBsum]
        refine Finset.sum_lt_sum (fun k _ ↦ truncCoord_le m β k) ⟨m, Finset.mem_univ m, ?_⟩
        simp only [θ, truncCoord_apply, ↓reduceIte]; omega
      have hθ_bound : ∀ k, θ k ≤ (S k).card - 1 :=
        fun k ↦ (truncCoord_le m β k).trans (hβ k)
      have hg_supp : ∀ γ ∈ g.support, γ ≤ θ := fun γ hγ k ↦ by
        obtain ⟨α, hα, rfl⟩ := support_coordSubst_subset m b f hγ
        simp only [θ, truncCoord_apply]
        split_ifs with hkm
        · exact le_rfl
        · exact hsupp α hα k
      obtain ⟨ε, hε_b, hε_sum, hε_prod⟩ :=
        ih (∑ k, θ k) hθ_sum_lt θ hθ_bound hg0 hg_supp rfl
      have hεm : ε m = (S m).card := by
        have hm := hε_b m
        have hθm : θ m = 0 := by simp [θ]
        omega
      have hpm_dvd : (∏ u ∈ S m \ E m, (X m - C u : MvPolynomial (Fin n) R)) ∣ f :=
        dvd_trans (Finset.dvd_prod_of_mem
          (fun k ↦ ∏ u ∈ S k \ E k, (X k - C u : MvPolynomial (Fin n) R)) (Finset.mem_univ m))
          hdvd_prod
      obtain ⟨hsdiff_le_βm, hdeg_wit, hf_deg, hg_deg_le⟩ :=
        sdiff_prod_dvd_bounds (E_m := E m) (hES m) m b hf0 hsupp hpm_dvd
      change g.totalDegree ≤ hdeg_wit at hg_deg_le
      let lam : Fin n → ℕ := Function.update (ε : Fin n → ℕ) m (E m).card
      have hEm_le_Sm : (E m).card ≤ (S m).card := Finset.card_le_card (hES m)
      have hlam_iv : ∀ k : Fin n, (S k).card - β k ≤ lam k ∧ lam k ≤ (S k).card := fun k ↦ by
        by_cases hkm : k = m
        · subst hkm; simp only [lam, Function.update_self]; exact ⟨by omega, hEm_le_Sm⟩
        · have hk := hε_b k
          simpa [lam, θ, hkm] using hk
      have hf_deg_le_β : f.totalDegree ≤ ∑ k : Fin n, β k := by
        rw [totalDegree]
        refine Finset.sup_le fun α hα ↦ ?_
        rw [Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ fun _ _ ↦ rfl]
        exact Finset.sum_le_sum fun k _ ↦ hsupp α hα k
      have hβ_sum_le_S : ∑ k : Fin n, β k ≤ ∑ k : Fin n, (S k).card :=
        Finset.sum_le_sum fun k _ ↦ (hβ k).trans (Nat.sub_le _ _)
      have hlam_sum_eq :
          (∑ k : Fin n, lam k) + ((S m).card - (E m).card) = ∑ k : Fin n, ε k := by
        rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ m),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ ε k) (Finset.mem_univ m)]
        have herase : ∑ k ∈ Finset.univ.erase m, lam k = ∑ k ∈ Finset.univ.erase m, ε k :=
          Finset.sum_congr rfl fun k hk ↦
            Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
        simp only [lam, Function.update_self, herase, hεm]; omega
      have hlam_v : (∑ k : Fin n, (S k).card) - f.totalDegree ≤ ∑ k : Fin n, lam k := by
        have := hf_deg_le_β.trans hβ_sum_le_S; omega
      have hlam_vi : (∏ k : Fin n, lam k) ≤ Q.card := by
        let P_rest := ∏ k ∈ Finset.univ.erase m, ε k
        have hprod_ε : (∏ k : Fin n, ε k) = (S m).card * P_rest := by
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ε k) (Finset.mem_univ m), hεm]
        have hprod_lam : (∏ k : Fin n, lam k) = (E m).card * P_rest := by
          rw [← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ m)]
          exact congrArg₂ (· * ·) (Function.update_self m (E m).card (ε : Fin n → ℕ))
            (Finset.prod_congr rfl fun k hk ↦
              Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _)
        refine Nat.le_of_mul_le_mul_left ?_ (hSne m).card_pos
        calc
          (S m).card * (∏ k : Fin n, lam k)
              = (E m).card * ((S m).card * P_rest) := by rw [hprod_lam, Nat.mul_left_comm]
          _ = (E m).card * (∏ k : Fin n, ε k) := by rw [hprod_ε]
          _ ≤ (E m).card * Q_g.card := Nat.mul_le_mul_left _ hε_prod
          _ = (S m).card * ((E m).card * Q_b.card) := by rw [heq_6_4, Nat.mul_left_comm]
          _ ≤ (S m).card * Q.card := Nat.mul_le_mul_left _ heq_6_3
      have hlow_sum :
          ∑ k : Fin n, ((S k).card - β k) ≤ (∑ k : Fin n, (S k).card) - f.totalDegree := by
        have hadd_eq :
            (∑ k : Fin n, ((S k).card - β k)) + ∑ k : Fin n, β k = ∑ k : Fin n, (S k).card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦
            Nat.sub_add_cancel ((hβ k).trans (Nat.sub_le _ _))
        omega
      obtain ⟨μ₀, hμ₀_b, hμ₀_sum⟩ := exists_nat_tuple_sum_eq Finset.univ
        (fun k ↦ (S k).card - β k) lam (fun k _ ↦ (hlam_iv k).1) hlow_sum hlam_v
      refine ⟨Finsupp.equivFunOnFinite.symm μ₀, fun k ↦ ?_, hμ₀_sum,
        (Finset.prod_le_prod fun k hk ↦ (hμ₀_b k hk).2).trans hlam_vi⟩
      obtain ⟨hl, hr⟩ := hμ₀_b k (Finset.mem_univ k)
      exact ⟨hl, hr.trans (hlam_iv k).2⟩

/-- Generalized Alon–Füredi theorem over a commutative ring: for nonempty finite subsets `S k ⊆ R`
satisfying Condition `(D)`, `β k ≤ |S k| - 1`, and a nonzero polynomial `f` whose support is
componentwise bounded by `β`, there exists `μ : Fin n →₀ ℕ` with `|S k| - β k ≤ μ k ≤ |S k|`,
`∑ k, μ k = (∑ k, |S k|) - f.totalDegree`, and `∏ k, μ k` bounding the number of grid points in
`∏ i, S i` at which `f` does not vanish. -/
theorem generalized_alon_furedi (S : Fin n → Finset R) (hSne : ∀ k, (S k).Nonempty)
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (β : Fin n →₀ ℕ)
    (hβ : ∀ k, β k ≤ (S k).card - 1) {f : MvPolynomial (Fin n) R} (hf0 : f ≠ 0)
    (hsupp : ∀ α ∈ f.support, α ≤ β) :
    ∃ μ : Fin n →₀ ℕ,
      (∀ k : Fin n, (S k).card - β k ≤ μ k ∧ μ k ≤ (S k).card) ∧
        (∑ k : Fin n, μ k) = (∑ k : Fin n, (S k).card) - f.totalDegree ∧
        (∏ k : Fin n, μ k) ≤ ({v : Fin n → R | (∀ i, v i ∈ S i) ∧ f.eval v ≠ 0}).ncard := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hf_eq_C : f = C (f.coeff 0) :=
      eq_C_coeff_zero_of_support_eq_zero fun α _ ↦ Finsupp.ext fun i ↦ Fin.elim0 i
    have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf0 (by rw [hf_eq_C, hc, map_zero])
    refine ⟨0, fun k ↦ Fin.elim0 k, ?_, ?_⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, Nat.zero_sub]
    · have hv₀ : (Fin.elim0 : Fin 0 → R) ∈
          {v : Fin 0 → R | (∀ i, v i ∈ S i) ∧ f.eval v ≠ 0} :=
        ⟨fun i ↦ Fin.elim0 i, by rw [hf_eq_C, eval_C]; exact hc0⟩
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      exact Nat.succ_le_of_lt ((Set.ncard_pos).mpr ⟨Fin.elim0, hv₀⟩)
  · have : NeZero n := ⟨hn0⟩
    rw [ncard_grid_nonzero_eq]
    exact generalized_alon_furedi_neZero S hSne hSD β hβ hf0 hsupp

/-- `Finset.card` formulation of the generalized Alon–Füredi theorem over a commutative ring with
decidable equality. -/
theorem generalized_alon_furedi_finset [DecidableEq R] (S : Fin n → Finset R)
    (hSne : ∀ k, (S k).Nonempty) (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (β : Fin n →₀ ℕ)
    (hβ : ∀ k, β k ≤ (S k).card - 1) {f : MvPolynomial (Fin n) R} (hf0 : f ≠ 0)
    (hsupp : ∀ α ∈ f.support, α ≤ β) :
    ∃ μ : Fin n →₀ ℕ,
      (∀ k : Fin n, (S k).card - β k ≤ μ k ∧ μ k ≤ (S k).card) ∧
        (∑ k : Fin n, μ k) = (∑ k : Fin n, (S k).card) - f.totalDegree ∧
        (∏ k : Fin n, μ k) ≤ ((Fintype.piFinset S).filter fun v ↦ f.eval v ≠ 0).card := by
  simpa only [ncard_grid_nonzero_eq] using generalized_alon_furedi S hSne hSD β hβ hf0 hsupp

end GeneralizedAlonFuredi

end Papers.arxiv_2304_07701
