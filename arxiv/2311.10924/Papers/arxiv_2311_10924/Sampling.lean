module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import Papers.arxiv_2311_10924.Probability
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform `k`-Subset Sampling, Bernoulli Sampling, and Negative-Correlation Counterexample

Formalizes the two elementary edge-sampling primitives used throughout `arXiv:2311.10924` —
uniform fixed-size subset sampling without replacement (`uniformSubsetPMF`) and independent
Bernoulli subset sampling (`bernoulliSubsetPMF`) — proves that both satisfy two-sided negative
correlation, and constructs the concrete counterexample (`chernoff_one_sided_counterexample`)
refuting the literal one-sided statement of Lemma 4.4 (`chernoff`, `main.tex:528-533`).

## Main definitions

* `Papers.arxiv_2311_10924.uniformSubsetPMF`: uniform distribution over `k`-subsets of `U`.
* `Papers.arxiv_2311_10924.bernoulliSubsetPMF`: independent Bernoulli(`p`) subset of `U`.

## Main results

* `Papers.arxiv_2311_10924.uniformSubsetPMF_negativelyCorrelated`: two-sided negative
  correlation for uniform `k`-subset sampling without replacement.
* `Papers.arxiv_2311_10924.bernoulliSubsetPMF_negativelyCorrelated`: two-sided negative
  correlation for independent Bernoulli subset sampling.
* `Papers.arxiv_2311_10924.chernoff_one_sided_counterexample`: refutes the literal one-sided
  statement of Lemma 4.4 (`main.tex:528-533`).
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section UniformSubset

variable {α : Type*}

/-- Uniform distribution over `k`-element subsets of a finite set `U` (`k ≤ |U|`). -/
noncomputable def uniformSubsetPMF (U : Finset α) (k : ℕ) (hk : k ≤ U.card) : PMF (Finset α) :=
  uniformOfFinset (U.powersetCard k) (Finset.powersetCard_nonempty.2 hk)

/-- Point mass of `uniformSubsetPMF U k hk`: `1 / |U.powersetCard k|` for `k`-subsets of `U`,
and `0` otherwise. -/
theorem uniformSubsetPMF_apply [DecidableEq α] (U : Finset α) {k : ℕ} (hk : k ≤ U.card)
    (A : Finset α) :
    uniformSubsetPMF U k hk A =
      if A ∈ U.powersetCard k then ((U.powersetCard k).card : ℝ≥0∞)⁻¹ else 0 := by
  simp only [uniformSubsetPMF, uniformOfFinset_apply]
  split_ifs <;> rfl

/-- Support membership for `uniformSubsetPMF`. -/
theorem mem_support_uniformSubsetPMF {U : Finset α} {k : ℕ} (hk : k ≤ U.card) {A : Finset α} :
    A ∈ (uniformSubsetPMF U k hk).support ↔ A ⊆ U ∧ A.card = k := by
  simp only [uniformSubsetPMF, mem_support_uniformOfFinset_iff, Finset.mem_powersetCard]

/-- Exact count of `k`-element subsets of `U` containing a given subset `S ⊆ U`. -/
theorem card_powersetCard_superset [DecidableEq α] {U S : Finset α} (hSU : S ⊆ U) (k : ℕ) :
    ((U.powersetCard k).filter fun A ↦ S ⊆ A).card =
      if S.card ≤ k then (U.card - S.card).choose (k - S.card) else 0 := by
  split_ifs with hSk
  · have hbij : ((U.powersetCard k).filter fun A ↦ S ⊆ A).card =
        ((U \ S).powersetCard (k - S.card)).card := by
      refine Finset.card_bij (fun A _ ↦ A \ S) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.sdiff_subset_sdiff hA.1.1 (Finset.Subset.refl S), by
          rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]⟩
      · intro A₁ h₁ A₂ h₂ heq
        rw [Finset.mem_filter] at h₁ h₂
        rw [← Finset.sdiff_union_of_subset h₁.2, ← Finset.sdiff_union_of_subset h₂.2, heq]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        have hdisj : Disjoint B S := Finset.disjoint_of_subset_left hB.1 disjoint_sdiff_self_left
        refine ⟨B ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset (hB.1.trans Finset.sdiff_subset) hSU, ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hB.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hSU]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hSA
    rw [Finset.mem_powersetCard] at hA
    have := Finset.card_le_card hSA
    omega

/-- Probability that a uniform `k`-subset of `U` contains every element of `S ⊆ U`. -/
theorem uniformSubsetPMF_prob_superset {U S : Finset α} {k : ℕ} (hk : k ≤ U.card) (hSU : S ⊆ U) :
    ((uniformSubsetPMF U k hk).toOuterMeasure {A | S ⊆ A}).toReal =
      if S.card ≤ k then
        ((U.card - S.card).choose (k - S.card) : ℝ) / (U.card.choose k : ℝ)
      else 0 := by
  classical
  rw [uniformSubsetPMF, toOuterMeasure_uniformOfFinset_toReal]
  have hfilt : ((U.powersetCard k).filter (· ∈ {A : Finset α | S ⊆ A})).card =
      ((U.powersetCard k).filter fun A ↦ S ⊆ A).card := by
    congr 1
  rw [hfilt, card_powersetCard_superset hSU k, Finset.card_powersetCard]
  split_ifs with hSk
  · rfl
  · simp

/-- Marginal inclusion probability for a uniform `k`-subset of `U`: `Pr[e ∈ H] = k / |U|` for
`e ∈ U`. -/
theorem uniformSubsetPMF_prob_mem {U : Finset α} {k : ℕ} (hk : k ≤ U.card) {e : α} (he : e ∈ U) :
    ((uniformSubsetPMF U k hk).toOuterMeasure {A | e ∈ A}).toReal = (k : ℝ) / (U.card : ℝ) := by
  have hsub : {e} ⊆ U := Finset.singleton_subset_iff.2 he
  have hset : {A : Finset α | e ∈ A} = {A : Finset α | {e} ⊆ A} := by
    ext A; simp only [Set.mem_ofPred_eq, Finset.singleton_subset_iff]
  rw [hset, uniformSubsetPMF_prob_superset hk hsub, Finset.card_singleton]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rw [ite_eq_left (Nat.succ_le_of_lt hkpos)]
    have hUpos : 0 < U.card := Finset.card_pos.2 ⟨e, he⟩
    have hch : (U.card.choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
    have hU_ne : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hUpos.ne'
    rw [div_eq_div_iff hch hU_ne]
    have hnat : U.card * (U.card - 1).choose (k - 1) = k * U.card.choose k := by
      have h := Nat.add_one_mul_choose_eq (U.card - 1) (k - 1)
      have h1 : U.card - 1 + 1 = U.card := Nat.sub_add_cancel hUpos
      have h2 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
      rw [h1, h2] at h
      linarith
    have hcast : (U.card : ℝ) * ((U.card - 1).choose (k - 1) : ℝ) =
        (k : ℝ) * (U.card.choose k : ℝ) := by exact_mod_cast hnat
    linarith

/-- Ratio step for binomial coefficients:
`(N - s) choose (k - s) * N ≤ k * ((N - (s - 1)) choose (k - (s - 1)))` for `1 ≤ s ≤ k ≤ N`. -/
private theorem choose_step_le {N k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hkN : k ≤ N) :
    ((N - s).choose (k - s) : ℝ) * (N : ℝ) ≤
      (k : ℝ) * ((N - (s - 1)).choose (k - (s - 1)) : ℝ) := by
  have h1 : (N - (s - 1)) * (N - s).choose (k - s) =
      (k - (s - 1)) * (N - (s - 1)).choose (k - (s - 1)) := by
    have h := Nat.add_one_mul_choose_eq (N - s) (k - s)
    have ha : N - s + 1 = N - (s - 1) := by omega
    have hb : k - s + 1 = k - (s - 1) := by omega
    rw [ha, hb] at h
    linarith
  have h2 : (k - (s - 1)) * N ≤ k * (N - (s - 1)) := by
    have : (s - 1) * k ≤ (s - 1) * N := Nat.mul_le_mul_left _ hkN
    zify [show s - 1 ≤ k by omega, show s - 1 ≤ N by omega]
    nlinarith
  have hpos : 0 < N - (s - 1) := by omega
  have h3 : (N - (s - 1)) * ((N - s).choose (k - s) * N) ≤
      (N - (s - 1)) * (k * (N - (s - 1)).choose (k - (s - 1))) := by
    calc (N - (s - 1)) * ((N - s).choose (k - s) * N)
        = ((N - (s - 1)) * (N - s).choose (k - s)) * N := by ring
      _ = (k - (s - 1)) * (N - (s - 1)).choose (k - (s - 1)) * N := by rw [h1]
      _ = ((k - (s - 1)) * N) * (N - (s - 1)).choose (k - (s - 1)) := by ring
      _ ≤ (k * (N - (s - 1))) * (N - (s - 1)).choose (k - (s - 1)) :=
          Nat.mul_le_mul_right _ h2
      _ = (N - (s - 1)) * (k * (N - (s - 1)).choose (k - (s - 1))) := by ring
  exact_mod_cast Nat.le_of_mul_le_mul_left h3 hpos

/-- Uniform `k`-subset indicators on `U` are upper negatively correlated. -/
theorem uniformSubsetPMF_negativelyCorrelatedUpper [DecidableEq α] (U : Finset α) (k : ℕ)
    (hk : k ≤ U.card) :
    NegativelyCorrelatedUpper (uniformSubsetPMF U k hk) (fun e : U ↦ fun A ↦ decide (e.1 ∈ A)) := by
  intro S a ha
  set SU : Finset α := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSU : SU ⊆ U := by
    intro x hx
    rcases Finset.mem_map.1 hx with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hSU_card : SU.card = S.card := Finset.card_map _
  have hS_eq : {A : Finset α | ∀ i ∈ S, decide (i.1 ∈ A) = true} = {A | SU ⊆ A} := by
    ext A
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Finset.subset_iff, SU, Finset.mem_map,
      Function.Embedding.coeFn_mk, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  set SE : Finset α := (S.erase a).map ⟨Subtype.val, Subtype.val_injective⟩
  have hSE : SE ⊆ U := by
    intro x hx
    rcases Finset.mem_map.1 hx with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hSE_card : SE.card = S.card - 1 := by
    rw [Finset.card_map, Finset.card_erase_of_mem ha]
  have hE_eq : {A : Finset α | ∀ b ∈ S, b ≠ a → decide (b.1 ∈ A) = true} = {A | SE ⊆ A} := by
    ext A
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Finset.subset_iff, SE, Finset.mem_map,
      Finset.mem_erase, Function.Embedding.coeFn_mk]
    constructor
    · rintro hA x ⟨b, ⟨hba, hbS⟩, rfl⟩; exact hA b hbS hba
    · rintro hA b hbS hba; exact hA ⟨b, ⟨hba, hbS⟩, rfl⟩
  have ha_eq : {A : Finset α | decide (a.1 ∈ A) = true} = {A | a.1 ∈ A} := by
    ext A; simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
  rw [hS_eq, hE_eq, ha_eq, uniformSubsetPMF_prob_superset hk hSU,
    uniformSubsetPMF_prob_superset hk hSE, uniformSubsetPMF_prob_mem hk a.2, hSU_card, hSE_card]
  by_cases hSk : S.card ≤ k
  · have hS1k : S.card - 1 ≤ k := by omega
    rw [ite_eq_left hSk, ite_eq_left hS1k]
    have hch_pos : (0 : ℝ) < (U.card.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hk)
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨a.1, a.2⟩)
    rw [← mul_div_mul_comm, div_le_div_iff₀ hch_pos (mul_pos hU_pos hch_pos)]
    have hstep := choose_step_le (Finset.card_pos.2 ⟨a, ha⟩) hSk hk
    nlinarith
  · rw [ite_eq_right hSk]
    positivity

/-- Complement map `A ↦ U \ A` maps `uniformSubsetPMF U k` to `uniformSubsetPMF U (|U| - k)`. -/
theorem uniformSubsetPMF_map_sdiff [DecidableEq α] (U : Finset α) (k : ℕ) (hk : k ≤ U.card) :
    (uniformSubsetPMF U k hk).map (fun A ↦ U \ A) =
      uniformSubsetPMF U (U.card - k) (Nat.sub_le U.card k) := by
  ext B
  rw [PMF.map_apply]
  unfold uniformSubsetPMF
  by_cases hB : B ∈ U.powersetCard (U.card - k)
  · rw [Finset.mem_powersetCard] at hB
    have hUB : U \ B ∈ U.powersetCard k := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hB.1]; omega⟩
    rw [tsum_eq_single (U \ B)]
    · have hcard_eq : (U.powersetCard k).card = (U.powersetCard (U.card - k)).card := by
        rw [Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_symm hk]
      have hinv : U \ (U \ B) = B := Finset.sdiff_sdiff_eq_self hB.1
      simp only [hinv, ite_true, uniformOfFinset_apply, hUB,
        Finset.mem_powersetCard.2 hB, hcard_eq]
    · intro A hAne
      by_cases hA : A ∈ U.powersetCard k
      · have hne : B ≠ U \ A := by
          intro heq
          apply hAne
          rw [heq, Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hA).1]
        simp only [hne, ite_false]
      · simp only [uniformOfFinset_apply, ite_eq_right hA, ite_self]
  · rw [uniformOfFinset_apply, ite_eq_right hB]
    refine tsum_eq_zero_iff.2 fun A ↦ ?_
    by_cases hA : A ∈ U.powersetCard k
    · have hne : B ≠ U \ A := by
        intro heq
        apply hB
        rw [heq, Finset.mem_powersetCard]
        exact ⟨Finset.sdiff_subset, by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 hA).1,
            (Finset.mem_powersetCard.1 hA).2]⟩
      simp only [hne, ite_false]
    · simp only [uniformOfFinset_apply, ite_eq_right hA, ite_self]

/-- Uniform `k`-subset indicators on `U` are **two-sided negatively correlated**. -/
theorem uniformSubsetPMF_negativelyCorrelated [DecidableEq α] (U : Finset α) (k : ℕ)
    (hk : k ≤ U.card) :
    NegativelyCorrelated (uniformSubsetPMF U k hk) (fun e : U ↦ fun A ↦ decide (e.1 ∈ A)) := by
  refine ⟨uniformSubsetPMF_negativelyCorrelatedUpper U k hk, ?_⟩
  intro S a ha
  have hcompl := uniformSubsetPMF_negativelyCorrelatedUpper U (U.card - k) (Nat.sub_le U.card k)
    S a ha
  have hrewrite : ∀ (T : Finset U),
      ((uniformSubsetPMF U (U.card - k) (Nat.sub_le U.card k)).toOuterMeasure
        {B | ∀ i ∈ T, decide (i.1 ∈ B) = true}).toReal =
      ((uniformSubsetPMF U k hk).toOuterMeasure
        {A | ∀ i ∈ T, decide (i.1 ∈ A) = false}).toReal := by
    intro T
    rw [← uniformSubsetPMF_map_sdiff U k hk, PMF.toOuterMeasure_map_apply]
    congr 2
    ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_true_eq, decide_eq_false_iff_not,
      Finset.mem_sdiff]
    exact ⟨fun h i hi ↦ (h i hi).2, fun h i hi ↦ ⟨i.2, h i hi⟩⟩
  have h1 := hrewrite S
  have h2 := hrewrite (S.erase a)
  have h3 := hrewrite {a}
  simp only [Finset.mem_singleton, forall_eq] at h3
  have h2a : {B : Finset α | ∀ b ∈ S, b ≠ a → decide (b.1 ∈ B) = true} =
      {B | ∀ i ∈ S.erase a, decide (i.1 ∈ B) = true} := by
    ext B; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp]
    exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
  have hS_f : {A : Finset α | ∀ i ∈ S, (!(decide (i.1 ∈ A))) = true} =
      {A | ∀ i ∈ S, decide (i.1 ∈ A) = false} := by
    ext A; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
  have hE_f : {A : Finset α | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ A))) = true} =
      {A | ∀ i ∈ S.erase a, decide (i.1 ∈ A) = false} := by
    ext A; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp, Bool.not_eq_true']
    exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
  have ha_f : {A : Finset α | (!(decide (a.1 ∈ A))) = true} =
      {A | decide (a.1 ∈ A) = false} := by
    ext A; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
  rw [h2a] at hcompl
  change ((uniformSubsetPMF U k hk).toOuterMeasure
        {A | ∀ i ∈ S, (!(decide (i.1 ∈ A))) = true}).toReal ≤
      ((uniformSubsetPMF U k hk).toOuterMeasure {A | (!(decide (a.1 ∈ A))) = true}).toReal *
        ((uniformSubsetPMF U k hk).toOuterMeasure
          {A | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ A))) = true}).toReal
  rw [hS_f, hE_f, ha_f, ← h1, ← h2, ← h3]
  exact hcompl

end UniformSubset

section OneSidedCounterexample

/-- Concrete counterexample to the literal one-sided statement of **Lemma 4.4 (`chernoff`,
`main.tex:528-533`)**: with `n = 140`, `k = 28`, `r = 135/139`, mixing `∅` (weight `4/139`) with
a uniform `28`-subset of `Fin 140` (weight `135/139`) satisfies `NegativelyCorrelatedUpper` (the
exact one-sided condition of `main.tex:528`) for every subset `S` and `a ∈ S`, yet violates the
claimed two-sided Chernoff bound at `ε = 9/10`. -/
theorem chernoff_one_sided_counterexample :
    ∃ (μ : PMF (Finset (Fin 140))) (X : Fin 140 → Finset (Fin 140) → Bool) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      NegativelyCorrelatedUpper μ X ∧
      3 * Real.exp (-(ε ^ 2 * boolMean μ X / 3)) <
        (μ.toOuterMeasure {A | ε * boolMean μ X < |boolSum X A - boolMean μ X|}).toReal := by
  let r : I := ⟨(135 : ℝ) / 139, by norm_num, by norm_num⟩
  have hk : 28 ≤ (Finset.univ : Finset (Fin 140)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  let μ_unif : PMF (Finset (Fin 140)) := uniformSubsetPMF Finset.univ 28 hk
  let μ : PMF (Finset (Fin 140)) :=
    (coin r).bind fun b ↦ if b then μ_unif else PMF.pure ∅
  let X : Fin 140 → Finset (Fin 140) → Bool := fun i A ↦ decide (i ∈ A)
  refine ⟨μ, X, 9 / 10, by norm_num, by norm_num, ?_, ?_⟩
  · have hprob_nonempty : ∀ {S : Finset (Fin 140)}, S.Nonempty →
        (μ.toOuterMeasure {A | ∀ i ∈ S, X i A = true}).toReal =
          (r : ℝ) * (μ_unif.toOuterMeasure {A | S ⊆ A}).toReal := by
      intro S hSne
      rw [toOuterMeasure_bind_toReal]
      simp only [Fintype.sum_bool, coin_apply_toReal, ite_true, ite_false, Bool.false_eq_true]
      have hemp : ((PMF.pure (∅ : Finset (Fin 140))).toOuterMeasure
          {A | ∀ i ∈ S, X i A = true}).toReal = 0 := by
        obtain ⟨a, ha⟩ := hSne
        have hnot : (∅ : Finset (Fin 140)) ∉ {A | ∀ i ∈ S, X i A = true} := by
          intro h
          have := h a ha
          simp [X] at this
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, ENNReal.toReal_zero]
      have hset : {A : Finset (Fin 140) | ∀ i ∈ S, X i A = true} = {A | S ⊆ A} := by
        ext A; simp only [Set.mem_ofPred_eq, X, decide_eq_true_eq, Finset.subset_iff]
      rw [hemp, mul_zero, add_zero, hset]
    intro S a ha
    have hSne : S.Nonempty := ⟨a, ha⟩
    have hSa_prob : (μ.toOuterMeasure {A | X a A = true}).toReal = 27 / 139 := by
      have h1 : {A : Finset (Fin 140) | X a A = true} =
          {A | ∀ i ∈ ({a} : Finset _), X i A = true} := by
        ext A; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
      rw [h1, hprob_nonempty (Finset.singleton_nonempty a)]
      have h2 : {A : Finset (Fin 140) | {a} ⊆ A} = {A | a ∈ A} := by
        ext A; simp only [Set.mem_ofPred_eq, Finset.singleton_subset_iff]
      rw [h2, uniformSubsetPMF_prob_mem hk (Finset.mem_univ a)]
      norm_num [r]
    have hrest_eq : {A : Finset (Fin 140) | ∀ b ∈ S, b ≠ a → X b A = true} =
        {A | ∀ b ∈ S.erase a, X b A = true} := by
      ext A; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp]
      exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
    rw [hrest_eq]
    by_cases hE : (S.erase a).Nonempty
    · rw [hprob_nonempty hSne, hprob_nonempty hE, hSa_prob,
        uniformSubsetPMF_prob_superset hk (Finset.subset_univ S),
        uniformSubsetPMF_prob_superset hk (Finset.subset_univ (S.erase a))]
      have hcardE : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
      rw [hcardE, Finset.card_univ, Fintype.card_fin]
      by_cases hSk : S.card ≤ 28
      · have hS1k : S.card - 1 ≤ 28 := by omega
        have hSge2 : 2 ≤ S.card := by
          obtain ⟨b, hb⟩ := hE
          have hba : b ≠ a := (Finset.mem_erase.1 hb).1
          have hbS : b ∈ S := (Finset.mem_erase.1 hb).2
          have : ({a, b} : Finset (Fin 140)) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact ha
            · rwa [Finset.mem_singleton.1 hx]
          have hcard2 := Finset.card_le_card this
          rw [Finset.card_pair hba.symm] at hcard2
          exact hcard2
        rw [ite_eq_left hSk, ite_eq_left hS1k]
        have hch_pos : (0 : ℝ) < ((140 : ℕ).choose 28 : ℝ) :=
          Nat.cast_pos.2 (Nat.choose_pos (by omega))
        have hstep : ((140 - S.card).choose (28 - S.card) : ℝ) * 139 ≤
            27 * ((140 - (S.card - 1)).choose (28 - (S.card - 1)) : ℝ) := by
          have hrel : (140 - (S.card - 1)) * (140 - S.card).choose (28 - S.card) =
              (28 - (S.card - 1)) * (140 - (S.card - 1)).choose (28 - (S.card - 1)) := by
            have h := Nat.add_one_mul_choose_eq (140 - S.card) (28 - S.card)
            have ha1 : 140 - S.card + 1 = 140 - (S.card - 1) := by omega
            have hb1 : 28 - S.card + 1 = 28 - (S.card - 1) := by omega
            rw [ha1, hb1] at h
            linarith
          have hineq : (28 - (S.card - 1)) * 139 ≤ 27 * (140 - (S.card - 1)) := by omega
          have hpos : 0 < 140 - (S.card - 1) := by omega
          have hmul : (140 - (S.card - 1)) * ((140 - S.card).choose (28 - S.card) * 139) ≤
              (140 - (S.card - 1)) * (27 * (140 - (S.card - 1)).choose (28 - (S.card - 1))) := by
            calc (140 - (S.card - 1)) * ((140 - S.card).choose (28 - S.card) * 139)
                = ((140 - (S.card - 1)) * (140 - S.card).choose (28 - S.card)) * 139 := by ring
              _ = ((28 - (S.card - 1)) * 139) *
                    (140 - (S.card - 1)).choose (28 - (S.card - 1)) := by rw [hrel]; ring
              _ ≤ (27 * (140 - (S.card - 1))) *
                    (140 - (S.card - 1)).choose (28 - (S.card - 1)) := Nat.mul_le_mul_right _ hineq
              _ = (140 - (S.card - 1)) *
                    (27 * (140 - (S.card - 1)).choose (28 - (S.card - 1))) := by ring
          exact_mod_cast Nat.le_of_mul_le_mul_left hmul hpos
        have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := by norm_num [r]
        have hdiv : ((140 - S.card).choose (28 - S.card) : ℝ) / ((140 : ℕ).choose 28 : ℝ) ≤
            (27 / 139 : ℝ) * (((140 - (S.card - 1)).choose (28 - (S.card - 1)) : ℝ) /
              ((140 : ℕ).choose 28 : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hch_pos]
          linarith
        calc (r : ℝ) * (((140 - S.card).choose (28 - S.card) : ℝ) / ((140 : ℕ).choose 28 : ℝ))
            ≤ (r : ℝ) * ((27 / 139 : ℝ) *
                (((140 - (S.card - 1)).choose (28 - (S.card - 1)) : ℝ) /
                  ((140 : ℕ).choose 28 : ℝ))) := mul_le_mul_of_nonneg_left hdiv hr_nonneg
          _ = (27 / 139 : ℝ) * ((r : ℝ) *
                (((140 - (S.card - 1)).choose (28 - (S.card - 1)) : ℝ) /
                  ((140 : ℕ).choose 28 : ℝ))) := by ring
      · rw [ite_eq_right hSk, mul_zero]
        positivity
    · have hEempty : S.erase a = ∅ := Finset.not_nonempty_iff_eq_empty.1 hE
      have hSeq : S = {a} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxa
          have : x ∈ S.erase a := Finset.mem_erase.2 ⟨hxa, hx⟩
          rw [hEempty] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact ha
      rw [hEempty, hSeq]
      have huniv : μ.toOuterMeasure
          {A : Finset (Fin 140) | ∀ b ∈ (∅ : Finset _), X b A = true} = 1 := by
        simp only [Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true,
          PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe]
      rw [huniv, ENNReal.toReal_one, mul_one]
      have hset : {A : Finset (Fin 140) | ∀ i ∈ ({a} : Finset _), X i A = true} =
          {A | X a A = true} := by
        ext A; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
      rw [hset]
  · have hmean : boolMean μ X = 3780 / 139 := by
      rw [boolMean_eq_sum_prob]
      have hterm : ∀ i : Fin 140, (μ.toOuterMeasure {A | X i A = true}).toReal = 27 / 139 := by
        intro i
        rw [toOuterMeasure_bind_toReal]
        simp only [Fintype.sum_bool, coin_apply_toReal, ite_true, ite_false, Bool.false_eq_true]
        have hemp : ((PMF.pure (∅ : Finset (Fin 140))).toOuterMeasure
            {A | X i A = true}).toReal = 0 := by
          have hnot : (∅ : Finset (Fin 140)) ∉ {A | X i A = true} := by simp [X]
          rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, ENNReal.toReal_zero]
        have hset : {A : Finset (Fin 140) | X i A = true} = {A | i ∈ A} := by
          ext A; simp only [Set.mem_ofPred_eq, X, decide_eq_true_eq]
        rw [hemp, mul_zero, add_zero, hset, uniformSubsetPMF_prob_mem hk (Finset.mem_univ i)]
        norm_num [r]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hmean]
    have hexp_le : 3 * Real.exp (-((9 / 10 : ℝ) ^ 2 * (3780 / 139 : ℝ) / 3)) ≤ 3 / 128 := by
      have h7 : -((9 / 10 : ℝ) ^ 2 * (3780 / 139 : ℝ) / 3) ≤ -(7 : ℕ) := by norm_num
      have hpow := Real.exp_le_half_pow 7 h7
      linarith [show (3 : ℝ) * (1 / 2 : ℝ) ^ 7 = 3 / 128 by norm_num]
    have htail_ge : (4 / 139 : ℝ) ≤
        (μ.toOuterMeasure
          {A | (9 / 10 : ℝ) * (3780 / 139) < |boolSum X A - 3780 / 139|}).toReal := by
      have hmem : (∅ : Finset (Fin 140)) ∈
          {A | (9 / 10 : ℝ) * (3780 / 139) < |boolSum X A - 3780 / 139|} := by
        simp only [Set.mem_ofPred_eq, boolSum_eq_sum, X, Finset.notMem_empty, decide_false,
          Bool.false_eq_true, ite_false, Finset.sum_const_zero]
        norm_num
      have hsub : {(∅ : Finset (Fin 140))} ⊆
          {A | (9 / 10 : ℝ) * (3780 / 139) < |boolSum X A - 3780 / 139|} :=
        Set.singleton_subset_iff.2 hmem
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
      have hsing : (μ.toOuterMeasure {(∅ : Finset (Fin 140))}).toReal = 4 / 139 := by
        rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply]
        rw [tsum_eq_sum (s := Finset.univ)]
        · simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true,
            PMF.pure_apply_self, mul_one]
          have h0 : μ_unif ∅ = 0 := by
            rw [PMF.apply_eq_zero_iff, mem_support_uniformSubsetPMF]
            simp
          rw [h0, mul_zero, zero_add, coin_apply_toReal]
          norm_num [r]
        · intro x hx; exact absurd (Finset.mem_univ x) hx
      exact hsing.ge.trans hmono
    linarith

end OneSidedCounterexample

section BernoulliSubset

variable {α : Type*}

/-- Independent Bernoulli subset sampling on a finite set `U`: each `e ∈ U` is included
independently with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliSubsetPMF (U : Finset α) (p : I) : PMF (Finset α) :=
  (pi (fun _ : U ↦ coin p)).map fun f ↦
    (U.attach.filter fun x ↦ f x).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Every subset in the support of `bernoulliSubsetPMF U p` is a subset of `U`. -/
theorem subset_of_mem_support_bernoulliSubsetPMF {U : Finset α} {p : I} {H : Finset α}
    (hH : H ∈ (bernoulliSubsetPMF U p).support) : H ⊆ U := by
  rw [bernoulliSubsetPMF, PMF.mem_support_map_iff] at hH
  rcases hH with ⟨f, _, rfl⟩
  intro x hx
  rcases Finset.mem_map.1 hx with ⟨⟨y, hy⟩, _, rfl⟩
  exact hy

/-- Probability of any specific subset `K` under `bernoulliSubsetPMF U p`, in real units. -/
theorem bernoulliSubsetPMF_apply_toReal [DecidableEq α] (U : Finset α) (p : I) (K : Finset α) :
    (bernoulliSubsetPMF U p K).toReal =
      if K ⊆ U then (p : ℝ) ^ K.card * (1 - (p : ℝ)) ^ (U.card - K.card) else 0 := by
  classical
  unfold bernoulliSubsetPMF
  rw [PMF.map_apply]
  split_ifs with hKU
  · let f₀ : U → Bool := fun x ↦ decide (x.1 ∈ K)
    have hf₀_img :
        (U.attach.filter fun x ↦ f₀ x).map ⟨Subtype.val, Subtype.val_injective⟩ = K := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, f₀, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨y, _⟩, hyK, rfl⟩; exact hyK
      · intro hxK; exact ⟨⟨x, hKU hxK⟩, hxK, rfl⟩
    rw [tsum_eq_single f₀]
    · simp only [hf₀_img, ite_true, pi_apply, ENNReal.toReal_prod, coin_apply_toReal]
      have hcard1 : (Finset.univ.filter fun x : U ↦ f₀ x = true).card = K.card := by
        refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f₀, decide_eq_true_eq] at hx
          exact hx
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro y hy
          exact ⟨⟨y, hKU hy⟩, by simp [f₀, hy], rfl⟩
      have hcard0 : (Finset.univ.filter fun x : U ↦ ¬f₀ x = true).card = U.card - K.card := by
        have htot : (Finset.univ.filter fun x : U ↦ f₀ x = true).card +
            (Finset.univ.filter fun x : U ↦ ¬f₀ x = true).card = U.card := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
            (p := fun x : U ↦ f₀ x = true)
          simpa only [Finset.card_univ, Fintype.card_coe] using this
        omega
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : U ↦ f₀ x = true)]
      have hp1 : ∏ x ∈ Finset.univ.filter (fun x : U ↦ f₀ x = true),
          (if f₀ x = true then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ K.card := by
        have hcongr : ∏ x ∈ Finset.univ.filter (fun x : U ↦ f₀ x = true),
            (if f₀ x = true then (p : ℝ) else 1 - (p : ℝ)) =
            ∏ _x ∈ Finset.univ.filter (fun x : U ↦ f₀ x = true), (p : ℝ) :=
          Finset.prod_congr rfl fun x hx ↦ by rw [ite_eq_left (Finset.mem_filter.1 hx).2]
        rw [hcongr, Finset.prod_const, hcard1]
      have hp0 : ∏ x ∈ Finset.univ.filter (fun x : U ↦ ¬f₀ x = true),
          (if f₀ x = true then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (U.card - K.card) := by
        have hcongr : ∏ x ∈ Finset.univ.filter (fun x : U ↦ ¬f₀ x = true),
            (if f₀ x = true then (p : ℝ) else 1 - (p : ℝ)) =
            ∏ _x ∈ Finset.univ.filter (fun x : U ↦ ¬f₀ x = true), (1 - (p : ℝ)) :=
          Finset.prod_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.mem_filter.1 hx).2]
        rw [hcongr, Finset.prod_const, hcard0]
      rw [hp1, hp0]
    · intro f hf
      have hne : K ≠ (U.attach.filter fun x ↦ f x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro heq
        apply hf
        funext ⟨x, hx⟩
        have hmem : x ∈ K ↔ f ⟨x, hx⟩ = true := by
          rw [heq]
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨y, hy⟩, hfy, rfl⟩; exact hfy
          · intro hfx; exact ⟨⟨x, hx⟩, hfx, rfl⟩
        cases hfx : f ⟨x, hx⟩
        · symm
          simp only [f₀, decide_eq_false_iff_not]
          intro hxK; exact Bool.false_ne_true (hfx ▸ hmem.1 hxK)
        · symm
          simp only [f₀, decide_eq_true_eq]
          exact hmem.2 hfx
      simp only [hne, ite_false]
  · have h0 : (∑' f : U → Bool,
        if K = (U.attach.filter fun x ↦ f x).map ⟨Subtype.val, Subtype.val_injective⟩
        then pi (fun _ : U ↦ coin p) f else 0) = 0 := by
      refine tsum_eq_zero_iff.2 fun f ↦ ?_
      have hne : K ≠ (U.attach.filter fun x ↦ f x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro heq
        apply hKU
        rw [heq]
        intro x hx
        rcases Finset.mem_map.1 hx with ⟨⟨y, hy⟩, _, rfl⟩
        exact hy
      simp only [hne, ite_false]
    have h0' : (∑' f : U → Bool,
        if K = (U.attach.filter fun x ↦ f x).map ⟨Subtype.val, Subtype.val_injective⟩
        then pi (fun _ : U ↦ coin p) f else 0).toReal = 0 := by
      rw [h0, ENNReal.toReal_zero]
    rw [← h0']
    congr 1
    refine tsum_congr fun f ↦ ?_
    split_ifs <;> rfl

/-- Marginal inclusion probability for `bernoulliSubsetPMF U p`: `Pr[e ∈ H] = p` for `e ∈ U`. -/
theorem bernoulliSubsetPMF_prob_mem (U : Finset α) (p : I) {e : α} (he : e ∈ U) :
    ((bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H}).toReal = (p : ℝ) := by
  classical
  unfold bernoulliSubsetPMF
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun f : U → Bool ↦
      (U.attach.filter fun x ↦ f x).map ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹' {H | e ∈ H} =
      {f : U → Bool | f ⟨e, he⟩ = true} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_filter,
      Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩; exact hfy
    · intro hfe; exact ⟨⟨e, he⟩, hfe, rfl⟩
  rw [hpre, toOuterMeasure_toReal_eq_sum_ite]
  have hcongr : ∑ f : U → Bool, ((pi fun _ : U ↦ coin p) f).toReal *
      (if f ∈ {f : U → Bool | f ⟨e, he⟩ = true} then (1 : ℝ) else 0) =
      ∑ f : U → Bool, ((pi fun _ : U ↦ coin p) f).toReal *
        (if f ⟨e, he⟩ = true then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun f _ ↦ by simp only [Set.mem_ofPred_eq]
  rw [hcongr, sum_pi_mul_eval (fun _ : U ↦ coin p) ⟨e, he⟩
    (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)]
  simp [coin_apply_toReal]

/-- For independent Bernoulli subset sampling, `Pr[∀ i ∈ S, X_i = b] = ∏ i ∈ S, Pr[X_i = b]`. -/
theorem bernoulliSubsetPMF_prob_all [DecidableEq α] (U : Finset α) (p : I) (b : Bool)
    (S : Finset U) :
    ((bernoulliSubsetPMF U p).toOuterMeasure {H | ∀ x ∈ S, decide (x.1 ∈ H) = b}).toReal =
      (if b then (p : ℝ) else 1 - (p : ℝ)) ^ S.card := by
  classical
  unfold bernoulliSubsetPMF
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun f : U → Bool ↦
      (U.attach.filter fun x ↦ f x).map ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹'
        {H | ∀ x ∈ S, decide (x.1 ∈ H) = b} =
      {f : U → Bool | ∀ x ∈ S, f x = b} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
    have hmem : x.1 ∈ (U.attach.filter fun y ↦ f y).map ⟨Subtype.val, Subtype.val_injective⟩ ↔
        f x = true := by
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨y, hy⟩, hfy, hyx⟩
        have : (⟨y, hy⟩ : U) = x := Subtype.ext hyx
        rwa [← this]
      · intro hfx; exact ⟨x, hfx, rfl⟩
    have hdec : decide (x.1 ∈ (U.attach.filter fun y ↦ f y).map
        ⟨Subtype.val, Subtype.val_injective⟩) = f x := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact hmem
    rw [hdec]
  rw [hpre, toOuterMeasure_apply_toReal]
  have hprod : ∑ f : U → Bool,
      (if f ∈ {f : U → Bool | ∀ x ∈ S, f x = b} then (pi (fun _ : U ↦ coin p) f).toReal else 0) =
      ∏ x : U, ∑ v : Bool,
        (if x ∈ S → v = b then (coin p v).toReal else 0) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hf : ∀ x ∈ S, f x = b
    · rw [ite_eq_left hf, pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [ite_eq_left (fun hx ↦ hf x hx)]
    · rw [ite_eq_right hf]
      push Not at hf
      rcases hf with ⟨x, hxS, hfx⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [ite_eq_right (fun h ↦ hfx (h hxS))]
  trans (∏ x : U, ∑ v : Bool, if x ∈ S → v = b then (coin p v).toReal else 0)
  · rw [← hprod]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> rfl
  have hval : ∀ x : U, (∑ v : Bool, if x ∈ S → v = b then (coin p v).toReal else 0) =
      if x ∈ S then (if b then (p : ℝ) else 1 - (p : ℝ)) else 1 := by
    intro x
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      simp only [hx, true_implies, Fintype.sum_bool, coin_apply_toReal]
      cases b <;> simp
    · rw [ite_eq_right hx]
      simp only [hx, false_implies, ite_true, Fintype.sum_bool, coin_apply_toReal,
        Bool.false_eq_true, ite_false]
      ring
  simp_rw [hval]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Independent Bernoulli subset indicators are two-sided negatively correlated (with equality). -/
theorem bernoulliSubsetPMF_negativelyCorrelated [DecidableEq α] (U : Finset α) (p : I) :
    NegativelyCorrelated (bernoulliSubsetPMF U p) (fun e : U ↦ fun H ↦ decide (e.1 ∈ H)) := by
  constructor
  · intro S a ha
    have hrest : {H : Finset α | ∀ b ∈ S, b ≠ a → decide (b.1 ∈ H) = true} =
        {H | ∀ b ∈ S.erase a, decide (b.1 ∈ H) = true} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp]
      exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
    have h1 := bernoulliSubsetPMF_prob_all U p true S
    have h2 := bernoulliSubsetPMF_prob_all U p true (S.erase a)
    have h3 := bernoulliSubsetPMF_prob_all U p true {a}
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, ite_true] at h3
    simp only [ite_true] at h1 h2
    rw [hrest, h1, h2, h3, Finset.card_erase_of_mem ha, ← pow_succ',
      Nat.sub_add_cancel (Finset.card_pos.2 ⟨a, ha⟩)]
  · intro S a ha
    have hconv : {H : Finset α | ∀ x ∈ S, (!(decide (x.1 ∈ H))) = true} =
        {H | ∀ x ∈ S, decide (x.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
    have hrest : {H : Finset α | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ H))) = true} =
        {H | ∀ b ∈ S.erase a, decide (b.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp, Bool.not_eq_true']
      exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
    have hconv1 : {H : Finset α | (!(decide (a.1 ∈ H))) = true} =
        {H | ∀ x ∈ ({a} : Finset U), decide (x.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Bool.not_eq_true']
    change ((bernoulliSubsetPMF U p).toOuterMeasure
        {H | ∀ x ∈ S, (!(decide (x.1 ∈ H))) = true}).toReal ≤
      ((bernoulliSubsetPMF U p).toOuterMeasure {H | (!(decide (a.1 ∈ H))) = true}).toReal *
        ((bernoulliSubsetPMF U p).toOuterMeasure
          {H | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ H))) = true}).toReal
    rw [hconv, hrest, hconv1,
      bernoulliSubsetPMF_prob_all U p false S,
      bernoulliSubsetPMF_prob_all U p false (S.erase a),
      bernoulliSubsetPMF_prob_all U p false {a}]
    simp only [Bool.false_eq_true, ite_false, Finset.card_singleton, pow_one,
      Finset.card_erase_of_mem ha]
    rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.2 ⟨a, ha⟩)]

end BernoulliSubset

end Papers.arxiv_2311_10924

end
