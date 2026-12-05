module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Justo Puerto, Antonio M.
   Rodríguez-Chía, Francisco Temprano, "A Mathematical Programming approach to Overlapping
   community detection by cluster's Shapley value", arXiv:2301.10580,
   https://arxiv.org/abs/2301.10580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10580.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Configuration Model Probabilities and Expected Topological Weights

This module formalizes Section 2.1 of Benati, Puerto, Rodríguez-Chía, and Temprano
(`arXiv:2301.10580`) under standard Lean axioms, establishing the exact inclusion-exclusion
formulas for adjacency, common-neighbor, and triangle probabilities in the finite configuration
model (`Proposition 1`) and the closed-form expected Jonnalagadda--Kuppusamy edge weights
(`Theorem 1`), together with concrete non-vacuity evaluations.

## Main declarations

- `Papers.arxiv_2301_10580.configExpectation_indicator`,
  `Papers.arxiv_2301_10580.configExpectation_add`,
  `Papers.arxiv_2301_10580.configExpectation_sub`,
  `Papers.arxiv_2301_10580.configExpectation_const_mul`,
  `Papers.arxiv_2301_10580.configExpectation_sum`:
  linearity and indicator-probability identities for uniform expectations over `Configuration k`.
- `Papers.arxiv_2301_10580.configProb_stubIndicator_eq`,
  `Papers.arxiv_2301_10580.expected_edgeCount_eq`:
  exact stub-pairing probability `(2m - 1)⁻¹` and expected multi-edge count `k_i k_j / (2m - 1)`.
- `Papers.arxiv_2301_10580.configProb_adj_eq_pAdjacency`,
  `Papers.arxiv_2301_10580.configProb_commonNeighbour_eq_pCommonNeighbour`,
  `Papers.arxiv_2301_10580.configProb_triangle_eq_pTriangle`:
  Proposition 1 closed-form adjacency, common-neighbor, and triangle probabilities.
- `Papers.arxiv_2301_10580.expectedConfigWeight_eq_of_deg_one`,
  `Papers.arxiv_2301_10580.expectedConfigWeight_eq_of_one_lt_deg`,
  `Papers.arxiv_2301_10580.expectedConfigWeight_simpleGraph_eq_of_deg_one`,
  `Papers.arxiv_2301_10580.expectedConfigWeight_simpleGraph_eq_of_one_lt_deg`:
  Theorem 1 exact expected configuration-model weights for degree sequences and simple graphs.
- `Papers.arxiv_2301_10580.triangle_configModel_example`,
  `Papers.arxiv_2301_10580.deg_one_configModel_example`:
  concrete non-vacuity evaluations for the 3-node degree-2 configuration model and a 4-node
  degree-1 model.

## Source correspondence

Corresponds to Section 2.1 (`templateArxiv.tex`, Proposition 1, Theorem 1, Equations (22)–(25),
and Equations (31)–(32)) of `arXiv:2301.10580`.
-/

namespace Papers.arxiv_2301_10580

open Finset
open scoped BigOperators Nat
open ProbabilityTheory.ConfigurationModel

public section

noncomputable section

/-! ### 1. Uniform Expectation API on `Configuration k` -/

/-- The expectation of a `{0, 1}`-valued indicator random variable equals the uniform
configuration-model probability of its defining event. -/
theorem configExpectation_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (P : Configuration k → Prop) [DecidablePred P] :
    configExpectation k (fun C ↦ if P C then (1 : ℝ) else 0) = configProb k P := by
  rw [configExpectation_def, configProb_def]
  simp [Finset.sum_boole]

/-- Additivity of uniform expectation on `Configuration k`. -/
theorem configExpectation_add {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (f g : Configuration k → ℝ) :
    configExpectation k (fun C ↦ f C + g C) =
      configExpectation k f + configExpectation k g := by
  rw [configExpectation_def, configExpectation_def, configExpectation_def,
    Finset.sum_add_distrib, add_div]

/-- Subtractivity of uniform expectation on `Configuration k`. -/
theorem configExpectation_sub {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (f g : Configuration k → ℝ) :
    configExpectation k (fun C ↦ f C - g C) =
      configExpectation k f - configExpectation k g := by
  rw [configExpectation_def, configExpectation_def, configExpectation_def,
    Finset.sum_sub_distrib, sub_div]

/-- Homogeneity of uniform expectation on `Configuration k`. -/
theorem configExpectation_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (c : ℝ) (f : Configuration k → ℝ) :
    configExpectation k (fun C ↦ c * f C) = c * configExpectation k f := by
  rw [configExpectation_def, configExpectation_def, ← Finset.mul_sum, mul_div_assoc]

/-- Finite-sum linearity of uniform expectation on `Configuration k`. -/
theorem configExpectation_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (s : Finset ι) (f : ι → Configuration k → ℝ) :
    configExpectation k (fun C ↦ ∑ x ∈ s, f x C) =
      ∑ x ∈ s, configExpectation k (f x) := by
  simp only [configExpectation_def]
  rw [Finset.sum_comm, Finset.sum_div]

/-- The expected value of the stub-pairing indicator `X_{l₁ l₂}` for distinct stubs `l₁ ≠ l₂`
equals `1 / (2m - 1)`. -/
theorem configProb_stubIndicator_eq {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {l₁ l₂ : Stub k} (hne : l₁ ≠ l₂) :
    configExpectation k (stubIndicator l₁ l₂) = 1 / (2 * (m : ℝ) - 1) := by
  have hfn : stubIndicator l₁ l₂ = fun C ↦ if C l₁ = l₂ then (1 : ℝ) else 0 := by
    funext C
    exact stubIndicator_def l₁ l₂ C
  rw [hfn, configExpectation_indicator, configProb_pair_eq hd hne]

/-- The expected number of stub-pair edges between distinct vertices `i ≠ j` in the configuration
model equals `k_i k_j / (2m - 1)`. -/
theorem expected_edgeCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j : V} (hij : i ≠ j) :
    configExpectation k
        (fun C ↦ ∑ s₁ : Fin (k i), ∑ s₂ : Fin (k j), stubIndicator ⟨i, s₁⟩ ⟨j, s₂⟩ C) =
      (k i : ℝ) * (k j : ℝ) / (2 * (m : ℝ) - 1) := by
  rw [configExpectation_sum]
  have hinner : ∀ s₁ : Fin (k i),
      configExpectation k (fun C ↦ ∑ s₂ : Fin (k j), stubIndicator ⟨i, s₁⟩ ⟨j, s₂⟩ C) =
        (k j : ℝ) / (2 * (m : ℝ) - 1) := by
    intro s₁
    rw [configExpectation_sum]
    have hterm : ∀ s₂ : Fin (k j),
        configExpectation k (stubIndicator ⟨i, s₁⟩ ⟨j, s₂⟩) = 1 / (2 * (m : ℝ) - 1) := by
      intro s₂
      apply configProb_stubIndicator_eq hd
      intro h
      exact hij (congrArg Sigma.fst h)
    simp [hterm, div_eq_mul_inv]
  simp [hinner, div_eq_mul_inv, mul_assoc]

/-! ### 2. Inclusion-Exclusion Engine on Fixed-Point-Free Involutions -/

/-- Event that a fixed-point-free involution `σ` pairs at least one element of `A` with an element
of `B`. -/
private def connects {α : Type*} (A B : Finset α) (σ : FixedPointFreeInvolution α) : Prop :=
  ∃ a ∈ A, σ a ∈ B

private instance instDecidableConnects {α : Type*} [DecidableEq α]
    (A B : Finset α) (σ : FixedPointFreeInvolution α) : Decidable (connects A B σ) :=
  inferInstanceAs (Decidable (∃ a ∈ A, σ a ∈ B))

/-- A finite set of pairs `S ⊆ α × α` is a partial bijection if both coordinate projections are
injective on `S`. -/
private def isPartialBijection {α : Type*} (S : Finset (α × α)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p = q) ∧ (p.2 = q.2 → p = q)

private instance instDecidableIsPartialBijection {α : Type*} [DecidableEq α]
    (S : Finset (α × α)) : Decidable (isPartialBijection S) :=
  inferInstanceAs (Decidable (∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p = q) ∧ (p.2 = q.2 → p = q)))

/-- Number of `t`-element partial bijections between `A` and `B`:
`\binom{|A|}{t} \binom{|B|}{t} t!`. -/
private theorem card_partialBijections {α : Type*} [DecidableEq α]
    (t : ℕ) (A B : Finset α) :
    #(((A ×ˢ B).powersetCard t).filter isPartialBijection) =
      A.card.choose t * B.card.choose t * t.factorial := by
  induction t generalizing A B with
  | zero =>
    have hset : ((A ×ˢ B).powersetCard 0).filter isPartialBijection = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, rfl⟩, _⟩
        rfl
      · rintro rfl
        exact ⟨⟨Finset.empty_subset _, rfl⟩, fun p hp ↦ False.elim (Finset.notMem_empty p hp)⟩
    rw [hset]
    simp
  | succ t ih =>
    by_cases hA : A = ∅
    · subst hA
      have hset : (((∅ : Finset α) ×ˢ B).powersetCard (t + 1)).filter isPartialBijection = ∅ := by
        ext S
        simp only [Finset.empty_product, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨rfl, hcard⟩ _
        simp at hcard
      rw [hset]
      simp
    · by_cases hB : B = ∅
      · subst hB
        have hset :
            ((A ×ˢ (∅ : Finset α)).powersetCard (t + 1)).filter isPartialBijection = ∅ := by
          ext S
          simp only [Finset.product_empty, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨rfl, hcard⟩ _
          simp at hcard
        rw [hset]
        simp
      · set P := ((A ×ˢ B).powersetCard (t + 1)).filter isPartialBijection
        have hdouble :
            (t + 1) * #P = ∑ p ∈ A ×ˢ B, #(P.filter (fun S ↦ p ∈ S)) := by
          calc
            (t + 1) * #P = ∑ S ∈ P, #S := by
              rw [Finset.sum_const_nat (fun S hS ↦ by
                have hS' := (Finset.mem_filter.mp hS).1
                exact (Finset.mem_powersetCard.mp hS').2), mul_comm]
            _ = ∑ S ∈ P, ∑ p ∈ A ×ˢ B, if p ∈ S then 1 else 0 := by
              refine Finset.sum_congr rfl fun S hS ↦ ?_
              have hsub : S ⊆ A ×ˢ B := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr hsub]
            _ = ∑ p ∈ A ×ˢ B, ∑ S ∈ P, if p ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ p ∈ A ×ˢ B, #(P.filter (fun S ↦ p ∈ S)) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.card_filter]
        have hfiber : ∀ p ∈ A ×ˢ B,
            #(P.filter (fun S ↦ p ∈ S)) =
              #((((A.erase p.1) ×ˢ (B.erase p.2)).powersetCard t).filter isPartialBijection) := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          refine Finset.card_bij (fun S _ ↦ S.erase p) ?_ ?_ ?_
          · intro S hS
            obtain ⟨hSP, hpS⟩ := Finset.mem_filter.mp hS
            obtain ⟨hScard, hSpb⟩ := Finset.mem_filter.mp hSP
            obtain ⟨hSsub, hSlen⟩ := Finset.mem_powersetCard.mp hScard
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
            · intro q hq
              obtain ⟨hqne, hqS⟩ := Finset.mem_erase.mp hq
              obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (hSsub hqS)
              refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, hq1⟩,
                Finset.mem_erase.mpr ⟨?_, hq2⟩⟩
              · intro heq; exact hqne ((hSpb q hqS p hpS).1 heq)
              · intro heq; exact hqne ((hSpb q hqS p hpS).2 heq)
            · rw [Finset.card_erase_of_mem hpS, hSlen]; omega
            · intro q₁ hq₁ q₂ hq₂
              exact hSpb q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂)
          · intro S₁ hS₁ S₂ hS₂ hEq
            have hp₁ : p ∈ S₁ := (Finset.mem_filter.mp hS₁).2
            have hp₂ : p ∈ S₂ := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, hEq]
          · intro T hT
            obtain ⟨hTcard, hTpb⟩ := Finset.mem_filter.mp hT
            obtain ⟨hTsub, hTlen⟩ := Finset.mem_powersetCard.mp hTcard
            have hpnot : p ∉ T := by
              intro hpT
              have := (Finset.mem_product.mp (hTsub hpT)).1
              exact (Finset.mem_erase.mp this).1 rfl
            refine ⟨insert p T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, Finset.mem_insert_self p T⟩,
              Finset.erase_insert hpnot⟩
            · intro q hq
              rcases Finset.mem_insert.mp hq with rfl | hqT
              · exact hp
              · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (hTsub hqT)
                exact Finset.mem_product.mpr
                  ⟨Finset.mem_of_mem_erase hq1, Finset.mem_of_mem_erase hq2⟩
            · rw [Finset.card_insert_of_notMem hpnot, hTlen]
            · intro q₁ hq₁ q₂ hq₂
              rcases Finset.mem_insert.mp hq₁ with rfl | hq₁T <;>
                rcases Finset.mem_insert.mp hq₂ with rfl | hq₂T
              · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
              · obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hTsub hq₂T)
                exact ⟨fun heq ↦ absurd heq.symm (Finset.mem_erase.mp h1).1,
                  fun heq ↦ absurd heq.symm (Finset.mem_erase.mp h2).1⟩
              · obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hTsub hq₁T)
                exact ⟨fun heq ↦ absurd heq (Finset.mem_erase.mp h1).1,
                  fun heq ↦ absurd heq (Finset.mem_erase.mp h2).1⟩
              · exact hTpb q₁ hq₁T q₂ hq₂T
        have hApos : 1 ≤ A.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
        have hBpos : 1 ≤ B.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.card ≠ 0)
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B.card ≠ 0)
        have hsum :
            (t + 1) * #P =
              (a + 1) * (b + 1) * (a.choose t * b.choose t * t.factorial) := by
          rw [hdouble]
          have hterm : ∀ p ∈ A ×ˢ B,
              #(P.filter (fun S ↦ p ∈ S)) = a.choose t * b.choose t * t.factorial := by
            intro p hp
            rw [hfiber p hp, ih (A.erase p.1) (B.erase p.2)]
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
            rw [Finset.card_erase_of_mem hp1, Finset.card_erase_of_mem hp2, ha, hb]
            simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, ha, hb,
            smul_eq_mul]
        have hchA : (a + 1) * a.choose t = (t + 1) * (a + 1).choose (t + 1) := by
          rw [Nat.add_one_mul_choose_eq a t, mul_comm]
        have hchB : (b + 1) * b.choose t = (t + 1) * (b + 1).choose (t + 1) := by
          rw [Nat.add_one_mul_choose_eq b t, mul_comm]
        have hmul :
            (t + 1) * #P =
              (t + 1) * ((a + 1).choose (t + 1) * (b + 1).choose (t + 1) * (t + 1).factorial) := by
          calc
            (t + 1) * #P =
                ((a + 1) * a.choose t) * ((b + 1) * b.choose t) * t.factorial := by
              rw [hsum]; ring
            _ = ((t + 1) * (a + 1).choose (t + 1)) * ((t + 1) * (b + 1).choose (t + 1)) *
                  t.factorial := by rw [hchA, hchB]
            _ = (t + 1) * ((a + 1).choose (t + 1) * (b + 1).choose (t + 1) *
                  ((t + 1) * t.factorial)) := by ring
            _ = (t + 1) * ((a + 1).choose (t + 1) * (b + 1).choose (t + 1) *
                  (t + 1).factorial) := by rw [Nat.factorial_succ]
        rw [ha, hb]
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos t) hmul

/-- General inclusion-exclusion count for the joint event `E σ ∧ connects A B σ` when the number of
involutions satisfying `E` and extending any size-`t` partial bijection `S ⊆ A ×ˢ B` depends only
on `t`. -/
private theorem card_filter_and_connects {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (E : FixedPointFreeInvolution α → Prop) [DecidablePred E]
    (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 1 (min A.card B.card),
      ∀ S ∈ ((A ×ˢ B).powersetCard t).filter isPartialBijection,
        (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
            E σ ∧ ∀ p ∈ S, σ p.1 = p.2) : ℝ) = c t) :
    (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦ E σ ∧ connects A B σ) : ℝ) =
      ∑ t ∈ Finset.Icc 1 (min A.card B.card),
        (-1 : ℝ) ^ (t + 1) * c t *
          (A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ) := by
  classical
  let Ev : α × α → Finset (FixedPointFreeInvolution α) :=
    fun p ↦ Finset.univ.filter (fun σ ↦ E σ ∧ σ p.1 = p.2)
  have hunion :
      Finset.univ.filter (fun σ : FixedPointFreeInvolution α ↦ E σ ∧ connects A B σ) =
        (A ×ˢ B).biUnion Ev := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Ev,
      Finset.mem_product]
    simp only [connects]
    constructor
    · rintro ⟨hE, a, ha, hσa⟩
      exact ⟨(a, σ a), ⟨ha, hσa⟩, hE, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hE, hσa⟩
      exact ⟨hE, a, ha, hσa ▸ hb⟩
  have hieInt :
      (#((A ×ˢ B).biUnion Ev) : ℤ) =
        ∑ S ∈ (A ×ˢ B).powerset.filter (·.Nonempty),
          (-1 : ℤ) ^ (#S + 1) *
            (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
                E σ ∧ ∀ p ∈ S, σ p.1 = p.2) : ℤ) := by
    have h0 := Finset.inclusion_exclusion_card_biUnion (A ×ˢ B) Ev
    rw [h0, ← Finset.sum_attach ((A ×ˢ B).powerset.filter (·.Nonempty))]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 3
    ext σ
    have hne : S.1.Nonempty := (Finset.mem_filter.mp S.2).2
    simp only [Finset.mem_inf' hne, Finset.mem_filter, Finset.mem_univ, true_and, Ev]
    constructor
    · intro h
      obtain ⟨p₀, hp₀⟩ := hne
      exact ⟨(h p₀ hp₀).1, fun p hp ↦ (h p hp).2⟩
    · rintro ⟨hE, hall⟩ p hp
      exact ⟨hE, hall p hp⟩
  have hie :
      (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦ E σ ∧ connects A B σ) : ℝ) =
        ∑ S ∈ (A ×ˢ B).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (#S + 1) *
            (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
                E σ ∧ ∀ p ∈ S, σ p.1 = p.2) : ℝ) := by
    rw [hunion]
    have hcast := congrArg (Int.cast : ℤ → ℝ) hieInt
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hcast
  rw [hie]
  have hzero : ∀ S ∈ (A ×ˢ B).powerset.filter (·.Nonempty),
      ¬ isPartialBijection S →
        #(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
            E σ ∧ ∀ p ∈ S, σ p.1 = p.2) = 0 := by
    intro S _ hnpb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨_, hall⟩
    apply hnpb
    intro p hp q hq
    refine ⟨fun h1 ↦ Prod.ext h1 ?_, fun h2 ↦ Prod.ext ?_ h2⟩
    · rw [← hall p hp, ← hall q hq, h1]
    · exact σ.injective ((hall p hp).trans (h2.trans (hall q hq).symm))
  have hsub_pb :
      ∑ S ∈ (A ×ˢ B).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (#S + 1) *
            (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
                E σ ∧ ∀ p ∈ S, σ p.1 = p.2) : ℝ) =
        ∑ S ∈ ((A ×ˢ B).powerset.filter (·.Nonempty)).filter isPartialBijection,
          (-1 : ℝ) ^ (#S + 1) *
            (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
                E σ ∧ ∀ p ∈ S, σ p.1 = p.2) : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot ↦ ?_
    have hnpb : ¬ isPartialBijection S := fun hpb ↦ hnot (Finset.mem_filter.mpr ⟨hS, hpb⟩)
    rw [hzero S hS hnpb]
    simp
  rw [hsub_pb]
  have hcard_le : ∀ S ∈ ((A ×ˢ B).powerset.filter (·.Nonempty)).filter isPartialBijection,
      #S ∈ Finset.Icc 1 (min A.card B.card) := by
    intro S hS
    obtain ⟨hSne, hpb⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSpow, hne⟩ := Finset.mem_filter.mp hSne
    have hSsub : S ⊆ A ×ˢ B := Finset.mem_powerset.mp hSpow
    have h1 : 1 ≤ #S := Finset.one_le_card.mpr hne
    have hleA : #S ≤ A.card := by
      have hinj : Set.InjOn Prod.fst (S : Set (α × α)) := fun p hp q hq heq ↦
        (hpb p hp q hq).1 heq
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card fun a ha ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_product.mp (hSsub hp)).1
    have hleB : #S ≤ B.card := by
      have hinj : Set.InjOn Prod.snd (S : Set (α × α)) := fun p hp q hq heq ↦
        (hpb p hp q hq).2 heq
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card fun b hb ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_product.mp (hSsub hp)).2
    exact Finset.mem_Icc.mpr ⟨h1, le_min hleA hleB⟩
  rw [← Finset.sum_fiberwise_of_maps_to hcard_le]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hfib_eq :
      (((A ×ˢ B).powerset.filter (·.Nonempty)).filter isPartialBijection).filter (fun S ↦ #S = t) =
        ((A ×ˢ B).powersetCard t).filter isPartialBijection := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hsub, _⟩, hpb⟩, hlen⟩
      exact ⟨⟨hsub, hlen⟩, hpb⟩
    · rintro ⟨⟨hsub, hlen⟩, hpb⟩
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      exact ⟨⟨⟨hsub, Finset.card_pos.mp (by omega)⟩, hpb⟩, hlen⟩
  rw [hfib_eq]
  have hterm : ∀ S ∈ ((A ×ˢ B).powersetCard t).filter isPartialBijection,
      (-1 : ℝ) ^ (#S + 1) *
          (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
              E σ ∧ ∀ p ∈ S, σ p.1 = p.2) : ℝ) =
        (-1 : ℝ) ^ (t + 1) * c t := by
    intro S hS
    have hlen : #S = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rw [hlen, hc t ht S hS]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_partialBijections t A B]
  push_cast
  ring

/-- Equivalence between involutions extending a partial bijection `S ⊆ A ×ˢ B` (with `Disjoint A B`)
and fixed-point-free involutions on the complement of `S.image Prod.fst ∪ S.image Prod.snd`. -/
private def restrictPartialBijectionEquiv {α : Type*} [DecidableEq α]
    {A B : Finset α} (hAB : Disjoint A B)
    (S : Finset (α × α)) (hSsub : S ⊆ A ×ˢ B) (hSpb : isPartialBijection S) :
    {σ : FixedPointFreeInvolution α // ∀ p ∈ S, σ p.1 = p.2} ≃
      FixedPointFreeInvolution {x : α // x ∉ S.image Prod.fst ∧ x ∉ S.image Prod.snd} := by
  classical
  let S₁ := S.image Prod.fst
  let S₂ := S.image Prod.snd
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hx2
    have h1 : p.1 ∈ A := (Finset.mem_product.mp (hSsub hp)).1
    have h2 : q.2 ∈ B := (Finset.mem_product.mp (hSsub hq)).2
    exact Finset.disjoint_left.mp hAB h1 (hqp ▸ h2)
  refine
    { toFun := fun ⟨σ, hσ⟩ ↦
        FixedPointFreeInvolution.ofFun
          (fun x ↦ ⟨σ x.1, ⟨fun h1 ↦ by
              obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp h1
              have hx2 : x.1 = p.2 := by
                rw [← σ.apply_apply x.1, ← hp1, hσ p hp]
              exact x.2.2 (Finset.mem_image.mpr ⟨p, hp, hx2.symm⟩),
            fun h2 ↦ by
              obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp h2
              have hx1 : x.1 = p.1 := σ.injective (hp2.symm.trans (hσ p hp).symm)
              exact x.2.1 (Finset.mem_image.mpr ⟨p, hp, hx1.symm⟩)⟩⟩)
          (fun x ↦ Subtype.ext (σ.apply_apply x.1))
          (fun x h ↦ σ.apply_ne_self x.1 (congrArg Subtype.val h))
      invFun := fun τ ↦
        let g : α → α := fun a ↦
          if h1 : ∃ p ∈ S, p.1 = a then h1.choose.2
          else if h2 : ∃ p ∈ S, p.2 = a then h2.choose.1
          else (τ ⟨a, ⟨fun ha1 ↦ by
              obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp ha1
              exact h1 ⟨p, hp, hp1⟩,
            fun ha2 ↦ by
              obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp ha2
              exact h2 ⟨p, hp, hp2⟩⟩⟩).1
        have hg1 : ∀ p ∈ S, g p.1 = p.2 := by
          intro p hp
          have h1 : ∃ q ∈ S, q.1 = p.1 := ⟨p, hp, rfl⟩
          simp only [g, h1, ↓reduceDIte]
          obtain ⟨hqS, hq1⟩ := h1.choose_spec
          exact congrArg Prod.snd ((hSpb h1.choose hqS p hp).1 hq1)
        have hg2 : ∀ p ∈ S, g p.2 = p.1 := by
          intro p hp
          have h1 : ¬ ∃ q ∈ S, q.1 = p.2 := by
            rintro ⟨q, hqS, hq1⟩
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_image.mpr ⟨q, hqS, hq1⟩)
              (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
          have h2 : ∃ q ∈ S, q.2 = p.2 := ⟨p, hp, rfl⟩
          simp only [g, h1, h2, ↓reduceDIte]
          obtain ⟨hqS, hq2⟩ := h2.choose_spec
          exact congrArg Prod.fst ((hSpb h2.choose hqS p hp).2 hq2)
        have hg3 : ∀ a (ha : a ∉ S₁ ∧ a ∉ S₂), g a = (τ ⟨a, ha⟩).1 := by
          intro a ha
          have h1 : ¬ ∃ q ∈ S, q.1 = a := by
            rintro ⟨q, hqS, hq1⟩
            exact ha.1 (Finset.mem_image.mpr ⟨q, hqS, hq1⟩)
          have h2 : ¬ ∃ q ∈ S, q.2 = a := by
            rintro ⟨q, hqS, hq2⟩
            exact ha.2 (Finset.mem_image.mpr ⟨q, hqS, hq2⟩)
          simp only [g, h1, h2, ↓reduceDIte]
        ⟨FixedPointFreeInvolution.ofFun g
          (fun a ↦ by
            by_cases h1 : ∃ p ∈ S, p.1 = a
            · obtain ⟨p, hp, rfl⟩ := h1; rw [hg1 p hp, hg2 p hp]
            · by_cases h2 : ∃ p ∈ S, p.2 = a
              · obtain ⟨p, hp, rfl⟩ := h2; rw [hg2 p hp, hg1 p hp]
              · have ha : a ∉ S₁ ∧ a ∉ S₂ :=
                  ⟨fun ha1 ↦ by
                      obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp ha1
                      exact h1 ⟨p, hp, hp1⟩,
                    fun ha2 ↦ by
                      obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp ha2
                      exact h2 ⟨p, hp, hp2⟩⟩
                rw [hg3 a ha, hg3 _ (τ ⟨a, ha⟩).2]
                exact congrArg Subtype.val (τ.apply_apply ⟨a, ha⟩))
          (fun a ↦ by
            by_cases h1 : ∃ p ∈ S, p.1 = a
            · obtain ⟨p, hp, rfl⟩ := h1
              rw [hg1 p hp]
              intro heq
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
                (Finset.mem_image.mpr ⟨p, hp, heq⟩)
            · by_cases h2 : ∃ p ∈ S, p.2 = a
              · obtain ⟨p, hp, rfl⟩ := h2
                rw [hg2 p hp]
                intro heq
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_image.mpr ⟨p, hp, heq⟩)
                  (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
              · have ha : a ∉ S₁ ∧ a ∉ S₂ :=
                  ⟨fun ha1 ↦ by
                      obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp ha1
                      exact h1 ⟨p, hp, hp1⟩,
                    fun ha2 ↦ by
                      obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp ha2
                      exact h2 ⟨p, hp, hp2⟩⟩
                rw [hg3 a ha]
                intro heq
                exact τ.apply_ne_self ⟨a, ha⟩ (Subtype.ext heq)),
          fun p hp ↦ by
            rw [FixedPointFreeInvolution.ofFun_apply]
            exact hg1 p hp⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext
        ext a
        rw [FixedPointFreeInvolution.ofFun_apply]
        by_cases h1 : ∃ p ∈ S, p.1 = a
        · obtain ⟨p, hp, rfl⟩ := h1
          have h1' : ∃ q ∈ S, q.1 = p.1 := ⟨p, hp, rfl⟩
          simp only [h1', ↓reduceDIte]
          obtain ⟨hqS, hq1⟩ := h1'.choose_spec
          have hpeq : h1'.choose = p := (hSpb h1'.choose hqS p hp).1 hq1
          rw [hpeq, hσ p hp]
        · by_cases h2 : ∃ p ∈ S, p.2 = a
          · obtain ⟨p, hp, rfl⟩ := h2
            have h2' : ∃ q ∈ S, q.2 = p.2 := ⟨p, hp, rfl⟩
            simp only [h1, h2', ↓reduceDIte]
            obtain ⟨hqS, hq2⟩ := h2'.choose_spec
            have hpeq : h2'.choose = p := (hSpb h2'.choose hqS p hp).2 hq2
            rw [hpeq, ← hσ p hp, σ.apply_apply]
          · simp only [h1, h2, ↓reduceDIte, FixedPointFreeInvolution.ofFun_apply]
      right_inv := fun τ ↦ by
        ext ⟨a, ha⟩
        have h1 : ¬ ∃ q ∈ S, q.1 = a := by
          rintro ⟨q, hqS, hq1⟩
          exact ha.1 (Finset.mem_image.mpr ⟨q, hqS, hq1⟩)
        have h2 : ¬ ∃ q ∈ S, q.2 = a := by
          rintro ⟨q, hqS, hq2⟩
          exact ha.2 (Finset.mem_image.mpr ⟨q, hqS, hq2⟩)
        simp only [FixedPointFreeInvolution.ofFun_apply, h1, h2, ↓reduceDIte] }

private theorem restrictPartialBijectionEquiv_apply {α : Type*} [DecidableEq α]
    {A B : Finset α} (hAB : Disjoint A B)
    (S : Finset (α × α)) (hSsub : S ⊆ A ×ˢ B) (hSpb : isPartialBijection S)
    (σ : {σ : FixedPointFreeInvolution α // ∀ p ∈ S, σ p.1 = p.2})
    (x : {x : α // x ∉ S.image Prod.fst ∧ x ∉ S.image Prod.snd}) :
    ((restrictPartialBijectionEquiv hAB S hSsub hSpb σ) x).1 = σ.1 x.1 := by
  simp [restrictPartialBijectionEquiv, FixedPointFreeInvolution.ofFun_apply]

/-- Cardinality of the complement of a size-`t` partial bijection between disjoint sets. -/
private theorem card_compl_partialBijection {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hAB : Disjoint A B) {m t : ℕ}
    (hcard : Fintype.card α = 2 * m)
    (S : Finset (α × α)) (hSsub : S ⊆ A ×ˢ B) (hSlen : #S = t) (hSpb : isPartialBijection S) :
    Fintype.card {x : α // x ∉ S.image Prod.fst ∧ x ∉ S.image Prod.snd} = 2 * (m - t) := by
  have h1 : #(S.image Prod.fst) = t := by
    rw [Finset.card_image_of_injOn (fun p hp q hq heq ↦ (hSpb p hp q hq).1 heq), hSlen]
  have h2 : #(S.image Prod.snd) = t := by
    rw [Finset.card_image_of_injOn (fun p hp q hq heq ↦ (hSpb p hp q hq).2 heq), hSlen]
  have hdisj : Disjoint (S.image Prod.fst) (S.image Prod.snd) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hx2
    exact Finset.disjoint_left.mp hAB
      (Finset.mem_product.mp (hSsub hp)).1 (hqp ▸ (Finset.mem_product.mp (hSsub hq)).2)
  have heq :
      {x : α // x ∉ S.image Prod.fst ∧ x ∉ S.image Prod.snd} ≃
        {x : α // x ∉ S.image Prod.fst ∪ S.image Prod.snd} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by simpa [Finset.mem_union] using hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, by simpa [Finset.mem_union] using hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hle : 2 * t ≤ 2 * m := by
    calc
      2 * t = #(S.image Prod.fst ∪ S.image Prod.snd) := by
        rw [Finset.card_union_of_disjoint hdisj, h1, h2]; ring
      _ ≤ Fintype.card α := Finset.card_le_univ _
      _ = 2 * m := hcard
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_union_of_disjoint hdisj, h1, h2, hcard]
  omega

/-- Ratio `(pairingCount (m - t)) / (pairingCount m)` expressed via `stubPairDenom m t`. -/
private theorem pairingCount_sub_div_eq_inv_stubPairDenom {m t : ℕ} (ht : t ≤ m) :
    (pairingCount (m - t) : ℝ) / (pairingCount m : ℝ) = (stubPairDenom m t)⁻¹ := by
  rw [pairingCount_sub_div_pairingCount_eq_inv_prod ht, stubPairDenom_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- `t ≤ m` whenever `t ≤ min A.card B.card` for disjoint `A, B` in a `2m`-element type. -/
private theorem le_half_of_le_min_card {α : Type*} [Fintype α]
    {A B : Finset α} (hAB : Disjoint A B) {m t : ℕ}
    (hcard : Fintype.card α = 2 * m) (ht : t ≤ min A.card B.card) : t ≤ m := by
  classical
  have hsum : A.card + B.card ≤ 2 * m := by
    calc
      A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB).symm
      _ ≤ Fintype.card α := Finset.card_le_univ _
      _ = 2 * m := hcard
  have h1 : t ≤ A.card := le_trans ht (min_le_left _ _)
  have h2 : t ≤ B.card := le_trans ht (min_le_right _ _)
  omega

/-- Lifting a subset `X ⊆ α` disjoint from `S.image Prod.fst ∪ S.image Prod.snd` into the
complement subtype preserves cardinality. -/
private def liftFinset {α : Type*} [DecidableEq α]
    (U V : Finset α) (X : Finset α) (hXU : Disjoint X U) (hXV : Disjoint X V) :
    Finset {x : α // x ∉ U ∧ x ∉ V} :=
  X.attach.image fun x ↦
    ⟨x.1, ⟨Finset.disjoint_left.mp hXU x.2, Finset.disjoint_left.mp hXV x.2⟩⟩

private theorem card_liftFinset {α : Type*} [DecidableEq α]
    (U V X : Finset α) (hXU : Disjoint X U) (hXV : Disjoint X V) :
    #(liftFinset U V X hXU hXV) = #X := by
  rw [liftFinset, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : {x : α // x ∉ U ∧ x ∉ V} → α) hxy)

private theorem mem_liftFinset_iff {α : Type*} [DecidableEq α]
    (U V X : Finset α) (hXU : Disjoint X U) (hXV : Disjoint X V)
    (y : {x : α // x ∉ U ∧ x ∉ V}) :
    y ∈ liftFinset U V X hXU hXV ↔ y.1 ∈ X := by
  simp only [liftFinset, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, hxy⟩
    have : x = y.1 := congrArg Subtype.val hxy
    exact this ▸ hx
  · intro hy
    exact ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩

private theorem disjoint_liftFinset {α : Type*} [DecidableEq α]
    (U V X Y : Finset α) (hXU : Disjoint X U) (hXV : Disjoint X V)
    (hYU : Disjoint Y U) (hYV : Disjoint Y V) (hXY : Disjoint X Y) :
    Disjoint (liftFinset U V X hXU hXV) (liftFinset U V Y hYU hYV) := by
  refine Finset.disjoint_left.mpr fun z hzX hzY ↦ ?_
  rw [mem_liftFinset_iff] at hzX hzY
  exact Finset.disjoint_left.mp hXY hzX hzY

/-- Exact adjacency probability on an abstract `2m`-element type with disjoint stub sets `A, B`. -/
private theorem prob_connects_eq_pAdjacency {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m)
    {A B : Finset α} (hAB : Disjoint A B) :
    (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦ connects A B σ) : ℝ) /
        (pairingCount m : ℝ) =
      pAdjacency A.card B.card m := by
  have hcnt := card_filter_and_connects A B (fun _ ↦ True)
    (fun t ↦ (pairingCount (m - t) : ℝ)) (by
      intro t ht S hS
      obtain ⟨hScard, hSpb⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hSlen⟩ := Finset.mem_powersetCard.mp hScard
      have heq :
          #(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
              True ∧ ∀ p ∈ S, σ p.1 = p.2) =
            Fintype.card {σ : FixedPointFreeInvolution α // ∀ p ∈ S, σ p.1 = p.2} := by
        rw [Fintype.card_subtype]
        congr 1
      rw [heq, Fintype.card_congr (restrictPartialBijectionEquiv hAB S hSsub hSpb),
        FixedPointFreeInvolution.card_of_card_eq_two_mul (m - t)
          (card_compl_partialBijection hAB hcard S hSsub hSlen hSpb)])
  have hfilt :
      (Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦ True ∧ connects A B σ) =
        Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦ connects A B σ := by
    ext σ; simp
  rw [hfilt] at hcnt
  rw [hcnt, Finset.sum_div, pAdjacency_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htm : t ≤ m := le_half_of_le_min_card hAB hcard (Finset.mem_Icc.mp ht).2
  rw [matchingTerm_def]
  have hdiv : (pairingCount (m - t) : ℝ) / (pairingCount m : ℝ) = (stubPairDenom m t)⁻¹ :=
    pairingCount_sub_div_eq_inv_stubPairDenom htm
  calc
    (-1 : ℝ) ^ (t + 1) * (pairingCount (m - t) : ℝ) *
        (A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ) /
        (pairingCount m : ℝ)
      = (-1 : ℝ) ^ (t + 1) * ((A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ)) *
          ((pairingCount (m - t) : ℝ) / (pairingCount m : ℝ)) := by ring
    _ = (-1 : ℝ) ^ (t + 1) * ((A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ)) *
          (stubPairDenom m t)⁻¹ := by rw [hdiv]
    _ = (-1 : ℝ) ^ (t + 1) *
          ((A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ) /
            stubPairDenom m t) := by ring

/-- Exact common-neighbor probability on an abstract `2m`-element type with pairwise disjoint
stub sets `A, B, C`. -/
private theorem prob_commonNeighbour_eq_pCommonNeighbour {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m)
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
        connects A C σ ∧ connects B C σ) : ℝ) / (pairingCount m : ℝ) =
      pCommonNeighbour A.card B.card C.card m := by
  have hcnt := card_filter_and_connects B C (connects A C)
    (fun t ↦ pAdjacency A.card (C.card - t) (m - t) * (pairingCount (m - t) : ℝ)) (by
      intro t ht S hS
      obtain ⟨hScard, hSpb⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hSlen⟩ := Finset.mem_powersetCard.mp hScard
      let S₁ := S.image Prod.fst
      let S₂ := S.image Prod.snd
      have hS1B : S₁ ⊆ B := fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (hSsub hp)).1
      have hS2C : S₂ ⊆ C := fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (hSsub hp)).2
      have hAS1 : Disjoint A S₁ := Finset.disjoint_of_subset_right hS1B hAB
      have hAS2 : Disjoint A S₂ := Finset.disjoint_of_subset_right hS2C hAC
      have hCS1 : Disjoint (C \ S₂) S₁ :=
        hBC.symm.mono Finset.sdiff_subset hS1B
      have hCS2 : Disjoint (C \ S₂) S₂ := Finset.sdiff_disjoint
      let A' := liftFinset S₁ S₂ A hAS1 hAS2
      let C' := liftFinset S₁ S₂ (C \ S₂) hCS1 hCS2
      have hA'C' : Disjoint A' C' :=
        disjoint_liftFinset S₁ S₂ A (C \ S₂) hAS1 hAS2 hCS1 hCS2
          (Finset.disjoint_of_subset_right Finset.sdiff_subset hAC)
      have hcard' :
          Fintype.card {x : α // x ∉ S₁ ∧ x ∉ S₂} = 2 * (m - t) :=
        card_compl_partialBijection hBC hcard S hSsub hSlen hSpb
      let hEquiv := restrictPartialBijectionEquiv hBC S hSsub hSpb
      have hEquiv_apply : ∀ σ x, (hEquiv σ x).1 = σ.1 x.1 :=
        restrictPartialBijectionEquiv_apply hBC S hSsub hSpb
      have hbij :
          #(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
              connects A C σ ∧ ∀ p ∈ S, σ p.1 = p.2) =
            #(Finset.univ.filter fun τ : FixedPointFreeInvolution {x : α // x ∉ S₁ ∧ x ∉ S₂} ↦
              connects A' C' τ) := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨σ, hσ⟩ ↦
              ⟨hEquiv ⟨σ, hσ.2⟩, by
                obtain ⟨a, ha, hσa⟩ := hσ.1
                have ha' : a ∉ S₁ ∧ a ∉ S₂ :=
                  ⟨Finset.disjoint_left.mp hAS1 ha, Finset.disjoint_left.mp hAS2 ha⟩
                refine ⟨⟨a, ha'⟩, (mem_liftFinset_iff _ _ _ _ _ _).mpr ha, ?_⟩
                rw [mem_liftFinset_iff, hEquiv_apply]
                refine Finset.mem_sdiff.mpr ⟨hσa, fun hmem ↦ ?_⟩
                obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp hmem
                have : a = p.1 := σ.injective (hp2.symm.trans (hσ.2 p hp).symm)
                exact ha'.1 (Finset.mem_image.mpr ⟨p, hp, this.symm⟩)⟩
            invFun := fun ⟨τ, hτ⟩ ↦
              let σ := hEquiv.symm τ
              ⟨σ.1, ⟨by
                obtain ⟨a', ha', hτa'⟩ := hτ
                rw [mem_liftFinset_iff] at ha' hτa'
                have hval : (τ a').1 = σ.1 a'.1 := by
                  have h := hEquiv_apply σ a'
                  rwa [show hEquiv σ = τ from hEquiv.apply_symm_apply τ] at h
                exact ⟨a'.1, ha', hval ▸ (Finset.mem_sdiff.mp hτa').1⟩, σ.2⟩⟩
            left_inv := fun ⟨σ, hσ⟩ ↦ by
              apply Subtype.ext
              change (hEquiv.symm (hEquiv ⟨σ, hσ.2⟩)).1 = σ
              exact congrArg Subtype.val (hEquiv.symm_apply_apply ⟨σ, hσ.2⟩)
            right_inv := fun ⟨τ, hτ⟩ ↦ by
              apply Subtype.ext
              exact hEquiv.apply_symm_apply τ }
      rw [hbij]
      have hprob := prob_connects_eq_pAdjacency hcard' hA'C'
      have hpos : (pairingCount (m - t) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pairingCount_pos (m - t)))
      have hA'card : A'.card = A.card := card_liftFinset S₁ S₂ A hAS1 hAS2
      have hS2card : S₂.card = t := by
        rw [Finset.card_image_of_injOn (fun p hp q hq heq ↦ (hSpb p hp q hq).2 heq), hSlen]
      have hC'card : C'.card = C.card - t := by
        rw [card_liftFinset S₁ S₂ (C \ S₂) hCS1 hCS2, Finset.card_sdiff_of_subset hS2C, hS2card]
      rw [hA'card, hC'card] at hprob
      exact (div_eq_iff hpos).mp hprob)
  rw [hcnt, Finset.sum_div, pCommonNeighbour_def]
  have hsubIcc : Finset.Icc 1 (min B.card (C.card - 1)) ⊆ Finset.Icc 1 (min B.card C.card) := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 (min_le_min_left _ (Nat.sub_le _ _))⟩
  rw [← Finset.sum_subset hsubIcc]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t ∈ Finset.Icc 1 (min B.card C.card) := hsubIcc ht
    have htm : t ≤ m := le_half_of_le_min_card hBC hcard (Finset.mem_Icc.mp ht').2
    rw [matchingTerm_def]
    have hdiv : (pairingCount (m - t) : ℝ) / (pairingCount m : ℝ) = (stubPairDenom m t)⁻¹ :=
      pairingCount_sub_div_eq_inv_stubPairDenom htm
    calc
      (-1 : ℝ) ^ (t + 1) * (pAdjacency A.card (C.card - t) (m - t) * (pairingCount (m - t) : ℝ)) *
          (B.card.choose t : ℝ) * (C.card.choose t : ℝ) * (t.factorial : ℝ) /
          (pairingCount m : ℝ)
        = (-1 : ℝ) ^ (t + 1) * pAdjacency A.card (C.card - t) (m - t) *
            ((C.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ)) *
            ((pairingCount (m - t) : ℝ) / (pairingCount m : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (t + 1) * pAdjacency A.card (C.card - t) (m - t) *
            ((C.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ)) *
            (stubPairDenom m t)⁻¹ := by rw [hdiv]
      _ = (-1 : ℝ) ^ (t + 1) * pAdjacency A.card (C.card - t) (m - t) *
            ((C.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ) /
              stubPairDenom m t) := by ring
  · intro t ht hnot
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    have hleB : t ≤ B.card := le_trans h2 (min_le_left _ _)
    have hleC : t ≤ C.card := le_trans h2 (min_le_right _ _)
    have hnotle : ¬ t ≤ min B.card (C.card - 1) := fun h ↦ hnot (Finset.mem_Icc.mpr ⟨h1, h⟩)
    have hCt : C.card - t = 0 := by omega
    simp [hCt]

/-- Exact triangle probability on an abstract `2m`-element type with pairwise disjoint
stub sets `A, B, C`. -/
private theorem prob_triangle_eq_pTriangle {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m)
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (#(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
        connects A C σ ∧ connects B C σ ∧ connects A B σ) : ℝ) / (pairingCount m : ℝ) =
      pTriangle A.card B.card C.card m := by
  have hcnt := card_filter_and_connects A B (fun σ ↦ connects A C σ ∧ connects B C σ)
    (fun t ↦ pCommonNeighbour (A.card - t) (B.card - t) C.card (m - t) *
      (pairingCount (m - t) : ℝ)) (by
      intro t ht S hS
      obtain ⟨hScard, hSpb⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hSlen⟩ := Finset.mem_powersetCard.mp hScard
      let S₁ := S.image Prod.fst
      let S₂ := S.image Prod.snd
      have hS1A : S₁ ⊆ A := fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (hSsub hp)).1
      have hS2B : S₂ ⊆ B := fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (hSsub hp)).2
      have hAS1 : Disjoint (A \ S₁) S₁ := Finset.sdiff_disjoint
      have hAS2 : Disjoint (A \ S₁) S₂ :=
        hAB.mono Finset.sdiff_subset hS2B
      have hBS1 : Disjoint (B \ S₂) S₁ :=
        hAB.symm.mono Finset.sdiff_subset hS1A
      have hBS2 : Disjoint (B \ S₂) S₂ := Finset.sdiff_disjoint
      have hCS1 : Disjoint C S₁ := Finset.disjoint_of_subset_right hS1A hAC.symm
      have hCS2 : Disjoint C S₂ := Finset.disjoint_of_subset_right hS2B hBC.symm
      let A' := liftFinset S₁ S₂ (A \ S₁) hAS1 hAS2
      let B' := liftFinset S₁ S₂ (B \ S₂) hBS1 hBS2
      let C' := liftFinset S₁ S₂ C hCS1 hCS2
      have hA'B' : Disjoint A' B' :=
        disjoint_liftFinset S₁ S₂ (A \ S₁) (B \ S₂) hAS1 hAS2 hBS1 hBS2
          (hAB.mono Finset.sdiff_subset Finset.sdiff_subset)
      have hA'C' : Disjoint A' C' :=
        disjoint_liftFinset S₁ S₂ (A \ S₁) C hAS1 hAS2 hCS1 hCS2
          (Finset.disjoint_of_subset_left Finset.sdiff_subset hAC)
      have hB'C' : Disjoint B' C' :=
        disjoint_liftFinset S₁ S₂ (B \ S₂) C hBS1 hBS2 hCS1 hCS2
          (Finset.disjoint_of_subset_left Finset.sdiff_subset hBC)
      have hcard' :
          Fintype.card {x : α // x ∉ S₁ ∧ x ∉ S₂} = 2 * (m - t) :=
        card_compl_partialBijection hAB hcard S hSsub hSlen hSpb
      let hEquiv := restrictPartialBijectionEquiv hAB S hSsub hSpb
      have hEquiv_apply : ∀ σ x, (hEquiv σ x).1 = σ.1 x.1 :=
        restrictPartialBijectionEquiv_apply hAB S hSsub hSpb
      have hbij :
          #(Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
              (connects A C σ ∧ connects B C σ) ∧ ∀ p ∈ S, σ p.1 = p.2) =
            #(Finset.univ.filter fun τ : FixedPointFreeInvolution {x : α // x ∉ S₁ ∧ x ∉ S₂} ↦
              connects A' C' τ ∧ connects B' C' τ) := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨σ, hσ⟩ ↦
              ⟨hEquiv ⟨σ, hσ.2⟩, ⟨by
                obtain ⟨a, ha, hσa⟩ := hσ.1.1
                have haS1 : a ∉ S₁ := by
                  intro ha1
                  obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp ha1
                  have hσaB : σ a ∈ B := by
                    rw [← hp1, hσ.2 p hp]
                    exact (Finset.mem_product.mp (hSsub hp)).2
                  exact Finset.disjoint_left.mp hBC hσaB hσa
                have haS2 : a ∉ S₂ := Finset.disjoint_left.mp
                  (Finset.disjoint_of_subset_right hS2B hAB) ha
                refine ⟨⟨a, ⟨haS1, haS2⟩⟩,
                  (mem_liftFinset_iff _ _ _ _ _ _).mpr (Finset.mem_sdiff.mpr ⟨ha, haS1⟩), ?_⟩
                rw [mem_liftFinset_iff, hEquiv_apply]
                exact hσa, by
                obtain ⟨b, hb, hσb⟩ := hσ.1.2
                have hbS2 : b ∉ S₂ := by
                  intro hb2
                  obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp hb2
                  have hσbA : σ b ∈ A := by
                    rw [← hp2, ← hσ.2 p hp, σ.apply_apply]
                    exact (Finset.mem_product.mp (hSsub hp)).1
                  exact Finset.disjoint_left.mp hAC hσbA hσb
                have hbS1 : b ∉ S₁ := Finset.disjoint_left.mp
                  (Finset.disjoint_of_subset_right hS1A hAB.symm) hb
                refine ⟨⟨b, ⟨hbS1, hbS2⟩⟩,
                  (mem_liftFinset_iff _ _ _ _ _ _).mpr (Finset.mem_sdiff.mpr ⟨hb, hbS2⟩), ?_⟩
                rw [mem_liftFinset_iff, hEquiv_apply]
                exact hσb⟩⟩
            invFun := fun ⟨τ, hτ⟩ ↦
              let σ := hEquiv.symm τ
              ⟨σ.1, ⟨⟨by
                obtain ⟨a', ha', hτa'⟩ := hτ.1
                rw [mem_liftFinset_iff] at ha' hτa'
                have hval : (τ a').1 = σ.1 a'.1 := by
                  have h := hEquiv_apply σ a'
                  rwa [show hEquiv σ = τ from hEquiv.apply_symm_apply τ] at h
                exact ⟨a'.1, (Finset.mem_sdiff.mp ha').1, hval ▸ hτa'⟩, by
                obtain ⟨b', hb', hτb'⟩ := hτ.2
                rw [mem_liftFinset_iff] at hb' hτb'
                have hval : (τ b').1 = σ.1 b'.1 := by
                  have h := hEquiv_apply σ b'
                  rwa [show hEquiv σ = τ from hEquiv.apply_symm_apply τ] at h
                exact ⟨b'.1, (Finset.mem_sdiff.mp hb').1, hval ▸ hτb'⟩⟩, σ.2⟩⟩
            left_inv := fun ⟨σ, hσ⟩ ↦ by
              apply Subtype.ext
              change (hEquiv.symm (hEquiv ⟨σ, hσ.2⟩)).1 = σ
              exact congrArg Subtype.val (hEquiv.symm_apply_apply ⟨σ, hσ.2⟩)
            right_inv := fun ⟨τ, hτ⟩ ↦ by
              apply Subtype.ext
              exact hEquiv.apply_symm_apply τ }
      rw [hbij]
      have hprob := prob_commonNeighbour_eq_pCommonNeighbour hcard' hA'B' hA'C' hB'C'
      have hpos : (pairingCount (m - t) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pairingCount_pos (m - t)))
      have hS1card : S₁.card = t := by
        rw [Finset.card_image_of_injOn (fun p hp q hq heq ↦ (hSpb p hp q hq).1 heq), hSlen]
      have hS2card : S₂.card = t := by
        rw [Finset.card_image_of_injOn (fun p hp q hq heq ↦ (hSpb p hp q hq).2 heq), hSlen]
      have hA'card : A'.card = A.card - t := by
        rw [card_liftFinset S₁ S₂ (A \ S₁) hAS1 hAS2, Finset.card_sdiff_of_subset hS1A, hS1card]
      have hB'card : B'.card = B.card - t := by
        rw [card_liftFinset S₁ S₂ (B \ S₂) hBS1 hBS2, Finset.card_sdiff_of_subset hS2B, hS2card]
      have hC'card : C'.card = C.card := card_liftFinset S₁ S₂ C hCS1 hCS2
      rw [hA'card, hB'card, hC'card] at hprob
      exact (div_eq_iff hpos).mp hprob)
  have hfilt :
      (Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
          connects A C σ ∧ connects B C σ ∧ connects A B σ) =
        Finset.univ.filter fun σ : FixedPointFreeInvolution α ↦
          (connects A C σ ∧ connects B C σ) ∧ connects A B σ := by
    ext σ; simp [and_assoc]
  rw [hfilt, hcnt, Finset.sum_div, pTriangle_def]
  have hsubIcc :
      Finset.Icc 1 (min (A.card - 1) (B.card - 1)) ⊆ Finset.Icc 1 (min A.card B.card) := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 (min_le_min (Nat.sub_le _ _) (Nat.sub_le _ _))⟩
  rw [← Finset.sum_subset hsubIcc]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t ∈ Finset.Icc 1 (min A.card B.card) := hsubIcc ht
    have htm : t ≤ m := le_half_of_le_min_card hAB hcard (Finset.mem_Icc.mp ht').2
    rw [matchingTerm_def]
    have hdiv : (pairingCount (m - t) : ℝ) / (pairingCount m : ℝ) = (stubPairDenom m t)⁻¹ :=
      pairingCount_sub_div_eq_inv_stubPairDenom htm
    calc
      (-1 : ℝ) ^ (t + 1) *
          (pCommonNeighbour (A.card - t) (B.card - t) C.card (m - t) *
            (pairingCount (m - t) : ℝ)) *
          (A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ) /
          (pairingCount m : ℝ)
        = (-1 : ℝ) ^ (t + 1) * pCommonNeighbour (A.card - t) (B.card - t) C.card (m - t) *
            ((A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ)) *
            ((pairingCount (m - t) : ℝ) / (pairingCount m : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (t + 1) * pCommonNeighbour (A.card - t) (B.card - t) C.card (m - t) *
            ((A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ)) *
            (stubPairDenom m t)⁻¹ := by rw [hdiv]
      _ = (-1 : ℝ) ^ (t + 1) * pCommonNeighbour (A.card - t) (B.card - t) C.card (m - t) *
            ((A.card.choose t : ℝ) * (B.card.choose t : ℝ) * (t.factorial : ℝ) /
              stubPairDenom m t) := by ring
  · intro t ht hnot
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    have hleA : t ≤ A.card := le_trans h2 (min_le_left _ _)
    have hleB : t ≤ B.card := le_trans h2 (min_le_right _ _)
    have hnotle : ¬ t ≤ min (A.card - 1) (B.card - 1) :=
      fun h ↦ hnot (Finset.mem_Icc.mpr ⟨h1, h⟩)
    have hzero : A.card - t = 0 ∨ B.card - t = 0 := by omega
    rcases hzero with hA0 | hB0
    · simp [hA0]
    · simp [hB0]

/-! ### 3. Proposition 1 on `Configuration k` -/

/-- The finite set of stubs incident to vertex `i`. -/
private def stubFinset {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) (i : V) :
    Finset (Stub k) :=
  Finset.univ.filter fun x : Stub k ↦ x.1 = i

private theorem card_stubFinset {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) (i : V) :
    #(stubFinset k i) = k i := by
  have h := card_filter_stub_fst_mem k {i}
  simpa [stubFinset] using h

private theorem disjoint_stubFinset {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ)
    {i j : V} (hij : i ≠ j) :
    Disjoint (stubFinset k i) (stubFinset k j) := by
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hi : x.1 = i := (Finset.mem_filter.mp hxi).2
  have hj : x.1 = j := (Finset.mem_filter.mp hxj).2
  exact hij (hi.symm.trans hj)

private theorem toSimpleGraph_adj_iff_connects {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} (C : Configuration k) {i j : V} (hij : i ≠ j) :
    (C.toSimpleGraph).Adj i j ↔ connects (stubFinset k i) (stubFinset k j) C := by
  rw [Configuration.toSimpleGraph_adj]
  simp only [hij, ne_eq, not_false_eq_true, true_and, connects, stubFinset, Finset.mem_filter,
    Finset.mem_univ]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨⟨i, s⟩, rfl, hs⟩
  · rintro ⟨⟨u, s⟩, rfl, hs⟩
    exact ⟨s, hs⟩

/-- **Proposition 1 (Part 1, `\label{p-adj}`)**: In the configuration model with degree sequence
`k` summing to `2m`, the probability that distinct nodes `i` and `j` are adjacent equals
`pAdjacency (k i) (k j) m`. -/
theorem configProb_adj_eq_pAdjacency {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j : V} (hij : i ≠ j) :
    configProb k (fun C ↦ (C.toSimpleGraph).Adj i j) = pAdjacency (k i) (k j) m := by
  rw [configProb_def, card_configuration_eq_pairingCount hd]
  have hfilt :
      (Finset.univ.filter fun C : Configuration k ↦ (C.toSimpleGraph).Adj i j) =
        Finset.univ.filter fun C : Configuration k ↦
          connects (stubFinset k i) (stubFinset k j) C := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      toSimpleGraph_adj_iff_connects C hij]
  rw [hfilt]
  have hcard : Fintype.card (Stub k) = 2 * m := by rw [card_stub, hd]
  have h := prob_connects_eq_pAdjacency hcard (disjoint_stubFinset k hij)
  rwa [card_stubFinset, card_stubFinset] at h

/-- **Proposition 1 (Part 2, `\label{p-com}`)**: In the configuration model with degree sequence
`k` summing to `2m`, the probability that pairwise distinct nodes `i, j, r` satisfy both
`Adj i r` and `Adj j r` equals `pCommonNeighbour (k i) (k j) (k r) m`. -/
theorem configProb_commonNeighbour_eq_pCommonNeighbour {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j r : V} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    configProb k (fun C ↦ (C.toSimpleGraph).Adj i r ∧ (C.toSimpleGraph).Adj j r) =
      pCommonNeighbour (k i) (k j) (k r) m := by
  rw [configProb_def, card_configuration_eq_pairingCount hd]
  have hfilt :
      (Finset.univ.filter fun C : Configuration k ↦
          (C.toSimpleGraph).Adj i r ∧ (C.toSimpleGraph).Adj j r) =
        Finset.univ.filter fun C : Configuration k ↦
          connects (stubFinset k i) (stubFinset k r) C ∧
            connects (stubFinset k j) (stubFinset k r) C := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      toSimpleGraph_adj_iff_connects C hir, toSimpleGraph_adj_iff_connects C hjr]
  rw [hfilt]
  have hcard : Fintype.card (Stub k) = 2 * m := by rw [card_stub, hd]
  have h := prob_commonNeighbour_eq_pCommonNeighbour hcard
    (disjoint_stubFinset k hij) (disjoint_stubFinset k hir) (disjoint_stubFinset k hjr)
  rwa [card_stubFinset, card_stubFinset, card_stubFinset] at h

/-- **Proposition 1 (Part 3, `\label{p-tri}`)**: In the configuration model with degree sequence
`k` summing to `2m`, the probability that pairwise distinct nodes `i, j, r` form a triangle
equals `pTriangle (k i) (k j) (k r) m`. -/
theorem configProb_triangle_eq_pTriangle {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j r : V} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    configProb k
        (fun C ↦ (C.toSimpleGraph).Adj i r ∧ (C.toSimpleGraph).Adj j r ∧
          (C.toSimpleGraph).Adj i j) =
      pTriangle (k i) (k j) (k r) m := by
  rw [configProb_def, card_configuration_eq_pairingCount hd]
  have hfilt :
      (Finset.univ.filter fun C : Configuration k ↦
          (C.toSimpleGraph).Adj i r ∧ (C.toSimpleGraph).Adj j r ∧ (C.toSimpleGraph).Adj i j) =
        Finset.univ.filter fun C : Configuration k ↦
          connects (stubFinset k i) (stubFinset k r) C ∧
            connects (stubFinset k j) (stubFinset k r) C ∧
            connects (stubFinset k i) (stubFinset k j) C := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      toSimpleGraph_adj_iff_connects C hir, toSimpleGraph_adj_iff_connects C hjr,
      toSimpleGraph_adj_iff_connects C hij]
  rw [hfilt]
  have hcard : Fintype.card (Stub k) = 2 * m := by rw [card_stub, hd]
  have h := prob_triangle_eq_pTriangle hcard
    (disjoint_stubFinset k hij) (disjoint_stubFinset k hir) (disjoint_stubFinset k hjr)
  rwa [card_stubFinset, card_stubFinset, card_stubFinset] at h

/-! ### 4. Theorem 1: Exact Expected Configuration-Model Weights -/

/-- A degree-1 endpoint `i` or `j` cannot simultaneously be adjacent to the other endpoint and to a
third distinct vertex `r`. -/
private theorem no_triangle_of_deg_one {V : Type*}
    {k : V → ℕ} (C : Configuration k) {i j r : V}
    (hir : i ≠ r) (hjr : j ≠ r) (hone : k i = 1 ∨ k j = 1)
    (hadj : (C.toSimpleGraph).Adj i j) :
    ¬ ((C.toSimpleGraph).Adj i r ∧ (C.toSimpleGraph).Adj j r) := by
  rintro ⟨hair, hajr⟩
  rcases hone with hki | hkj
  · obtain ⟨_, s₁, hs₁⟩ := (Configuration.toSimpleGraph_adj C i j).mp hadj
    obtain ⟨_, s₂, hs₂⟩ := (Configuration.toSimpleGraph_adj C i r).mp hair
    have hs : s₁ = s₂ := Fin.ext (by omega)
    exact hjr (hs₁.symm.trans (hs ▸ hs₂))
  · obtain ⟨_, s₁, hs₁⟩ := (Configuration.toSimpleGraph_adj C j i).mp hadj.symm
    obtain ⟨_, s₂, hs₂⟩ := (Configuration.toSimpleGraph_adj C j r).mp hajr
    have hs : s₁ = s₂ := Fin.ext (by omega)
    exact hir (hs₁.symm.trans (hs ▸ hs₂))

/-- Pointwise decomposition of `configJKWeight` when `k i = 1 ∨ k j = 1`. -/
private theorem configJKWeight_eq_of_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {i j : V} (hij : i ≠ j)
    (hki : 1 ≤ k i) (hkj : 1 ≤ k j) (hone : k i = 1 ∨ k j = 1) (C : Configuration k) :
    configJKWeight k i j C =
      partitionRatio (k i) (k j) *
        (∑ r ∈ (Finset.univ.erase i).erase j, adjIndicator i r C * adjIndicator j r C) / 4 +
      partitionRatio (k i) (k j) * adjIndicator i j C := by
  rw [configJKWeight_def]
  by_cases hadj : (C.toSimpleGraph).Adj i j
  · have hzero :
        ∑ r ∈ (Finset.univ.erase i).erase j, adjIndicator i r C * adjIndicator j r C = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hnt := no_triangle_of_deg_one C hri.symm hrj.symm hone hadj
      rw [adjIndicator_def, adjIndicator_def]
      split_ifs with h1 h2
      · exact False.elim (hnt ⟨h1, h2⟩)
      · ring
      · ring
      · ring
    rw [hzero]
    simp only [hij, ↓reduceIte, hadj, not_true_eq_false, and_false, hone, and_self,
      adjIndicator_def]
    ring
  · simp only [hij, ↓reduceIte, hki, hkj, hadj, not_false_eq_true, and_self, adjIndicator_def]
    ring

/-- Pointwise decomposition of `configJKWeight` when `1 < k i` and `1 < k j`. -/
private theorem configJKWeight_eq_of_one_lt_deg {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {i j : V} (hij : i ≠ j)
    (hki : 1 < k i) (hkj : 1 < k j) (C : Configuration k) :
    configJKWeight k i j C =
      (partitionRatio (k i) (k j) / 4) *
        (∑ r ∈ (Finset.univ.erase i).erase j,
          (adjIndicator i r C * adjIndicator j r C -
            adjIndicator i r C * adjIndicator j r C * adjIndicator i j C)) +
      2 * partitionRatio (k i) (k j) *
        (∑ r ∈ (Finset.univ.erase i).erase j,
          adjIndicator i r C * adjIndicator j r C * adjIndicator i j C) +
      3 * partitionRatio (k i) (k j) * adjIndicator i j C := by
  rw [configJKWeight_def]
  have hki1 : 1 ≤ k i := le_of_lt hki
  have hkj1 : 1 ≤ k j := le_of_lt hkj
  have hnot1 : ¬ (k i = 1 ∨ k j = 1) := by omega
  by_cases hadj : (C.toSimpleGraph).Adj i j
  · simp only [hij, ↓reduceIte, hadj, not_true_eq_false, and_false, hnot1, false_and, hki, hkj,
      and_self, adjIndicator_def, mul_one, sub_self, Finset.sum_const_zero]
    ring
  · simp only [hij, ↓reduceIte, hki1, hkj1, hadj, not_false_eq_true, and_self, adjIndicator_def,
      mul_zero, sub_zero, Finset.sum_const_zero]
    ring

/-- Expectation of `adjIndicator i j` equals `pAdjacency (k i) (k j) m`. -/
private theorem configExpectation_adjIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j : V} (hij : i ≠ j) :
    configExpectation k (adjIndicator i j) = pAdjacency (k i) (k j) m := by
  have hfn :
      (adjIndicator i j : Configuration k → ℝ) =
        fun C : Configuration k ↦ if (C.toSimpleGraph).Adj i j then (1 : ℝ) else 0 := by
    funext C; exact adjIndicator_def i j C
  rw [hfn, configExpectation_indicator, configProb_adj_eq_pAdjacency hd hij]

/-- Expectation of `adjIndicator i r * adjIndicator j r` equals
`pCommonNeighbour (k i) (k j) (k r) m`. -/
private theorem configExpectation_commonNeighbourIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j r : V} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    configExpectation k (fun C ↦ adjIndicator i r C * adjIndicator j r C) =
      pCommonNeighbour (k i) (k j) (k r) m := by
  have hfn :
      (fun C : Configuration k ↦ adjIndicator i r C * adjIndicator j r C) =
        fun C ↦ if (C.toSimpleGraph).Adj i r ∧ (C.toSimpleGraph).Adj j r then (1 : ℝ) else 0 := by
    funext C
    rw [adjIndicator_def, adjIndicator_def]
    split_ifs <;> simp_all
  rw [hfn, configExpectation_indicator,
    configProb_commonNeighbour_eq_pCommonNeighbour hd hij hir hjr]

/-- Expectation of `adjIndicator i r * adjIndicator j r * adjIndicator i j` equals
`pTriangle (k i) (k j) (k r) m`. -/
private theorem configExpectation_triangleIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j r : V} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    configExpectation k
        (fun C ↦ adjIndicator i r C * adjIndicator j r C * adjIndicator i j C) =
      pTriangle (k i) (k j) (k r) m := by
  have hfn :
      (fun C : Configuration k ↦ adjIndicator i r C * adjIndicator j r C * adjIndicator i j C) =
        fun C ↦ if (C.toSimpleGraph).Adj i r ∧ (C.toSimpleGraph).Adj j r ∧
            (C.toSimpleGraph).Adj i j then (1 : ℝ) else 0 := by
    funext C
    rw [adjIndicator_def, adjIndicator_def, adjIndicator_def]
    split_ifs <;> simp_all
  rw [hfn, configExpectation_indicator, configProb_triangle_eq_pTriangle hd hij hir hjr]

/-- **Theorem 1 (Part 1, `\label{eq:exp_weights1}`)**: Expected Jonnalagadda--Kuppusamy weight
between distinct nodes `i` and `j` when at least one endpoint has degree `1`. -/
theorem expectedConfigWeight_eq_of_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j : V} (hij : i ≠ j)
    (hki : 1 ≤ k i) (hkj : 1 ≤ k j) (hone : k i = 1 ∨ k j = 1) :
    expectedConfigWeight k i j =
      partitionRatio (k i) (k j) *
        (∑ r ∈ (Finset.univ.erase i).erase j, pCommonNeighbour (k i) (k j) (k r) m) / 4 +
      partitionRatio (k i) (k j) * pAdjacency (k i) (k j) m := by
  rw [expectedConfigWeight_def]
  have hfn :
      configJKWeight k i j =
        fun C ↦ (partitionRatio (k i) (k j) / 4) *
          (∑ r ∈ (Finset.univ.erase i).erase j, adjIndicator i r C * adjIndicator j r C) +
          partitionRatio (k i) (k j) * adjIndicator i j C := by
    funext C
    rw [configJKWeight_eq_of_deg_one hij hki hkj hone C]
    ring
  rw [hfn, configExpectation_add, configExpectation_const_mul, configExpectation_const_mul,
    configExpectation_sum, configExpectation_adjIndicator hd hij]
  have hsum :
      ∑ r ∈ (Finset.univ.erase i).erase j,
          configExpectation k (fun C ↦ adjIndicator i r C * adjIndicator j r C) =
        ∑ r ∈ (Finset.univ.erase i).erase j, pCommonNeighbour (k i) (k j) (k r) m := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    exact configExpectation_commonNeighbourIndicator hd hij hri.symm hrj.symm
  rw [hsum]
  ring

/-- **Theorem 1 (Part 2, `\label{eq:exp_weights2}`)**: Expected Jonnalagadda--Kuppusamy weight
between distinct nodes `i` and `j` when both endpoints have degree strictly greater than `1`. -/
theorem expectedConfigWeight_eq_of_one_lt_deg {V : Type*} [Fintype V] [DecidableEq V]
    {k : V → ℕ} {m : ℕ} (hd : degreeSequenceSum k = 2 * m)
    {i j : V} (hij : i ≠ j) (hki : 1 < k i) (hkj : 1 < k j) :
    expectedConfigWeight k i j =
      (partitionRatio (k i) (k j) / 4) *
        (∑ r ∈ (Finset.univ.erase i).erase j,
          (pCommonNeighbour (k i) (k j) (k r) m - pTriangle (k i) (k j) (k r) m)) +
      2 * partitionRatio (k i) (k j) *
        (∑ r ∈ (Finset.univ.erase i).erase j, pTriangle (k i) (k j) (k r) m) +
      3 * partitionRatio (k i) (k j) * pAdjacency (k i) (k j) m := by
  rw [expectedConfigWeight_def]
  have hfn :
      configJKWeight k i j =
        fun C ↦
          ((partitionRatio (k i) (k j) / 4) *
            (∑ r ∈ (Finset.univ.erase i).erase j,
              (adjIndicator i r C * adjIndicator j r C -
                adjIndicator i r C * adjIndicator j r C * adjIndicator i j C)) +
          (2 * partitionRatio (k i) (k j)) *
            (∑ r ∈ (Finset.univ.erase i).erase j,
              adjIndicator i r C * adjIndicator j r C * adjIndicator i j C)) +
          (3 * partitionRatio (k i) (k j)) * adjIndicator i j C := by
    funext C
    rw [configJKWeight_eq_of_one_lt_deg hij hki hkj C]
  rw [hfn, configExpectation_add, configExpectation_add,
    configExpectation_const_mul, configExpectation_const_mul, configExpectation_const_mul,
    configExpectation_sum, configExpectation_sum, configExpectation_adjIndicator hd hij]
  have hsum1 :
      ∑ r ∈ (Finset.univ.erase i).erase j,
          configExpectation k
            (fun C ↦ adjIndicator i r C * adjIndicator j r C -
              adjIndicator i r C * adjIndicator j r C * adjIndicator i j C) =
        ∑ r ∈ (Finset.univ.erase i).erase j,
          (pCommonNeighbour (k i) (k j) (k r) m - pTriangle (k i) (k j) (k r) m) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [configExpectation_sub,
      configExpectation_commonNeighbourIndicator hd hij hri.symm hrj.symm,
      configExpectation_triangleIndicator hd hij hri.symm hrj.symm]
  have hsum2 :
      ∑ r ∈ (Finset.univ.erase i).erase j,
          configExpectation k
            (fun C ↦ adjIndicator i r C * adjIndicator j r C * adjIndicator i j C) =
        ∑ r ∈ (Finset.univ.erase i).erase j, pTriangle (k i) (k j) (k r) m := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    exact configExpectation_triangleIndicator hd hij hri.symm hrj.symm
  rw [hsum1, hsum2]

/-- Simple-graph specialization of Theorem 1 (Part 1), using the handshaking lemma
`∑ v, G.degree v = 2 * G.edgeFinset.card`. -/
theorem expectedConfigWeight_simpleGraph_eq_of_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (hij : i ≠ j)
    (hki : 1 ≤ G.degree i) (hkj : 1 ≤ G.degree j)
    (hone : G.degree i = 1 ∨ G.degree j = 1) :
    expectedConfigWeight (fun v ↦ G.degree v) i j =
      partitionRatio (G.degree i) (G.degree j) *
        (∑ r ∈ (Finset.univ.erase i).erase j,
          pCommonNeighbour (G.degree i) (G.degree j) (G.degree r) G.edgeFinset.card) / 4 +
      partitionRatio (G.degree i) (G.degree j) *
        pAdjacency (G.degree i) (G.degree j) G.edgeFinset.card := by
  have hd : degreeSequenceSum (fun v ↦ G.degree v) = 2 * G.edgeFinset.card := by
    rw [degreeSequenceSum_def]
    exact G.sum_degrees_eq_twice_card_edges
  exact expectedConfigWeight_eq_of_deg_one hd hij hki hkj hone

/-- Simple-graph specialization of Theorem 1 (Part 2), using the handshaking lemma
`∑ v, G.degree v = 2 * G.edgeFinset.card`. -/
theorem expectedConfigWeight_simpleGraph_eq_of_one_lt_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (hij : i ≠ j)
    (hki : 1 < G.degree i) (hkj : 1 < G.degree j) :
    expectedConfigWeight (fun v ↦ G.degree v) i j =
      (partitionRatio (G.degree i) (G.degree j) / 4) *
        (∑ r ∈ (Finset.univ.erase i).erase j,
          (pCommonNeighbour (G.degree i) (G.degree j) (G.degree r) G.edgeFinset.card -
            pTriangle (G.degree i) (G.degree j) (G.degree r) G.edgeFinset.card)) +
      2 * partitionRatio (G.degree i) (G.degree j) *
        (∑ r ∈ (Finset.univ.erase i).erase j,
          pTriangle (G.degree i) (G.degree j) (G.degree r) G.edgeFinset.card) +
      3 * partitionRatio (G.degree i) (G.degree j) *
        pAdjacency (G.degree i) (G.degree j) G.edgeFinset.card := by
  have hd : degreeSequenceSum (fun v ↦ G.degree v) = 2 * G.edgeFinset.card := by
    rw [degreeSequenceSum_def]
    exact G.sum_degrees_eq_twice_card_edges
  exact expectedConfigWeight_eq_of_one_lt_deg hd hij hki hkj

/-! ### 5. Concrete Non-Vacuity Evaluations -/

/-- Exact evaluation on the 3-node degree-2 configuration model (`k = (2, 2, 2)`, `m = 3`):
`pAdjacency = 2/3`, `pCommonNeighbour = 8/15`, `pTriangle = 8/15`, and
`expectedConfigWeight = 46/15`. -/
theorem triangle_configModel_example :
    pAdjacency 2 2 3 = 2 / 3 ∧
      pCommonNeighbour 2 2 2 3 = 8 / 15 ∧
      pTriangle 2 2 2 3 = 8 / 15 ∧
      expectedConfigWeight (fun _ : Fin 3 ↦ 2) 0 1 = 46 / 15 := by
  have hadj : pAdjacency 2 2 3 = 2 / 3 := by
    rw [pAdjacency_def]
    simp only [min_self, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : 1 ≠ 2), matchingTerm_def, stubPairDenom_def,
      show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton,
      Finset.prod_pair (by decide : 1 ≠ 2)]
    norm_num [Nat.choose, Nat.factorial]
  have hcom : pCommonNeighbour 2 2 2 3 = 8 / 15 := by
    rw [pCommonNeighbour_def]
    simp only [show min 2 (2 - 1) = 1 by decide, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_singleton, pAdjacency_def, matchingTerm_def, stubPairDenom_def,
      Finset.prod_singleton]
    norm_num [Nat.choose, Nat.factorial]
  have htri : pTriangle 2 2 2 3 = 8 / 15 := by
    rw [pTriangle_def]
    simp only [show min (2 - 1) (2 - 1) = 1 by decide, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_singleton, pCommonNeighbour_def, pAdjacency_def, matchingTerm_def,
      stubPairDenom_def, Finset.prod_singleton]
    norm_num [Nat.choose, Nat.factorial]
  have hd : degreeSequenceSum (fun _ : Fin 3 ↦ 2) = 2 * 3 := by
    rw [degreeSequenceSum_def]
    decide
  have hexp : expectedConfigWeight (fun _ : Fin 3 ↦ 2) 0 1 = 46 / 15 := by
    rw [expectedConfigWeight_eq_of_one_lt_deg hd (by decide : (0 : Fin 3) ≠ 1) (by decide)
      (by decide)]
    have herase : ((Finset.univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
    rw [herase, Finset.sum_singleton, Finset.sum_singleton, hadj, hcom, htri, partitionRatio_def]
    norm_num
  exact ⟨hadj, hcom, htri, hexp⟩

/-- Exact evaluation of Theorem 1 (Part 1) on a non-degenerate 4-node degree sequence
`k = ![1, 2, 2, 1]` (`m = 3`) with `k 0 = 1` and `k 1 = 2`, yielding
`expectedConfigWeight k 0 1 = 7 / 10`. -/
theorem deg_one_configModel_example :
    expectedConfigWeight (![1, 2, 2, 1] : Fin 4 → ℕ) 0 1 = 7 / 10 := by
  let k : Fin 4 → ℕ := ![1, 2, 2, 1]
  have hd : degreeSequenceSum k = 2 * 3 := by
    rw [degreeSequenceSum_def]
    decide
  have hki : 1 ≤ k 0 := by decide
  have hkj : 1 ≤ k 1 := by decide
  have hone : k 0 = 1 ∨ k 1 = 1 := Or.inl rfl
  change expectedConfigWeight k 0 1 = 7 / 10
  rw [expectedConfigWeight_eq_of_deg_one hd (by decide : (0 : Fin 4) ≠ 1) hki hkj hone]
  have herase : ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 = {2, 3} := by decide
  rw [herase, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
  have hadj : pAdjacency 1 2 3 = 2 / 5 := by
    rw [pAdjacency_def]
    simp only [show min 1 2 = 1 by decide, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_singleton, matchingTerm_def, stubPairDenom_def, Finset.prod_singleton]
    norm_num [Nat.choose, Nat.factorial]
  have hcom2 : pCommonNeighbour 1 2 2 3 = 4 / 15 := by
    rw [pCommonNeighbour_def]
    simp only [show min 2 (2 - 1) = 1 by decide, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_singleton, pAdjacency_def, show min 1 (2 - 1) = 1 by decide,
      matchingTerm_def, stubPairDenom_def, Finset.prod_singleton]
    norm_num [Nat.choose, Nat.factorial]
  have hcom3 : pCommonNeighbour 1 2 1 3 = 0 := pCommonNeighbour_one_right 1 2 3
  have hk0 : k 0 = 1 := rfl
  have hk1 : k 1 = 2 := rfl
  have hk2 : k 2 = 2 := rfl
  have hk3 : k 3 = 1 := rfl
  rw [hk0, hk1, hk2, hk3, hadj, hcom2, hcom3, partitionRatio_def]
  norm_num

end

end

end Papers.arxiv_2301_10580
