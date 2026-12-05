module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09512.Defs

import Papers.arxiv_2302_09512.Moments
import Papers.arxiv_2302_09512.SecondMoment
import Papers.arxiv_2302_09512.PhaseTransition
import Papers.arxiv_2302_09512.SelfUnsatHelpers
import Papers.arxiv_2302_09512.SelfUnsatScope

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-n Conditional Self-Unsatisfiability Bound (`arXiv:2302.09512v9`)

This module combines the single-constraint bound, Chernoff degree concentration, greedy
collision-free subset extraction, and hypergeometric sequential-revelation chain rule from
`SelfUnsatHelpers` to prove **Lemma 2.4** (`lemma_selfunsat`, `Hard-examples-exist.tex:182-219`)
completely rigorously without the flawed independence assumption at `Hard-examples-exist.tex:212`.

## Main results

* `prob_not_selfUnsatVar_given_J_le`: finite-$n$ conditional bound given a good degree set $J$.
* `condTEq`, `condTNe`: conditional second-moment summands for overlap `S'` outside `x`.
* `choose_mul_choose_eq`: exact binomial identity canceling `choose (n - 1) (k - 1)`.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-! ### Conditional Counting Averages for Fixed `x` and `J` -/

/-- Exact binomial identity
`choose (n - 1) S' * choose S' (k - 1) = choose (n - 1) (k - 1) * choose (n - k) (S' - (k - 1))`. -/
theorem choose_mul_choose_eq {n k S' : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hSk : k - 1 ≤ S') :
    Nat.choose (n - 1) S' * Nat.choose S' (k - 1) =
      Nat.choose (n - 1) (k - 1) * Nat.choose (n - k) (S' - (k - 1)) := by
  have h1 := Nat.choose_mul (n := n - 1) (k := S') (s := k - 1) hSk
  have h2 : n - 1 - (k - 1) = n - k := by omega
  rw [h2] at h1
  exact h1

/-- Number of pairs `(σ, τ)` agreeing at `x` and on `S'` variables outside `x` is
`d^n * choose (n - 1) S' * (d - 1)^(n - 1 - S')`. -/
private theorem card_pairs_eq_x {n d S' : ℕ} (x : Fin n) :
    ((Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter fun p =>
      p.1 x = p.2 x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ p.1 y = p.2 y).card = S').card =
      d ^ n * Nat.choose (n - 1) S' * (d - 1) ^ (n - 1 - S') := by
  classical
  have hsub_card : ∀ (σ : Fin n → Fin d),
      (Finset.univ.filter fun τ : Fin n → Fin d =>
        σ x = τ x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card = S').card =
        Nat.choose (n - 1) S' * (d - 1) ^ (n - 1 - S') := by
    intro σ
    let eqOut (τ : Fin n → Fin d) : Finset (Fin n) :=
      Finset.univ.filter fun y => y ≠ x ∧ τ y = σ y
    let fiber (A : Finset (Fin n)) : Finset (Fin n → Fin d) :=
      Finset.univ.filter fun τ => τ x = σ x ∧ eqOut τ = A
    have hpart :
        (Finset.univ.filter fun τ : Fin n → Fin d =>
          σ x = τ x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card = S') =
        (Finset.powersetCard S' ((Finset.univ : Finset (Fin n)).erase x)).biUnion fiber := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, fiber, eqOut]
      constructor
      · rintro ⟨hx, hcard⟩
        refine ⟨eqOut τ, ⟨fun y hy => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1,
          Finset.mem_univ y⟩, ?_⟩, hx.symm, rfl⟩
        convert hcard using 2; ext y; simp [eqOut, eq_comm]
      · rintro ⟨A, ⟨_, hAcard⟩, hx, hEq⟩
        refine ⟨hx.symm, ?_⟩
        rw [← hAcard, ← hEq]; congr 1; ext y; simp [eq_comm]
    rw [hpart, Finset.card_biUnion]
    · have hfib : ∀ A ∈ Finset.powersetCard S' ((Finset.univ : Finset (Fin n)).erase x),
          (fiber A).card = (d - 1) ^ (n - 1 - S') := by
        intro A hA
        rw [Finset.mem_powersetCard] at hA
        have hxA : x ∉ A := fun h => (Finset.mem_erase.mp (hA.1 h)).1 rfl
        have hbi : (fiber A).card =
            Fintype.card (∀ y : {y : Fin n // y ≠ x ∧ y ∉ A}, {v : Fin d // v ≠ σ y.val}) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_of_bijective (f := fun (τ : {τ // τ ∈ fiber A})
              (y : {y : Fin n // y ≠ x ∧ y ∉ A}) => (⟨τ.val y.val, by
            have hmem := (Finset.mem_filter.mp τ.property).2.2
            intro heq
            have : y.val ∈ eqOut τ.val :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property.1, heq⟩
            rw [hmem] at this; exact y.property.2 this⟩ : {v : Fin d // v ≠ σ y.val})) ⟨?_, ?_⟩
          · intro τ₁ τ₂ heq; apply Subtype.ext; funext y
            by_cases hy : y = x
            · subst hy; exact (Finset.mem_filter.mp τ₁.property).2.1.trans
                (Finset.mem_filter.mp τ₂.property).2.1.symm
            · by_cases hyA : y ∈ A
              · have h1 : y ∈ eqOut τ₁.val := by
                  rw [(Finset.mem_filter.mp τ₁.property).2.2]; exact hyA
                have h2 : y ∈ eqOut τ₂.val := by
                  rw [(Finset.mem_filter.mp τ₂.property).2.2]; exact hyA
                exact (Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm
              · exact congrArg Subtype.val (congrFun heq ⟨y, hy, hyA⟩)
          · intro g
            let τ : Fin n → Fin d := fun y =>
              if hy : y = x then σ x
              else if hyA : y ∈ A then σ y
              else (g ⟨y, hy, hyA⟩).val
            have hτ : τ ∈ fiber A := by
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by simp [τ], ?_⟩
              ext y; simp only [eqOut, Finset.mem_filter, Finset.mem_univ, true_and, τ]
              by_cases hy : y = x
              · simp [hy, hxA]
              · by_cases hyA : y ∈ A
                · simp [hy, hyA]
                · simp [hy, hyA, (g ⟨y, hy, hyA⟩).property]
            exact ⟨⟨τ, hτ⟩, by ext ⟨y, hy, hyA⟩; simp [τ, hy, hyA]⟩
        rw [hbi, Fintype.card_pi]
        have hc : Fintype.card {y : Fin n // y ≠ x ∧ y ∉ A} = n - 1 - S' := by
          have heq : Fintype.card {y : Fin n // y ≠ x ∧ y ∉ A} =
              (((Finset.univ : Finset (Fin n)).erase x) \ A).card := by
            rw [Fintype.card_subtype]; congr 1; ext y; simp [Finset.mem_sdiff, Finset.mem_erase]
          rw [heq, Finset.card_sdiff_of_subset hA.1, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, Fintype.card_fin, hA.2]
        have hv : ∀ y : {y : Fin n // y ≠ x ∧ y ∉ A},
            Fintype.card {v : Fin d // v ≠ σ y.val} = d - 1 :=
          fun y => by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        simp only [hv, Finset.prod_const, Finset.card_univ, hc]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro A _ B _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro τ hA hB
      exact hne ((Finset.mem_filter.mp hA).2.2.symm.trans (Finset.mem_filter.mp hB).2.2)
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ σ : Fin n → Fin d,
      (∑ τ : Fin n → Fin d,
        if σ x = τ x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card = S'
        then 1 else 0) = Nat.choose (n - 1) S' * (d - 1) ^ (n - 1 - S') := fun σ => by
    rw [← Finset.card_filter]; exact hsub_card σ
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, Nat.mul_assoc]

/-- Number of pairs `(σ, τ)` disagreeing at `x` and agreeing on `S'` variables outside `x` is
`d^n * (d - 1) * choose (n - 1) S' * (d - 1)^(n - 1 - S')`. -/
private theorem card_pairs_ne_x {n d S' : ℕ} (x : Fin n) :
    ((Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter fun p =>
      p.1 x ≠ p.2 x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ p.1 y = p.2 y).card = S').card =
      d ^ n * (d - 1) * Nat.choose (n - 1) S' * (d - 1) ^ (n - 1 - S') := by
  classical
  have hsub_card : ∀ (σ : Fin n → Fin d),
      (Finset.univ.filter fun τ : Fin n → Fin d =>
        σ x ≠ τ x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card = S').card =
        (d - 1) * Nat.choose (n - 1) S' * (d - 1) ^ (n - 1 - S') := by
    intro σ
    let eqOut (τ : Fin n → Fin d) : Finset (Fin n) := Finset.univ.filter fun y => y ≠ x ∧ τ y = σ y
    let fiber (v : {v : Fin d // v ≠ σ x}) (A : Finset (Fin n)) : Finset (Fin n → Fin d) :=
      Finset.univ.filter fun τ => τ x = v.val ∧ eqOut τ = A
    have hpart :
        (Finset.univ.filter fun τ : Fin n → Fin d =>
          σ x ≠ τ x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card = S') =
        Finset.univ.biUnion fun v : {v : Fin d // v ≠ σ x} =>
          (Finset.powersetCard S' ((Finset.univ : Finset (Fin n)).erase x)).biUnion (fiber v) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, fiber, eqOut]
      constructor
      · rintro ⟨hx, hcard⟩
        refine ⟨⟨τ x, hx.symm⟩, eqOut τ, ⟨fun y hy => Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hy).2.1, Finset.mem_univ y⟩, ?_⟩, rfl, rfl⟩
        convert hcard using 2; ext y; simp [eqOut, eq_comm]
      · rintro ⟨v, A, ⟨_, hAcard⟩, htx, hEq⟩
        refine ⟨by rw [htx]; exact v.property.symm, ?_⟩
        rw [← hAcard, ← hEq]; congr 1; ext y; simp [eq_comm]
    rw [hpart, Finset.card_biUnion]
    · have hv_eq : ∀ v : {v : Fin d // v ≠ σ x},
          ((Finset.powersetCard S' ((Finset.univ : Finset (Fin n)).erase x)).biUnion
            (fiber v)).card =
            Nat.choose (n - 1) S' * (d - 1) ^ (n - 1 - S') := by
        intro v
        rw [Finset.card_biUnion]
        · have hfib : ∀ A ∈ Finset.powersetCard S' ((Finset.univ : Finset (Fin n)).erase x),
              (fiber v A).card = (d - 1) ^ (n - 1 - S') := by
            intro A hA
            rw [Finset.mem_powersetCard] at hA
            have hxA : x ∉ A := fun h => (Finset.mem_erase.mp (hA.1 h)).1 rfl
            have hbi : (fiber v A).card =
                Fintype.card (∀ y : {y : Fin n // y ≠ x ∧ y ∉ A}, {w : Fin d // w ≠ σ y.val}) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_of_bijective (f := fun (τ : {τ // τ ∈ fiber v A})
                  (y : {y : Fin n // y ≠ x ∧ y ∉ A}) => (⟨τ.val y.val, by
                have hmem := (Finset.mem_filter.mp τ.property).2.2
                intro heq
                have : y.val ∈ eqOut τ.val :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property.1, heq⟩
                rw [hmem] at this; exact y.property.2 this⟩ : {w : Fin d // w ≠ σ y.val})) ⟨?_, ?_⟩
              · intro τ₁ τ₂ heq; apply Subtype.ext; funext y
                by_cases hy : y = x
                · subst hy; exact (Finset.mem_filter.mp τ₁.property).2.1.trans
                    (Finset.mem_filter.mp τ₂.property).2.1.symm
                · by_cases hyA : y ∈ A
                  · have h1 : y ∈ eqOut τ₁.val := by
                      rw [(Finset.mem_filter.mp τ₁.property).2.2]; exact hyA
                    have h2 : y ∈ eqOut τ₂.val := by
                      rw [(Finset.mem_filter.mp τ₂.property).2.2]; exact hyA
                    exact (Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm
                  · exact congrArg Subtype.val (congrFun heq ⟨y, hy, hyA⟩)
              · intro g
                let τ : Fin n → Fin d := fun y =>
                  if hy : y = x then v.val else if hyA : y ∈ A then σ y else (g ⟨y, hy, hyA⟩).val
                have hτ : τ ∈ fiber v A := by
                  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨by simp [τ], ?_⟩
                  ext y; simp only [eqOut, Finset.mem_filter, Finset.mem_univ, true_and, τ]
                  by_cases hy : y = x
                  · simp [hy, hxA]
                  · by_cases hyA : y ∈ A
                    · simp [hy, hyA]
                    · simp [hy, hyA, (g ⟨y, hy, hyA⟩).property]
                exact ⟨⟨τ, hτ⟩, by ext ⟨y, hy, hyA⟩; simp [τ, hy, hyA]⟩
            rw [hbi, Fintype.card_pi]
            have hc : Fintype.card {y : Fin n // y ≠ x ∧ y ∉ A} = n - 1 - S' := by
              have heq : Fintype.card {y : Fin n // y ≠ x ∧ y ∉ A} =
                  (((Finset.univ : Finset (Fin n)).erase x) \ A).card := by
                rw [Fintype.card_subtype]; congr 1; ext y; simp [Finset.mem_sdiff, Finset.mem_erase]
              rw [heq, Finset.card_sdiff_of_subset hA.1,
                Finset.card_erase_of_mem (Finset.mem_univ x),
                Finset.card_univ, Fintype.card_fin, hA.2]
            have hv' : ∀ y : {y : Fin n // y ≠ x ∧ y ∉ A},
                Fintype.card {w : Fin d // w ≠ σ y.val} = d - 1 :=
              fun y => by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
            simp only [hv', Finset.prod_const, Finset.card_univ, hc]
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        · intro A _ B _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro τ hA hB
          exact hne ((Finset.mem_filter.mp hA).2.2.symm.trans (Finset.mem_filter.mp hB).2.2)
      rw [Finset.sum_congr rfl fun v _ => hv_eq v, Finset.sum_const, Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, smul_eq_mul,
        Nat.mul_assoc]
    · intro v₁ _ v₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro τ h1 h2
      simp only [Finset.mem_biUnion, fiber, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, _, h1, _⟩; rcases h2 with ⟨_, _, _, h2, _⟩
      exact hne (Subtype.ext (h1.symm.trans h2))
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ σ : Fin n → Fin d,
      (∑ τ : Fin n → Fin d,
        if σ x ≠ τ x ∧ (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card = S'
        then 1 else 0) = (d - 1) * Nat.choose (n - 1) S' * (d - 1) ^ (n - 1 - S') := fun σ => by
    rw [← Finset.card_filter]; exact hsub_card σ
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, Nat.mul_assoc]

/-- Exact formula for the number of scopes containing `x`. -/
private theorem card_scopeIn_eq {n k : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      x ∈ Set.range s).card = Nat.choose (n - 1) (k - 1) * Nat.factorial k := by
  have h1 := card_scope_in_subset hk x ((Finset.univ : Finset (Fin n)).erase x)
    (Finset.notMem_erase x _)
  have h2 : ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      x ∈ Set.range s) =
      (Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
        x ∈ Set.range s ∧
          ∀ j : Fin k, s j ∈ insert x ((Finset.univ : Finset (Fin n)).erase x) := by
    ext s; simp [Finset.insert_erase (Finset.mem_univ x)]
  rw [h2, h1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

/-- Exact formula for the number of scopes omitting `x`. -/
private theorem card_scopeOut_eq {n k : ℕ} (x : Fin n) :
    ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      x ∉ Set.range s).card = Nat.choose (n - 1) k * Nat.factorial k := by
  have h1 := card_scope_out_subset (k := k) x ((Finset.univ : Finset (Fin n)).erase x)
    (Finset.notMem_erase x _)
  have h2 : ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      x ∉ Set.range s) =
      (Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
        x ∉ Set.range s ∧ ∀ j : Fin k, s j ∈ (Finset.univ : Finset (Fin n)).erase x := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Set.mem_range]
    exact ⟨fun h => ⟨h, fun j => ⟨fun heq => h ⟨j, heq⟩, trivial⟩⟩, fun h => h.1⟩
  rw [h2, h1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

/-- Helper algebraic identity for combining `(1 - 1/d)^(n - 1 - S') * (1/d)^S' * (d^n)^2`. -/
private theorem prob_overlap_factor_eq {n d S' : ℕ} (hd : 1 ≤ d) (hSn : S' < n) :
    (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' * ((d : ℝ) ^ n) ^ 2 =
      (d : ℝ) ^ n * (d : ℝ) * ((d : ℝ) - 1) ^ (n - 1 - S') := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
  rw [h1d, div_pow, one_div, inv_pow, ← pow_mul,
    show n * 2 = n + 1 + ((n - 1 - S') + S') by omega, pow_add, pow_add, pow_add, pow_one]
  field_simp

/-! ### Finite-`n` Conditional Bound on `¬I.IsSelfUnsatVar x` Given Fixed `J` -/

/-- The two conditional second-moment summands `T_=` and `T_≠` for overlap `S'` outside `x`. -/
noncomputable def condTEq (n d k h0 h1 : ℕ) (p : ℝ) (S' : ℕ) : ℝ :=
  (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
    (1 / (d : ℝ)) ^ S' *
    (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
    (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1

/-- Explicit formula for `condTEq`. -/
theorem condTEq_eq (n d k h0 h1 : ℕ) (p : ℝ) (S' : ℕ) :
    condTEq n d k h0 h1 p S' =
      (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' *
        (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
        (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) /
          (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1 := by
  rfl

/-- The conditional second-moment summand `T_≠` (for pairs disagreeing at `x`). -/
noncomputable def condTNe (n d k h0 : ℕ) (p : ℝ) (S' : ℕ) : ℝ :=
  (1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
    (1 / (d : ℝ)) ^ S' *
    (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0

/-- Explicit formula for `condTNe`. -/
theorem condTNe_eq (n d k h0 : ℕ) (p : ℝ) (S' : ℕ) :
    condTNe n d k h0 p S' =
      (1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' *
        (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 := by
  rfl

/-- Private helper: product constraint fiber `Ω_H` on `H = Finset.univ \ G`. -/
private noncomputable def condOmegaH {n m : ℕ} (d k t : ℕ) (x : Fin n)
    (J G : Finset (Fin m)) : Finset ((Finset.univ \ G : Finset (Fin m)) → RBConstraint n d k) :=
  Fintype.piFinset fun i : (Finset.univ \ G : Finset (Fin m)) =>
    ((if i.val ∈ J then Finset.univ.filter fun s : Fin k ↪ Fin n => x ∈ Set.range s
      else Finset.univ.filter fun s : Fin k ↪ Fin n => x ∉ Set.range s) ×ˢ
      Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).image fun p => ⟨p.1, p.2⟩

private theorem condOmegaH_eq {n m : ℕ} (d k t : ℕ) (x : Fin n) (J G : Finset (Fin m)) :
    condOmegaH d k t x J G =
      Fintype.piFinset fun i : (Finset.univ \ G : Finset (Fin m)) =>
        ((if i.val ∈ J then Finset.univ.filter fun s : Fin k ↪ Fin n => x ∈ Set.range s
          else Finset.univ.filter fun s : Fin k ↪ Fin n => x ∉ Set.range s) ×ˢ
          Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).image
            fun p => ⟨p.1, p.2⟩ :=
  rfl

/-- Helper: exact first moment of `|SolH IH|` over `Ω_H`. -/
private theorem cond_solH_first_moment {n d k m t q : ℕ} (hkn : k ≤ n - 1)
    (ht : t < d ^ k) (hd : 1 ≤ d) (x : Fin n) (J G : Finset (Fin m))
    (hGcard : G.card = q) :
    (∑ IH ∈ condOmegaH d k t x J G,
      ((Finset.univ.filter fun σ : Fin n → Fin d => ∀ i, (IH i).Satisfies σ).card : ℝ)) =
      ((condOmegaH d k t x J G).card : ℝ) *
        ((d : ℝ) ^ n * ((t : ℝ) / ((d ^ k : ℕ) : ℝ)) ^ (m - q)) := by
  classical
  rw [condOmegaH_eq]
  let u := (t : ℝ) / ((d ^ k : ℕ) : ℝ)
  let H : Finset (Fin m) := Finset.univ \ G
  let ScopeIn : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun s => x ∈ Set.range s
  let ScopeOut : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun s => x ∉ Set.range s
  let Ω_single := Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))
  let GoodH (i : H) : Finset (RBConstraint n d k) :=
    ((if i.val ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).image fun p => ⟨p.1, p.2⟩
  let Ω_H : Finset (H → RBConstraint n d k) := Fintype.piFinset GoodH
  let SolH (IH : H → RBConstraint n d k) : Finset (Fin n → Fin d) :=
    Finset.univ.filter fun σ => ∀ i : H, (IH i).Satisfies σ
  change (∑ IH ∈ Ω_H, ((SolH IH).card : ℝ)) = (Ω_H.card : ℝ) * ((d : ℝ) ^ n * u ^ (m - q))
  have hH_univ : (Finset.univ : Finset H).card = m - q := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ G),
      Finset.card_univ, Fintype.card_fin, hGcard]
  have hexpand : ∀ IH : H → RBConstraint n d k,
      ((SolH IH).card : ℝ) = ∑ σ : Fin n → Fin d,
        if ∀ i : H, (IH i).Satisfies σ then 1 else 0 := by
    intro IH; simp [SolH, Finset.sum_boole]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hterm : ∀ σ : Fin n → Fin d,
      (∑ IH ∈ Ω_H, if ∀ i : H, (IH i).Satisfies σ then (1 : ℝ) else 0) =
        (Ω_H.card : ℝ) * u ^ (m - q) := by
    intro σ
    have hprod :
        (∑ IH ∈ Ω_H, if ∀ i : H, (IH i).Satisfies σ then (1 : ℝ) else 0) =
          ∏ i : H, (((GoodH i).filter fun c => c.Satisfies σ).card : ℝ) := by
      rw [Finset.sum_boole,
        show Ω_H.filter (fun IH => ∀ i : H, (IH i).Satisfies σ) =
          Fintype.piFinset (fun i : H => (GoodH i).filter fun c => c.Satisfies σ) by
          ext IH; simp [Ω_H, Fintype.mem_piFinset, forall_and],
        Fintype.card_piFinset, Nat.cast_prod]
    rw [hprod, Fintype.card_piFinset, Nat.cast_prod, ← hH_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [GoodH]
    have h1 : (((if i.val ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).image
        (fun p => (⟨p.1, p.2⟩ : RBConstraint n d k))).filter (fun c => c.Satisfies σ) =
        (((if i.val ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).filter
          (fun p => (σ ∘ p.1) ∈ p.2)).image (fun p => ⟨p.1, p.2⟩) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_image, RBConstraint.satisfies_iff]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hsat⟩; exact ⟨p, ⟨hp, hsat⟩, rfl⟩
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩; exact ⟨⟨p, hp1, rfl⟩, hp2⟩
    have hinj : Function.Injective (fun p : (Fin k ↪ Fin n) × Finset (Fin k → Fin d) =>
        (⟨p.1, p.2⟩ : RBConstraint n d k)) :=
      fun _ _ h => Prod.ext (congrArg RBConstraint.scope h) (congrArg RBConstraint.permitted h)
    rw [h1, Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
      Finset.card_filter, Finset.sum_product, Finset.card_product,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_sum]
    have hsum_s :
        (∑ s ∈ (if i.val ∈ J then ScopeIn else ScopeOut),
          ((∑ R ∈ Ω_single, if (σ ∘ s) ∈ R then 1 else 0 : ℕ) : ℝ)) =
        (((if i.val ∈ J then ScopeIn else ScopeOut).card : ℝ) *
          ((Nat.choose (d ^ k) t : ℝ) * u)) := by
      have : ∀ s ∈ (if i.val ∈ J then ScopeIn else ScopeOut),
          ((∑ R ∈ Ω_single, if (σ ∘ s) ∈ R then 1 else 0 : ℕ) : ℝ) =
            (Nat.choose (d ^ k) t : ℝ) * u := fun s _ => by
        have hps := prob_satisfies_cond_scope (n := n) (d := d) (k := k) (t := t)
          (by omega) ht.le (by omega) s σ
        have hch_ne : (Nat.choose (d ^ k) t : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos ht.le).ne'
        have hmul := (div_eq_iff hch_ne).mp hps
        rw [← Finset.card_filter]; linarith
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    dsimp only
    rw [hsum_s]
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  ring

/-- Helper: pairwise satisfaction upper bound over `Ω_H` for fixed assignments `(σ, τ)`. -/
private theorem cond_solH_pair_le {n d k m t q : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (ht0 : 0 < t) (ht : t < d ^ k) (hd : 1 ≤ d) (x : Fin n) (J G : Finset (Fin m))
    (hGJ : G ⊆ J) (hGcard : G.card = q) (σ τ : Fin n → Fin d) :
    let u := (t : ℝ) / ((d ^ k : ℕ) : ℝ)
    let p := 1 - u
    let h0 := m - J.card
    let h1 := J.card - q
    let S' := (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card
    (∑ IH ∈ condOmegaH d k t x J G, if (∀ i, (IH i).Satisfies σ) ∧
      (∀ i, (IH i).Satisfies τ) then (1 : ℝ) else 0) ≤
      ((condOmegaH d k t x J G).card : ℝ) * u ^ (2 * (m - q)) *
        (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
        (if σ x = τ x then
          (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) /
            (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1
         else 1) := by
  classical
  intro u p h0 h1 S'
  rw [condOmegaH_eq]
  let H : Finset (Fin m) := Finset.univ \ G
  let ScopeIn : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun s => x ∈ Set.range s
  let ScopeOut : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun s => x ∉ Set.range s
  let Ω_single := Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))
  let GoodH (i : H) : Finset (RBConstraint n d k) :=
    ((if i.val ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).image fun p => ⟨p.1, p.2⟩
  let Ω_H : Finset (H → RBConstraint n d k) := Fintype.piFinset GoodH
  change (∑ IH ∈ Ω_H, if (∀ i : H, (IH i).Satisfies σ) ∧
      (∀ i : H, (IH i).Satisfies τ) then (1 : ℝ) else 0) ≤ _
  let H₀ : Finset (Fin m) := Finset.univ \ J
  let H₁ : Finset (Fin m) := J \ G
  have hH_card : H.card = m - q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ, Fintype.card_fin,
      hGcard]
  have hprod :
      (∑ IH ∈ Ω_H, if (∀ i : H, (IH i).Satisfies σ) ∧
        (∀ i : H, (IH i).Satisfies τ) then (1 : ℝ) else 0) =
        ∏ i : H, (((GoodH i).filter fun c => c.Satisfies σ ∧ c.Satisfies τ).card : ℝ) := by
    rw [Finset.sum_boole,
      show Ω_H.filter (fun IH => (∀ i : H, (IH i).Satisfies σ) ∧ (∀ i : H, (IH i).Satisfies τ)) =
        Fintype.piFinset (fun i : H => (GoodH i).filter fun c => c.Satisfies σ ∧ c.Satisfies τ) by
        ext IH; simp [Ω_H, Fintype.mem_piFinset, forall_and],
      Fintype.card_piFinset, Nat.cast_prod]
  rw [hprod]
  set q₀ := (Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ)
  set q₁ := if σ x = τ x then
    (Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ) else 0
  have hinj : Function.Injective (fun p : (Fin k ↪ Fin n) × Finset (Fin k → Fin d) =>
      (⟨p.1, p.2⟩ : RBConstraint n d k)) :=
    fun _ _ h => Prod.ext (congrArg RBConstraint.scope h) (congrArg RBConstraint.permitted h)
  have hfac : ∀ i : H,
      (((GoodH i).filter fun c => c.Satisfies σ ∧ c.Satisfies τ).card : ℝ) ≤
        ((GoodH i).card : ℝ) * u ^ 2 *
          (if i.val ∈ J then (1 + p / (1 - p) * q₁) else (1 + p / (1 - p) * q₀)) := by
    intro i
    have hGood_card : ((GoodH i).card : ℝ) =
        ((if i.val ∈ J then ScopeIn else ScopeOut).card : ℝ) * (Nat.choose (d ^ k) t : ℝ) := by
      dsimp only [GoodH]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have hfilt_eq : (((GoodH i).filter fun c => c.Satisfies σ ∧ c.Satisfies τ).card : ℝ) =
        ((((if i.val ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).filter
          fun p => (σ ∘ p.1) ∈ p.2 ∧ (τ ∘ p.1) ∈ p.2).card : ℝ) := by
      dsimp only [GoodH]
      have h1 : (((if i.val ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).image
          (fun p => (⟨p.1, p.2⟩ : RBConstraint n d k))).filter
            (fun c => c.Satisfies σ ∧ c.Satisfies τ) =
          (((if i.val ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).filter
            (fun p => (σ ∘ p.1) ∈ p.2 ∧ (τ ∘ p.1) ∈ p.2)).image (fun p => ⟨p.1, p.2⟩) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_image, RBConstraint.satisfies_iff]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hsat⟩; exact ⟨p, ⟨hp, hsat⟩, rfl⟩
        · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩; exact ⟨⟨p, hp1, rfl⟩, hp2⟩
      rw [h1, Finset.card_image_of_injective _ hinj]
    rw [hGood_card, hfilt_eq]
    have hu_pos : 0 < u :=
      div_pos (by exact_mod_cast ht0) (by exact_mod_cast pow_pos (by omega : 0 < d) k)
    have h1mp : 1 - p = u := by simp only [p]; ring
    have hch_pos : (0 : ℝ) < (Nat.choose (d ^ k) t : ℝ) := by
      exact_mod_cast Nat.choose_pos ht.le
    by_cases hJ : i.val ∈ J
    · simp only [hJ, ↓reduceIte]
      have hSI_pos : (0 : ℝ) < (ScopeIn.card : ℝ) := by
        rw [card_scopeIn_eq (by omega) x]
        exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos k)
      have hle := (div_le_iff₀ (mul_pos hSI_pos hch_pos)).mp
        (single_cond_in_both_le (by omega) (by omega) ht.le (by omega) x σ τ)
      refine hle.trans_eq ?_
      have hrew : u * q₁ + u ^ 2 * (1 - q₁) = u ^ 2 * (1 + p / (1 - p) * q₁) := by
        rw [h1mp]; have hne : u ≠ 0 := hu_pos.ne'; simp only [p]; field_simp; ring
      rw [hrew]; ring
    · simp only [hJ, ↓reduceIte]
      have hSO_pos : (0 : ℝ) < (ScopeOut.card : ℝ) := by
        rw [card_scopeOut_eq x]
        exact_mod_cast Nat.mul_pos (Nat.choose_pos hkn) (Nat.factorial_pos k)
      have hle := (div_le_iff₀ (mul_pos hSO_pos hch_pos)).mp
        (single_cond_out_both_le hkn ht.le (by omega) x σ τ)
      refine hle.trans_eq ?_
      have hrew : u * q₀ + u ^ 2 * (1 - q₀) = u ^ 2 * (1 + p / (1 - p) * q₀) := by
        rw [h1mp]; have hne : u ≠ 0 := hu_pos.ne'; simp only [p]; field_simp; ring
      rw [hrew]; ring
  have hprod_le :
      (∏ i : H, (((GoodH i).filter fun c => c.Satisfies σ ∧ c.Satisfies τ).card : ℝ)) ≤
        ∏ i : H, (((GoodH i).card : ℝ) * u ^ 2 *
          (if i.val ∈ J then (1 + p / (1 - p) * q₁) else (1 + p / (1 - p) * q₀))) := by
    have haux : ∀ s : Finset H,
        ∏ i ∈ s, (((GoodH i).filter fun c => c.Satisfies σ ∧ c.Satisfies τ).card : ℝ) ≤
          ∏ i ∈ s, (((GoodH i).card : ℝ) * u ^ 2 *
            (if i.val ∈ J then (1 + p / (1 - p) * q₁) else (1 + p / (1 - p) * q₀))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has]
        have hpos_rhs : 0 ≤ (((GoodH a).card : ℝ) * u ^ 2 *
            (if a.val ∈ J then (1 + p / (1 - p) * q₁) else (1 + p / (1 - p) * q₀))) :=
          (Nat.cast_nonneg _).trans (hfac a)
        exact mul_le_mul (hfac a) ih (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hpos_rhs
    exact haux Finset.univ
  refine hprod_le.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const, ← Nat.cast_prod, ← Fintype.card_piFinset]
  have hc1 : (Finset.univ.filter fun i : H => i.val ∈ J).card = h1 := by
    have hbi : (Finset.univ.filter fun i : H => i.val ∈ J).card = H₁.card :=
      Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_sdiff.mp i.property).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).1⟩, rfl⟩)
    rw [hbi, Finset.card_sdiff_of_subset hGJ, hGcard]
  have hc2 : (Finset.univ.filter fun i : H => i.val ∉ J).card = h0 := by
    have hbi : (Finset.univ.filter fun i : H => i.val ∉ J).card = H₀.card :=
      Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
            fun hg => (Finset.mem_sdiff.mp hi).2 (hGJ hg)⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩, rfl⟩)
    rw [hbi, Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  have hc3 : (Finset.univ : Finset H).card = m - q := by
    rw [Finset.card_univ, Fintype.card_coe, hH_card]
  rw [hc1, hc2, hc3, ← pow_mul]
  by_cases hx : σ x = τ x
  · simp only [hx, ↓reduceIte, q₁, q₀, S']; ring
  · simp only [hx, ↓reduceIte, q₁, mul_zero, add_zero, one_pow, q₀, S']; ring

/-- Helper: second moment upper bound of `|SolH IH|` over `Ω_H`. -/
private theorem cond_solH_second_moment {n d k m t q : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (ht0 : 0 < t) (ht : t < d ^ k) (hd : 1 ≤ d) (x : Fin n) (J G : Finset (Fin m))
    (hGJ : G ⊆ J) (hGcard : G.card = q) :
    (∑ IH ∈ condOmegaH d k t x J G,
      ((Finset.univ.filter fun σ : Fin n → Fin d => ∀ i, (IH i).Satisfies σ).card : ℝ) ^ 2) ≤
      ((condOmegaH d k t x J G).card : ℝ) *
        ((d : ℝ) ^ n * ((t : ℝ) / ((d ^ k : ℕ) : ℝ)) ^ (m - q)) ^ 2 *
        (∑ S' ∈ Finset.range n,
          (condTEq n d k (m - J.card) (J.card - q) (1 - (t : ℝ) / ((d ^ k : ℕ) : ℝ)) S' +
            condTNe n d k (m - J.card) (1 - (t : ℝ) / ((d ^ k : ℕ) : ℝ)) S')) := by
  classical
  let u := (t : ℝ) / ((d ^ k : ℕ) : ℝ)
  let p := 1 - u
  let h0 := m - J.card
  let h1 := J.card - q
  let E₀ := (d : ℝ) ^ n * u ^ (m - q)
  let H : Finset (Fin m) := Finset.univ \ G
  let Ω_H : Finset (H → RBConstraint n d k) := condOmegaH d k t x J G
  let SolH (IH : H → RBConstraint n d k) : Finset (Fin n → Fin d) :=
    Finset.univ.filter fun σ => ∀ i : H, (IH i).Satisfies σ
  change (∑ IH ∈ Ω_H, ((SolH IH).card : ℝ) ^ 2) ≤
    (Ω_H.card : ℝ) * E₀ ^ 2 *
      (∑ S' ∈ Finset.range n, (condTEq n d k h0 h1 p S' + condTNe n d k h0 p S'))
  have hsq : ∀ IH : H → RBConstraint n d k,
      ((SolH IH).card : ℝ) ^ 2 =
        ∑ pr : (Fin n → Fin d) × (Fin n → Fin d),
          if (∀ i : H, (IH i).Satisfies pr.1) ∧ (∀ i : H, (IH i).Satisfies pr.2) then 1 else 0 := by
    intro IH
    have h1 : ((SolH IH).card : ℝ) = ∑ σ : Fin n → Fin d,
        if ∀ i : H, (IH i).Satisfies σ then 1 else 0 := by
      simp [SolH, Finset.sum_boole]
    rw [sq, h1, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp_all
  simp_rw [hsq]; rw [Finset.sum_comm]
  let fS (S' : ℕ) : ℝ :=
    (Ω_H.card : ℝ) * u ^ (2 * (m - q)) *
      (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0
  let gS (S' : ℕ) : ℝ :=
    (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1
  let ov (pr : (Fin n → Fin d) × (Fin n → Fin d)) : ℕ :=
    (Finset.univ.filter fun y : Fin n => y ≠ x ∧ pr.1 y = pr.2 y).card
  refine (Finset.sum_le_sum fun pr _ =>
    cond_solH_pair_le hk2 hkn ht0 ht hd x J G hGJ hGcard pr.1 pr.2).trans_eq ?_
  have hsplit_x :
      (∑ pr : (Fin n → Fin d) × (Fin n → Fin d),
        fS (ov pr) * (if pr.1 x = pr.2 x then gS (ov pr) else 1)) =
      (∑ S' ∈ Finset.range n,
        (((Finset.univ.filter fun pr : (Fin n → Fin d) × (Fin n → Fin d) =>
            pr.1 x = pr.2 x ∧ ov pr = S').card : ℝ) * (fS S' * gS S'))) +
      (∑ S' ∈ Finset.range n,
        (((Finset.univ.filter fun pr : (Fin n → Fin d) × (Fin n → Fin d) =>
            pr.1 x ≠ pr.2 x ∧ ov pr = S').card : ℝ) * fS S')) := by
    have hfib_maps : ∀ pr : (Fin n → Fin d) × (Fin n → Fin d), ov pr ∈ Finset.range n := fun pr =>
      Finset.mem_range.mpr (by
        have hsub : (Finset.univ.filter fun y : Fin n => y ≠ x ∧ pr.1 y = pr.2 y) ⊆
            (Finset.univ : Finset (Fin n)).erase x := fun y hy =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, Finset.mem_univ y⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
        dsimp only [ov]; omega)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun pr : (Fin n → Fin d) × (Fin n → Fin d) => pr.1 x = pr.2 x)]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := ov) (fun pr _ => hfib_maps pr)]
      refine Finset.sum_congr rfl fun S' _ => ?_
      have hcongr : ∀ pr ∈ (Finset.univ.filter fun pr : (Fin n → Fin d) × (Fin n → Fin d) =>
          pr.1 x = pr.2 x).filter (fun pr => ov pr = S'),
          fS (ov pr) * (if pr.1 x = pr.2 x then gS (ov pr) else 1) = fS S' * gS S' := by
        intro pr hpr; rw [Finset.mem_filter, Finset.mem_filter] at hpr
        rw [ite_eq_left hpr.1.2, hpr.2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := ov) (fun pr _ => hfib_maps pr)]
      refine Finset.sum_congr rfl fun S' _ => ?_
      have hcongr : ∀ pr ∈ (Finset.univ.filter fun pr : (Fin n → Fin d) × (Fin n → Fin d) =>
          ¬pr.1 x = pr.2 x).filter (fun pr => ov pr = S'),
          fS (ov pr) * (if pr.1 x = pr.2 x then gS (ov pr) else 1) = fS S' := by
        intro pr hpr; rw [Finset.mem_filter, Finset.mem_filter] at hpr
        rw [ite_eq_right hpr.1.2, hpr.2, mul_one]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  rw [hsplit_x, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' hS' => ?_
  have hSn : S' < n := Finset.mem_range.mp hS'
  rw [card_pairs_eq_x x, card_pairs_ne_x x]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hfactor1 := prob_overlap_factor_eq hd hSn
  unfold condTEq condTNe E₀
  dsimp only [fS, gS]
  push_cast [Nat.cast_sub hd]
  have hrew_u : u ^ (2 * (m - q)) = (u ^ (m - q)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hrew_u]
  calc _ = (Nat.choose (n - 1) S' : ℝ) * ((d : ℝ) ^ n * (d : ℝ) * ((d : ℝ) - 1) ^ (n - 1 - S')) *
          (1 / (d : ℝ)) * (Ω_H.card : ℝ) * (u ^ (m - q)) ^ 2 *
          (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
          (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) /
            (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1 +
          (Nat.choose (n - 1) S' : ℝ) * ((d : ℝ) ^ n * (d : ℝ) * ((d : ℝ) - 1) ^ (n - 1 - S')) *
          (1 - 1 / (d : ℝ)) * (Ω_H.card : ℝ) * (u ^ (m - q)) ^ 2 *
          (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 := by
        have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
        rw [h1d]; field_simp
    _ = _ := by rw [← hfactor1]; ring

/-- Helper: collision-set average bound over `Ω_H ×ˢ Ω_sG`. -/
private theorem cond_collSet_avg_le {n d k m t q : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (ht0 : 0 < t) (ht : t < d ^ k) (hd : 1 ≤ d) (x : Fin n) (J G : Finset (Fin m))
    (hGJ : G ⊆ J) (hGcard : G.card = q) :
    let Ω_H := condOmegaH d k t x J G
    let Ω_sG : Finset (G → (Fin k ↪ Fin n)) :=
      Fintype.piFinset (fun _ : G => Finset.univ.filter fun s : Fin k ↪ Fin n => x ∈ Set.range s)
    let CollSet (cfg : ((Finset.univ \ G : Finset (Fin m)) → RBConstraint n d k) ×
        (G → (Fin k ↪ Fin n))) : Finset ((Fin n → Fin d) × (Fin n → Fin d)) :=
      ((Finset.univ.filter fun σ : Fin n → Fin d => ∀ i, (cfg.1 i).Satisfies σ) ×ˢ
        (Finset.univ.filter fun σ : Fin n → Fin d => ∀ i, (cfg.1 i).Satisfies σ)).filter fun pr =>
        pr.1 ≠ pr.2 ∧ ∃ j : G, (pr.1 ∘ cfg.2 j) = (pr.2 ∘ cfg.2 j)
    (∑ cfg ∈ Ω_H ×ˢ Ω_sG, ((CollSet cfg).card : ℝ)) ≤
      ((Ω_H ×ˢ Ω_sG).card : ℝ) * (q : ℝ) *
        ((d : ℝ) ^ n * ((t : ℝ) / ((d ^ k : ℕ) : ℝ)) ^ (m - q)) ^ 2 *
        (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
          condTEq n d k (m - J.card) (J.card - q) (1 - (t : ℝ) / ((d ^ k : ℕ) : ℝ)) S' *
            ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) := by
  classical
  intro Ω_H Ω_sG CollSet
  let H : Finset (Fin m) := Finset.univ \ G
  let ScopeIn : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun s => x ∈ Set.range s
  let u := (t : ℝ) / ((d ^ k : ℕ) : ℝ)
  let p := 1 - u
  let E₀ := (d : ℝ) ^ n * u ^ (m - q)
  let h0 := m - J.card
  let h1 := J.card - q
  change (∑ cfg ∈ Ω_H ×ˢ Ω_sG, ((CollSet cfg).card : ℝ)) ≤
    ((Ω_H ×ˢ Ω_sG).card : ℝ) * (q : ℝ) * E₀ ^ 2 *
      (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
        condTEq n d k h0 h1 p S' *
          ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)))
  let ov (pr : (Fin n → Fin d) × (Fin n → Fin d)) : ℕ :=
    (Finset.univ.filter fun y : Fin n => y ≠ x ∧ pr.1 y = pr.2 y).card
  have hstep1 :
      (∑ cfg ∈ Ω_H ×ˢ Ω_sG, ((CollSet cfg).card : ℝ)) ≤
        ∑ j : G, ∑ pr ∈ (Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
            (fun pr => pr.1 ≠ pr.2),
          (∑ IH ∈ Ω_H, if (∀ i : H, (IH i).Satisfies pr.1) ∧
            (∀ i : H, (IH i).Satisfies pr.2) then (1 : ℝ) else 0) *
          (∑ sG ∈ Ω_sG, if pr.1 ∘ sG j = pr.2 ∘ sG j then (1 : ℝ) else 0) := by
    have hpoint : ∀ cfg ∈ Ω_H ×ˢ Ω_sG,
        ((CollSet cfg).card : ℝ) ≤
          ∑ j : G, ∑ pr ∈ (Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
              (fun pr => pr.1 ≠ pr.2),
            if ((∀ i : H, (cfg.1 i).Satisfies pr.1) ∧ (∀ i : H, (cfg.1 i).Satisfies pr.2)) ∧
              pr.1 ∘ cfg.2 j = pr.2 ∘ cfg.2 j then (1 : ℝ) else 0 := by
      intro cfg _
      rw [Finset.sum_comm]
      have hcoll_eq : CollSet cfg =
          ((Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
            fun pr => pr.1 ≠ pr.2).filter fun pr =>
              ((∀ i : H, (cfg.1 i).Satisfies pr.1) ∧ (∀ i : H, (cfg.1 i).Satisfies pr.2)) ∧
              ∃ j : G, pr.1 ∘ cfg.2 j = pr.2 ∘ cfg.2 j := by
        ext pr
        simp only [CollSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne, hex⟩; exact ⟨hne, ⟨h1, h2⟩, hex⟩
        · rintro ⟨hne, ⟨h1, h2⟩, hex⟩; exact ⟨⟨h1, h2⟩, hne, hex⟩
      rw [hcoll_eq, ← Finset.sum_boole]
      refine Finset.sum_le_sum fun pr _ => ?_
      by_cases h : ((∀ i : H, (cfg.1 i).Satisfies pr.1) ∧ (∀ i : H, (cfg.1 i).Satisfies pr.2)) ∧
          ∃ j : G, pr.1 ∘ cfg.2 j = pr.2 ∘ cfg.2 j
      · rw [ite_eq_left h]
        rcases h.2 with ⟨j₀, hj₀⟩
        refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀))
        simp [h.1, hj₀]
      · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc _ ≤ ∑ cfg ∈ Ω_H ×ˢ Ω_sG, ∑ j : G,
            ∑ pr ∈ (Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
              (fun pr => pr.1 ≠ pr.2),
              if ((∀ i : H, (cfg.1 i).Satisfies pr.1) ∧ (∀ i : H, (cfg.1 i).Satisfies pr.2)) ∧
                pr.1 ∘ cfg.2 j = pr.2 ∘ cfg.2 j then (1 : ℝ) else 0 := Finset.sum_le_sum hpoint
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pr _ => ?_
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun IH _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sG _ => by split_ifs <;> simp_all
  have hsG_sum : ∀ (j : G) (pr : (Fin n → Fin d) × (Fin n → Fin d)),
      (∑ sG ∈ Ω_sG, if pr.1 ∘ sG j = pr.2 ∘ sG j then (1 : ℝ) else 0) =
        (Ω_sG.card : ℝ) *
          (if pr.1 x = pr.2 x then
            (Nat.choose (ov pr) (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ) else 0) := by
    intro j pr
    let A := Finset.univ.filter fun y : Fin n => y ≠ x ∧ pr.1 y = pr.2 y
    have hcard_agree : ((ScopeIn.filter fun s : Fin k ↪ Fin n => pr.1 ∘ s = pr.2 ∘ s).card : ℝ) =
        (ScopeIn.card : ℝ) *
          (if pr.1 x = pr.2 x then (Nat.choose A.card (k - 1) : ℝ) /
            (Nat.choose (n - 1) (k - 1) : ℝ) else 0) := by
      have hSI_eq := card_scopeIn_eq (by omega : 1 ≤ k) x
      by_cases hx : pr.1 x = pr.2 x
      · rw [ite_eq_left hx]
        have hsub : ScopeIn.filter (fun s : Fin k ↪ Fin n => pr.1 ∘ s = pr.2 ∘ s) =
            (Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
              x ∈ Set.range s ∧ ∀ i : Fin k, s i ∈ insert x A := by
          ext s; simp only [ScopeIn, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, A]
          constructor
          · rintro ⟨hs, heq⟩; refine ⟨hs, fun i => ?_⟩
            by_cases hi : s i = x
            · exact Or.inl hi
            · exact Or.inr ⟨hi, congrFun heq i⟩
          · rintro ⟨hs, hall⟩; refine ⟨hs, funext fun i => ?_⟩
            dsimp only [Function.comp_apply]
            rcases hall i with hi | ⟨_, hi⟩
            · rw [hi]; exact hx
            · exact hi
        rw [hsub, card_scope_in_subset (by omega : 1 ≤ k) x A (by simp [A]), hSI_eq,
          Nat.cast_mul, Nat.cast_mul]
        have hch_ne : (Nat.choose (n - 1) (k - 1) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ n - 1)).ne'
        field_simp
      · rw [ite_eq_right hx, mul_zero]
        have hemp : ScopeIn.filter (fun s : Fin k ↪ Fin n => pr.1 ∘ s = pr.2 ∘ s) = ∅ := by
          ext s; simp only [ScopeIn, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          rintro ⟨i, hi⟩ heq; exact hx (by simpa [hi] using congrFun heq i)
        simp [hemp]
    rw [Finset.sum_boole,
      show Ω_sG.filter (fun sG => pr.1 ∘ sG j = pr.2 ∘ sG j) =
        Fintype.piFinset (fun j' : G => if j' = j then ScopeIn.filter
          (fun s : Fin k ↪ Fin n => pr.1 ∘ s = pr.2 ∘ s) else ScopeIn) by
        ext sG; simp only [Ω_sG, Finset.mem_filter, Fintype.mem_piFinset]; constructor
        · intro ⟨h1, h2⟩ j'; by_cases hjj : j' = j
          · subst hjj; simpa [ScopeIn, h2] using h1 j'
          · simpa [ScopeIn, hjj] using h1 j'
        · intro h; refine ⟨fun j' => ?_, ?_⟩
          · have h' := h j'
            split_ifs at h'
            · exact Finset.mem_filter.mp (Finset.mem_filter.mp h').1
            · exact Finset.mem_filter.mp h'
          · have hj := h j; simp only [↓reduceIte] at hj; exact (Finset.mem_filter.mp hj).2,
      Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ite_eq_left rfl, Nat.cast_mul, hcard_agree]
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hprod_eq : (∏ j' ∈ Finset.univ.erase j,
          (if j' = j then ScopeIn.filter (fun s : Fin k ↪ Fin n => pr.1 ∘ s = pr.2 ∘ s)
            else ScopeIn).card) =
        ∏ j' ∈ Finset.univ.erase j, ScopeIn.card :=
      Finset.prod_congr rfl fun j' hj' => by rw [ite_eq_right (Finset.mem_erase.mp hj').1]
    rw [hprod_eq, Nat.cast_mul]; dsimp only [A, ov]; ring
  refine hstep1.trans ?_
  let termS (S' : ℕ) : ℝ :=
    (Ω_H.card : ℝ) * (Ω_sG.card : ℝ) * u ^ (2 * (m - q)) *
      (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
      (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1 *
      ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))
  have hinner_bound : ∀ j : G,
      (∑ pr ∈ (Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
        (fun pr => pr.1 ≠ pr.2),
        (∑ IH ∈ Ω_H, if (∀ i : H, (IH i).Satisfies pr.1) ∧
          (∀ i : H, (IH i).Satisfies pr.2) then (1 : ℝ) else 0) *
        (∑ sG ∈ Ω_sG, if pr.1 ∘ sG j = pr.2 ∘ sG j then (1 : ℝ) else 0)) ≤
      ((Ω_H ×ˢ Ω_sG).card : ℝ) * E₀ ^ 2 *
        (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
          condTEq n d k h0 h1 p S' *
            ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) := by
    intro j
    simp_rw [hsG_sum j]
    have hterm_le : ∀ pr ∈ (Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
        (fun pr => pr.1 ≠ pr.2),
        (∑ IH ∈ Ω_H, if (∀ i : H, (IH i).Satisfies pr.1) ∧
          (∀ i : H, (IH i).Satisfies pr.2) then (1 : ℝ) else 0) *
          ((Ω_sG.card : ℝ) *
            (if pr.1 x = pr.2 x then
              (Nat.choose (ov pr) (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ) else 0)) ≤
        if pr.1 x = pr.2 x then termS (ov pr) else 0 := by
      intro pr _
      by_cases hx : pr.1 x = pr.2 x
      · simp only [hx, ↓reduceIte]
        have hpair_pr := cond_solH_pair_le hk2 hkn ht0 ht hd x J G hGJ hGcard pr.1 pr.2
        simp only [hx, ↓reduceIte] at hpair_pr
        have hmul := mul_le_mul_of_nonneg_right hpair_pr
          (show 0 ≤ (Ω_sG.card : ℝ) *
            ((Nat.choose (ov pr) (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)) by positivity)
        dsimp only [termS]; linarith
      · simp [hx]
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [← Finset.sum_filter, Finset.filter_filter]
    have hfib_zero :
        (∑ pr ∈ (Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
            (fun pr => pr.1 ≠ pr.2 ∧ pr.1 x = pr.2 x), termS (ov pr)) =
        ∑ S' ∈ Finset.Icc (k - 1) (n - 2),
          (((Finset.univ.filter fun pr : (Fin n → Fin d) × (Fin n → Fin d) =>
              pr.1 x = pr.2 x ∧ ov pr = S').card : ℝ) * termS S') := by
      have hlt_nm1 : ∀ pr ∈ (Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).filter
          (fun pr => pr.1 ≠ pr.2 ∧ pr.1 x = pr.2 x), ov pr ∈ Finset.range (n - 1) := by
        intro pr hpr
        rcases (Finset.mem_filter.mp hpr).2 with ⟨hne, hx⟩
        have hne_y : ∃ y : Fin n, y ≠ x ∧ pr.1 y ≠ pr.2 y := by
          by_contra hall; push Not at hall; apply hne; funext y
          by_cases hy : y = x
          · exact hy ▸ hx
          · exact hall y hy
        rcases hne_y with ⟨y₀, hy₀, hdy₀⟩
        have hsub : (Finset.univ.filter fun y : Fin n => y ≠ x ∧ pr.1 y = pr.2 y) ⊂
            (Finset.univ : Finset (Fin n)).erase x := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y₀, Finset.mem_erase.mpr ⟨hy₀, Finset.mem_univ y₀⟩, by simp [hdy₀]⟩
          · intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1,
            Finset.mem_univ y⟩
        have hlt := Finset.card_lt_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hlt
        exact Finset.mem_range.mpr hlt
      rw [← Finset.sum_fiberwise_of_maps_to (g := ov) hlt_nm1]
      have hdrop :
          (∑ S' ∈ Finset.range (n - 1),
            ∑ pr ∈ ((Finset.univ.filter fun pr : (Fin n → Fin d) × (Fin n → Fin d) =>
                pr.1 ≠ pr.2 ∧ pr.1 x = pr.2 x).filter fun pr => ov pr = S'), termS (ov pr)) =
          ∑ S' ∈ Finset.Icc (k - 1) (n - 2),
            ∑ pr ∈ ((Finset.univ.filter fun pr : (Fin n → Fin d) × (Fin n → Fin d) =>
                pr.1 ≠ pr.2 ∧ pr.1 x = pr.2 x).filter fun pr => ov pr = S'), termS S' := by
        rw [← Finset.sum_subset (s₁ := Finset.Icc (k - 1) (n - 2)) (s₂ := Finset.range (n - 1))
          (fun S' hS' => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hS').2; omega))]
        · refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun pr hpr => ?_
          rw [(Finset.mem_filter.mp hpr).2]
        · intro S' hSr hSnot
          have hSlt : S' < k - 1 := by
            have := Finset.mem_range.mp hSr; rw [Finset.mem_Icc] at hSnot; omega
          refine Finset.sum_eq_zero fun pr hpr => ?_
          rw [(Finset.mem_filter.mp hpr).2]
          simp [termS, Nat.choose_eq_zero_of_lt hSlt]
      rw [hdrop]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
      congr 1; congr 1; congr 1; ext pr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hx⟩, hcard⟩; exact ⟨hx, hcard⟩
      · rintro ⟨hx, hcard⟩
        refine ⟨⟨?_, hx⟩, hcard⟩
        intro heq
        have hcard_eq : ov pr = n - 1 := by
          have : (Finset.univ.filter fun y : Fin n => y ≠ x ∧ pr.1 y = pr.2 y) =
              (Finset.univ : Finset (Fin n)).erase x := by
            ext y; simp [Finset.mem_erase, heq]
          dsimp only [ov]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, Fintype.card_fin]
        have hlt := (Finset.mem_Icc.mp hS').2
        omega
    rw [hfib_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' hS' => ?_
    have hSn : S' < n := by have := (Finset.mem_Icc.mp hS').2; omega
    rw [card_pairs_eq_x x, Finset.card_product, Nat.cast_mul]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd_cancel : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    have hfactor1 := prob_overlap_factor_eq hd hSn
    unfold condTEq E₀
    dsimp only [termS]
    push_cast [Nat.cast_sub hd]
    have hrew_u : u ^ (2 * (m - q)) = (u ^ (m - q)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hrew_u]
    calc _ = (Nat.choose (n - 1) S' : ℝ) * ((d : ℝ) ^ n * ((d : ℝ) - 1) ^ (n - 1 - S')) *
            (Ω_H.card : ℝ) * (Ω_sG.card : ℝ) * (u ^ (m - q)) ^ 2 *
            (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
            (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) /
              (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1 *
            ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)) * 1 := by ring
      _ = (Nat.choose (n - 1) S' : ℝ) * ((d : ℝ) ^ n * ((d : ℝ) - 1) ^ (n - 1 - S')) *
            (Ω_H.card : ℝ) * (Ω_sG.card : ℝ) * (u ^ (m - q)) ^ 2 *
            (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
            (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) /
              (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1 *
            ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)) *
            ((d : ℝ) * (1 / (d : ℝ))) := by rw [hd_cancel]
      _ = (Nat.choose (n - 1) S' : ℝ) * ((d : ℝ) ^ n * (d : ℝ) * ((d : ℝ) - 1) ^ (n - 1 - S')) *
            (1 / (d : ℝ)) * (Ω_H.card : ℝ) * (Ω_sG.card : ℝ) * (u ^ (m - q)) ^ 2 *
            (1 + p / (1 - p) * ((Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 *
            (1 + p / (1 - p) * ((Nat.choose S' (k - 1) : ℝ) /
              (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1 *
            ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)) := by ring
      _ = _ := by rw [← hfactor1]; ring
  calc _ ≤ ∑ _j : G, ((Ω_H ×ˢ Ω_sG).card : ℝ) * E₀ ^ 2 *
          (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
            condTEq n d k h0 h1 p S' *
              ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) :=
        Finset.sum_le_sum fun j _ => hinner_bound j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hGcard,
      nsmul_eq_mul]; ring

/-- Core finite-`n` conditional bound: for a fixed variable `x`, a fixed index subset `J` of size
`q ≤ J.card`, and a fixed `G ⊆ J` of size `q`, letting `H = univ \ G` (`h0 = m - J.card`,
`h1 = J.card - q`), `E₀ = d^n * u^(m - q)`, and `K = ⌊E₀ / 4⌋₊`:
the conditional probability of `¬I.IsSelfUnsatVar x` given `{scopeSet I x = J}` is bounded by
`4 * (∑_{S'=0}^{n-1} (condTEq S' + condTNe S') - 1) +
  4 * q * E₀ * ∑_{S'=k-1}^{n-2} condTEq S' * q₁(S') + exp(-K * ρ)`. -/
theorem prob_not_selfUnsatVar_given_J_le {n d k m t q : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (ht0 : 0 < t) (ht : t < d ^ k) (hd : 1 ≤ d) (hq : 1 ≤ q) (x : Fin n)
    (J : Finset (Fin m)) (hJq : q ≤ J.card) :
    let u := (t : ℝ) / ((d ^ k : ℕ) : ℝ)
    let p := 1 - u
    let h0 := m - J.card
    let h1 := J.card - q
    let E₀ := (d : ℝ) ^ n * u ^ (m - q)
    let K := ⌊E₀ / 4⌋₊
    let ρ := (q : ℝ) * (p - (K : ℝ) / ((d ^ k : ℕ) : ℝ)) * (u - (K : ℝ) / ((d ^ k : ℕ) : ℝ)) ^ (q -
      1)
    (hK_lt : K ≤ d ^ k) →
    (hpt : (K : ℝ) ≤ (t : ℝ)) →
    (hpf : (K : ℝ) ≤ ((d ^ k : ℕ) : ℝ) - (t : ℝ)) →
    let ScopeSet (I : RBInstance n d k m) : Finset (Fin m) :=
      Finset.univ.filter fun i => x ∈ Set.range (I.constraints i).scope
    ((modelRBPMF n d k m t (by omega) ht.le).toOuterMeasure
        {I | ScopeSet I = J ∧ ¬I.IsSelfUnsatVar x}).toReal ≤
      ((modelRBPMF n d k m t (by omega) ht.le).toOuterMeasure {I | ScopeSet I = J}).toReal *
        (4 * ((∑ S' ∈ Finset.range n, (condTEq n d k h0 h1 p S' + condTNe n d k h0 p S')) - 1) +
         4 * (q : ℝ) * E₀ *
           (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
             condTEq n d k h0 h1 p S' *
               ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) +
         Real.exp (-(K : ℝ) * ρ)) := by
  classical
  intro u p h0 h1 E₀ K ρ hK_lt hpt hpf ScopeSet
  obtain ⟨G, hGJ, hGcard⟩ := Finset.exists_subset_card_eq hJq
  let H : Finset (Fin m) := Finset.univ \ G
  let H₀ : Finset (Fin m) := Finset.univ \ J
  let H₁ : Finset (Fin m) := J \ G
  have hH_card : H.card = m - q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ, Fintype.card_fin,
      hGcard]
  have hH₀_card : H₀.card = h0 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  have hH₁_card : H₁.card = h1 := by rw [Finset.card_sdiff_of_subset hGJ, hGcard]
  let ScopeIn : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun s => x ∈ Set.range s
  let ScopeOut : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun s => x ∉ Set.range s
  let Ω_single : Finset (Finset (Fin k → Fin d)) :=
    Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))
  let GoodC (i : Fin m) : Finset (RBConstraint n d k) :=
    ((if i ∈ J then ScopeIn else ScopeOut) ×ˢ Ω_single).image fun p => ⟨p.1, p.2⟩
  let Ω_J : Finset (RBInstance n d k m) :=
    (Fintype.piFinset GoodC).map (RBInstance.equivFun n d k m).symm.toEmbedding
  have hinj : Function.Injective (fun p : (Fin k ↪ Fin n) × Finset (Fin k → Fin d) =>
      (⟨p.1, p.2⟩ : RBConstraint n d k)) :=
    fun _ _ h => Prod.ext (congrArg RBConstraint.scope h) (congrArg RBConstraint.permitted h)
  have hΩ_J_mem : ∀ I : RBInstance n d k m,
      I ∈ Ω_J ↔ (∀ i : Fin m, (I.constraints i).permitted.card = t) ∧ ScopeSet I = J := by
    intro I
    simp only [Ω_J, Finset.mem_map, Equiv.coe_toEmbedding, RBInstance.equivFun_symm_apply,
      Fintype.mem_piFinset, GoodC, Finset.mem_image, Finset.mem_product, Ω_single,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, ScopeIn, ScopeOut]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun i => ?_, ?_⟩
      · rcases hf i with ⟨⟨s, R⟩, ⟨_, hR⟩, hEq⟩; dsimp only; rw [← hEq]; exact hR
      · ext i; simp only [ScopeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hf i with ⟨⟨s, R⟩, ⟨hs, _⟩, hEq⟩; rw [← hEq]
        by_cases hJ : i ∈ J <;> simp_all
    · rintro ⟨hperm, hscope⟩
      refine ⟨I.constraints, fun i => ⟨⟨(I.constraints i).scope, (I.constraints i).permitted⟩,
        ⟨?_, hperm i⟩, by cases I.constraints i; rfl⟩, by cases I; rfl⟩
      have hmem : i ∈ ScopeSet I ↔ i ∈ J := by rw [hscope]
      simp only [ScopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hJ : i ∈ J
      · simpa [hJ] using hmem.mpr hJ
      · simpa [hJ] using mt hmem.mp hJ
  let W : ℝ := ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ ^ m
  have hW_nn : 0 ≤ W := by positivity
  have hprob_eq : ∀ P : RBInstance n d k m → Prop, [DecidablePred P] →
      ((modelRBPMF n d k m t (by omega) ht.le).toOuterMeasure {I | ScopeSet I = J ∧ P I}).toReal =
        ((Ω_J.filter P).card : ℝ) * W := by
    intro P _
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun _ _ => by simp only [Set.indicator_apply]; split_ifs <;>
        simp [PMF.apply_ne_top])]
    have h1 :
        (∑ I : RBInstance n d k m,
          (Set.indicator {I | ScopeSet I = J ∧ P I}
            (modelRBPMF n d k m t (by omega) ht.le) I).toReal) =
        ∑ I ∈ Ω_J.filter P, W := by
      rw [show Ω_J.filter P = Finset.univ.filter (fun I => I ∈ Ω_J ∧ P I) by ext I; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hJ : ScopeSet I = J ∧ P I
      · rw [Set.indicator_of_mem (show I ∈ {I | ScopeSet I = J ∧ P I} from hJ), modelRBPMF_apply]
        by_cases hperm : ∀ i : Fin m, (I.constraints i).permitted.card = t
        · have hI : I ∈ Ω_J := (hΩ_J_mem I).mpr ⟨hperm, hJ.1⟩
          rw [ite_eq_left ⟨hI, hJ.2⟩, ENNReal.toReal_prod]
          have hfac : ∀ i : Fin m,
              (singleConstraintPMF n d k t (by omega) ht.le (I.constraints i)).toReal =
                ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ := fun i => by
            rw [singleConstraintPMF_apply, ite_eq_left (hperm i), ENNReal.toReal_inv,
              ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
          simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, W]
        · have hI : I ∉ Ω_J := fun h => hperm ((hΩ_J_mem I).mp h).1
          rw [ite_eq_right (fun h => hI h.1)]
          push Not at hperm; rcases hperm with ⟨i, hi⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [singleConstraintPMF_apply, hi]),
            ENNReal.toReal_zero]
      · rw [Set.indicator_of_notMem (show I ∉ {I | ScopeSet I = J ∧ P I} from hJ),
          ENNReal.toReal_zero]
        by_cases hI : I ∈ Ω_J
        · have hscope := ((hΩ_J_mem I).mp hI).2
          have hnotP : ¬P I := fun hP => hJ ⟨hscope, hP⟩
          simp [hI, hnotP]
        · simp [hI]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hprob_J : ((modelRBPMF n d k m t (by omega) ht.le).toOuterMeasure
      {I | ScopeSet I = J}).toReal = (Ω_J.card : ℝ) * W := by
    have h := hprob_eq (fun _ => True)
    simpa using h
  rw [hprob_eq (fun I => ¬I.IsSelfUnsatVar x), hprob_J]
  have hΩ_J_card : Ω_J.card =
      ScopeIn.card ^ J.card * ScopeOut.card ^ h0 * (Nat.choose (d ^ k) t) ^ m := by
    have hcard_GoodC : ∀ i : Fin m, (GoodC i).card =
        (if i ∈ J then ScopeIn.card else ScopeOut.card) * Nat.choose (d ^ k) t := by
      intro i
      dsimp only [GoodC]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      split_ifs <;> rfl
    rw [Finset.card_map, Fintype.card_piFinset]
    simp_rw [hcard_GoodC, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hf1 : (Finset.univ.filter fun i : Fin m => i ∈ J) = J := by ext i; simp
    have hf2 : (Finset.univ.filter fun i : Fin m => i ∉ J) = H₀ := by ext i; simp [H₀]
    rw [hf1, hf2, hH₀_card]
  let GoodH (i : H) : Finset (RBConstraint n d k) := GoodC i.val
  let Ω_H : Finset (H → RBConstraint n d k) := Fintype.piFinset GoodH
  let Ω_sG : Finset (G → (Fin k ↪ Fin n)) := Fintype.piFinset (fun _ : G => ScopeIn)
  let Ω_RG : Finset (G → Finset (Fin k → Fin d)) := Fintype.piFinset (fun _ : G => Ω_single)
  let mkInst (cfg : (H → RBConstraint n d k) × (G → (Fin k ↪ Fin n)))
      (RG : G → Finset (Fin k → Fin d)) : RBInstance n d k m :=
    ⟨fun i => if hi : i ∈ G then ⟨cfg.2 ⟨i, hi⟩, RG ⟨i, hi⟩⟩
      else cfg.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  let SolH (IH : H → RBConstraint n d k) : Finset (Fin n → Fin d) :=
    Finset.univ.filter fun σ => ∀ i : H, (IH i).Satisfies σ
  let CollSet (cfg : (H → RBConstraint n d k) × (G → (Fin k ↪ Fin n))) :
      Finset ((Fin n → Fin d) × (Fin n → Fin d)) :=
    (SolH cfg.1 ×ˢ SolH cfg.1).filter fun pr =>
      pr.1 ≠ pr.2 ∧ ∃ j : G, (pr.1 ∘ cfg.2 j) = (pr.2 ∘ cfg.2 j)
  let GoodCfg (cfg : (H → RBConstraint n d k) × (G → (Fin k ↪ Fin n))) : Prop :=
    E₀ / 2 ≤ ((SolH cfg.1).card : ℝ) ∧ ((CollSet cfg).card : ℝ) ≤ E₀ / 4
  have hcard_Ω_H : Ω_H.card =
      ScopeIn.card ^ h1 * ScopeOut.card ^ h0 * (Nat.choose (d ^ k) t) ^ (m - q) := by
    have hcard_GoodH : ∀ i : H, (GoodH i).card =
        (if i.val ∈ J then ScopeIn.card else ScopeOut.card) * Nat.choose (d ^ k) t := fun i => by
      dsimp only [GoodH, GoodC]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      split_ifs <;> rfl
    rw [Fintype.card_piFinset]
    simp_rw [hcard_GoodH, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const]
    have hc1 : (Finset.univ.filter fun i : H => i.val ∈ J).card = h1 := by
      have hbi : (Finset.univ.filter fun i : H => i.val ∈ J).card = H₁.card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_sdiff.mp i.property).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).1⟩, rfl⟩)
      rw [hbi, hH₁_card]
    have hc2 : (Finset.univ.filter fun i : H => i.val ∉ J).card = h0 := by
      have hbi : (Finset.univ.filter fun i : H => i.val ∉ J).card = H₀.card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
              fun hg => (Finset.mem_sdiff.mp hi).2 (hGJ hg)⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩, rfl⟩)
      rw [hbi, hH₀_card]
    have hc3 : (Finset.univ : Finset H).card = m - q := by
      rw [Finset.card_univ, Fintype.card_coe, hH_card]
    rw [hc1, hc2, hc3]
  have hcard_Ω_sG : Ω_sG.card = ScopeIn.card ^ q := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hGcard]
  have hcard_Ω_RG : Ω_RG.card = (Nat.choose (d ^ k) t) ^ q := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hGcard,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  have hΩ_J_eq_prod : Ω_J.card = (Ω_H ×ˢ Ω_sG).card * Ω_RG.card := by
    rw [Finset.card_product, hΩ_J_card, hcard_Ω_H, hcard_Ω_sG, hcard_Ω_RG]
    have hJq' : J.card = h1 + q := by omega
    have hmq' : m = (m - q) + q := by
      have : J.card ≤ m := (Finset.card_le_univ J).trans_eq (Fintype.card_fin m)
      omega
    conv_lhs => rw [hJq', hmq']
    rw [pow_add, pow_add]; ring
  have hbad_card :
      ((Ω_J.filter fun I => ¬I.IsSelfUnsatVar x).card : ℝ) ≤
        (((Ω_H ×ˢ Ω_sG).filter fun cfg => ¬GoodCfg cfg).card : ℝ) * (Ω_RG.card : ℝ) +
        (((Ω_H ×ˢ Ω_sG).card : ℝ) * ((Ω_RG.card : ℝ) * Real.exp (-(K : ℝ) * ρ))) := by
    have hsplit : (Ω_J.filter fun I => ¬I.IsSelfUnsatVar x).card =
        ∑ cfg ∈ Ω_H ×ˢ Ω_sG,
          (Ω_RG.filter fun RG => ¬(mkInst cfg RG).IsSelfUnsatVar x).card := by
      have hbi :
          (Ω_J.filter fun I => ¬I.IsSelfUnsatVar x).card =
            (((Ω_H ×ˢ Ω_sG) ×ˢ Ω_RG).filter fun pr =>
              ¬(mkInst pr.1 pr.2).IsSelfUnsatVar x).card := by
        refine Finset.card_bij (fun I _ =>
          ((fun i : H => I.constraints i.val, fun j : G => (I.constraints j.val).scope),
            fun j : G => (I.constraints j.val).permitted)) ?_ ?_ ?_
        · intro I hI
          rcases Finset.mem_filter.mp hI with ⟨hIJ, hnot⟩
          have hmem := (hΩ_J_mem I).mp hIJ
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
            ?_⟩, ?_⟩
          · rw [Fintype.mem_piFinset]; intro i
            simp only [GoodH, GoodC, Finset.mem_image, Finset.mem_product, Ω_single,
              Finset.mem_powersetCard, Finset.subset_univ, true_and, ScopeIn, ScopeOut]
            refine ⟨⟨(I.constraints i.val).scope, (I.constraints i.val).permitted⟩,
              ⟨?_, hmem.1 i.val⟩, by cases I.constraints i.val; rfl⟩
            have hs : i.val ∈ ScopeSet I ↔ i.val ∈ J := by rw [hmem.2]
            simp only [ScopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            by_cases hJ : i.val ∈ J
            · simpa [hJ] using hs.mpr hJ
            · simpa [hJ] using mt hs.mp hJ
          · rw [Fintype.mem_piFinset]; intro j
            have hs : j.val ∈ ScopeSet I := by rw [hmem.2]; exact hGJ j.property
            simpa [ScopeIn, ScopeSet] using hs
          · rw [Fintype.mem_piFinset]; intro j
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hmem.1 j.val⟩
          · have hEq : mkInst (fun i : H => I.constraints i.val,
                fun j : G => (I.constraints j.val).scope)
                (fun j : G => (I.constraints j.val).permitted) = I := by
              apply RBInstance.ext; funext i
              by_cases hi : i ∈ G <;> simp [mkInst, hi]
            rwa [hEq]
        · intro I₁ _ I₂ _ hEq
          have h1 := congrArg (fun pr => pr.1.1) hEq
          have h2 := congrArg (fun pr => pr.1.2) hEq
          have h3 := congrArg (fun pr => pr.2) hEq
          apply RBInstance.ext; funext i; apply RBConstraint.ext
          · by_cases hi : i ∈ G
            · exact congrFun h2 ⟨i, hi⟩
            · exact congrArg RBConstraint.scope (congrFun h1 ⟨i,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
          · by_cases hi : i ∈ G
            · exact congrFun h3 ⟨i, hi⟩
            · exact congrArg RBConstraint.permitted (congrFun h1 ⟨i,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        · intro pr hp
          rcases Finset.mem_filter.mp hp with ⟨hprod, hnot⟩
          rcases Finset.mem_product.mp hprod with ⟨hcfg, hRG⟩
          rcases Finset.mem_product.mp hcfg with ⟨hIH, hsG⟩
          rw [Fintype.mem_piFinset] at hIH hsG hRG
          refine ⟨mkInst pr.1 pr.2, Finset.mem_filter.mpr ⟨(hΩ_J_mem _).mpr ⟨?_, ?_⟩, hnot⟩, ?_⟩
          · intro i; by_cases hi : i ∈ G
            · simp only [mkInst, dite_eq_left hi]
              exact (Finset.mem_powersetCard.mp (hRG ⟨i, hi⟩)).2
            · simp only [mkInst, dite_eq_right hi]
              rcases Finset.mem_image.mp (hIH ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
                hi⟩⟩) with ⟨⟨s, R⟩, hpair, hEq⟩
              rw [← hEq]; exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpair).2).2
          · ext i; simp only [ScopeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ G
            · simp only [mkInst, dite_eq_left hi]
              exact ⟨fun _ => hGJ hi, fun _ => (Finset.mem_filter.mp (hsG ⟨i, hi⟩)).2⟩
            · simp only [mkInst, dite_eq_right hi]
              rcases Finset.mem_image.mp (hIH ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
                hi⟩⟩) with ⟨⟨s, R⟩, hpair, hEq⟩
              have hs := (Finset.mem_product.mp hpair).1
              rw [← hEq]; by_cases hJ : i ∈ J <;> simp_all [ScopeIn, ScopeOut]
          · refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
              (funext fun j => ?_)
            · have hi : i.val ∉ G := (Finset.mem_sdiff.mp i.property).2
              simp [mkInst, hi]
            · simp [mkInst, j.property]
            · simp [mkInst, j.property]
      rw [hbi, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun cfg _ => by rw [Finset.card_filter]
    rw [hsplit, Nat.cast_sum]
    have hterm : ∀ cfg ∈ Ω_H ×ˢ Ω_sG,
        ((Ω_RG.filter fun RG => ¬(mkInst cfg RG).IsSelfUnsatVar x).card : ℝ) ≤
          (if ¬GoodCfg cfg then (Ω_RG.card : ℝ)
           else (Ω_RG.card : ℝ) * Real.exp (-(K : ℝ) * ρ)) := by
      intro cfg hcfg
      by_cases hG : GoodCfg cfg
      · rw [ite_eq_right (not_not.mpr hG)]
        obtain ⟨B, hBsub, hBind, hBcard⟩ := exists_noncolliding_subset (SolH cfg.1)
          (fun σ τ => ∃ j : G, (σ ∘ cfg.2 j) = (τ ∘ cfg.2 j))
        have hK_le_B : K ≤ B.card := by
          have h1 : E₀ / 4 ≤ (B.card : ℝ) := by
            have hcard_r : ((SolH cfg.1).card : ℝ) ≤ (B.card : ℝ) + ((CollSet cfg).card : ℝ) := by
              rw [Finset.product_eq_sprod] at hBcard
              exact_mod_cast hBcard
            linarith [hG.1, hG.2]
          exact Nat.floor_le_of_le h1
        let eB : Fin B.card ≃ {σ : Fin n → Fin d // σ ∈ B} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
        let eG : Fin q ≃ G :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hGcard])).symm
        let a : Fin K → Fin q → (Fin k → Fin d) := fun ℓ j =>
          (eB (Fin.castLE hK_le_B ℓ)).val ∘ cfg.2 (eG j)
        have ha_inj : ∀ j : Fin q, Function.Injective fun ℓ : Fin K => a ℓ j := by
          intro j ℓ₁ ℓ₂ heq
          by_contra hne
          have hBne : (eB (Fin.castLE hK_le_B ℓ₁)).val ≠ (eB (Fin.castLE hK_le_B ℓ₂)).val :=
            fun h => hne (by
              have := eB.injective (Subtype.ext h)
              exact Fin.ext (by simpa using congrArg Fin.val this))
          exact hBind _ (eB (Fin.castLE hK_le_B ℓ₁)).property _
            (eB (Fin.castLE hK_le_B ℓ₂)).property hBne ⟨eG j, heq⟩
        have hchain := prob_hypergeom_chain_rule (U := Fin k → Fin d) (q := q) (t := t) (K := K)
          (by simpa [Fintype.card_fin] using ht.le) hq (by simpa [Fintype.card_fin] using hK_lt)
          a ha_inj hpt (by simpa [Fintype.card_fin] using hpf)
        have hden_pos : (0 : ℝ) < (Nat.choose (d ^ k) t : ℝ) ^ q :=
          pow_pos (by exact_mod_cast Nat.choose_pos ht.le) q
        have hbad_sub :
            (Ω_RG.filter fun RG => ¬(mkInst cfg RG).IsSelfUnsatVar x).card ≤
              ((Finset.univ : Finset (Fin q → Finset (Fin k → Fin d))).filter fun R =>
                (∀ j : Fin q, R j ∈ Ω_single) ∧
                ∀ ℓ : Fin K, ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j →
                  a ℓ j' ∈ R j').card := by
          refine Finset.card_le_card_of_injOn (fun RG j => RG (eG j)) ?_ ?_
          · intro RG hRG
            rcases Finset.mem_filter.mp hRG with ⟨hRGm, hnot⟩
            rw [Fintype.mem_piFinset] at hRGm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => hRGm (eG j), fun ℓ => ?_⟩⟩
            rintro ⟨j, hj_no, hj_yes⟩
            apply hnot
            refine ⟨(eG j).val, ?_, (eB (Fin.castLE hK_le_B ℓ)).val, ?_, ?_⟩
            · simp only [mkInst, dite_eq_left (eG j).property]
              have hsG : cfg.2 (eG j) ∈ ScopeIn := by
                rcases Finset.mem_product.mp hcfg with ⟨_, hsG⟩
                rw [Fintype.mem_piFinset] at hsG; exact hsG (eG j)
              exact (Finset.mem_filter.mp hsG).2
            · simp only [RBConstraint.satisfies_iff, mkInst, dite_eq_left (eG j).property]
              exact hj_no
            · intro i hij
              by_cases hiG : i ∈ G
              · simp only [RBConstraint.satisfies_iff, mkInst, dite_eq_left hiG]
                have hne_q : eG.symm ⟨i, hiG⟩ ≠ j := fun h => hij (by
                  have := congrArg (fun z => (eG z).val) h; simpa using this)
                simpa [a] using hj_yes (eG.symm ⟨i, hiG⟩) hne_q
              · simp only [mkInst, dite_eq_right hiG]
                have hmemB := hBsub (eB (Fin.castLE hK_le_B ℓ)).property
                exact (Finset.mem_filter.mp hmemB).2
                  ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiG⟩⟩
          · intro RG₁ _ RG₂ _ hEq
            funext j; have := congrFun hEq (eG.symm j); simpa using this
        have hle_chain :
            ((Ω_RG.filter fun RG => ¬(mkInst cfg RG).IsSelfUnsatVar x).card : ℝ) ≤
              ((Nat.choose (d ^ k) t : ℝ) ^ q) * Real.exp (-(K : ℝ) * ρ) := by
          have hcardU : Fintype.card (Fin k → Fin d) = d ^ k := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          have hch : (((Finset.univ : Finset (Fin q → Finset (Fin k → Fin d))).filter fun R =>
              (∀ j : Fin q, R j ∈ Ω_single) ∧
              ∀ ℓ : Fin K, ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j →
                a ℓ j' ∈ R j').card : ℝ) / ((Nat.choose (d ^ k) t : ℝ) ^ q) ≤
              Real.exp (-(K : ℝ) * ρ) := by
            simpa only [hcardU] using hchain
          have hc1 := (div_le_iff₀ hden_pos).mp hch
          have hc2 : ((Ω_RG.filter fun RG => ¬(mkInst cfg RG).IsSelfUnsatVar x).card : ℝ) ≤
              (((Finset.univ : Finset (Fin q → Finset (Fin k → Fin d))).filter fun R =>
                (∀ j : Fin q, R j ∈ Ω_single) ∧
                ∀ ℓ : Fin K, ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j →
                  a ℓ j' ∈ R j').card : ℝ) := by
            exact_mod_cast hbad_sub
          linarith
        rw [hcard_Ω_RG, Nat.cast_pow]; exact hle_chain
      · rw [ite_eq_left hG]
        exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ ∑ cfg ∈ Ω_H ×ˢ Ω_sG,
            (if ¬GoodCfg cfg then (Ω_RG.card : ℝ) else (Ω_RG.card : ℝ) * Real.exp (-(K : ℝ) * ρ)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ cfg ∈ Ω_H ×ˢ Ω_sG,
            ((if ¬GoodCfg cfg then (Ω_RG.card : ℝ) else 0) +
              (Ω_RG.card : ℝ) * Real.exp (-(K : ℝ) * ρ)) :=
          Finset.sum_le_sum fun cfg _ => by
            split_ifs
            · rw [zero_add]
            · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
            add_zero, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hE₀_pos : 0 < E₀ := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
    positivity
  have hAvg_X : (∑ IH ∈ Ω_H, ((SolH IH).card : ℝ)) = (Ω_H.card : ℝ) * E₀ := by
    have h := cond_solH_first_moment hkn ht hd x J G hGcard
    rw [condOmegaH_eq] at h; exact h
  have hAvg_X2 : (∑ IH ∈ Ω_H, ((SolH IH).card : ℝ) ^ 2) ≤
      (Ω_H.card : ℝ) * E₀ ^ 2 *
        (∑ S' ∈ Finset.range n, (condTEq n d k h0 h1 p S' + condTNe n d k h0 p S')) := by
    have h := cond_solH_second_moment hk2 hkn ht0 ht hd x J G hGJ hGcard
    rw [condOmegaH_eq] at h; exact h
  have hAvg_Coll : (∑ cfg ∈ Ω_H ×ˢ Ω_sG, ((CollSet cfg).card : ℝ)) ≤
      ((Ω_H ×ˢ Ω_sG).card : ℝ) * (q : ℝ) * E₀ ^ 2 *
        (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
          condTEq n d k h0 h1 p S' *
            ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) := by
    have h := cond_collSet_avg_le hk2 hkn ht0 ht hd x J G hGJ hGcard
    rw [condOmegaH_eq] at h; exact h
  have hbad_cfg :
      (((Ω_H ×ˢ Ω_sG).filter fun cfg => ¬GoodCfg cfg).card : ℝ) ≤
        ((Ω_H ×ˢ Ω_sG).card : ℝ) *
          (4 * ((∑ S' ∈ Finset.range n, (condTEq n d k h0 h1 p S' + condTNe n d k h0 p S')) - 1) +
           4 * (q : ℝ) * E₀ *
             (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
               condTEq n d k h0 h1 p S' *
                 ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)))) := by
    have hunion : (((Ω_H ×ˢ Ω_sG).filter fun cfg => ¬GoodCfg cfg).card : ℝ) ≤
        (((Ω_H ×ˢ Ω_sG).filter fun cfg => ((SolH cfg.1).card : ℝ) < E₀ / 2).card : ℝ) +
        (((Ω_H ×ˢ Ω_sG).filter fun cfg => E₀ / 4 < ((CollSet cfg).card : ℝ)).card : ℝ) := by
      have hsub : ((Ω_H ×ˢ Ω_sG).filter fun cfg => ¬GoodCfg cfg) ⊆
          ((Ω_H ×ˢ Ω_sG).filter fun cfg => ((SolH cfg.1).card : ℝ) < E₀ / 2) ∪
          ((Ω_H ×ˢ Ω_sG).filter fun cfg => E₀ / 4 < ((CollSet cfg).card : ℝ)) := by
        intro cfg hcfg; simp only [Finset.mem_filter, Finset.mem_union, GoodCfg, not_and_or,
          not_le] at hcfg ⊢
        rcases hcfg with ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcheb :
        (((Ω_H ×ˢ Ω_sG).filter fun cfg => ((SolH cfg.1).card : ℝ) < E₀ / 2).card : ℝ) ≤
        ((Ω_H ×ˢ Ω_sG).card : ℝ) *
          (4 * ((∑ S' ∈ Finset.range n, (condTEq n d k h0 h1 p S' +
            condTNe n d k h0 p S')) - 1)) := by
      have hcheb_1 : (((Ω_H ×ˢ Ω_sG).filter fun cfg => ((SolH cfg.1).card : ℝ) < E₀ / 2).card : ℝ) *
          (E₀ / 2) ^ 2 ≤ ∑ cfg ∈ Ω_H ×ˢ Ω_sG, (((SolH cfg.1).card : ℝ) - E₀) ^ 2 := by
        rw [← Finset.sum_boole, Finset.sum_mul]
        refine Finset.sum_le_sum fun cfg _ => ?_
        by_cases h : ((SolH cfg.1).card : ℝ) < E₀ / 2
        · rw [ite_eq_left h, one_mul]; nlinarith
        · rw [ite_eq_right h, zero_mul]; exact sq_nonneg _
      have hvar : (∑ cfg ∈ Ω_H ×ˢ Ω_sG, (((SolH cfg.1).card : ℝ) - E₀) ^ 2) =
          (Ω_sG.card : ℝ) * ((∑ IH ∈ Ω_H, ((SolH IH).card : ℝ) ^ 2) - (Ω_H.card : ℝ) * E₀ ^ 2) := by
        rw [Finset.sum_product]
        have hconst : ∀ IH ∈ Ω_H,
            (∑ _sG ∈ Ω_sG, (((SolH IH).card : ℝ) - E₀) ^ 2) =
              (Ω_sG.card : ℝ) * (((SolH IH).card : ℝ) - E₀) ^ 2 := fun _ _ => by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
        congr 1
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hAvg_X]
        ring
      have hvar_le : ∑ cfg ∈ Ω_H ×ˢ Ω_sG, (((SolH cfg.1).card : ℝ) - E₀) ^ 2 ≤
          ((Ω_H ×ˢ Ω_sG).card : ℝ) * E₀ ^ 2 *
            ((∑ S' ∈ Finset.range n, (condTEq n d k h0 h1 p S' + condTNe n d k h0 p S')) - 1) := by
        rw [hvar, Finset.card_product, Nat.cast_mul]
        have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hAvg_X2 ((Ω_H.card : ℝ) * E₀ ^ 2))
          (Nat.cast_nonneg Ω_sG.card)
        linarith
      have hE2_pos : 0 < (E₀ / 2) ^ 2 := by positivity
      have htot := hcheb_1.trans hvar_le
      rw [← le_div_iff₀ hE2_pos] at htot
      refine htot.trans_eq ?_
      rw [div_eq_iff hE2_pos.ne']
      ring
    have hmarkov :
        (((Ω_H ×ˢ Ω_sG).filter fun cfg => E₀ / 4 < ((CollSet cfg).card : ℝ)).card : ℝ) ≤
        ((Ω_H ×ˢ Ω_sG).card : ℝ) *
          (4 * (q : ℝ) * E₀ *
            (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
              condTEq n d k h0 h1 p S' *
                ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)))) := by
      have hmarkov_1 :
          (((Ω_H ×ˢ Ω_sG).filter fun cfg => E₀ / 4 < ((CollSet cfg).card : ℝ)).card : ℝ) *
          (E₀ / 4) ≤ ∑ cfg ∈ Ω_H ×ˢ Ω_sG, ((CollSet cfg).card : ℝ) := by
        rw [← Finset.sum_boole, Finset.sum_mul]
        refine Finset.sum_le_sum fun cfg _ => ?_
        by_cases h : E₀ / 4 < ((CollSet cfg).card : ℝ)
        · rw [ite_eq_left h, one_mul]; exact h.le
        · rw [ite_eq_right h, zero_mul]; exact Nat.cast_nonneg _
      have htot := hmarkov_1.trans hAvg_Coll
      have hE4_pos : 0 < E₀ / 4 := by positivity
      rw [← le_div_iff₀ hE4_pos] at htot
      refine htot.trans_eq ?_
      rw [div_eq_iff hE4_pos.ne']
      ring
    linarith
  have hfinal_card :
      ((Ω_J.filter fun I => ¬I.IsSelfUnsatVar x).card : ℝ) ≤
        (Ω_J.card : ℝ) *
          (4 * ((∑ S' ∈ Finset.range n, (condTEq n d k h0 h1 p S' + condTNe n d k h0 p S')) - 1) +
           4 * (q : ℝ) * E₀ *
             (∑ S' ∈ Finset.Icc (k - 1) (n - 2),
               condTEq n d k h0 h1 p S' *
                 ((Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ))) +
           Real.exp (-(K : ℝ) * ρ)) := by
    rw [hΩ_J_eq_prod, Nat.cast_mul]
    have hmul := mul_le_mul_of_nonneg_right hbad_cfg (Nat.cast_nonneg Ω_RG.card)
    linarith [hbad_card]
  have := mul_le_mul_of_nonneg_right hfinal_card hW_nn
  linarith

end Papers.arxiv_2302_09512
