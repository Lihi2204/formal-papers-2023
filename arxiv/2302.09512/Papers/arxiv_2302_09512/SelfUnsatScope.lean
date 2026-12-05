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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Scope Counting Helpers for Lemma 2.4 (`arXiv:2302.09512v9`)

This module contains the conditional single-constraint probability and scope-counting lemmas used
by `SelfUnsatCond` to bound the conditional second moment and collision expectation given `J`.

## Main results

* `prob_satisfies_cond_scope`: conditional satisfaction probability given scope is `t / d^k`.
* `card_scope_out_subset`, `card_scope_in_subset`: exact counts of scopes avoiding/containing `x`.
* `single_cond_out_both_le`, `single_cond_in_both_le`: conditional pair-satisfaction bounds.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators

/-! ### Step 4: Conditional Second-Moment and Collision Bounds Given `J` -/

/-- Exact factor `choose (N - 2) (t - 2) * N^2 ≤ t^2 * choose N t` for `2 ≤ t ≤ N`. -/
private theorem choose_sub_two_mul_sq_le_scope {N t : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ N) :
    Nat.choose (N - 2) (t - 2) * N ^ 2 ≤ t ^ 2 * Nat.choose N t := by
  have hN1 : 1 ≤ N := by omega
  have h1 : N * Nat.choose (N - 1) (t - 1) = t * Nat.choose N t := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simpa [Nat.succ_sub_one, Nat.mul_comm] using Nat.add_one_mul_choose_eq N' T
  have h2 : (N - 1) * Nat.choose (N - 2) (t - 2) = (t - 1) * Nat.choose (N - 1) (t - 1) := by
    obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (show N - 1 ≠ 0 by omega)
    obtain ⟨T, hT⟩ := Nat.exists_eq_succ_of_ne_zero (show t - 1 ≠ 0 by omega)
    rw [hN', hT, show N - 2 = N' by omega, show t - 2 = T by omega]
    simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq N' T
  have hpair : N * (N - 1) * Nat.choose (N - 2) (t - 2) = t * (t - 1) * Nat.choose N t := by
    calc N * (N - 1) * Nat.choose (N - 2) (t - 2)
        = N * ((N - 1) * Nat.choose (N - 2) (t - 2)) := by ring
      _ = N * ((t - 1) * Nat.choose (N - 1) (t - 1)) := by rw [h2]
      _ = (t - 1) * (N * Nat.choose (N - 1) (t - 1)) := by ring
      _ = (t - 1) * (t * Nat.choose N t) := by rw [h1]
      _ = t * (t - 1) * Nat.choose N t := by ring
  have haux : t * (t - 1) * N ≤ t ^ 2 * (N - 1) := by
    zify [show 1 ≤ t by omega, hN1]; nlinarith
  have hmul : (N - 1) * (Nat.choose (N - 2) (t - 2) * N ^ 2) ≤
      (N - 1) * (t ^ 2 * Nat.choose N t) := by
    calc (N - 1) * (Nat.choose (N - 2) (t - 2) * N ^ 2)
        = (N * (N - 1) * Nat.choose (N - 2) (t - 2)) * N := by ring
      _ = (t * (t - 1) * Nat.choose N t) * N := by rw [hpair]
      _ = (t * (t - 1) * N) * Nat.choose N t := by ring
      _ ≤ (t ^ 2 * (N - 1)) * Nat.choose N t := Nat.mul_le_mul_right _ haux
      _ = (N - 1) * (t ^ 2 * Nat.choose N t) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Exact probability that a fixed assignment `σ` satisfies a random constraint conditioned on
whether `x ∈ range s` (`x ∈ range s` vs `x ∉ range s`) is still `t / d^k`. -/
theorem prob_satisfies_cond_scope {n d k t : ℕ} (_hk : k ≤ n) (ht : t ≤ d ^ k)
    (hd : 0 < d) (s : Fin k ↪ Fin n) (σ : Fin n → Fin d) :
    let Ω_single := Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))
    ((Ω_single.filter fun R => (σ ∘ s) ∈ R).card : ℝ) / (Nat.choose (d ^ k) t : ℝ) =
      (t : ℝ) / ((d ^ k : ℕ) : ℝ) := by
  classical
  intro Ω_single
  have hdk_pos : 0 < d ^ k := pow_pos hd k
  have hch_ne : (Nat.choose (d ^ k) t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
  have hdk_ne : ((d ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdk_pos.ne'
  by_cases ht0 : t = 0
  · subst ht0
    have hemp : Ω_single.filter (fun R => (σ ∘ s) ∈ R) = ∅ := by
      ext R
      simp only [Ω_single, Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact Finset.notMem_empty _
    simp [hemp]
  · rw [card_powersetCard_mem (σ ∘ s) t (by omega)]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hsucc : d ^ k * Nat.choose (d ^ k - 1) (t - 1) = t * Nat.choose (d ^ k) t := by
      obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hdk_pos.ne'
      obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      rw [hN]
      simpa [Nat.succ_sub_one, Nat.mul_comm] using Nat.add_one_mul_choose_eq N T
    have hr : (Nat.choose (d ^ k - 1) (t - 1) : ℝ) * ((d ^ k : ℕ) : ℝ) =
        (t : ℝ) * (Nat.choose (d ^ k) t : ℝ) := by exact_mod_cast (by linarith : _ = _)
    rw [div_eq_div_iff hch_ne hdk_ne]; exact hr

/-- Number of scopes `s : Fin k ↪ Fin n` avoiding `x` whose image lies in `A ⊆ Fin n \ {x}`:
exact formula `choose A.card k * k!`. -/
theorem card_scope_out_subset {n k : ℕ} (x : Fin n) (A : Finset (Fin n)) (hxA : x ∉ A) :
    ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      x ∉ Set.range s ∧ ∀ j : Fin k, s j ∈ A).card = Nat.choose A.card k * Nat.factorial k := by
  have heq : ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      x ∉ Set.range s ∧ ∀ j : Fin k, s j ∈ A) =
      (Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s => ∀ j : Fin k, s j ∈ A := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨fun ⟨j, hj⟩ => hxA (hj ▸ h j), h⟩⟩
  rw [heq]; exact card_scope_subset A

/-- Number of scopes `s : Fin k ↪ Fin n` containing `x` whose image lies in `insert x A`
(with `x ∉ A`): exact formula `choose A.card (k - 1) * k!`. -/
theorem card_scope_in_subset {n k : ℕ} (hk : 1 ≤ k) (x : Fin n) (A : Finset (Fin n))
    (hxA : x ∉ A) :
    ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      x ∈ Set.range s ∧ ∀ j : Fin k, s j ∈ insert x A).card =
      Nat.choose A.card (k - 1) * Nat.factorial k := by
  have hbij :
      ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
        x ∈ Set.range s ∧ ∀ j : Fin k, s j ∈ insert x A).card =
        (Finset.univ.biUnion fun j₀ : Fin k =>
          (Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
            s j₀ = x ∧ ∀ j : Fin k, j ≠ j₀ → s j ∈ A).card := by
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Set.mem_range]
    constructor
    · rintro ⟨⟨j₀, hj₀⟩, hall⟩
      refine ⟨j₀, hj₀, fun j hne => ?_⟩
      rcases Finset.mem_insert.mp (hall j) with h | h
      · exact absurd (s.injective (h.trans hj₀.symm)) hne
      · exact h
    · rintro ⟨j₀, hj₀, hall⟩
      refine ⟨⟨j₀, hj₀⟩, fun j => ?_⟩
      by_cases h : j = j₀
      · subst h; exact hj₀ ▸ Finset.mem_insert_self x A
      · exact Finset.mem_insert_of_mem (hall j h)
  rw [hbij, Finset.card_biUnion]
  · have hslot : ∀ j₀ : Fin k,
        ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
          s j₀ = x ∧ ∀ j : Fin k, j ≠ j₀ → s j ∈ A).card =
          Nat.descFactorial A.card (k - 1) := by
      intro j₀
      have hbi : ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
          s j₀ = x ∧ ∀ j : Fin k, j ≠ j₀ → s j ∈ A).card =
          Fintype.card ({j : Fin k // j ≠ j₀} ↪ {y : Fin n // y ∈ A}) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_of_bijective
          (f := fun s =>
            (⟨fun j => ⟨s.val j.val, (Finset.mem_filter.mp s.property).2.2 j.val j.property⟩,
              fun j₁ j₂ h => Subtype.ext (s.val.injective (congrArg Subtype.val h))⟩ :
              {j : Fin k // j ≠ j₀} ↪ {y : Fin n // y ∈ A})) ⟨?_, ?_⟩
        · intro s₁ s₂ h; apply Subtype.ext; apply Function.Embedding.ext; intro j
          by_cases hj : j = j₀
          · subst hj; exact (Finset.mem_filter.mp s₁.property).2.1.trans
              (Finset.mem_filter.mp s₂.property).2.1.symm
          · exact congrArg Subtype.val (DFunLike.congr_fun h ⟨j, hj⟩)
        · intro e
          let f : Fin k → Fin n := fun j => if hj : j = j₀ then x else (e ⟨j, hj⟩).val
          have hf_inj : Function.Injective f := by
            intro j₁ j₂ h
            by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
            · exact h1.trans h2.symm
            · simp only [f, dite_eq_left h1, dite_eq_right h2] at h
              exact absurd (h ▸ (e ⟨j₂, h2⟩).property) hxA
            · simp only [f, dite_eq_right h1, dite_eq_left h2] at h
              exact absurd (h.symm ▸ (e ⟨j₁, h1⟩).property) hxA
            · simp only [f, dite_eq_right h1, dite_eq_right h2] at h
              exact congrArg Subtype.val (e.injective (Subtype.ext h))
          exact ⟨⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f],
            fun j hj => by simp [f, hj, (e ⟨j, hj⟩).property]⟩⟩,
            by apply Function.Embedding.ext; rintro ⟨j, hj⟩; apply Subtype.ext; simp [f, hj]⟩
      rw [hbi, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun j₀ _ => hslot j₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]
    have hkfact : k * Nat.factorial (k - 1) = Nat.factorial k := by
      obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.succ_sub_one, Nat.factorial_succ]
    calc k * (Nat.factorial (k - 1) * Nat.choose A.card (k - 1))
        = (k * Nat.factorial (k - 1)) * Nat.choose A.card (k - 1) := by ring
      _ = Nat.factorial k * Nat.choose A.card (k - 1) := by rw [hkfact]
      _ = Nat.choose A.card (k - 1) * Nat.factorial k := Nat.mul_comm _ _
  · intro j₁ _ j₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (s.injective (h1.2.1.trans h2.2.1.symm))

/-- Exact probability that a single random constraint conditioned on `x ∉ range s` is satisfied by
both `σ` and `τ`: bounded by `u * q₀ + u^2 * (1 - q₀)` with `q₀ = choose S' k / choose (n-1) k`,
where `S' = |{y ≠ x | σ y = τ y}|`. -/
theorem single_cond_out_both_le {n d k t : ℕ} (hk : k ≤ n - 1) (ht : t ≤ d ^ k)
    (hd : 0 < d) (x : Fin n) (σ τ : Fin n → Fin d) :
    let ScopeOut := (Finset.univ : Finset (Fin k ↪ Fin n)).filter
      fun s : Fin k ↪ Fin n => x ∉ Set.range s
    let Ω_single := Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))
    let S' := (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card
    let q₀ := (Nat.choose S' k : ℝ) / (Nat.choose (n - 1) k : ℝ)
    let u := (t : ℝ) / ((d ^ k : ℕ) : ℝ)
    (((ScopeOut.product Ω_single).filter fun p =>
        (σ ∘ p.1) ∈ p.2 ∧ (τ ∘ p.1) ∈ p.2).card : ℝ) /
      ((ScopeOut.card : ℝ) * (Nat.choose (d ^ k) t : ℝ)) ≤
      u * q₀ + u ^ 2 * (1 - q₀) := by
  classical
  intro ScopeOut Ω_single S' q₀ u
  have hdk_pos : 0 < d ^ k := pow_pos hd k
  have hdk_pos_r : (0 : ℝ) < ((d ^ k : ℕ) : ℝ) := by exact_mod_cast hdk_pos
  have hch_pos : 0 < Nat.choose (d ^ k) t := Nat.choose_pos ht
  let A : Finset (Fin n) := Finset.univ.filter fun y => y ≠ x ∧ σ y = τ y
  have hxA : x ∉ A := by simp [A]
  have hScopeOut_card : ScopeOut.card = Nat.choose (n - 1) k * Nat.factorial k := by
    have h1 := card_scope_out_subset (k := k) x ((Finset.univ : Finset (Fin n)).erase x)
      (Finset.notMem_erase x _)
    have h2 : ScopeOut = (Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
        x ∉ Set.range s ∧ ∀ j : Fin k, s j ∈ (Finset.univ : Finset (Fin n)).erase x := by
      ext s; simp only [ScopeOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Set.mem_range]
      exact ⟨fun h => ⟨h, fun j => ⟨fun heq => h ⟨j, heq⟩, trivial⟩⟩, fun h => h.1⟩
    rw [h2, h1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hSO_pos : 0 < ScopeOut.card := by
    rw [hScopeOut_card]; exact Nat.mul_pos (Nat.choose_pos hk) (Nat.factorial_pos k)
  have hsum :
      (((ScopeOut.product Ω_single).filter fun p =>
          (σ ∘ p.1) ∈ p.2 ∧ (τ ∘ p.1) ∈ p.2).card : ℝ) ≤
        ∑ s ∈ ScopeOut, (if ∀ j : Fin k,
          s j ∈ A then u else u ^ 2) * (Nat.choose (d ^ k) t : ℝ) := by
    have hbij' : ((ScopeOut.product Ω_single).filter fun p => (σ ∘ p.1) ∈ p.2 ∧
      (τ ∘ p.1) ∈ p.2).card =
        ∑ s ∈ ScopeOut, (Ω_single.filter fun R => (σ ∘ s) ∈ R ∧ (τ ∘ s) ∈ R).card := by
      rw [Finset.card_filter, show ScopeOut.product Ω_single = ScopeOut ×ˢ Ω_single from rfl,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => by rw [Finset.card_filter]
    rw [hbij', Nat.cast_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs_out : x ∉ Set.range s := (Finset.mem_filter.mp hs).2
    by_cases hA : ∀ j : Fin k, s j ∈ A
    · rw [ite_eq_left hA]
      have heq : τ ∘ s = σ ∘ s := by funext j; exact ((Finset.mem_filter.mp (hA j)).2.2).symm
      rw [heq]; simp only [and_self]
      have h1 := prob_satisfies_cond_scope (d := d) (t := t) (by omega : k ≤ n) ht hd s σ
      have hch_ne : (Nat.choose (d ^ k) t : ℝ) ≠ 0 := by exact_mod_cast hch_pos.ne'
      have := (div_eq_iff hch_ne).mp h1
      exact this.le
    · rw [ite_eq_right hA]
      have hne : σ ∘ s ≠ τ ∘ s := fun heq => hA fun j =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hx => hs_out ⟨j, hx⟩, congrFun heq j⟩
      by_cases ht2 : t < 2
      · have hemp : Ω_single.filter (fun R => (σ ∘ s) ∈ R ∧ (τ ∘ s) ∈ R) = ∅ := by
          ext R; simp only [Ω_single, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro hcard h1 h2
          have hsub : ({σ ∘ s, τ ∘ s} : Finset _) ⊆ R := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne, hcard] at hle; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · push Not at ht2
        rw [card_powersetCard_mem_pair hne t ht2]
        simp only [Fintype.card_fun, Fintype.card_fin, u, div_pow, div_mul_eq_mul_div,
          le_div_iff₀ (pow_pos hdk_pos_r 2)]
        exact_mod_cast choose_sub_two_mul_sq_le_scope ht2 ht
  rw [div_le_iff₀ (mul_pos (by exact_mod_cast hSO_pos) (by exact_mod_cast hch_pos))]
  refine hsum.trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  have hcard_in : (ScopeOut.filter fun s => ∀ j : Fin k, s j ∈ A).card =
      Nat.choose S' k * Nat.factorial k := by
    simpa [ScopeOut, A, S', Finset.filter_filter] using card_scope_out_subset (k := k) x A hxA
  have hcard_tot := ScopeOut.card_filter_add_card_filter_not (fun s => ∀ j : Fin k, s j ∈ A)
  have hcard_compl : ((ScopeOut.filter fun s => ¬∀ j : Fin k, s j ∈ A).card : ℝ) =
      (ScopeOut.card : ℝ) - (Nat.choose S' k : ℝ) * (Nat.factorial k : ℝ) := by
    have h1 : ((ScopeOut.filter fun s => ∀ j : Fin k, s j ∈ A).card : ℝ) +
        ((ScopeOut.filter fun s => ¬∀ j : Fin k, s j ∈ A).card : ℝ) = (ScopeOut.card : ℝ) := by
      exact_mod_cast hcard_tot
    rw [hcard_in, Nat.cast_mul] at h1; linarith
  have hsc_eq : (ScopeOut.card : ℝ) = (Nat.choose (n - 1) k : ℝ) * (Nat.factorial k : ℝ) := by
    rw [hScopeOut_card, Nat.cast_mul]
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hch_n_ne : (Nat.choose (n - 1) k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [hcard_in, Nat.cast_mul, hcard_compl, hsc_eq]
  simp only [q₀]; field_simp

/-- Exact probability that a single random constraint conditioned on `x ∈ range s` is satisfied by
both `σ` and `τ`: `u^2` when `σ x ≠ τ x`, and `≤ u * q₁ + u^2 * (1 - q₁)` when `σ x = τ x`,
with `q₁ = choose (S - 1) (k - 1) / choose (n - 1) (k - 1)`. -/
theorem single_cond_in_both_le {n d k t : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (ht : t ≤ d ^ k)
    (hd : 0 < d) (x : Fin n) (σ τ : Fin n → Fin d) :
    let ScopeIn := (Finset.univ : Finset (Fin k ↪ Fin n)).filter
      fun s : Fin k ↪ Fin n => x ∈ Set.range s
    let Ω_single := Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))
    let S' := (Finset.univ.filter fun y : Fin n => y ≠ x ∧ σ y = τ y).card
    let q₁ := if σ x = τ x then (Nat.choose S' (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)
      else 0
    let u := (t : ℝ) / ((d ^ k : ℕ) : ℝ)
    (((ScopeIn.product Ω_single).filter fun p =>
        (σ ∘ p.1) ∈ p.2 ∧ (τ ∘ p.1) ∈ p.2).card : ℝ) /
      ((ScopeIn.card : ℝ) * (Nat.choose (d ^ k) t : ℝ)) ≤
      u * q₁ + u ^ 2 * (1 - q₁) := by
  classical
  intro ScopeIn Ω_single S' q₁ u
  have hdk_pos : 0 < d ^ k := pow_pos hd k
  have hdk_pos_r : (0 : ℝ) < ((d ^ k : ℕ) : ℝ) := by exact_mod_cast hdk_pos
  have hch_pos : 0 < Nat.choose (d ^ k) t := Nat.choose_pos ht
  let A : Finset (Fin n) := Finset.univ.filter fun y => y ≠ x ∧ σ y = τ y
  have hxA : x ∉ A := by simp [A]
  have hScopeIn_card : ScopeIn.card = Nat.choose (n - 1) (k - 1) * Nat.factorial k := by
    have h1 := card_scope_in_subset hk1 x ((Finset.univ : Finset (Fin n)).erase x)
      (Finset.notMem_erase x _)
    have h2 : ScopeIn = (Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
        x ∈ Set.range s ∧ ∀ j : Fin k, s j ∈ insert x ((Finset.univ : Finset (Fin n)).erase x) := by
      ext s; simp [ScopeIn, Finset.insert_erase (Finset.mem_univ x)]
    rw [h2, h1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hSI_pos : 0 < ScopeIn.card := by
    rw [hScopeIn_card]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos k)
  have hsum :
      (((ScopeIn.product Ω_single).filter fun p =>
          (σ ∘ p.1) ∈ p.2 ∧ (τ ∘ p.1) ∈ p.2).card : ℝ) ≤
        ∑ s ∈ ScopeIn, (if σ x = τ x ∧ ∀ j : Fin k, s j ∈ insert x A then u else u ^ 2) *
          (Nat.choose (d ^ k) t : ℝ) := by
    have hbij : ((ScopeIn.product Ω_single).filter fun p => (σ ∘ p.1) ∈ p.2 ∧
      (τ ∘ p.1) ∈ p.2).card =
        ∑ s ∈ ScopeIn, (Ω_single.filter fun R => (σ ∘ s) ∈ R ∧ (τ ∘ s) ∈ R).card := by
      rw [Finset.card_filter, show ScopeIn.product Ω_single = ScopeIn ×ˢ Ω_single from rfl,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => by rw [Finset.card_filter]
    rw [hbij, Nat.cast_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs_in : x ∈ Set.range s := (Finset.mem_filter.mp hs).2
    by_cases hA : σ x = τ x ∧ ∀ j : Fin k, s j ∈ insert x A
    · rw [ite_eq_left hA]
      have heq : τ ∘ s = σ ∘ s := by
        funext j
        rcases Finset.mem_insert.mp (hA.2 j) with hj | hj
        · simp only [Function.comp_apply, hj]; exact hA.1.symm
        · exact ((Finset.mem_filter.mp hj).2.2).symm
      rw [heq]; simp only [and_self]
      have h1 := prob_satisfies_cond_scope (d := d) (t := t) hk ht hd s σ
      exact ((div_eq_iff (by exact_mod_cast hch_pos.ne')).mp h1).le
    · rw [ite_eq_right hA]
      have hne : σ ∘ s ≠ τ ∘ s := by
        intro heq; apply hA
        rcases hs_in with ⟨j₀, hj₀⟩
        refine ⟨by simpa [hj₀] using congrFun heq j₀, fun j => ?_⟩
        by_cases hj : s j = x
        · exact hj ▸ Finset.mem_insert_self x A
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj,
          congrFun heq j⟩)
      by_cases ht2 : t < 2
      · have hemp : Ω_single.filter (fun R => (σ ∘ s) ∈ R ∧ (τ ∘ s) ∈ R) = ∅ := by
          ext R; simp only [Ω_single, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro hcard h1 h2
          have hsub : ({σ ∘ s, τ ∘ s} : Finset _) ⊆ R := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne, hcard] at hle; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · push Not at ht2
        rw [card_powersetCard_mem_pair hne t ht2]
        simp only [Fintype.card_fun, Fintype.card_fin, u, div_pow, div_mul_eq_mul_div,
          le_div_iff₀ (pow_pos hdk_pos_r 2)]
        exact_mod_cast choose_sub_two_mul_sq_le_scope ht2 ht
  rw [div_le_iff₀ (mul_pos (by exact_mod_cast hSI_pos) (by exact_mod_cast hch_pos))]
  refine hsum.trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  by_cases hxeq : σ x = τ x
  · simp only [hxeq, ↓reduceIte, true_and, q₁]
    have hcard_in : (ScopeIn.filter fun s => ∀ j : Fin k, s j ∈ insert x A).card =
        Nat.choose S' (k - 1) * Nat.factorial k := by
      simpa [ScopeIn, A, S', Finset.filter_filter] using card_scope_in_subset hk1 x A hxA
    have hcard_tot := ScopeIn.card_filter_add_card_filter_not
      (fun s => ∀ j : Fin k, s j ∈ insert x A)
    have hcard_compl : ((ScopeIn.filter fun s => ¬∀ j : Fin k, s j ∈ insert x A).card : ℝ) =
        (ScopeIn.card : ℝ) - (Nat.choose S' (k - 1) : ℝ) * (Nat.factorial k : ℝ) := by
      have h1 : ((ScopeIn.filter fun s => ∀ j : Fin k, s j ∈ insert x A).card : ℝ) +
          ((ScopeIn.filter fun s => ¬∀ j : Fin k, s j ∈ insert x A).card : ℝ) =
            (ScopeIn.card : ℝ) := by
        exact_mod_cast hcard_tot
      rw [hcard_in, Nat.cast_mul] at h1; linarith
    have hsc_eq : (ScopeIn.card : ℝ) =
      (Nat.choose (n - 1) (k - 1) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [hScopeIn_card, Nat.cast_mul]
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hch_n_ne : (Nat.choose (n - 1) (k - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ n - 1)).ne'
    rw [hcard_in, Nat.cast_mul, hcard_compl, hsc_eq]
    field_simp
  · have hf0 : (ScopeIn.filter fun _ => False) = ∅ := by ext; simp
    have ht1 : (ScopeIn.filter fun _ => ¬False) = ScopeIn := by ext; simp
    simp only [hxeq, false_and, ↓reduceIte, q₁, hf0, ht1, Finset.card_empty, Nat.cast_zero,
      zero_mul, zero_add, mul_zero, sub_zero, mul_one]
    ring

end Papers.arxiv_2302_09512
