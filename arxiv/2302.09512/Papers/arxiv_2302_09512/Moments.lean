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

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact First and Second Moment Bounds for Model RB (`arXiv:2302.09512v9`)

This module proves exact finite-$n$ combinatorial identities and first- and second-moment bounds
for the solution count $X$ (`RBInstance.solCount`) and single-constraint exception count $N_i$
(`RBInstance.exceptSolCount`) in standard Model RB (`Hard-examples-exist.tex:142-200`).

## Main definitions

* `modelRBG`: the exact finite-$n$ second-moment summand
  $G(S) = \binom{n}{S} (1 - 1/d)^{n-S} (1/d)^S (1 + \frac{p}{1-p}
  \frac{\binom{S}{k}}{\binom{n}{k}})^m$.

## Main results

* `expectedSolCount_eq`: $\mathbf{E}[X] = d^n (1 - p)^m$.
* `prob_isSatisfiable_le_expected`: Markov upper bound
  $\mathbf{Pr}(I \text{ is SAT}) \le \mathbf{E}[X]$.
* `secondMomentRatio_le_sum_G`: $\mathbf{E}[X^2] / \mathbf{E}[X]^2 \le \sum_{S=0}^n G(S)$.
* `expectedExceptSolCount_eq`, `expectedExceptSolCountSq_ratio_le`: exact first-moment and
  second-moment ratio bounds for `exceptSolCount` (`Hard-examples-exist.tex:186-200`).
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators

/-! ### Combinatorial Identities -/

/-- Number of `t`-subsets of `Finset.univ` containing a fixed element `a`. -/
theorem card_powersetCard_mem {α : Type*} [Fintype α] [DecidableEq α] (a : α) (t : ℕ)
    (ht1 : 1 ≤ t) :
    ((Finset.powersetCard t (Finset.univ : Finset α)).filter fun R => a ∈ R).card =
      Nat.choose (Fintype.card α - 1) (t - 1) := by
  have hbij :
      ((Finset.powersetCard t (Finset.univ : Finset α)).filter fun R => a ∈ R).card =
        (Finset.powersetCard (t - 1) ((Finset.univ : Finset α).erase a)).card := by
    refine Finset.card_bij (fun R _ => R.erase a) ?_ ?_ ?_
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hR
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase a hR.1.1, by rw [Finset.card_erase_of_mem hR.2, hR.1.2]⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      simp only [Finset.mem_filter] at hR₁ hR₂
      rw [← Finset.insert_erase hR₁.2, ← Finset.insert_erase hR₂.2, heq]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have haS : a ∉ S := fun ha => (Finset.mem_erase.mp (hS.1 ha)).1 rfl
      refine ⟨insert a S, ?_, Finset.erase_insert haS⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem haS, hS.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

/-- Number of `t`-subsets of `Finset.univ` containing two distinct fixed elements `a ≠ b`. -/
theorem card_powersetCard_mem_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α}
    (hab : a ≠ b) (t : ℕ) (ht2 : 2 ≤ t) :
    ((Finset.powersetCard t (Finset.univ : Finset α)).filter fun R => a ∈ R ∧ b ∈ R).card =
      Nat.choose (Fintype.card α - 2) (t - 2) := by
  have hbij :
      ((Finset.powersetCard t (Finset.univ : Finset α)).filter fun R => a ∈ R ∧ b ∈ R).card =
        (Finset.powersetCard (t - 2) (((Finset.univ : Finset α).erase a).erase b)).card := by
    refine Finset.card_bij (fun R _ => (R.erase a).erase b) ?_ ?_ ?_
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hR
      rw [Finset.mem_powersetCard]
      have hb' : b ∈ R.erase a := Finset.mem_erase.mpr ⟨hab.symm, hR.2.2⟩
      refine ⟨Finset.erase_subset_erase b (Finset.erase_subset_erase a hR.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem hR.2.1, hR.1.2]
      omega
    · intro R₁ hR₁ R₂ hR₂ heq
      simp only [Finset.mem_filter] at hR₁ hR₂
      have hb₁ : b ∈ R₁.erase a := Finset.mem_erase.mpr ⟨hab.symm, hR₁.2.2⟩
      have hb₂ : b ∈ R₂.erase a := Finset.mem_erase.mpr ⟨hab.symm, hR₂.2.2⟩
      have h1 : R₁.erase a = R₂.erase a := by
        rw [← Finset.insert_erase hb₁, ← Finset.insert_erase hb₂, heq]
      rw [← Finset.insert_erase hR₁.2.1, ← Finset.insert_erase hR₂.2.1, h1]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hbS : b ∉ S := fun hb => (Finset.mem_erase.mp (hS.1 hb)).1 rfl
      have haS : a ∉ S := fun ha =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hS.1 ha)).2).1 rfl
      have ha_ins : a ∉ insert b S := by simp [Finset.mem_insert, hab, haS]
      refine ⟨insert a (insert b S), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert_self, Finset.mem_insert, or_true, and_self, and_true]
        rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbS, hS.2]
        omega
      · rw [Finset.erase_insert ha_ins, Finset.erase_insert hbS]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Nat.sub_sub]

/-- Number of `t`-subsets of `Finset.univ` omitting a fixed element `a`. -/
theorem card_powersetCard_not_mem {α : Type*} [Fintype α] [DecidableEq α] (a : α) (t : ℕ) :
    ((Finset.powersetCard t (Finset.univ : Finset α)).filter fun R => a ∉ R).card =
      Nat.choose (Fintype.card α - 1) t := by
  have hEq :
      (Finset.powersetCard t (Finset.univ : Finset α)).filter (fun R => a ∉ R) =
        Finset.powersetCard t ((Finset.univ : Finset α).erase a) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hc, ha⟩ => ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx),
        Finset.mem_univ x⟩, hc⟩,
      fun ⟨hs, hc⟩ => ⟨hc, fun ha => (Finset.mem_erase.mp (hs ha)).1 rfl⟩⟩
  rw [hEq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

/-- Number of `t`-subsets of `Finset.univ` omitting two distinct fixed elements `a ≠ b`. -/
theorem card_powersetCard_not_mem_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α}
    (hab : a ≠ b) (t : ℕ) :
    ((Finset.powersetCard t (Finset.univ : Finset α)).filter fun R => a ∉ R ∧ b ∉ R).card =
      Nat.choose (Fintype.card α - 2) t := by
  have hEq :
      (Finset.powersetCard t (Finset.univ : Finset α)).filter (fun R => a ∉ R ∧ b ∉ R) =
        Finset.powersetCard t (((Finset.univ : Finset α).erase a).erase b) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hc, ha, hb⟩ => ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hb (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx), Finset.mem_univ x⟩⟩, hc⟩,
      fun ⟨hs, hc⟩ => ⟨hc,
        fun ha => (Finset.mem_erase.mp (Finset.mem_erase.mp (hs ha)).2).1 rfl,
        fun hb => (Finset.mem_erase.mp (hs hb)).1 rfl⟩⟩
  rw [hEq, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Nat.sub_sub]

/-- Ratio inequality $\binom{S}{k} / \binom{n}{k} \le (S / n)^k$ for $k \le n$ and $S \le n$. -/
theorem choose_div_choose_le_pow {n S k : ℕ} (hk : k ≤ n) (hSn : S ≤ n) (hn : 0 < n) :
    (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ) ≤ ((S : ℝ) / (n : ℝ)) ^ k := by
  by_cases hSk : S < k
  · rw [Nat.choose_eq_zero_of_lt hSk, Nat.cast_zero, zero_div]
    positivity
  · push Not at hSk
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hrew : (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ) =
        (Nat.descFactorial S k : ℝ) / (Nat.descFactorial n k : ℝ) := by
      have hSr : (Nat.descFactorial S k : ℝ) = (Nat.factorial k : ℝ) * (Nat.choose S k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose S k
      have hnr : (Nat.descFactorial n k : ℝ) = (Nat.factorial k : ℝ) * (Nat.choose n k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
      rw [hSr, hnr, mul_div_mul_left _ _ hfact_pos.ne']
    rw [hrew]
    have hdesc_pos : (0 : ℝ) < (Nat.descFactorial n k : ℝ) := by
      have : 0 < Nat.descFactorial n k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk)
      exact_mod_cast this
    rw [div_le_iff₀ hdesc_pos, div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos (by exact_mod_cast hn) k)]
    have hnat : Nat.descFactorial S k * n ^ k ≤ S ^ k * Nat.descFactorial n k := by
      clear hrew hdesc_pos hfact_pos
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ n := by omega
        have hSk' : k ≤ S := by omega
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
        have hstep : (S - k) * n ≤ S * (n - k) := by zify [hSk', hk']; nlinarith
        calc (S - k) * Nat.descFactorial S k * (n ^ k * n)
            = (Nat.descFactorial S k * n ^ k) * ((S - k) * n) := by ring
          _ ≤ (S ^ k * Nat.descFactorial n k) * (S * (n - k)) :=
              Nat.mul_le_mul (ih hk' hSk') hstep
          _ = S ^ k * S * ((n - k) * Nat.descFactorial n k) := by ring
    exact_mod_cast hnat

/-- Number of assignments `τ : Fin n → Fin d` agreeing with a fixed `σ` on `S` coordinates. -/
theorem card_assignments_agree_eq {n d S : ℕ} (σ : Fin n → Fin d) :
    (Finset.univ.filter fun τ : Fin n → Fin d =>
      (Finset.univ.filter fun x : Fin n => τ x = σ x).card = S).card =
      Nat.choose n S * (d - 1) ^ (n - S) := by
  classical
  let eqSet (τ : Fin n → Fin d) : Finset (Fin n) := Finset.univ.filter fun x => τ x = σ x
  let fiber (A : Finset (Fin n)) : Finset (Fin n → Fin d) := Finset.univ.filter fun τ => eqSet τ = A
  have hpart :
      (Finset.univ.filter fun τ : Fin n → Fin d => (eqSet τ).card = S) =
        (Finset.powersetCard S (Finset.univ : Finset (Fin n))).biUnion fiber := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, fiber]
    exact ⟨fun h => ⟨eqSet τ, h, rfl⟩, fun ⟨_, hA, hEq⟩ => hEq ▸ hA⟩
  rw [hpart, Finset.card_biUnion]
  · have hfib : ∀ A ∈ Finset.powersetCard S (Finset.univ : Finset (Fin n)),
        (fiber A).card = (d - 1) ^ (n - S) := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      have hcard : (fiber A).card =
          Fintype.card (∀ x : {x : Fin n // x ∉ A}, {v : Fin d // v ≠ σ x.val}) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_of_bijective
          (f := fun (τ : fiber A) =>
            (fun (x : {x : Fin n // x ∉ A}) =>
              (⟨τ.val x.val, by
                have hmem := (Finset.mem_filter.mp τ.property).2
                intro heq
                have : x.val ∈ eqSet τ.val := by simp [eqSet, heq]
                rw [hmem] at this
                exact x.property this⟩ : {v : Fin d // v ≠ σ x.val}))) ?_
        constructor
        · intro τ₁ τ₂ heq
          apply Subtype.ext; funext x
          by_cases hx : x ∈ A
          · have h1 : x ∈ eqSet τ₁.val := by rw [(Finset.mem_filter.mp τ₁.property).2]; exact hx
            have h2 : x ∈ eqSet τ₂.val := by rw [(Finset.mem_filter.mp τ₂.property).2]; exact hx
            simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h1.trans h2.symm
          · exact congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
        · intro g
          let τ : Fin n → Fin d := fun x => if hx : x ∈ A then σ x else (g ⟨x, hx⟩).val
          have hτ : τ ∈ fiber A := by
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
            ext x
            simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and, τ]
            by_cases hx : x ∈ A
            · simp [hx]
            · simp [hx, (g ⟨x, hx⟩).property]
          exact ⟨⟨τ, hτ⟩, by ext x; simp [τ, x.property]⟩
      rw [hcard, Fintype.card_pi]
      have hcompl : Fintype.card {x : Fin n // x ∉ A} = n - S := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Fintype.card_fin, hA.2]
      have hval : ∀ x : {x : Fin n // x ∉ A}, Fintype.card {v : Fin d // v ≠ σ x.val} = d - 1 := by
        intro x
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      simp only [hval, Finset.prod_const, Finset.card_univ, hcompl]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro A _ B _ hAB
    simp only [Function.onFun, Finset.disjoint_left]
    intro τ hA hB
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact hAB (hA.symm.trans hB)

/-- Number of injective scopes `s : Fin k ↪ Fin n` whose range lies in `A`. -/
theorem card_scope_subset {n k : ℕ} (A : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
      ∀ j : Fin k, s j ∈ A).card = Nat.choose A.card k * Nat.factorial k := by
  have hbij :
      ((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s : Fin k ↪ Fin n =>
        ∀ j : Fin k, s j ∈ A).card = Fintype.card (Fin k ↪ {x : Fin n // x ∈ A}) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective
      (f := fun s =>
        (⟨fun j => ⟨s.val j, (Finset.mem_filter.mp s.property).2 j⟩, fun j₁ j₂ h =>
          s.val.injective (congrArg Subtype.val h)⟩ : Fin k ↪ {x : Fin n // x ∈ A})) ?_
    constructor
    · intro s₁ s₂ h
      apply Subtype.ext; exact Function.Embedding.ext fun j =>
        congrArg Subtype.val (DFunLike.congr_fun h j)
    · intro e
      exact ⟨⟨⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (e j).property⟩⟩, by ext j; rfl⟩
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]

/-! ### Shared Single-Constraint Counting Helpers -/

/-- Indicator of any `PMF` is never `⊤`. -/
private theorem indicator_ne_top {α : Type*} (μ : PMF α) (s : Set α) (a : α) :
    s.indicator μ a ≠ ⊤ := by
  by_cases h : a ∈ s
  · simp [h, PMF.apply_ne_top]
  · simp [h]

/-- Exact factor `choose(N - 2, t - 2) * N^2 ≤ t^2 * choose(N, t)` for `2 ≤ t ≤ N`. -/
private theorem choose_sub_two_mul_sq_le {N t : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ N) :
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
    zify [show 1 ≤ t by omega, hN1]
    nlinarith
  have hmul : (N - 1) * (Nat.choose (N - 2) (t - 2) * N ^ 2) ≤
    (N - 1) * (t ^ 2 * Nat.choose N t) := by
    calc (N - 1) * (Nat.choose (N - 2) (t - 2) * N ^ 2)
        = (N * (N - 1) * Nat.choose (N - 2) (t - 2)) * N := by ring
      _ = (t * (t - 1) * Nat.choose N t) * N := by rw [hpair]
      _ = (t * (t - 1) * N) * Nat.choose N t := by ring
      _ ≤ (t ^ 2 * (N - 1)) * Nat.choose N t := Nat.mul_le_mul_right _ haux
      _ = (N - 1) * (t ^ 2 * Nat.choose N t) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Fiberwise reduction of any constraint-event probability under `singleConstraintPMF` to a sum
over scopes `s : Fin k ↪ Fin n`. -/
private theorem singleConstraint_prob_eq_scope_sum {n d k t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (P : (Fin k ↪ Fin n) → Finset (Fin k → Fin d) → Prop) [∀ s R, Decidable (P s R)] :
    ((singleConstraintPMF n d k t hk ht).toOuterMeasure {c | P c.scope c.permitted}).toReal =
      (∑ s : Fin k ↪ Fin n,
        (((Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).filter
          fun R => P s R).card : ℝ)) *
        ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun c _ => indicator_ne_top _ _ c)]
  have h1 :
      (∑ c : RBConstraint n d k,
          (Set.indicator {c : RBConstraint n d k | P c.scope c.permitted}
            (singleConstraintPMF n d k t hk ht) c).toReal) =
        ((Finset.univ.filter fun c : RBConstraint n d k =>
            c.permitted.card = t ∧ P c.scope c.permitted).card : ℝ) *
          ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ := by
    have h2 :
        (∑ c : RBConstraint n d k,
            (Set.indicator {c : RBConstraint n d k | P c.scope c.permitted}
              (singleConstraintPMF n d k t hk ht) c).toReal) =
          ∑ c ∈ Finset.univ.filter (fun c : RBConstraint n d k =>
              c.permitted.card = t ∧ P c.scope c.permitted),
            ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hP : P c.scope c.permitted
      · simp only [Set.indicator_of_mem (show c ∈ {c | P c.scope c.permitted} from hP),
          singleConstraintPMF_apply]
        by_cases hct : c.permitted.card = t
        · simp [hct, hP, ENNReal.toReal_inv, ENNReal.toReal_mul]
        · simp [hct]
      · simp [hP]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  congr 1
  have hprod :
      (Finset.univ.filter fun c : RBConstraint n d k =>
          c.permitted.card = t ∧ P c.scope c.permitted).card =
        ∑ s : Fin k ↪ Fin n,
          ((Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).filter
            fun R => P s R).card := by
    have hbij :
        (Finset.univ.filter fun c : RBConstraint n d k =>
            c.permitted.card = t ∧ P c.scope c.permitted).card =
          (Finset.univ.biUnion fun s : Fin k ↪ Fin n =>
            ((Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).filter
              fun R => P s R).map
              ⟨fun R => ⟨s, R⟩, fun _ _ h => congrArg RBConstraint.permitted h⟩).card := by
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨hc, hP⟩ => ⟨c.scope, c.permitted, ⟨hc, hP⟩, by cases c; rfl⟩,
        fun ⟨_, _, ⟨hc, hP⟩, hEq⟩ => hEq ▸ ⟨hc, hP⟩⟩
    rw [hbij, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun s _ => Finset.card_map _
    · intro s₁ _ s₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [Finset.mem_map] at hc₁ hc₂
      rcases hc₁ with ⟨_, _, rfl⟩
      rcases hc₂ with ⟨_, _, heq⟩
      exact hne (congrArg RBConstraint.scope heq).symm
  rw [hprod, Nat.cast_sum]

/-- Shared reduction of scope-averaged `{same ? v : v^2}` bounds to `v * q + v^2 * (1 - q)`. -/
private theorem scope_avg_le_convex {n k t d : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (A : Finset (Fin n)) (v : ℝ) (f : (Fin k ↪ Fin n) → ℝ)
    (hf : ∀ s : Fin k ↪ Fin n, f s ≤
      (if ∀ j : Fin k, s j ∈ A then v else v ^ 2) * (Nat.choose (d ^ k) t : ℝ)) :
    (∑ s : Fin k ↪ Fin n, f s) *
      ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ ≤
      v * ((Nat.choose A.card k : ℝ) / (Nat.choose n k : ℝ)) +
        v ^ 2 * (1 - (Nat.choose A.card k : ℝ) / (Nat.choose n k : ℝ)) := by
  classical
  have hscope_pos : 0 < Fintype.card (Fin k ↪ Fin n) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk)
  have hchoose_pos : 0 < Nat.choose (d ^ k) t := Nat.choose_pos ht
  have hsum_le : (∑ s : Fin k ↪ Fin n, f s) ≤
      (∑ s : Fin k ↪ Fin n, if ∀ j : Fin k, s j ∈ A then v else v ^ 2) *
        (Nat.choose (d ^ k) t : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => hf s
  refine (mul_le_mul_of_nonneg_right hsum_le (by positivity)).trans_eq ?_
  have hsplit :
      (∑ s : Fin k ↪ Fin n, if ∀ j : Fin k, s j ∈ A then v else v ^ 2) =
        (((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s => ∀ j : Fin k, s j ∈ A).card : ℝ)
          * v +
        (((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s => ¬∀ j : Fin k, s j ∈ A).card : ℝ)
          * v ^ 2 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rw [hsplit]
  set q := (Nat.choose A.card k : ℝ) / (Nat.choose n k : ℝ)
  have hcard_tot :
      (((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s => ∀ j : Fin k, s j ∈ A).card : ℝ) +
      (((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s => ¬∀ j : Fin k, s j ∈ A).card : ℝ) =
        (Fintype.card (Fin k ↪ Fin n) : ℝ) := by
    exact_mod_cast (Finset.univ : Finset (Fin k ↪ Fin n)).card_filter_add_card_filter_not
      (fun s => ∀ j : Fin k, s j ∈ A)
  have hcard_A :
      (((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s => ∀ j : Fin k, s j ∈ A).card : ℝ) /
        (Fintype.card (Fin k ↪ Fin n) : ℝ) = q := by
    rw [card_scope_subset A]
    have hcard_emb : (Fintype.card (Fin k ↪ Fin n) : ℝ) =
        (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
      push_cast; rfl
    rw [hcard_emb, Nat.cast_mul]
    exact mul_div_mul_right _ _ (by exact_mod_cast (Nat.factorial_pos k).ne')
  have hsc_ne : (Fintype.card (Fin k ↪ Fin n) : ℝ) ≠ 0 := by exact_mod_cast hscope_pos.ne'
  have hch_ne : (Nat.choose (d ^ k) t : ℝ) ≠ 0 := by exact_mod_cast hchoose_pos.ne'
  have hcard_compl :
      (((Finset.univ : Finset (Fin k ↪ Fin n)).filter fun s => ¬∀ j : Fin k, s j ∈ A).card : ℝ) /
        (Fintype.card (Fin k ↪ Fin n) : ℝ) = 1 - q := by
    rw [← hcard_A]; field_simp; linarith [hcard_tot]
  rw [← hcard_compl, ← hcard_A]
  field_simp

/-! ### Exact Single-Constraint Probabilities -/

/-- Exact probability that a single random constraint is satisfied by a fixed assignment `σ`. -/
theorem singleConstraint_prob_satisfies {n d k t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (hd : 0 < d) (σ : Fin n → Fin d) :
    ((singleConstraintPMF n d k t hk ht).toOuterMeasure {c | c.Satisfies σ}).toReal =
      (t : ℝ) / (d ^ k : ℝ) := by
  classical
  have hdk_pos : 0 < d ^ k := pow_pos hd k
  have hscope_pos : 0 < Fintype.card (Fin k ↪ Fin n) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk)
  have hchoose_pos : 0 < Nat.choose (d ^ k) t := Nat.choose_pos ht
  simp only [RBConstraint.satisfies_iff]
  rw [singleConstraint_prob_eq_scope_sum hk ht (fun s R => (σ ∘ s) ∈ R)]
  by_cases ht0 : t = 0
  · subst ht0
    have hzero : ∀ s : Fin k ↪ Fin n,
        ((Finset.powersetCard 0 (Finset.univ : Finset (Fin k → Fin d))).filter
          fun R => (σ ∘ s) ∈ R) = ∅ := fun s => by
      ext R
      simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact Finset.notMem_empty _
    simp only [hzero, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero, zero_mul, zero_div]
  · have hconst : ∀ s : Fin k ↪ Fin n,
        (((Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).filter
          fun R => (σ ∘ s) ∈ R).card : ℝ) = (Nat.choose (d ^ k - 1) (t - 1) : ℝ) := by
      intro s
      exact_mod_cast (by
        simpa [Fintype.card_fin] using card_powersetCard_mem (σ ∘ s) t (by omega))
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsc_ne : (Fintype.card (Fin k ↪ Fin n) : ℝ) ≠ 0 := by exact_mod_cast hscope_pos.ne'
    have hch_ne : (Nat.choose (d ^ k) t : ℝ) ≠ 0 := by exact_mod_cast hchoose_pos.ne'
    have hdk_ne : (d ^ k : ℝ) ≠ 0 := by exact_mod_cast hdk_pos.ne'
    have hsucc : d ^ k * Nat.choose (d ^ k - 1) (t - 1) = t * Nat.choose (d ^ k) t := by
      obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hdk_pos.ne'
      obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      rw [hN]
      simpa [Nat.succ_sub_one, Nat.mul_comm] using Nat.add_one_mul_choose_eq N T
    have hr : (Nat.choose (d ^ k - 1) (t - 1) : ℝ) * (d ^ k : ℝ) =
        (t : ℝ) * (Nat.choose (d ^ k) t : ℝ) := by
      exact_mod_cast (by linarith [hsucc] :
        Nat.choose (d ^ k - 1) (t - 1) * d ^ k = t * Nat.choose (d ^ k) t)
    field_simp
    nlinarith [hr]

/-- Exact probability that a single random constraint is NOT satisfied by `σ`. -/
theorem singleConstraint_prob_not_satisfies {n d k t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (hd : 0 < d) (σ : Fin n → Fin d) :
    ((singleConstraintPMF n d k t hk ht).toOuterMeasure {c | ¬c.Satisfies σ}).toReal =
      1 - (t : ℝ) / (d ^ k : ℝ) := by
  have h1 := singleConstraint_prob_satisfies hk ht hd σ
  have hdisj : Disjoint {c : RBConstraint n d k | ¬c.Satisfies σ}
      {c : RBConstraint n d k | c.Satisfies σ} := by
    rw [Set.disjoint_left]; exact fun _ h1 h2 => h1 h2
  have hunion : {c : RBConstraint n d k | ¬c.Satisfies σ} ∪
      {c : RBConstraint n d k | c.Satisfies σ} = Set.univ := by
    ext c; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : c.Satisfies σ
    · exact Or.inr h
    · exact Or.inl h
  have htot := Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint
    (singleConstraintPMF n d k t hk ht) hdisj
  rw [hunion] at htot
  have htop1 : (singleConstraintPMF n d k t hk ht).toOuterMeasure {c | ¬c.Satisfies σ} ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) ENNReal.one_lt_top)
  have htop2 : (singleConstraintPMF n d k t hk ht).toOuterMeasure {c | c.Satisfies σ} ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) ENNReal.one_lt_top)
  have hsum :
      ((singleConstraintPMF n d k t hk ht).toOuterMeasure {c | ¬c.Satisfies σ}).toReal +
        ((singleConstraintPMF n d k t hk ht).toOuterMeasure {c | c.Satisfies σ}).toReal = 1 := by
    rw [← ENNReal.toReal_add htop1 htop2, ← htot, PMF.toOuterMeasure_apply,
      Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  linarith

/-- Upper bound on the probability that a single random constraint is satisfied by both
`σ` and `τ`. -/
theorem singleConstraint_prob_satisfies_both_le {n d k t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (hd : 0 < d) (σ τ : Fin n → Fin d) :
    let S := (Finset.univ.filter fun x : Fin n => σ x = τ x).card
    let q := (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)
    let u := (t : ℝ) / (d ^ k : ℝ)
    ((singleConstraintPMF n d k t hk ht).toOuterMeasure
        {c | c.Satisfies σ ∧ c.Satisfies τ}).toReal ≤
      u * q + u ^ 2 * (1 - q) := by
  classical
  intro S q u
  have hdk_pos : 0 < d ^ k := pow_pos hd k
  have hdk_pos_r : (0 : ℝ) < (d : ℝ) ^ k := by exact_mod_cast hdk_pos
  simp only [RBConstraint.satisfies_iff]
  rw [singleConstraint_prob_eq_scope_sum hk ht (fun s R => (σ ∘ s) ∈ R ∧ (τ ∘ s) ∈ R)]
  let A : Finset (Fin n) := Finset.univ.filter fun x => σ x = τ x
  refine scope_avg_le_convex hk ht A u _ fun s => ?_
  by_cases hs : ∀ j : Fin k, s j ∈ A
  · rw [ite_eq_left hs]
    have heq : τ ∘ s = σ ∘ s := by
      funext j; exact ((Finset.mem_filter.mp (hs j)).2).symm
    rw [heq]; simp only [and_self]
    by_cases ht0 : t = 0
    · subst ht0
      have hemp : ((Finset.powersetCard 0 (Finset.univ : Finset (Fin k → Fin d))).filter
          fun R => (σ ∘ s) ∈ R) = ∅ := by
        ext R
        simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl; exact Finset.notMem_empty _
      rw [hemp]; simp [u]
    · rw [card_powersetCard_mem (σ ∘ s) t (by omega)]
      simp only [Fintype.card_fun, Fintype.card_fin, u, div_mul_eq_mul_div,
        le_div_iff₀ hdk_pos_r]
      have hsucc : d ^ k * Nat.choose (d ^ k - 1) (t - 1) = t * Nat.choose (d ^ k) t := by
        obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hdk_pos.ne'
        obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        rw [hN]
        simpa [Nat.succ_sub_one, Nat.mul_comm] using Nat.add_one_mul_choose_eq N T
      exact_mod_cast (by linarith [hsucc] :
        Nat.choose (d ^ k - 1) (t - 1) * d ^ k ≤ t * Nat.choose (d ^ k) t)
  · rw [ite_eq_right hs]
    have hne : σ ∘ s ≠ τ ∘ s := fun heq => hs fun j =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun heq j⟩
    by_cases ht2 : t < 2
    · have hemp : ((Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).filter
          fun R => (σ ∘ s) ∈ R ∧ (τ ∘ s) ∈ R) = ∅ := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hcard h1 h2
        have hsub : ({σ ∘ s, τ ∘ s} : Finset _) ⊆ R := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne, hcard] at hle; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · push Not at ht2
      rw [card_powersetCard_mem_pair hne t ht2]
      simp only [Fintype.card_fun, Fintype.card_fin, u, div_pow, div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos hdk_pos_r 2)]
      exact_mod_cast choose_sub_two_mul_sq_le ht2 ht

/-- Upper bound on the probability that a single random constraint is violated by both
`σ` and `τ`. -/
theorem singleConstraint_prob_not_satisfies_both_le {n d k t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (hd : 0 < d) (σ τ : Fin n → Fin d) :
    let S := (Finset.univ.filter fun x : Fin n => σ x = τ x).card
    let q := (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)
    let p := 1 - (t : ℝ) / (d ^ k : ℝ)
    ((singleConstraintPMF n d k t hk ht).toOuterMeasure
        {c | ¬c.Satisfies σ ∧ ¬c.Satisfies τ}).toReal ≤
      p * q + p ^ 2 * (1 - q) := by
  classical
  intro S q p
  have hdk_pos : 0 < d ^ k := pow_pos hd k
  have hdk_pos_r : (0 : ℝ) < (d : ℝ) ^ k := by exact_mod_cast hdk_pos
  let t' := d ^ k - t
  have hp_eq : p = (t' : ℝ) / (d ^ k : ℝ) := by
    have hcast : (t' : ℝ) = (d ^ k : ℝ) - (t : ℝ) := by
      rw [Nat.cast_sub ht, Nat.cast_pow]
    have hdk_ne : (d ^ k : ℝ) ≠ 0 := by exact_mod_cast hdk_pos.ne'
    simp only [p, hcast]; field_simp
  simp only [RBConstraint.satisfies_iff]
  rw [singleConstraint_prob_eq_scope_sum hk ht (fun s R => (σ ∘ s) ∉ R ∧ (τ ∘ s) ∉ R)]
  let A : Finset (Fin n) := Finset.univ.filter fun x => σ x = τ x
  refine scope_avg_le_convex hk ht A p _ fun s => ?_
  by_cases hs : ∀ j : Fin k, s j ∈ A
  · rw [ite_eq_left hs]
    have heq : τ ∘ s = σ ∘ s := by funext j; exact ((Finset.mem_filter.mp (hs j)).2).symm
    rw [heq]; simp only [and_self]
    rw [card_powersetCard_not_mem (σ ∘ s) t]
    simp only [Fintype.card_fun, Fintype.card_fin, hp_eq, div_mul_eq_mul_div,
      le_div_iff₀ hdk_pos_r]
    have hnat : Nat.choose (d ^ k - 1) t * d ^ k = t' * Nat.choose (d ^ k) t := by
      rw [(Nat.choose_symm ht).symm]
      by_cases ht'0 : t' = 0
      · have hteq : t = d ^ k := by omega
        subst hteq
        rw [Nat.choose_eq_zero_of_lt (by omega : d ^ k - 1 < d ^ k), ht'0]; simp
      · have hle : t ≤ d ^ k - 1 := by omega
        rw [(Nat.choose_symm hle).symm, show d ^ k - 1 - t = t' - 1 by omega]
        obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hdk_pos.ne'
        obtain ⟨T, hT⟩ := Nat.exists_eq_succ_of_ne_zero ht'0
        change Nat.choose (d ^ k - 1) (t' - 1) * d ^ k = t' * Nat.choose (d ^ k) t'
        rw [hN, hT]
        simpa [Nat.succ_sub_one, Nat.mul_comm] using Nat.add_one_mul_choose_eq N T
    exact_mod_cast hnat.le
  · rw [ite_eq_right hs]
    have hne : σ ∘ s ≠ τ ∘ s := fun heq => hs fun j =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun heq j⟩
    have hdk2 : 2 ≤ d ^ k := by
      have h2 : ({σ ∘ s, τ ∘ s} : Finset (Fin k → Fin d)).card ≤
          (Finset.univ : Finset (Fin k → Fin d)).card := Finset.card_le_univ _
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin] at h2
      exact h2
    rw [card_powersetCard_not_mem_pair hne t]
    simp only [Fintype.card_fun, Fintype.card_fin, hp_eq, div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos hdk_pos_r 2)]
    by_cases ht'2 : t' < 2
    · have ht'2' : d ^ k - t < 2 := ht'2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
    · push Not at ht'2
      rw [(Nat.choose_symm ht).symm,
        (Nat.choose_symm (show t ≤ d ^ k - 2 by omega)).symm,
        show d ^ k - 2 - t = t' - 2 by omega]
      exact_mod_cast choose_sub_two_mul_sq_le ht'2 (by omega)

/-! ### Exact Instance-Level First and Second Moments -/

/-- Exact probability that a fixed assignment `σ` is a solution under `modelRBPMF`. -/
theorem modelRB_prob_isSolution {n d k m t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k) (hd : 0 < d)
    (σ : Fin n → Fin d) :
    ((modelRBPMF n d k m t hk ht).toOuterMeasure {I | I.IsSolution σ}).toReal =
      ((t : ℝ) / (d ^ k : ℝ)) ^ m := by
  classical
  let μ := singleConstraintPMF n d k t hk ht
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun I _ => indicator_ne_top _ _ I)]
  have hmap :
      (∑ I : RBInstance n d k m,
          (Set.indicator {I : RBInstance n d k m | I.IsSolution σ}
            (modelRBPMF n d k m t hk ht) I).toReal) =
        ∑ f : Fin m → RBConstraint n d k,
          ∏ i : Fin m, (μ (f i)).toReal * if (f i).Satisfies σ then 1 else 0 := by
    refine Fintype.sum_equiv (RBInstance.equivFun n d k m) _ _ fun I => ?_
    simp only [RBInstance.equivFun_apply, Finset.prod_mul_distrib]
    by_cases h : I.IsSolution σ
    · simp only [Set.indicator_of_mem (show I ∈ {I | I.IsSolution σ} from h),
        modelRBPMF_apply, ENNReal.toReal_prod]
      rw [show (∏ i : Fin m, if (I.constraints i).Satisfies σ then (1 : ℝ) else 0) = 1 from
        Finset.prod_eq_one fun i _ => by simp [h i], mul_one]
    · have hzero : (∏ i : Fin m, if (I.constraints i).Satisfies σ then (1 : ℝ) else 0) = 0 := by
        have hnot : ¬∀ i, (I.constraints i).Satisfies σ := h
        push Not at hnot; rcases hnot with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [Set.indicator_of_notMem (show I ∉ {I | I.IsSolution σ} from h), hzero]
  rw [hmap, ← Fintype.prod_sum fun (i : Fin m) (c : RBConstraint n d k) =>
      (μ c).toReal * if c.Satisfies σ then 1 else 0]
  have hsingle :
      (∑ c : RBConstraint n d k, (μ c).toReal * if c.Satisfies σ then 1 else 0) =
        (t : ℝ) / (d ^ k : ℝ) := by
    have h := singleConstraint_prob_satisfies hk ht hd σ
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun c _ => indicator_ne_top _ _ c)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hs : c.Satisfies σ
    · simp [hs, μ]
    · simp [hs]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact first moment of `solCount` under `modelRBPMF`:
$\mathbf{E}[X] = d^n (1 - p)^m$ (`Hard-examples-exist.tex:144`). -/
theorem expectedSolCount_eq {n d k m t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k) (hd : 0 < d) :
    (∑ I : RBInstance n d k m, (modelRBPMF n d k m t hk ht I).toReal * (I.solCount : ℝ)) =
      (d : ℝ) ^ n * ((t : ℝ) / (d ^ k : ℝ)) ^ m := by
  classical
  have hexpand : ∀ I : RBInstance n d k m,
      (I.solCount : ℝ) = ∑ σ : Fin n → Fin d, if I.IsSolution σ then (1 : ℝ) else 0 := by
    intro I; simp [RBInstance.solCount_eq_card, Finset.sum_boole]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Fin n → Fin d,
      (∑ I : RBInstance n d k m,
          (modelRBPMF n d k m t hk ht I).toReal * if I.IsSolution σ then 1 else 0) =
        ((t : ℝ) / (d ^ k : ℝ)) ^ m := by
    intro σ
    have h := modelRB_prob_isSolution (m := m) hk ht hd σ
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun I _ => indicator_ne_top _ _ I)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hs : I.IsSolution σ
    · simp [hs]
    · simp [hs]
  simp_rw [hterm]
  simp [Fintype.card_fin]

/-- First-moment (Markov) upper bound: $\mathbf{Pr}(I \text{ is SAT}) \le d^n (1-p)^m$
(`Hard-examples-exist.tex:144`). -/
theorem prob_isSatisfiable_le_expected {n d k m t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (hd : 0 < d) :
    ((modelRBPMF n d k m t hk ht).toOuterMeasure {I | I.IsSatisfiable}).toReal ≤
      (d : ℝ) ^ n * ((t : ℝ) / (d ^ k : ℝ)) ^ m := by
  classical
  rw [← expectedSolCount_eq hk ht hd, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun I _ => indicator_ne_top _ _ I)]
  refine Finset.sum_le_sum fun I _ => ?_
  by_cases h : I.IsSatisfiable
  · rw [Set.indicator_of_mem (show I ∈ {I | I.IsSatisfiable} from h)]
    have h1 : (1 : ℝ) ≤ (I.solCount : ℝ) := by
      exact_mod_cast (I.isSatisfiable_iff_solCount_pos.mp h)
    nlinarith [ENNReal.toReal_nonneg (a := modelRBPMF n d k m t hk ht I)]
  · rw [Set.indicator_of_notMem (show I ∉ {I | I.IsSatisfiable} from h), ENNReal.toReal_zero]
    positivity

/-- Exact finite-$n$ second-moment summand $G(S)$ (`Hard-examples-exist.tex:148-151`). -/
noncomputable def modelRBG (n d k m : ℕ) (p : ℝ) (S : ℕ) : ℝ :=
  (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
    (1 + p / (1 - p) * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m

/-- Explicit formula for `modelRBG`. -/
theorem modelRBG_eq (n d k m : ℕ) (p : ℝ) (S : ℕ) :
    modelRBG n d k m p S =
      (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
        (1 + p / (1 - p) * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m := by
  rfl

/-- Helper: grouping a pair-overlap function `φ` over all `(σ, τ)` by overlap size `S`. -/
private theorem sum_pair_overlap {n d : ℕ} (hd : 1 ≤ d) (φ : ℕ → ℝ) :
    (∑ σ : Fin n → Fin d, ∑ τ : Fin n → Fin d,
        φ (Finset.univ.filter fun x : Fin n => σ x = τ x).card) =
      ∑ S ∈ Finset.range (n + 1),
        (d : ℝ) ^ n * (Nat.choose n S : ℝ) * ((d : ℝ) - 1) ^ (n - S) * φ S := by
  classical
  have hgroup : ∀ σ : Fin n → Fin d,
      (∑ τ : Fin n → Fin d, φ (Finset.univ.filter fun x : Fin n => σ x = τ x).card) =
        ∑ S ∈ Finset.range (n + 1), (Nat.choose n S : ℝ) * ((d : ℝ) - 1) ^ (n - S) * φ S := by
    intro σ
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun τ : Fin n → Fin d => (Finset.univ.filter fun x : Fin n => τ x = σ x).card)
      (t := Finset.range (n + 1)) (fun τ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        calc (Finset.univ.filter fun x : Fin n => τ x = σ x).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp)))]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcongr :
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin n → Fin d =>
              (Finset.univ.filter fun x : Fin n => τ x = σ x).card = S),
            φ (Finset.univ.filter fun x : Fin n => σ x = τ x).card) =
          ∑ _τ ∈ Finset.univ.filter (fun τ : Fin n → Fin d =>
              (Finset.univ.filter fun x : Fin n => τ x = σ x).card = S), φ S := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hsymm : (Finset.univ.filter fun x : Fin n => σ x = τ x) =
          Finset.univ.filter fun x : Fin n => τ x = σ x := by ext x; simp [eq_comm]
      rw [hsymm, (Finset.mem_filter.mp hτ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_assignments_agree_eq σ, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_sub hd, Nat.cast_one]
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  ring

/-- Exact finite-$n$ Model RB second-moment upper bound (`Hard-examples-exist.tex:147-151`). -/
theorem secondMomentRatio_le_sum_G {n d k m t : ℕ} (hk : k ≤ n) (ht0 : 0 < t) (ht : t < d ^ k)
    (hd : 0 < d) :
    let u := (t : ℝ) / (d ^ k : ℝ)
    let p := 1 - u
    (∑ I : RBInstance n d k m, (modelRBPMF n d k m t hk ht.le I).toReal * (I.solCount : ℝ) ^ 2) /
      ((d : ℝ) ^ n * u ^ m) ^ 2 ≤
      ∑ S ∈ Finset.range (n + 1), modelRBG n d k m p S := by
  classical
  intro u p
  have hu_pos : 0 < u := div_pos (by exact_mod_cast ht0) (by exact_mod_cast pow_pos hd k)
  have h1mp : 1 - p = u := by ring
  have hEX_pos : 0 < (d : ℝ) ^ n * u ^ m := by positivity
  let μ := singleConstraintPMF n d k t hk ht.le
  have hsq_expand : ∀ I : RBInstance n d k m,
      (I.solCount : ℝ) ^ 2 =
        ∑ σ : Fin n → Fin d, ∑ τ : Fin n → Fin d,
          if I.IsSolution σ ∧ I.IsSolution τ then (1 : ℝ) else 0 := by
    intro I
    have h1 : (I.solCount : ℝ) = ∑ σ : Fin n → Fin d, if I.IsSolution σ then (1 : ℝ) else 0 := by
      simp [RBInstance.solCount_eq_card, Finset.sum_boole]
    rw [sq, h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp_all
  have hpair_bound : ∀ σ τ : Fin n → Fin d,
      (∑ I : RBInstance n d k m,
          (modelRBPMF n d k m t hk ht.le I).toReal *
            if I.IsSolution σ ∧ I.IsSolution τ then (1 : ℝ) else 0) ≤
        (u * ((Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
            (Nat.choose n k : ℝ)) +
          u ^ 2 * (1 - (Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
            (Nat.choose n k : ℝ))) ^ m := by
    intro σ τ
    have hmap :
        (∑ I : RBInstance n d k m,
            (modelRBPMF n d k m t hk ht.le I).toReal *
              if I.IsSolution σ ∧ I.IsSolution τ then (1 : ℝ) else 0) =
          ∑ f : Fin m → RBConstraint n d k,
            ∏ i : Fin m, (μ (f i)).toReal * if (f i).Satisfies σ ∧
              (f i).Satisfies τ then 1 else 0 := by
      refine Fintype.sum_equiv (RBInstance.equivFun n d k m) _ _ fun I => ?_
      simp only [RBInstance.equivFun_apply, modelRBPMF_apply, ENNReal.toReal_prod,
        Finset.prod_mul_distrib]
      congr 1
      by_cases h : I.IsSolution σ ∧ I.IsSolution τ
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one fun i _ => by simp [h.1 i, h.2 i]).symm
      · rw [ite_eq_right h]
        have hnot : ¬∀ i : Fin m, (I.constraints i).Satisfies σ ∧ (I.constraints i).Satisfies τ :=
          fun hall => h ⟨fun i => (hall i).1, fun i => (hall i).2⟩
        push Not at hnot; rcases hnot with ⟨i, hi⟩
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        by_cases h1 : (I.constraints i).Satisfies σ <;> simp [h1, hi]
    rw [hmap, ← Fintype.prod_sum fun (i : Fin m) (c : RBConstraint n d k) =>
        (μ c).toReal * if c.Satisfies σ ∧ c.Satisfies τ then 1 else 0]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbase_eq :
        (∑ c : RBConstraint n d k, (μ c).toReal * if c.Satisfies σ ∧ c.Satisfies τ then 1 else 0) =
          (μ.toOuterMeasure {c | c.Satisfies σ ∧ c.Satisfies τ}).toReal := by
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun c _ => indicator_ne_top _ _ c)]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hs : c.Satisfies σ ∧ c.Satisfies τ
      · simp [hs]
      · simp [hs]
    rw [hbase_eq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (singleConstraint_prob_satisfies_both_le hk ht.le hd σ τ) m
  have hEX2_le :
      (∑ I : RBInstance n d k m, (modelRBPMF n d k m t hk ht.le I).toReal * (I.solCount : ℝ) ^ 2) ≤
        ∑ S ∈ Finset.range (n + 1),
          (d : ℝ) ^ n * (Nat.choose n S : ℝ) * ((d : ℝ) - 1) ^ (n - S) *
            (u * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)) +
              u ^ 2 * (1 - (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m := by
    simp_rw [hsq_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm2 :
        (∑ σ : Fin n → Fin d, ∑ I : RBInstance n d k m, ∑ τ : Fin n → Fin d,
            (modelRBPMF n d k m t hk ht.le I).toReal *
              if I.IsSolution σ ∧ I.IsSolution τ then (1 : ℝ) else 0) =
          ∑ σ : Fin n → Fin d, ∑ τ : Fin n → Fin d, ∑ I : RBInstance n d k m,
            (modelRBPMF n d k m t hk ht.le I).toReal *
              if I.IsSolution σ ∧ I.IsSolution τ then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm2, ← sum_pair_overlap hd]
    exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hpair_bound σ τ
  rw [div_le_iff₀ (sq_pos_of_pos hEX_pos)]
  refine hEX2_le.trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSn : S ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold modelRBG
  have hfactor1 : (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S * ((d : ℝ) ^ n) ^ 2 =
      (d : ℝ) ^ n * ((d : ℝ) - 1) ^ (n - S) := by
    have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
    rw [h1d, div_pow, one_div, inv_pow, ← pow_mul,
      show n * 2 = n + ((n - S) + S) by omega, pow_add, pow_add]
    field_simp
  have hfactor2 :
      (1 + p / (1 - p) * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m * (u ^ m) ^ 2 =
        (u * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)) +
          u ^ 2 * (1 - (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m := by
    rw [← pow_mul, show m * 2 = m + m by ring, pow_add, ← mul_assoc, ← mul_pow, ← mul_pow, h1mp]
    congr 1
    have hne : u ≠ 0 := hu_pos.ne'
    dsimp only [p]
    field_simp; ring
  calc (d : ℝ) ^ n * (Nat.choose n S : ℝ) * ((d : ℝ) - 1) ^ (n - S) *
          (u * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)) +
            u ^ 2 * (1 - (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m
      = (Nat.choose n S : ℝ) * ((d : ℝ) ^ n * ((d : ℝ) - 1) ^ (n - S)) *
          (u * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)) +
            u ^ 2 * (1 - (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m := by ring
    _ = (Nat.choose n S : ℝ) * ((1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
          ((d : ℝ) ^ n) ^ 2) *
          ((1 + p / (1 - p) * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m *
            (u ^ m) ^ 2) := by rw [← hfactor1, ← hfactor2]
    _ = (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
          (1 + p / (1 - p) * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ m *
          ((d : ℝ) ^ n * u ^ m) ^ 2 := by ring

/-- Exact first moment of `exceptSolCount i` (`Hard-examples-exist.tex:188`):
$\mathbf{E}[N] = d^n (1 - p)^{m - 1} p$. -/
theorem expectedExceptSolCount_eq {n d k m t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k) (hd : 0 < d)
    (i : Fin m) :
    (∑ I : RBInstance n d k m,
        (modelRBPMF n d k m t hk ht I).toReal * (I.exceptSolCount i : ℝ)) =
      (d : ℝ) ^ n * ((t : ℝ) / (d ^ k : ℝ)) ^ (m - 1) * (1 - (t : ℝ) / (d ^ k : ℝ)) := by
  classical
  let μ := singleConstraintPMF n d k t hk ht
  have hexpand : ∀ I : RBInstance n d k m,
      (I.exceptSolCount i : ℝ) =
        ∑ σ : Fin n → Fin d,
          if ¬(I.constraints i).Satisfies σ ∧ ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ
          then (1 : ℝ) else 0 := by
    intro I; simp [RBInstance.exceptSolCount_eq_card, Finset.sum_boole]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Fin n → Fin d,
      (∑ I : RBInstance n d k m,
          (modelRBPMF n d k m t hk ht I).toReal *
            if ¬(I.constraints i).Satisfies σ ∧ ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ
            then (1 : ℝ) else 0) =
        ((t : ℝ) / (d ^ k : ℝ)) ^ (m - 1) * (1 - (t : ℝ) / (d ^ k : ℝ)) := by
    intro σ
    have hmap :
        (∑ I : RBInstance n d k m,
            (modelRBPMF n d k m t hk ht I).toReal *
              if ¬(I.constraints i).Satisfies σ ∧ ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ
              then (1 : ℝ) else 0) =
          ∑ f : Fin m → RBConstraint n d k,
            ∏ j : Fin m, (μ (f j)).toReal *
              (if j = i then (if ¬(f j).Satisfies σ then (1 : ℝ) else 0)
               else (if (f j).Satisfies σ then (1 : ℝ) else 0)) := by
      refine Fintype.sum_equiv (RBInstance.equivFun n d k m) _ _ fun I => ?_
      simp only [RBInstance.equivFun_apply, modelRBPMF_apply, ENNReal.toReal_prod,
        Finset.prod_mul_distrib]
      congr 1
      by_cases h : ¬(I.constraints i).Satisfies σ ∧
          ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ
      · rw [ite_eq_left h]
        refine (Finset.prod_eq_one fun j _ => ?_).symm
        by_cases hji : j = i
        · subst hji; simp [h.1]
        · simp [hji, h.2 j hji]
      · rw [ite_eq_right h]
        have hzero : ∃ j : Fin m,
            (if j = i then (if ¬(I.constraints j).Satisfies σ then (1 : ℝ) else 0)
             else (if (I.constraints j).Satisfies σ then (1 : ℝ) else 0)) = 0 := by
          by_cases hi : (I.constraints i).Satisfies σ
          · exact ⟨i, by simp [hi]⟩
          · have : ¬∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ := fun hall => h ⟨hi, hall⟩
            push Not at this; rcases this with ⟨j, hji, hj⟩
            exact ⟨j, by simp [hji, hj]⟩
        rcases hzero with ⟨j, hj⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j) hj).symm
    rw [hmap, ← Fintype.prod_sum fun (j : Fin m) (c : RBConstraint n d k) =>
        (μ c).toReal *
          if j = i then (if ¬c.Satisfies σ then 1 else 0) else (if c.Satisfies σ then 1 else 0)]
    have heach : ∀ j : Fin m,
        (∑ c : RBConstraint n d k, (μ c).toReal *
            if j = i then (if ¬c.Satisfies σ then 1 else 0) else (if c.Satisfies σ then 1 else 0)) =
          if j = i then (1 - (t : ℝ) / (d ^ k : ℝ)) else ((t : ℝ) / (d ^ k : ℝ)) := by
      intro j
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte]
        have h := singleConstraint_prob_not_satisfies hk ht hd σ
        rw [PMF.toOuterMeasure_apply_fintype,
          ENNReal.toReal_sum (fun c _ => indicator_ne_top _ _ c)] at h
        rw [← h]; refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hs : ¬c.Satisfies σ
        · simp [hs, μ]
        · simp [hs]
      · simp only [hji, ↓reduceIte]
        have h := singleConstraint_prob_satisfies hk ht hd σ
        rw [PMF.toOuterMeasure_apply_fintype,
          ENNReal.toReal_sum (fun c _ => indicator_ne_top _ _ c)] at h
        rw [← h]; refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hs : c.Satisfies σ
        · simp [hs, μ]
        · simp [hs]
    simp_rw [heach]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ i), Finset.card_singleton, pow_one,
      Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, mul_comm]
  simp_rw [hterm]
  simp [Fintype.card_fin]
  ring

/-- Second-moment ratio bound for `exceptSolCount i` (`Hard-examples-exist.tex:196-199`):
$\mathbf{E}[N^2] / \mathbf{E}[N]^2 \le \frac{1}{p} \sum_{S=0}^n G(S)$. -/
theorem expectedExceptSolCountSq_ratio_le {n d k m t : ℕ} (hk : k ≤ n) (ht0 : 0 < t)
    (ht : t < d ^ k) (hd : 0 < d) (hm : 1 ≤ m) (i : Fin m) :
    let u := (t : ℝ) / (d ^ k : ℝ)
    let p := 1 - u
    (∑ I : RBInstance n d k m,
        (modelRBPMF n d k m t hk ht.le I).toReal * (I.exceptSolCount i : ℝ) ^ 2) /
      ((d : ℝ) ^ n * u ^ (m - 1) * p) ^ 2 ≤
      (1 / p) * ∑ S ∈ Finset.range (n + 1), modelRBG n d k m p S := by
  classical
  intro u p
  have hu_pos : 0 < u := div_pos (by exact_mod_cast ht0) (by exact_mod_cast pow_pos hd k)
  have hu_lt : u < 1 := by
    rw [div_lt_one (by exact_mod_cast pow_pos hd k)]; exact_mod_cast ht
  have hp_pos : 0 < p := by linarith
  have h1mp : 1 - p = u := by ring
  have hEN_pos : 0 < (d : ℝ) ^ n * u ^ (m - 1) * p := by positivity
  let μ := singleConstraintPMF n d k t hk ht.le
  have hsq_expand : ∀ I : RBInstance n d k m,
      (I.exceptSolCount i : ℝ) ^ 2 =
        ∑ σ : Fin n → Fin d, ∑ τ : Fin n → Fin d,
          if (¬(I.constraints i).Satisfies σ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies σ) ∧
             (¬(I.constraints i).Satisfies τ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies τ)
          then (1 : ℝ) else 0 := by
    intro I
    have h1 : (I.exceptSolCount i : ℝ) =
        ∑ σ : Fin n → Fin d,
          if ¬(I.constraints i).Satisfies σ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies σ
          then (1 : ℝ) else 0 := by simp [RBInstance.exceptSolCount_eq_card, Finset.sum_boole]
    rw [sq, h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp_all
  have hpair_bound : ∀ σ τ : Fin n → Fin d,
      (∑ I : RBInstance n d k m,
          (modelRBPMF n d k m t hk ht.le I).toReal *
            if (¬(I.constraints i).Satisfies σ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies σ) ∧
               (¬(I.constraints i).Satisfies τ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies τ)
            then (1 : ℝ) else 0) ≤
        (u * ((Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
            (Nat.choose n k : ℝ)) +
          u ^ 2 * (1 - (Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
            (Nat.choose n k : ℝ))) ^ (m - 1) *
        (p * ((Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
            (Nat.choose n k : ℝ)) +
          p ^ 2 * (1 - (Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
            (Nat.choose n k : ℝ))) := by
    intro σ τ
    have hmap :
        (∑ I : RBInstance n d k m,
            (modelRBPMF n d k m t hk ht.le I).toReal *
              if (¬(I.constraints i).Satisfies σ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies σ) ∧
                 (¬(I.constraints i).Satisfies τ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies τ)
              then (1 : ℝ) else 0) =
          ∑ f : Fin m → RBConstraint n d k,
            ∏ j : Fin m, (μ (f j)).toReal *
              (if j = i then (if ¬(f j).Satisfies σ ∧ ¬(f j).Satisfies τ then (1 : ℝ) else 0)
               else (if (f j).Satisfies σ ∧ (f j).Satisfies τ then (1 : ℝ) else 0)) := by
      refine Fintype.sum_equiv (RBInstance.equivFun n d k m) _ _ fun I => ?_
      simp only [RBInstance.equivFun_apply, modelRBPMF_apply, ENNReal.toReal_prod,
        Finset.prod_mul_distrib]
      congr 1
      by_cases h :
          (¬(I.constraints i).Satisfies σ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies σ) ∧
          (¬(I.constraints i).Satisfies τ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies τ)
      · rw [ite_eq_left h]
        refine (Finset.prod_eq_one fun j _ => ?_).symm
        by_cases hji : j = i
        · subst hji; simp [h.1.1, h.2.1]
        · simp [hji, h.1.2 j hji, h.2.2 j hji]
      · rw [ite_eq_right h]
        have hzero : ∃ j : Fin m,
            (if j = i then
              (if ¬(I.constraints j).Satisfies σ ∧
                ¬(I.constraints j).Satisfies τ then (1 : ℝ) else 0)
             else (if (I.constraints j).Satisfies σ ∧
               (I.constraints j).Satisfies τ then (1 : ℝ) else 0)) = 0 := by
          by_cases hi : ¬(I.constraints i).Satisfies σ ∧ ¬(I.constraints i).Satisfies τ
          · have hnot : ¬∀ j : Fin m, j ≠ i →
                (I.constraints j).Satisfies σ ∧ (I.constraints j).Satisfies τ :=
              fun hall => h ⟨⟨hi.1, fun j hji => (hall j hji).1⟩,
                ⟨hi.2, fun j hji => (hall j hji).2⟩⟩
            push Not at hnot; rcases hnot with ⟨j, hji, hj⟩
            exact ⟨j, by by_cases hjs : (I.constraints j).Satisfies σ <;> simp [hji, hjs, hj]⟩
          · refine ⟨i, ?_⟩
            by_cases h1 : (I.constraints i).Satisfies σ
            · simp [h1]
            · have h2 : (I.constraints i).Satisfies τ := by
                by_contra h2; exact hi ⟨h1, h2⟩
              simp [h1, h2]
        rcases hzero with ⟨j, hj⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j) hj).symm
    rw [hmap, ← Fintype.prod_sum fun (j : Fin m) (c : RBConstraint n d k) =>
        (μ c).toReal *
          if j = i then (if ¬c.Satisfies σ ∧ ¬c.Satisfies τ then 1 else 0)
          else (if c.Satisfies σ ∧ c.Satisfies τ then 1 else 0)]
    have heach : ∀ j : Fin m,
        (∑ c : RBConstraint n d k, (μ c).toReal *
            if j = i then (if ¬c.Satisfies σ ∧ ¬c.Satisfies τ then 1 else 0)
            else (if c.Satisfies σ ∧ c.Satisfies τ then 1 else 0)) =
          if j = i then (μ.toOuterMeasure {c | ¬c.Satisfies σ ∧ ¬c.Satisfies τ}).toReal
          else (μ.toOuterMeasure {c | c.Satisfies σ ∧ c.Satisfies τ}).toReal := by
      intro j
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, PMF.toOuterMeasure_apply_fintype]
        rw [ENNReal.toReal_sum (fun c _ => indicator_ne_top _ _ c)]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hs : ¬c.Satisfies σ ∧ ¬c.Satisfies τ
        · simp [hs]
        · simp [hs]
      · simp only [hji, ↓reduceIte, PMF.toOuterMeasure_apply_fintype]
        rw [ENNReal.toReal_sum (fun c _ => indicator_ne_top _ _ c)]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hs : c.Satisfies σ ∧ c.Satisfies τ
        · simp [hs]
        · simp [hs]
    simp_rw [heach]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ i), Finset.card_singleton, pow_one,
      Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, mul_comm]
    have hq_le : (Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
        (Nat.choose n k : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast Nat.choose_pos hk)]
      exact_mod_cast Nat.choose_le_choose k (by
        calc (Finset.univ.filter fun x : Fin n => σ x = τ x).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp)
    have h1q : 0 ≤ 1 - (Nat.choose ((Finset.univ.filter fun x => σ x = τ x).card) k : ℝ) /
        (Nat.choose n k : ℝ) := sub_nonneg.mpr hq_le
    exact mul_le_mul
      (pow_le_pow_left₀ ENNReal.toReal_nonneg
        (singleConstraint_prob_satisfies_both_le hk ht.le hd σ τ) (m - 1))
      (singleConstraint_prob_not_satisfies_both_le hk ht.le hd σ τ)
      ENNReal.toReal_nonneg (by positivity)
  have hEN2_le :
      (∑ I : RBInstance n d k m,
          (modelRBPMF n d k m t hk ht.le I).toReal * (I.exceptSolCount i : ℝ) ^ 2) ≤
        ∑ S ∈ Finset.range (n + 1),
          (d : ℝ) ^ n * (Nat.choose n S : ℝ) * ((d : ℝ) - 1) ^ (n - S) *
            ((u * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)) +
              u ^ 2 * (1 - (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ (m - 1) *
            (p * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)) +
              p ^ 2 * (1 - (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)))) := by
    simp_rw [hsq_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm2 :
        (∑ σ : Fin n → Fin d, ∑ I : RBInstance n d k m, ∑ τ : Fin n → Fin d,
            (modelRBPMF n d k m t hk ht.le I).toReal *
              if (¬(I.constraints i).Satisfies σ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies σ) ∧
                 (¬(I.constraints i).Satisfies τ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies τ)
              then (1 : ℝ) else 0) =
          ∑ σ : Fin n → Fin d, ∑ τ : Fin n → Fin d, ∑ I : RBInstance n d k m,
            (modelRBPMF n d k m t hk ht.le I).toReal *
              if (¬(I.constraints i).Satisfies σ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies σ) ∧
                 (¬(I.constraints i).Satisfies τ ∧ ∀ j, j ≠ i → (I.constraints j).Satisfies τ)
              then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm2, ← sum_pair_overlap hd]
    exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hpair_bound σ τ
  rw [div_le_iff₀ (sq_pos_of_pos hEN_pos)]
  refine hEN2_le.trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun S hS => ?_
  have hSn : S ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
  set qS : ℝ := (Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)
  have hqS0 : 0 ≤ qS := by positivity
  have hqS1 : qS ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Nat.choose_pos hk)]
    exact_mod_cast Nat.choose_le_choose k hSn
  have hratio : (1 + (1 - p) / p * qS) ≤ (1 / p) * (1 + p / (1 - p) * qS) := by
    have h1 : 1 + (1 - p) / p * qS ≤ 1 / p := by
      have : (1 - p) / p * qS ≤ (1 - p) / p := by
        nlinarith [div_nonneg (by linarith : 0 ≤ 1 - p) hp_pos.le]
      have hrew : 1 + (1 - p) / p = 1 / p := by field_simp; ring
      linarith
    have h2 : 1 ≤ 1 + p / (1 - p) * qS := by
      have : 0 ≤ p / (1 - p) * qS := by rw [h1mp]; positivity
      linarith
    nlinarith [div_pos zero_lt_one hp_pos]
  have hfactor1 : (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S * ((d : ℝ) ^ n) ^ 2 =
      (d : ℝ) ^ n * ((d : ℝ) - 1) ^ (n - S) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
    rw [h1d, div_pow, one_div, inv_pow, ← pow_mul,
      show n * 2 = n + ((n - S) + S) by omega, pow_add, pow_add]
    field_simp
  have hA_eq :
      (u * qS + u ^ 2 * (1 - qS)) ^ (m - 1) =
        (1 + p / (1 - p) * qS) ^ (m - 1) * (u ^ (m - 1)) ^ 2 := by
    rw [← pow_mul, show (m - 1) * 2 = (m - 1) + (m - 1) by ring, pow_add, ← mul_assoc, ← mul_pow,
      ← mul_pow, h1mp]
    congr 1; have hne : u ≠ 0 := hu_pos.ne'; dsimp only [p]; field_simp; ring
  have hB_eq : p * qS + p ^ 2 * (1 - qS) = (1 + (1 - p) / p * qS) * p ^ 2 := by
    field_simp [hp_pos.ne']; ring
  have hpow_m : (1 + p / (1 - p) * qS) ^ m =
      (1 + p / (1 - p) * qS) ^ (m - 1) * (1 + p / (1 - p) * qS) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_add, pow_one]
  rw [hA_eq, hB_eq]
  have hLHS_rew :
      (d : ℝ) ^ n * (Nat.choose n S : ℝ) * ((d : ℝ) - 1) ^ (n - S) *
          ((1 + p / (1 - p) * qS) ^ (m - 1) * (u ^ (m - 1)) ^ 2 *
          ((1 + (1 - p) / p * qS) * p ^ 2)) =
        (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
          (1 + p / (1 - p) * qS) ^ (m - 1) * (1 + (1 - p) / p * qS) *
          ((d : ℝ) ^ n * u ^ (m - 1) * p) ^ 2 := by
    calc _ = (Nat.choose n S : ℝ) * ((d : ℝ) ^ n * ((d : ℝ) - 1) ^ (n - S)) *
            (1 + p / (1 - p) * qS) ^ (m - 1) * (1 + (1 - p) / p * qS) *
            ((u ^ (m - 1)) ^ 2 * p ^ 2) := by ring
      _ = (Nat.choose n S : ℝ) * ((1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
            ((d : ℝ) ^ n) ^ 2) *
            (1 + p / (1 - p) * qS) ^ (m - 1) * (1 + (1 - p) / p * qS) *
            ((u ^ (m - 1)) ^ 2 * p ^ 2) := by rw [← hfactor1]
      _ = _ := by ring
  rw [hLHS_rew]
  have hRHS_rew :
      1 / p * modelRBG n d k m p S * ((d : ℝ) ^ n * u ^ (m - 1) * p) ^ 2 =
        (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
          (1 + p / (1 - p) * qS) ^ (m - 1) * ((1 / p) * (1 + p / (1 - p) * qS)) *
          ((d : ℝ) ^ n * u ^ (m - 1) * p) ^ 2 := by
    unfold modelRBG; rw [hpow_m]; ring
  rw [hRHS_rew]
  have hcoeff_nn :
      0 ≤ (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
        (1 + p / (1 - p) * qS) ^ (m - 1) := by
    have h1d : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd
    rw [h1mp]; positivity
  have hsq_nn : 0 ≤ ((d : ℝ) ^ n * u ^ (m - 1) * p) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hratio hcoeff_nn]

end Papers.arxiv_2302_09512
