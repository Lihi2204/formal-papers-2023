module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03906.CorrelationDecay

import Mathlib.Algebra.BigOperators.Fin

/-!
# Sharp Finite-$N$ Gradient Bounds ($2M \le N$ and $2M \ge N + 2$)

Establishes mass/suffix product helpers and finite-$N$ bounds on `gradL1Norm` in the
vanishing ($2M \le N$) and non-boundary ($2M \ge N + 2$) regimes.

## Main declarations

- `gradL1Norm_eq_zero_of_two_mul_le`: vanishing gradient whenever `2 * ⌊(1 - α) N⌋ ≤ N`.
- `gradL1Norm_le_of_add_two_le_two_mul`: sharp `O((A + M + 2)(M - A) / Lmin^2 * d(d+1)/2)`
  gradient bound when `N + 2 ≤ 2 * ⌊(1 - α) N⌋`.
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Prefix Feasibility, Mass Bounds, and Suffix Product Estimates -/

section MassAndSuffixHelpers

private lemma assignPrefix_eq_of_list_eq' {V : Type*} [DecidableEq V] (β : V → Option ℕ)
    {l₁ l₂ : List V} (hl : l₁ = l₂) (f₁ : Fin l₁.length → ℕ) (f₂ : Fin l₂.length → ℕ)
    (hf : ∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length), f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩) :
    assignPrefix β l₁ f₁ = assignPrefix β l₂ f₂ := by
  subst hl
  congr 1
  funext i
  exact hf i.1 i.2 i.2

private lemma isFeasibleAssign_takePrefixAssign_of_le_alphaFloor {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {N : ℕ} {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β)
    (vs : List V) :
    ∀ (k : ℕ) (p : Fin k → ℕ), (∀ i, p i ≤ alphaFloor α N) →
      IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs k p)
  | 0, p, _ => by simpa [takePrefixAssign_zero] using hβ
  | k + 1, p, hp => by
    by_cases hk : k < vs.length
    · have hp_init : ∀ i : Fin k, Fin.init p i ≤ alphaFloor α N := fun i ↦ hp i.castSucc
      have hih := isFeasibleAssign_takePrefixAssign_of_le_alphaFloor hα0 hα1 hβ vs k
        (Fin.init p) hp_init
      rw [takePrefixAssign_succ_eq_init β vs hk p]
      exact isFeasibleAssign_update_le_alpha hα0 hα1 hih vs[k] (hp (Fin.last k))
    · have hlen : vs.take (k + 1) = vs.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have heq : takePrefixAssign β vs (k + 1) p =
          takePrefixAssign β vs k fun i ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
        simp only [takePrefixAssign_def]
        exact assignPrefix_eq_of_list_eq' β hlen _ _ fun _ _ _ ↦ rfl
      rw [heq]
      exact isFeasibleAssign_takePrefixAssign_of_le_alphaFloor hα0 hα1 hβ vs k _ fun i ↦
        hp ⟨i.1, Nat.lt_succ_of_lt i.2⟩

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (1 - x) ^ k ≤ (k : ℝ) * x
  | 0 => by simp
  | k + 1 => by
    have hih := one_sub_pow_le_mul hx0 hx1 k
    have hnonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hstep : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right (by linarith) hnonneg
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      have hkx : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
      linarith
    rw [pow_succ]
    linarith

private lemma prod_prefix_snoc_factor {d : ℕ}
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (k : ℕ) (hk : k < d) (hk1 : k + 1 ≤ d) (p : Fin k → ℕ) (x : ℕ) :
    (∏ j : Fin (k + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk1⟩
        fun i ↦ (Fin.snoc p x : Fin (k + 1) → ℕ) ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) =
      (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk.le⟩
        fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) *
        y ⟨k, hk⟩ (Fin.snoc p x) := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  funext i
  have hilt : i.1 < k := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.2) j.2
  change (Fin.snoc p x : Fin (k + 1) → ℕ) (Fin.castSucc ⟨i.1, hilt⟩) = p ⟨i.1, _⟩
  rw [Fin.snoc_castSucc]

private lemma feasibleMarginalDist_prod_sum_alphaFloor_ge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ}
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β)
    {vs : List V} {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) :
    ∀ (k : ℕ) (hk : k ≤ vs.length),
      (((alphaFloor α N : ℝ) + 1) / ((allowedUpper α N : ℝ) + 1)) ^ k ≤
        ∑ ns ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (alphaFloor α N)),
          ∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            fun i ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩
  | 0, _ => by simp
  | k + 1, hk => by
    let A := alphaFloor α N
    let M := allowedUpper α N
    have hk' : k < vs.length := Nat.lt_of_succ_le hk
    rw [piFinset_snoc_sum k (Finset.Icc 0 A)]
    have hsplit : ∀ p ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 A),
        (((A : ℝ) + 1) / ((M : ℝ) + 1)) *
          (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
            fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) ≤
        ∑ x ∈ Finset.Icc 0 A,
          ∏ j : Fin (k + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            fun i ↦ (Fin.snoc p x : Fin (k + 1) → ℕ)
              ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
      intro p hp
      have hp_le : ∀ i : Fin k, p i ≤ A := fun i ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp i)).2
      have hfeas_p : IsFeasibleAssign G U M N (takePrefixAssign β vs k p) :=
        isFeasibleAssign_takePrefixAssign_of_le_alphaFloor hα0 hα1 hβ vs k p hp_le
      have hw := feasibleMarginalDist_probDist hy ⟨k, hk'⟩ p hfeas_p
      have hsum_ge := (feasibleProbDist_sum_alphaFloor_bounds hα1 hw).1
      have hprod_nn : 0 ≤ ∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
          fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ :=
        Finset.prod_nonneg fun j _ ↦ feasibleMarginalDist_nonneg hy _ _
      calc
        (((A : ℝ) + 1) / ((M : ℝ) + 1)) *
            (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
              fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩)
            ≤ (∑ x ∈ Finset.Icc 0 A, y ⟨k, hk'⟩ (Fin.snoc p x)) *
                (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
                  fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) :=
              mul_le_mul_of_nonneg_right hsum_ge hprod_nn
        _ = ∑ x ∈ Finset.Icc 0 A,
              (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
                fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) *
                y ⟨k, hk'⟩ (Fin.snoc p x) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        _ = ∑ x ∈ Finset.Icc 0 A,
              ∏ j : Fin (k + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
                fun i ↦ (Fin.snoc p x : Fin (k + 1) → ℕ)
                  ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              exact (prod_prefix_snoc_factor y k hk' hk p x).symm
    have hih := feasibleMarginalDist_prod_sum_alphaFloor_ge hα0 hα1 hβ hy k hk'.le
    have hmul := mul_le_mul_of_nonneg_left hih (by positivity : 0 ≤ ((A : ℝ) + 1) / ((M : ℝ) + 1))
    rw [← pow_succ', Finset.mul_sum] at hmul
    exact le_trans hmul (Finset.sum_le_sum hsplit)

private lemma feasibleMarginalDist_prod_sum_sdiff_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ}
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β)
    {vs : List V} {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    {k : ℕ} (hk : k ≤ vs.length) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 0 (allowedUpper α N)) :
    ∑ ns ∈ Fintype.piFinset (fun _ : Fin k ↦ S) \
        Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (alphaFloor α N)),
      (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
        fun i ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) ≤
      (k : ℝ) * (((allowedUpper α N : ℝ) - alphaFloor α N) / ((allowedUpper α N : ℝ) + 1)) := by
  let A := alphaFloor α N
  let M := allowedUpper α N
  let S_M := Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 M)
  let S_A := Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 A)
  let S_S := Fintype.piFinset (fun _ : Fin k ↦ S)
  let g : (Fin k → ℕ) → ℝ := fun ns ↦
    ∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      fun i ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩
  have hg0 : ∀ ns, 0 ≤ g ns := fun ns ↦
    Finset.prod_nonneg fun j _ ↦ feasibleMarginalDist_nonneg hy _ _
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
  have hS_sub : S_S ⊆ S_M := fun ns hns ↦ by
    rw [Fintype.mem_piFinset] at hns ⊢
    exact fun i ↦ hS (hns i)
  have hA_sub : S_A ⊆ S_M := fun ns hns ↦ by
    rw [Fintype.mem_piFinset] at hns ⊢
    exact fun i ↦ Finset.Icc_subset_Icc_right hAM (hns i)
  have hsdiff_sub : S_S \ S_A ⊆ S_M \ S_A := Finset.sdiff_subset_sdiff hS_sub le_rfl
  have hle_M : ∑ ns ∈ S_S \ S_A, g ns ≤ ∑ ns ∈ S_M \ S_A, g ns :=
    Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun ns _ _ ↦ hg0 ns
  have hsum_eq : ∑ ns ∈ S_M \ S_A, g ns = 1 - ∑ ns ∈ S_A, g ns := by
    have h1 := feasibleMarginalDist_prod_sum_eq_one_prefix hβ hy k hk
    have hsplit := Finset.sum_sdiff (f := g) hA_sub
    change (∑ ns ∈ S_M \ S_A, g ns) + ∑ ns ∈ S_A, g ns = ∑ ns ∈ S_M, g ns at hsplit
    linarith
  have hge := feasibleMarginalDist_prod_sum_alphaFloor_ge hα0 hα1 hβ hy k hk
  have hratio : 1 - ((A : ℝ) + 1) / ((M : ℝ) + 1) = ((M : ℝ) - A) / ((M : ℝ) + 1) := by
    have hMpos : ((M : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hMpos]
    ring
  have hx0 : 0 ≤ ((M : ℝ) - A) / ((M : ℝ) + 1) := by
    have : (A : ℝ) ≤ M := by exact_mod_cast hAM
    positivity
  have hx1 : ((M : ℝ) - A) / ((M : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) A]
  have hpow := one_sub_pow_le_mul hx0 hx1 k
  have h1sub : (1 - ((M : ℝ) - A) / ((M : ℝ) + 1)) = ((A : ℝ) + 1) / ((M : ℝ) + 1) := by
    linarith [hratio]
  rw [h1sub] at hpow
  linarith

lemma sum_prefixProdB_eq_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 (allowedUpper α N)),
      prefixProdB vs.length y j p = 1 := by
  simp_rw [prefixProdB_def]
  exact feasibleMarginalDist_prod_sum_eq_one_prefix hβ hy j.1 j.2.le

private lemma sum_prefixProdB_sdiff_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ} {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 (allowedUpper α N)) \
        Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 (alphaFloor α N)),
      prefixProdB vs.length y j p ≤
      (j.1 : ℝ) * (((allowedUpper α N : ℝ) - alphaFloor α N) / ((allowedUpper α N : ℝ) + 1)) := by
  simp_rw [prefixProdB_def]
  exact feasibleMarginalDist_prod_sum_sdiff_le hα0 hα1 hβ hy j.2.le le_rfl

lemma sum_prefixProdB_outer_sdiff_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ} {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length) :
    ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 (allowedUpper α N)) \
        Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 (alphaFloor α N)),
      prefixProdB vs.length y j (Fin.init tup) ≤
      ((j.1 : ℝ) + 1) * ((allowedUpper α N : ℝ) - alphaFloor α N) := by
  let A := alphaFloor α N
  let M := allowedUpper α N
  let S_M := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)
  let S_A := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A)
  let P_M := Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 M)
  let P_A := Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 A)
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
  have hy0 := feasibleMarginalDist_nonneg hy
  have hsplit_sum :
      ∑ tup ∈ S_M \ S_A, prefixProdB vs.length y j (Fin.init tup) =
        ∑ tup ∈ S_M,
          (if tup ∈ S_A then (0 : ℝ) else prefixProdB vs.length y j (Fin.init tup)) := by
    rw [← Finset.sum_sdiff (s₁ := S_A) (s₂ := S_M) (fun tup h ↦ by
      rw [Fintype.mem_piFinset] at h ⊢
      exact fun i ↦ Finset.Icc_subset_Icc_right hAM (h i))]
    have h0 : ∑ tup ∈ S_A,
        (if tup ∈ S_A then (0 : ℝ) else prefixProdB vs.length y j (Fin.init tup)) = 0 :=
      Finset.sum_eq_zero fun tup h ↦ by simp only [h, ↓reduceIte]
    have h1 : ∑ tup ∈ S_M \ S_A,
        (if tup ∈ S_A then (0 : ℝ) else prefixProdB vs.length y j (Fin.init tup)) =
        ∑ tup ∈ S_M \ S_A, prefixProdB vs.length y j (Fin.init tup) :=
      Finset.sum_congr rfl fun tup h ↦ by simp only [(Finset.mem_sdiff.mp h).2, ↓reduceIte]
    linarith
  rw [hsplit_sum, piFinset_snoc_sum j.1 (Finset.Icc 0 M)]
  have hinner_eq : ∀ p ∈ P_M,
      ∑ x ∈ Finset.Icc 0 M,
        (if (Fin.snoc p x : Fin (j.1 + 1) → ℕ) ∈ S_A then (0 : ℝ)
         else prefixProdB vs.length y j (Fin.init (Fin.snoc p x : Fin (j.1 + 1) → ℕ))) ≤
      (if p ∈ P_A then ((M : ℝ) - A) * prefixProdB vs.length y j p
       else ((M : ℝ) + 1) * prefixProdB vs.length y j p) := by
    intro p hp
    have hinit : ∀ x, Fin.init (Fin.snoc p x : Fin (j.1 + 1) → ℕ) = p := fun x ↦ by
      funext i; simp only [Fin.init, Fin.snoc_castSucc]
    simp_rw [hinit]
    by_cases hpA : p ∈ P_A
    · simp only [hpA, ↓reduceIte]
      have hsub_A : Finset.Icc 0 A ⊆ Finset.Icc 0 M := Finset.Icc_subset_Icc_right hAM
      rw [← Finset.sum_sdiff hsub_A]
      have hzero : ∑ x ∈ Finset.Icc 0 A,
          (if (Fin.snoc p x : Fin (j.1 + 1) → ℕ) ∈ S_A then (0 : ℝ)
           else prefixProdB vs.length y j p) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hmem : (Fin.snoc p x : Fin (j.1 + 1) → ℕ) ∈ S_A := by
          rw [Fintype.mem_piFinset] at hpA ⊢
          intro i
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · simpa [Fin.snoc_last] using hx
          · simpa [Fin.snoc_castSucc] using hpA r
        simp only [hmem, ↓reduceIte]
      have hpos : ∑ x ∈ Finset.Icc 0 M \ Finset.Icc 0 A,
          (if (Fin.snoc p x : Fin (j.1 + 1) → ℕ) ∈ S_A then (0 : ℝ)
           else prefixProdB vs.length y j p) ≤
          ((M : ℝ) - A) * prefixProdB vs.length y j p := by
        have hle : ∑ x ∈ Finset.Icc 0 M \ Finset.Icc 0 A,
            (if (Fin.snoc p x : Fin (j.1 + 1) → ℕ) ∈ S_A then (0 : ℝ)
             else prefixProdB vs.length y j p) ≤
            ∑ _x ∈ Finset.Icc 0 M \ Finset.Icc 0 A, prefixProdB vs.length y j p := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs <;> [exact prefixProdB_nonneg hy0 j p; exact le_rfl]
        rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub_A, Nat.card_Icc, Nat.card_Icc,
          Nat.sub_zero, Nat.sub_zero, nsmul_eq_mul] at hle
        have hcard : (((M + 1) - (A + 1) : ℕ) : ℝ) = (M : ℝ) - A := by
          have : A + 1 ≤ M + 1 := Nat.add_le_add_right hAM 1
          rw [Nat.cast_sub this]
          push_cast; ring
        rwa [hcard] at hle
      linarith
    · simp only [hpA, ↓reduceIte]
      have hle : ∑ x ∈ Finset.Icc 0 M,
          (if (Fin.snoc p x : Fin (j.1 + 1) → ℕ) ∈ S_A then (0 : ℝ)
           else prefixProdB vs.length y j p) ≤
          ∑ _x ∈ Finset.Icc 0 M, prefixProdB vs.length y j p := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs <;> [exact prefixProdB_nonneg hy0 j p; exact le_rfl]
      rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul] at hle
      simpa using hle
  have h1 := Finset.sum_le_sum hinner_eq
  have hP_sub : P_A ⊆ P_M := fun p hp ↦ by
    rw [Fintype.mem_piFinset] at hp ⊢
    exact fun i ↦ Finset.Icc_subset_Icc_right hAM (hp i)
  have hsplit_P := (Finset.sum_sdiff (s₁ := P_A) (s₂ := P_M) (f := fun p ↦
    if p ∈ P_A then ((M : ℝ) - A) * prefixProdB vs.length y j p
    else ((M : ℝ) + 1) * prefixProdB vs.length y j p) hP_sub).symm
  have hpartA : ∑ p ∈ P_A, (if p ∈ P_A then ((M : ℝ) - A) * prefixProdB vs.length y j p
      else ((M : ℝ) + 1) * prefixProdB vs.length y j p) =
      ((M : ℝ) - A) * ∑ p ∈ P_A, prefixProdB vs.length y j p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ by simp only [hp, ↓reduceIte]
  have hpartB : ∑ p ∈ P_M \ P_A, (if p ∈ P_A then ((M : ℝ) - A) * prefixProdB vs.length y j p
      else ((M : ℝ) + 1) * prefixProdB vs.length y j p) =
      ((M : ℝ) + 1) * ∑ p ∈ P_M \ P_A, prefixProdB vs.length y j p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ by simp only [(Finset.mem_sdiff.mp hp).2, ↓reduceIte]
  have hsum_PA_le : ∑ p ∈ P_A, prefixProdB vs.length y j p ≤ 1 := by
    rw [← sum_prefixProdB_eq_one hβ hy j]
    exact Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun p _ _ ↦ prefixProdB_nonneg hy0 j p
  have hsum_PB_le := sum_prefixProdB_sdiff_le hα0 hα1 hβ hy j
  have hMA0 : (0 : ℝ) ≤ (M : ℝ) - A := by
    have : (A : ℝ) ≤ M := by exact_mod_cast hAM
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hboundA : ((M : ℝ) - A) * ∑ p ∈ P_A, prefixProdB vs.length y j p ≤ (M : ℝ) - A := by
    simpa using mul_le_mul_of_nonneg_left hsum_PA_le hMA0
  have hboundB : ((M : ℝ) + 1) * ∑ p ∈ P_M \ P_A, prefixProdB vs.length y j p ≤
      (j.1 : ℝ) * ((M : ℝ) - A) := by
    calc
      ((M : ℝ) + 1) * ∑ p ∈ P_M \ P_A, prefixProdB vs.length y j p
          ≤ ((M : ℝ) + 1) * ((j.1 : ℝ) * (((M : ℝ) - A) / ((M : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsum_PB_le hMpos.le
      _ = (j.1 : ℝ) * ((M : ℝ) - A) := by field_simp [hMpos.ne']
  rw [hsplit_P, hpartA, hpartB] at h1
  linarith

/-- Suffix marginal product summed over `S ^ (d - k)` extending a length-`k` prefix `p`. -/
noncomputable def sufProd (d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (k : ℕ) (S : Finset ℕ) (p : Fin k → ℕ) : ℝ :=
  ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - k) ↦ S),
    ∏ r : Fin (d - k),
      y ⟨k + r.1, by omega⟩
        fun i : Fin (k + r.1 + 1) ↦
          if h : i.1 < k then p ⟨i.1, h⟩
          else suf ⟨i.1 - k, by omega⟩

lemma sufProd_eq_one_of_ge {d : ℕ} (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    {k : ℕ} (hk : d ≤ k) (S : Finset ℕ) (p : Fin k → ℕ) :
    sufProd d y k S p = 1 := by
  have hcard : (Fintype.piFinset (fun _ : Fin (d - k) ↦ S)).card = 1 := by
    rw [Fintype.card_piFinset, Finset.prod_eq_one]
    intro i _
    exact absurd i.2 (by omega)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (by rw [hcard]; exact zero_lt_one)
  have huniq : ∀ g : Fin (d - k) → ℕ, g = f := fun g ↦ funext fun i ↦ absurd i.2 (by omega)
  have hsingle : Fintype.piFinset (fun _ : Fin (d - k) ↦ S) = {f} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hf, fun g _ ↦ huniq g⟩
  rw [sufProd, hsingle, Finset.sum_singleton, Finset.prod_eq_one]
  intro r _
  exact absurd r.2 (by omega)

private lemma apply_eq_of_index_eq {d : ℕ}
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a = b)
    (f : Fin (a + 1) → ℕ) (g : Fin (b + 1) → ℕ)
    (hfg : ∀ (i : ℕ) (hia : i < a + 1) (hib : i < b + 1), f ⟨i, hia⟩ = g ⟨i, hib⟩) :
    y ⟨a, ha⟩ f = y ⟨b, hb⟩ g := by
  subst hab
  congr 1
  funext i
  exact hfg i.1 i.2 i.2

private lemma sufProd_zero_eq_recursionNum {M N d : ℕ}
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) :
    sufProd d y 0 (allowedRange M N n) finZeroElim = recursionNum M N d y n := by
  rw [sufProd, recursionNum_def]
  refine Finset.sum_bij (fun suf _ r ↦ suf ⟨r.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro suf hsuf
    rw [Fintype.mem_piFinset] at hsuf ⊢
    exact fun r ↦ hsuf ⟨r.1, by omega⟩
  · intro a₁ _ a₂ _ h
    ext i
    have hi : i.1 < d := by omega
    exact congrFun h ⟨i.1, hi⟩
  · intro ns hns
    refine ⟨fun i ↦ ns ⟨i.1, by omega⟩, ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hns ⊢
      exact fun i ↦ hns ⟨i.1, by omega⟩
    · ext r; rfl
  · intro suf _
    refine Finset.prod_bij (fun r _ ↦ ⟨r.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro r _; exact ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro r _
      have hr2 := r.2
      refine apply_eq_of_index_eq y (by omega) (by omega)
          (by omega) _ _ fun i h1 h2 ↦ ?_
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]

lemma sufProd_succ_eq_suffixSumA {M N d : ℕ}
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) (j : Fin d)
    (tup : Fin (j.1 + 1) → ℕ) :
    sufProd d y (j.1 + 1) (allowedRange M N n) tup = suffixSumA M N d y n j tup := by
  rw [sufProd, suffixSumA_def]

private lemma sufProd_succ {d : ℕ} (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    {k : ℕ} (hk : k < d) (S : Finset ℕ) (p : Fin k → ℕ) :
    sufProd d y k S p =
      ∑ x ∈ S, y ⟨k, hk⟩ (Fin.snoc p x) * sufProd d y (k + 1) S (Fin.snoc p x) := by
  let toFun : (ℕ × (Fin (d - (k + 1)) → ℕ)) → (Fin (d - k) → ℕ) := fun q i ↦
    if h : i.1 = 0 then q.1 else q.2 ⟨i.1 - 1, by omega⟩
  let invFun : (Fin (d - k) → ℕ) → (ℕ × (Fin (d - (k + 1)) → ℕ)) := fun suf ↦
    (suf ⟨0, by omega⟩, fun r ↦ suf ⟨r.1 + 1, by omega⟩)
  rw [sufProd]
  calc
    (∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - k) ↦ S),
        ∏ r : Fin (d - k), y ⟨k + r.1, by omega⟩
          (fun i : Fin (k + r.1 + 1) ↦
            if h : i.1 < k then p ⟨i.1, h⟩ else suf ⟨i.1 - k, by omega⟩))
        = ∑ q ∈ S ×ˢ Fintype.piFinset (fun _ : Fin (d - (k + 1)) ↦ S),
            y ⟨k, hk⟩ (Fin.snoc p q.1) *
              ∏ r : Fin (d - (k + 1)), y ⟨(k + 1) + r.1, by omega⟩
                (fun i : Fin ((k + 1) + r.1 + 1) ↦
                  if h : i.1 < k + 1 then (Fin.snoc p q.1 : Fin (k + 1) → ℕ) ⟨i.1, h⟩
                  else q.2 ⟨i.1 - (k + 1), by omega⟩) := by
          symm
          refine Finset.sum_bij' (fun q _ ↦ toFun q) (fun suf _ ↦ invFun suf) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨x, suf⟩ hq
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
            intro i; dsimp only [toFun]; split_ifs with h
            · exact hq.1
            · exact hq.2 ⟨i.1 - 1, by omega⟩
          · intro suf hsuf
            simp only [Fintype.mem_piFinset, Finset.mem_product] at hsuf ⊢
            exact ⟨hsuf _, fun r ↦ hsuf _⟩
          · rintro ⟨x, suf⟩ _
            ext
            · simp [invFun, toFun]
            · simp [invFun, toFun]
          · intro suf _
            ext i
            dsimp only [toFun, invFun]; split_ifs with h
            · exact congrArg suf (Fin.ext h.symm)
            · exact congrArg suf (Fin.ext (by dsimp only; omega))
          · rintro ⟨x, suf⟩ _
            let f : Fin (d - k) → ℝ := fun r ↦
              y ⟨k + r.1, by omega⟩ (fun i : Fin (k + r.1 + 1) ↦
                if h : i.1 < k then p ⟨i.1, h⟩ else (toFun (x, suf)) ⟨i.1 - k, by omega⟩)
            have hprod_split : (∏ r : Fin (d - k), f r) =
                f ⟨0, by omega⟩ *
                  ∏ r : Fin (d - (k + 1)), f ⟨r.1 + 1, by omega⟩ := by
              rw [show (∏ r : Fin (d - k), f r) =
                  ∏ r : Fin ((d - (k + 1)) + 1), f ⟨r.1, by omega⟩ from
                Finset.prod_bij (fun r _ ↦ ⟨r.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun _ _ ↦ rfl)]
              rw [Fin.prod_univ_succ]
              rfl
            rw [hprod_split]
            congr 1
            · refine apply_eq_of_index_eq y hk (by omega) rfl _ _ fun i h1 h2 ↦ ?_
              dsimp only
              split_ifs with hik
              · have hi : (⟨i, h2⟩ : Fin (k + 1)) = Fin.castSucc ⟨i, hik⟩ := Fin.ext rfl
                rw [hi, Fin.snoc_castSucc]
              · have hik_eq : i = k := by omega
                subst hik_eq
                simp only [toFun, tsub_self, ↓reduceDIte]
                have hi : (⟨i, h2⟩ : Fin (i + 1)) = Fin.last i := Fin.ext rfl
                rw [hi, Fin.snoc_last]
            · refine Finset.prod_congr rfl fun r _ ↦ ?_
              have hr2 := r.2
              refine apply_eq_of_index_eq y (by omega) (by dsimp only; omega)
                  (by dsimp only; omega) _ _ fun i h1 h2 ↦ ?_
              dsimp only
              split_ifs with hlt1 hlt2
              · have hi : (⟨i, hlt1⟩ : Fin (k + 1)) = Fin.castSucc ⟨i, hlt2⟩ := Fin.ext rfl
                rw [hi, Fin.snoc_castSucc]
              · have hik_eq : i = k := by omega
                subst hik_eq
                simp only [toFun, tsub_self, ↓reduceDIte]
                have hi : (⟨i, hlt1⟩ : Fin (i + 1)) = Fin.last i := Fin.ext rfl
                rw [hi, Fin.snoc_last]
              · exfalso; omega
              · dsimp only [toFun]
                have hnz : i - k ≠ 0 := by omega
                simp only [hnz, ↓reduceDIte]
                exact congrArg suf (Fin.ext (by dsimp only; omega))
    _ = ∑ x ∈ S, y ⟨k, hk⟩ (Fin.snoc p x) * sufProd d y (k + 1) S (Fin.snoc p x) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only
          rw [← Finset.mul_sum, sufProd]

lemma sufProd_Icc_eq_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) :
    ∀ (m k : ℕ) (p : Fin k → ℕ), vs.length - k = m →
      IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs k p) →
      sufProd vs.length y k (Finset.Icc 0 (allowedUpper α N)) p = 1
  | 0, k, p, hm, _ => sufProd_eq_one_of_ge y (by omega) _ p
  | m + 1, k, p, hm, hp => by
    let M := allowedUpper α N
    have hk : k < vs.length := by omega
    rw [sufProd_succ y hk]
    have hstep : ∀ x ∈ Finset.Icc 0 M,
        y ⟨k, hk⟩ (Fin.snoc p x) *
          sufProd vs.length y (k + 1) (Finset.Icc 0 M) (Fin.snoc p x) =
        y ⟨k, hk⟩ (Fin.snoc p x) := by
      intro x _
      by_cases hx : IsFeasibleAssign G U M N (takePrefixAssign β vs (k + 1) (Fin.snoc p x))
      · rw [sufProd_Icc_eq_one hnd hvsβ hy m (k + 1) (Fin.snoc p x) (by omega) hx, mul_one]
      · have h0 := feasibleMarginalDist_eq_zero_of_not_feasible hy ⟨k, hk⟩ (Fin.snoc p x) hx
        rw [h0, zero_mul]
    rw [Finset.sum_congr rfl hstep]
    exact feasibleProbDist_sum_eq_one (feasibleMarginalDist_probDist hy ⟨k, hk⟩ p hp)

lemma sufProd_eq_zero_of_not_feasible {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) {k : ℕ} (hk : k < vs.length)
    (S : Finset ℕ) {p : Fin k → ℕ}
    (hp : ¬ IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs k p)) :
    sufProd vs.length y k S p = 0 := by
  rw [sufProd_succ y hk]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hnot : ¬ IsFeasibleAssign G U (allowedUpper α N) N
      (takePrefixAssign β vs (k + 1) (Fin.snoc p x)) := fun hc ↦ hp (by
    rw [takePrefixAssign_succ β vs hk p x] at hc
    have hnone : takePrefixAssign β vs k p vs[k] = none := by
      rw [takePrefixAssign_apply_mem_ge β vs hnd hk]
      exact hvsβ vs[k] (List.getElem_mem hk)
    exact isFeasibleAssign_update_rev hnone hc)
  rw [feasibleMarginalDist_eq_zero_of_not_feasible hy ⟨k, hk⟩ (Fin.snoc p x) hnot, zero_mul]

private lemma feasibleProbDist_last_le {α : ℝ} {N : ℕ} {w : ℕ → ℝ}
    (hw : IsFeasibleProbDist α N w) :
    w (allowedUpper α N) ≤ 1 / ((allowedUpper α N : ℝ) + 1) := by
  let M := allowedUpper α N
  have hle : ∑ _k ∈ Finset.Icc 0 M, w M ≤ ∑ k ∈ Finset.Icc 0 M, w k :=
    Finset.sum_le_sum fun k hk ↦
      feasibleProbDist_antitone hw (Finset.mem_Icc.mp hk).2 le_rfl
  rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
    feasibleProbDist_sum_eq_one hw] at hle
  push_cast at hle
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma sufProd_Icc_pred_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (hM : 1 ≤ allowedUpper α N) :
    ∀ (m k : ℕ) (p : Fin k → ℕ), vs.length - k = m →
      IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs k p) →
      1 - (m : ℝ) / ((allowedUpper α N : ℝ) + 1) ≤
        sufProd vs.length y k (Finset.Icc 0 (allowedUpper α N - 1)) p
  | 0, k, p, hm, _ => by
    rw [sufProd_eq_one_of_ge y (by omega) _ p]
    simp
  | m + 1, k, p, hm, hp => by
    let M := allowedUpper α N
    have hk : k < vs.length := by omega
    have hy0 := feasibleMarginalDist_nonneg hy
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [sufProd_succ y hk]
    have hw := feasibleMarginalDist_probDist hy ⟨k, hk⟩ p hp
    have hstep : ∀ x ∈ Finset.Icc 0 (M - 1),
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * y ⟨k, hk⟩ (Fin.snoc p x) ≤
          y ⟨k, hk⟩ (Fin.snoc p x) *
            sufProd vs.length y (k + 1) (Finset.Icc 0 (M - 1)) (Fin.snoc p x) := by
      intro x _
      by_cases hx : IsFeasibleAssign G U M N (takePrefixAssign β vs (k + 1) (Fin.snoc p x))
      · have hih := sufProd_Icc_pred_ge hy hM m (k + 1) (Fin.snoc p x) (by omega) hx
        rw [mul_comm (1 - (m : ℝ) / ((M : ℝ) + 1)) _]
        exact mul_le_mul_of_nonneg_left hih (hy0 ⟨k, hk⟩ _)
      · have h0 := feasibleMarginalDist_eq_zero_of_not_feasible hy ⟨k, hk⟩ (Fin.snoc p x) hx
        simp [h0]
    have hsum_step := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum] at hsum_step
    have hIcc_split : Finset.Icc 0 M = insert M (Finset.Icc 0 (M - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hM_notin : M ∉ Finset.Icc 0 (M - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hsum_pred :
        ∑ x ∈ Finset.Icc 0 (M - 1), y ⟨k, hk⟩ (Fin.snoc p x) = 1 - y ⟨k, hk⟩ (Fin.snoc p M) := by
      have h1 := feasibleProbDist_sum_eq_one hw
      rw [hIcc_split, Finset.sum_insert hM_notin] at h1
      linarith
    have hlast_le : y ⟨k, hk⟩ (Fin.snoc p M) ≤ 1 / ((M : ℝ) + 1) :=
      feasibleProbDist_last_le hw
    have hsum_pred_ge :
        1 - 1 / ((M : ℝ) + 1) ≤ ∑ x ∈ Finset.Icc 0 (M - 1), y ⟨k, hk⟩ (Fin.snoc p x) := by
      linarith [hsum_pred, hlast_le]
    rcases le_total 0 (1 - (m : ℝ) / ((M : ℝ) + 1)) with hm1_nn | hm1_neg
    · have hmul : (1 - (m : ℝ) / ((M : ℝ) + 1)) * (1 - 1 / ((M : ℝ) + 1)) ≤
          (1 - (m : ℝ) / ((M : ℝ) + 1)) * ∑ x ∈ Finset.Icc 0 (M - 1), y ⟨k, hk⟩ (Fin.snoc p x) :=
        mul_le_mul_of_nonneg_left hsum_pred_ge hm1_nn
      have hquad : 1 - ((m + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) ≤
          (1 - (m : ℝ) / ((M : ℝ) + 1)) * (1 - 1 / ((M : ℝ) + 1)) := by
        push_cast
        have hsq : 0 ≤ (m : ℝ) / ((M : ℝ) + 1) ^ 2 := by positivity
        field_simp [hMpos.ne']
        nlinarith [Nat.cast_nonneg (α := ℝ) m, hMpos]
      exact le_trans hquad (le_trans hmul hsum_step)
    · have hsuf_nn : 0 ≤ ∑ x ∈ Finset.Icc 0 (M - 1),
          y ⟨k, hk⟩ (Fin.snoc p x) *
            sufProd vs.length y (k + 1) (Finset.Icc 0 (M - 1)) (Fin.snoc p x) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (hy0 ⟨k, hk⟩ _) (by
          rw [sufProd]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hy0 _ _)
      have hm_ge : (M : ℝ) + 1 ≤ m := by
        rw [sub_nonpos, one_le_div hMpos] at hm1_neg
        exact hm1_neg
      have hnonpos : 1 - ((m + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) ≤ 0 := by
        push_cast
        rw [sub_nonpos, one_le_div hMpos]
        linarith
      exact le_trans hnonpos hsuf_nn

lemma prod_sum_Icc_pred_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (hM : 1 ≤ allowedUpper α N) :
    ∀ (k : ℕ) (hk : k ≤ vs.length),
      1 - (k : ℝ) / ((allowedUpper α N : ℝ) + 1) ≤
        ∑ ns ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (allowedUpper α N - 1)),
          ∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            fun i ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩
  | 0, _ => by simp
  | k + 1, hk => by
    let M := allowedUpper α N
    have hk' : k < vs.length := Nat.lt_of_succ_le hk
    have hy0 := feasibleMarginalDist_nonneg hy
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [piFinset_snoc_sum k (Finset.Icc 0 (M - 1))]
    have hstep : ∀ p ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (M - 1)),
        (1 - 1 / ((M : ℝ) + 1)) *
          (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
            fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) ≤
        ∑ x ∈ Finset.Icc 0 (M - 1),
          ∏ j : Fin (k + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            fun i ↦ (Fin.snoc p x : Fin (k + 1) → ℕ)
              ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
      intro p _
      by_cases hp : IsFeasibleAssign G U M N (takePrefixAssign β vs k p)
      · have hw := feasibleMarginalDist_probDist hy ⟨k, hk'⟩ p hp
        have hIcc_split : Finset.Icc 0 M = insert M (Finset.Icc 0 (M - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hM_notin : M ∉ Finset.Icc 0 (M - 1) := by
          simp only [Finset.mem_Icc]; omega
        have hsum_pred :
            ∑ x ∈ Finset.Icc 0 (M - 1), y ⟨k, hk'⟩ (Fin.snoc p x) =
              1 - y ⟨k, hk'⟩ (Fin.snoc p M) := by
          have h1 := feasibleProbDist_sum_eq_one hw
          rw [hIcc_split, Finset.sum_insert hM_notin] at h1
          linarith
        have hsum_ge : 1 - 1 / ((M : ℝ) + 1) ≤
            ∑ x ∈ Finset.Icc 0 (M - 1), y ⟨k, hk'⟩ (Fin.snoc p x) := by
          linarith [hsum_pred, feasibleProbDist_last_le hw]
        have hprod_nn : 0 ≤ ∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
            fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ :=
          Finset.prod_nonneg fun j _ ↦ hy0 _ _
        calc
          (1 - 1 / ((M : ℝ) + 1)) *
              (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
                fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩)
              ≤ (∑ x ∈ Finset.Icc 0 (M - 1), y ⟨k, hk'⟩ (Fin.snoc p x)) *
                  (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
                    fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) :=
                mul_le_mul_of_nonneg_right hsum_ge hprod_nn
          _ = ∑ x ∈ Finset.Icc 0 (M - 1),
                ∏ j : Fin (k + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
                  fun i ↦ (Fin.snoc p x : Fin (k + 1) → ℕ)
                    ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [mul_comm]
                exact (prod_prefix_snoc_factor y k hk' hk p x).symm
      · cases k with
        | zero =>
          simp only [takePrefixAssign_zero] at hp
          exact absurd hβ hp
        | succ r =>
          have h0_factor : y ⟨r, Nat.lt_trans (Nat.lt_succ_self r) hk'⟩
              (fun i : Fin (r + 1) ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) = 0 := by
            refine feasibleMarginalDist_eq_zero_of_not_feasible hy
              ⟨r, Nat.lt_trans (Nat.lt_succ_self r) hk'⟩ _ ?_
            simpa using hp
          have hprod0 : (∏ j : Fin (r + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
              fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (Fin.last r)) h0_factor
          have hsum_nn : 0 ≤ ∑ x ∈ Finset.Icc 0 (M - 1),
              ∏ j : Fin (r + 1 + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
                fun i ↦ (Fin.snoc p x : Fin (r + 1 + 1) → ℕ)
                  ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ :=
            Finset.sum_nonneg fun x _ ↦ Finset.prod_nonneg fun j _ ↦ hy0 _ _
          simpa [hprod0] using hsum_nn
    have hih := prod_sum_Icc_pred_ge hβ hy hM k hk'.le
    have h1_nn : 0 ≤ 1 - 1 / ((M : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
      rw [sub_nonneg, div_le_one hMpos]
      exact this
    have hmul := mul_le_mul_of_nonneg_left hih h1_nn
    rw [Finset.mul_sum] at hmul
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) ≤
        (1 - 1 / ((M : ℝ) + 1)) * (1 - (k : ℝ) / ((M : ℝ) + 1)) := by
      push_cast
      have hsq : 0 ≤ (k : ℝ) / ((M : ℝ) + 1) ^ 2 := by positivity
      field_simp [hMpos.ne']
      nlinarith [Nat.cast_nonneg (α := ℝ) k, hMpos]
    exact le_trans hquad (le_trans hmul (Finset.sum_le_sum hstep))

lemma sum_prefixProdB_Icc_sdiff_pred_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (hM : 1 ≤ allowedUpper α N)
    (j : Fin vs.length) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 (allowedUpper α N)) \
        Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 (allowedUpper α N - 1)),
      prefixProdB vs.length y j p ≤
      (j.1 : ℝ) / ((allowedUpper α N : ℝ) + 1) := by
  let M := allowedUpper α N
  let P_M := Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 M)
  let P_pred := Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 (M - 1))
  have hsub : P_pred ⊆ P_M := fun p hp ↦ by
    rw [Fintype.mem_piFinset] at hp ⊢
    exact fun i ↦ Finset.Icc_subset_Icc_right (Nat.sub_le M 1) (hp i)
  have hsplit := Finset.sum_sdiff (f := prefixProdB vs.length y j) hsub
  change (∑ p ∈ P_M \ P_pred, prefixProdB vs.length y j p) +
      ∑ p ∈ P_pred, prefixProdB vs.length y j p =
    ∑ p ∈ P_M, prefixProdB vs.length y j p at hsplit
  rw [sum_prefixProdB_eq_one hβ hy j] at hsplit
  have hge := prod_sum_Icc_pred_ge hβ hy hM j.1 j.2.le
  simp_rw [prefixProdB_def] at hsplit ⊢
  linarith

lemma sum_fin_succ_cast (d : ℕ) :
    ∑ j : Fin d, ((j.1 : ℝ) + 1) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_fin_cast (d : ℕ) :
    ∑ j : Fin d, (j.1 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

end MassAndSuffixHelpers

/-! ### 2. Structural Finite-$N$ Bounds on `gradL1Norm` -/

section SharpGradBounds

/-- When `2 * ⌊(1 - α) N⌋ ≤ N` and `b ≤ ⌊(1 - α) N⌋`, every `S_m` equals `[0, M]` and hence
`gradL1Norm M N b d y n = 0` identically. -/
theorem gradL1Norm_eq_zero_of_two_mul_le {α : ℝ} {N b d : ℕ}
    (hb : b ≤ allowedUpper α N) (h2M : 2 * allowedUpper α N ≤ N)
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) {n : ℕ} (hn : n ≤ allowedUpper α N) :
    gradL1Norm (allowedUpper α N) N b d y n = 0 := by
  let M := allowedUpper α N
  have hrange_eq : ∀ m ≤ M, allowedRange M N m = Finset.Icc 0 M := fun m hm ↦ by
    ext k; simp only [mem_allowedRange_iff, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  have hU_eq : ∀ m ≤ M, recursionNum M N d y m = recursionNum M N d y 0 := fun m hm ↦ by
    simp only [recursionNum_def, hrange_eq m hm, hrange_eq 0 (Nat.zero_le M)]
  have hdU_eq : ∀ (m : ℕ) (hm : m ≤ M) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ),
      partialDerivU M N d y m j tup = partialDerivU M N d y 0 j tup := fun m hm j tup ↦ by
    simp only [partialDerivU_def, hrange_eq m hm, hrange_eq 0 (Nat.zero_le M), suffixSumA_def]
  have hmin : min M (N - b) = M := min_eq_left (by omega)
  have hL_eq : recursionDenom M N b d y = ((M : ℝ) + 1) * recursionNum M N d y 0 := by
    rw [recursionDenom_def, hmin]
    have hsum : ∑ m ∈ Finset.Icc 0 M, recursionNum M N d y m =
        ∑ _m ∈ Finset.Icc 0 M, recursionNum M N d y 0 :=
      Finset.sum_congr rfl fun m hm ↦ hU_eq m (Finset.mem_Icc.mp hm).2
    rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    push_cast; ring
  have hdL_eq : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ),
      partialDerivL M N b d y j tup = ((M : ℝ) + 1) * partialDerivU M N d y 0 j tup := by
    intro j tup
    rw [partialDerivL_def, hmin]
    have hsum : ∑ m ∈ Finset.Icc 0 M, partialDerivU M N d y m j tup =
        ∑ _m ∈ Finset.Icc 0 M, partialDerivU M N d y 0 j tup :=
      Finset.sum_congr rfl fun m hm ↦ hdU_eq m (Finset.mem_Icc.mp hm).2 j tup
    rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    push_cast; ring
  rw [gradL1Norm_def]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun tup _ ↦ ?_
  rw [partialDerivF_def, hL_eq, hU_eq n hn, hdU_eq n hn, hdL_eq j tup]
  have hnum : ((M : ℝ) + 1) * recursionNum M N d y 0 * partialDerivU M N d y 0 j tup -
      recursionNum M N d y 0 * (((M : ℝ) + 1) * partialDerivU M N d y 0 j tup) = 0 := by ring
  rw [hnum, zero_div, abs_zero]

lemma allowedUpper_add_alphaFloor_of_ne {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {N : ℕ} (hint : α * (N : ℝ) ≠ (alphaFloor α N : ℝ)) :
    alphaFloor α N + allowedUpper α N = N - 1 := by
  let A := alphaFloor α N
  have hA_le : (A : ℝ) ≤ α * (N : ℝ) := by
    dsimp [A]
    rw [alphaFloor_def]
    exact Nat.floor_le (by positivity)
  have hA_lt : (A : ℝ) < α * (N : ℝ) := lt_of_le_of_ne hA_le (Ne.symm hint)
  have hA_lt1 : α * (N : ℝ) < (A : ℝ) + 1 := lt_alphaFloor_add_one α N
  have hAN : A + 1 ≤ N := by
    have h1 : α * (N : ℝ) ≤ N := by nlinarith [Nat.cast_nonneg (α := ℝ) N, hα1]
    have h2 : (A : ℝ) < (N : ℝ) := lt_of_lt_of_le hA_lt h1
    exact_mod_cast (by exact_mod_cast h2 : A < N)
  have hM_eq : allowedUpper α N = N - A - 1 := by
    rw [allowedUpper_def, Nat.floor_eq_iff (mul_nonneg (by linarith) (Nat.cast_nonneg N))]
    rw [Nat.cast_sub (by omega : 1 ≤ N - A), Nat.cast_sub (by omega : A ≤ N)]
    push_cast
    constructor <;> linarith
  omega

private lemma recursionDenom_ge_Lmin {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) (h2M : N + 2 ≤ 2 * allowedUpper α N)
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) :
    ((if α * (N : ℝ) = (alphaFloor α N : ℝ)
        then alphaFloor α N + 1 else alphaFloor α N + 2 : ℕ) : ℝ) ≤
      recursionDenom (allowedUpper α N) N b vs.length y := by
  let A := alphaFloor α N
  let M := allowedUpper α N
  split_ifs with hint
  · simpa [A, Nat.cast_add, Nat.cast_one] using
      recursionDenom_ge_alphaFloor_add_one hα0 hα1 hb hβ hy
  · have hAM_eq := allowedUpper_add_alphaFloor_of_ne hα0 hα1 hint
    change A + M = N - 1 at hAM_eq
    have hA1_min : A + 1 ≤ min M (N - b) := le_min (by omega) (by omega)
    have hsub : Finset.Icc 0 (A + 1) ⊆ Finset.Icc 0 (min M (N - b)) :=
      Finset.Icc_subset_Icc_right hA1_min
    have hnum_one : ∀ m ∈ Finset.Icc 0 (A + 1), recursionNum M N vs.length y m = 1 := by
      intro m hm
      have hm_le : m ≤ A + 1 := (Finset.mem_Icc.mp hm).2
      have hrange : allowedRange M N m = Finset.Icc 0 M := by
        ext k; simp only [mem_allowedRange_iff, Finset.mem_Icc, Nat.zero_le, true_and]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
      rw [recursionNum_def, hrange]
      exact feasibleMarginalDist_prod_sum_eq_one_prefix hβ hy vs.length le_rfl
    rw [recursionDenom_def]
    calc
      ((A + 2 : ℕ) : ℝ) = ∑ _m ∈ Finset.Icc 0 (A + 1), (1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one]
      _ = ∑ m ∈ Finset.Icc 0 (A + 1), recursionNum M N vs.length y m :=
            Finset.sum_congr rfl fun m hm ↦ (hnum_one m hm).symm
      _ ≤ ∑ m ∈ Finset.Icc 0 (min M (N - b)), recursionNum M N vs.length y m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
              recursionNum_nonneg (feasibleMarginalDist_nonneg hy) m

/-- Sharp finite-$N$ gradient bound in the regime `N + 2 ≤ 2 * ⌊(1 - α) N⌋`. -/
theorem gradL1Norm_le_of_add_two_le_two_mul {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) (h2M : N + 2 ≤ 2 * allowedUpper α N)
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    (hy_inv : IsPrefixAlphaInvariant α N y)
    {n : ℕ} (hn : n ≤ allowedUpper α N) :
    let A := alphaFloor α N
    let M := allowedUpper α N
    let Lmin : ℕ := if α * (N : ℝ) = (A : ℝ) then A + 1 else A + 2
    gradL1Norm M N b vs.length y n ≤
      ((((A : ℝ) + (M : ℝ) + 2) * ((M : ℝ) - (A : ℝ))) / (Lmin : ℝ) ^ 2) *
        ((vs.length : ℝ) * ((vs.length : ℝ) + 1) / 2) := by
  intro A M Lmin
  let d := vs.length
  have hy0 := feasibleMarginalDist_nonneg hy
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
  have hL_ge : (Lmin : ℝ) ≤ recursionDenom M N b d y :=
    recursionDenom_ge_Lmin hα0 hα1 hb h2M hβ hy
  have hLmin_pos : (0 : ℝ) < (Lmin : ℝ) := by
    dsimp only [Lmin]
    split_ifs <;> positivity
  have hL_pos : 0 < recursionDenom M N b d y := lt_of_lt_of_le hLmin_pos hL_ge
  have hL2 : (Lmin : ℝ) ^ 2 ≤ (recursionDenom M N b d y) ^ 2 :=
    pow_le_pow_left₀ hLmin_pos.le hL_ge 2
  have hMA0 : (0 : ℝ) ≤ (M : ℝ) - A := by
    have : (A : ℝ) ≤ M := by exact_mod_cast hAM
    linarith
  have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have htight_j : ∀ j : Fin d,
      ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A),
        |partialDerivF M N b d y n j tup| ≤
      ((A : ℝ) + 1) * ((M : ℝ) - A) / (Lmin : ℝ) ^ 2 * ((j.1 : ℝ) + 1) := by
    intro j
    let S_A := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A)
    have hSA_sub : ∀ {k : ℕ}, k ≤ M →
        S_A ⊆ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N k) := by
      intro k hk mp hmp
      rw [Fintype.mem_piFinset] at hmp ⊢
      exact fun i ↦ Icc_alphaFloor_subset_allowedRange hα0 hα1 N k hk (hmp i)
    have hpt : ∀ tup ∈ S_A,
        |partialDerivF M N b d y n j tup| ≤
          (1 / ((A : ℝ) + 1) ^ j.1) * ((j.1 : ℝ) + 1) * ((M : ℝ) - A) / (Lmin : ℝ) ^ 2 := by
      intro tup htup_mem
      have htup : ∀ i, tup i ≤ A := fun i ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp htup_mem i)).2
      have htup_in_range : ∀ k ≤ M, ∀ i, tup i ∈ allowedRange M N k := fun k hk i ↦
        Icc_alphaFloor_subset_allowedRange hα0 hα1 N k hk
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, htup i⟩)
      have hdU_eq : partialDerivU M N d y n j tup =
          prefixProdB d y j (Fin.init tup) * suffixSumA M N d y n j tup := by
        rw [partialDerivU_def, ite_eq_left (htup_in_range n hn)]
      have hdL_eq : partialDerivL M N b d y j tup =
          ∑ m ∈ Finset.Icc 0 (min M (N - b)),
            prefixProdB d y j (Fin.init tup) * suffixSumA M N d y m j tup := by
        rw [partialDerivL_def]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2.trans (min_le_left _ _)
        rw [partialDerivU_def, ite_eq_left (htup_in_range m hmM)]
      have hdiff_eq :
          recursionDenom M N b d y * partialDerivU M N d y n j tup -
            recursionNum M N d y n * partialDerivL M N b d y j tup =
          prefixProdB d y j (Fin.init tup) *
            ∑ m ∈ Finset.Icc 0 (min M (N - b)),
              ((∑ mp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N m),
                  prefixProdB d y j (Fin.init mp) * y j mp * suffixSumA M N d y m j mp *
                    suffixSumA M N d y n j tup) -
                (∑ pp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n),
                  prefixProdB d y j (Fin.init pp) * y j pp * suffixSumA M N d y n j pp *
                    suffixSumA M N d y m j tup)) := by
        rw [hdU_eq, hdL_eq, recursionDenom_def, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        conv_lhs => arg 1; rw [recursionNum_eq_sum_prefixProdB_suffixSumA M N d y m j]
        conv_lhs => arg 2; rw [recursionNum_eq_sum_prefixProdB_suffixSumA M N d y n j]
        rw [Finset.sum_mul, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hcancel : ∀ m ∈ Finset.Icc 0 (min M (N - b)),
          |(∑ mp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N m),
              prefixProdB d y j (Fin.init mp) * y j mp * suffixSumA M N d y m j mp *
                suffixSumA M N d y n j tup) -
            (∑ pp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n),
              prefixProdB d y j (Fin.init pp) * y j pp * suffixSumA M N d y n j pp *
                suffixSumA M N d y m j tup)| ≤
          ((j.1 : ℝ) + 1) * (((M : ℝ) - A) / ((M : ℝ) + 1)) := by
        intro m hm
        let f₁ : (Fin (j.1 + 1) → ℕ) → ℝ := fun mp ↦
          prefixProdB d y j (Fin.init mp) * y j mp * suffixSumA M N d y m j mp *
            suffixSumA M N d y n j tup
        let f₂ : (Fin (j.1 + 1) → ℕ) → ℝ := fun pp ↦
          prefixProdB d y j (Fin.init pp) * y j pp * suffixSumA M N d y n j pp *
            suffixSumA M N d y m j tup
        have heq_on_A : ∑ mp ∈ S_A, f₁ mp = ∑ pp ∈ S_A, f₂ pp := by
          refine Finset.sum_congr rfl fun mp hmp ↦ ?_
          have hmp_le : ∀ i, mp i ≤ A := fun i ↦
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmp i)).2
          dsimp only [f₁, f₂]
          rw [suffixSumA_eq_of_le_alphaFloor M N d hy_inv m j hmp_le htup,
            suffixSumA_eq_of_le_alphaFloor M N d hy_inv n j htup hmp_le]
          ring
        have hs1 := (Finset.sum_sdiff (hSA_sub ((Finset.mem_Icc.mp hm).2.trans (min_le_left _ _)))
          (f := f₁)).symm
        have hs2 := (Finset.sum_sdiff (hSA_sub hn) (f := f₂)).symm
        rw [hs1, hs2, heq_on_A, add_sub_add_right_eq_sub]
        have hsdiff_le : ∀ {k : ℕ} (n₁ n₂ : ℕ),
            ∑ p ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N k) \ S_A,
              prefixProdB d y j (Fin.init p) * y j p * suffixSumA M N d y n₁ j p *
                suffixSumA M N d y n₂ j tup ≤
              ((j.1 : ℝ) + 1) * (((M : ℝ) - A) / ((M : ℝ) + 1)) := by
          intro k n₁ n₂
          have hterm_le : ∀ p ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N k) \ S_A,
              prefixProdB d y j (Fin.init p) * y j p * suffixSumA M N d y n₁ j p *
                suffixSumA M N d y n₂ j tup ≤
              ∏ r : Fin (j.1 + 1), y ⟨r.1, lt_of_lt_of_le r.2 j.2⟩
                fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 r.2⟩ := by
            intro p _
            have hA1 := suffixSumA_le_one hnd hvsβ hy n₁ j p
            have hA2 := suffixSumA_le_one hnd hvsβ hy n₂ j tup
            have hby : 0 ≤ prefixProdB d y j (Fin.init p) * y j p :=
              mul_nonneg (prefixProdB_nonneg hy0 j _) (hy0 j p)
            have hprod_eq : prefixProdB d y j (Fin.init p) * y j p =
                ∏ r : Fin (j.1 + 1), y ⟨r.1, lt_of_lt_of_le r.2 j.2⟩
                  fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 r.2⟩ := by
              rw [Fin.prod_univ_castSucc, prefixProdB_def]
              congr 1
            rw [← hprod_eq]
            calc
              prefixProdB d y j (Fin.init p) * y j p * suffixSumA M N d y n₁ j p *
                  suffixSumA M N d y n₂ j tup
                  ≤ prefixProdB d y j (Fin.init p) * y j p * 1 * 1 := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left hA1 hby) hA2
                      (suffixSumA_nonneg hy0 n₂ j tup) (mul_nonneg hby zero_le_one)
              _ = prefixProdB d y j (Fin.init p) * y j p := by ring
          have hS_sub : allowedRange M N k ⊆ Finset.Icc 0 M := fun x hx ↦
            Finset.mem_Icc.mpr ⟨Nat.zero_le _, (mem_allowedRange_iff.mp hx).1⟩
          have hprod_le := feasibleMarginalDist_prod_sum_sdiff_le hα0 hα1 hβ hy j.2 hS_sub
          push_cast at hprod_le
          exact le_trans (Finset.sum_le_sum hterm_le) hprod_le
        refine abs_le.mpr ⟨?_, ?_⟩
        · have h1 :
              0 ≤ ∑ mp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N m) \ S_A,
                f₁ mp :=
            Finset.sum_nonneg fun mp _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
              (prefixProdB_nonneg hy0 j _) (hy0 j mp)) (suffixSumA_nonneg hy0 m j mp))
              (suffixSumA_nonneg hy0 n j tup)
          have h2 := hsdiff_le (k := n) n m
          linarith
        · have h1 := hsdiff_le (k := m) m n
          have h2 :
              0 ≤ ∑ pp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n) \ S_A,
                f₂ pp :=
            Finset.sum_nonneg fun pp _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
              (prefixProdB_nonneg hy0 j _) (hy0 j pp)) (suffixSumA_nonneg hy0 n j pp))
              (suffixSumA_nonneg hy0 m j tup)
          linarith
      have hsum_abs :
          |recursionDenom M N b d y * partialDerivU M N d y n j tup -
              recursionNum M N d y n * partialDerivL M N b d y j tup| ≤
            (1 / ((A : ℝ) + 1) ^ j.1) * (((j.1 : ℝ) + 1) * ((M : ℝ) - A)) := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg (prefixProdB_nonneg hy0 j (Fin.init tup))]
        refine mul_le_mul (prefixProdB_le hα1 hnd hvsβ hy j (Fin.init tup)) ?_
          (abs_nonneg _) (by positivity)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun m hm ↦ hcancel m hm) ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
        have hcard : ((min M (N - b) + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (min_le_left _ _) 1
        have hdiff_nn : 0 ≤ ((j.1 : ℝ) + 1) * (((M : ℝ) - A) / ((M : ℝ) + 1)) := by positivity
        calc
          ((min M (N - b) + 1 : ℕ) : ℝ) * (((j.1 : ℝ) + 1) * (((M : ℝ) - A) / ((M : ℝ) + 1)))
              ≤ ((M : ℝ) + 1) * (((j.1 : ℝ) + 1) * (((M : ℝ) - A) / ((M : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right hcard hdiff_nn
          _ = ((j.1 : ℝ) + 1) * ((M : ℝ) - A) := by field_simp [hMpos.ne']
      rw [partialDerivF_def, abs_div, abs_of_pos (pow_pos hL_pos 2)]
      refine le_trans (div_le_div_of_nonneg_right hsum_abs (pow_nonneg hL_pos.le 2)) ?_
      refine le_trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hLmin_pos 2) hL2) ?_
      apply le_of_eq
      ring
    have hcard_SA : (S_A.card : ℝ) = ((A : ℝ) + 1) ^ (j.1 + 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc, Nat.sub_zero]
      push_cast; rfl
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard_SA]
    apply le_of_eq
    have hAne : ((A : ℝ) + 1) ^ j.1 ≠ 0 := (pow_pos hApos _).ne'
    rw [pow_succ']
    field_simp [hAne]
  have hloose_j : ∀ j : Fin d,
      ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M) \
          Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A),
        |partialDerivF M N b d y n j tup| ≤
      ((M : ℝ) + 1) * ((M : ℝ) - A) / (Lmin : ℝ) ^ 2 * ((j.1 : ℝ) + 1) := by
    intro j
    let S_M := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)
    let S_A := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A)
    have hpt : ∀ tup ∈ S_M \ S_A,
        |partialDerivF M N b d y n j tup| ≤
          (((M : ℝ) + 1) / (Lmin : ℝ) ^ 2) * prefixProdB d y j (Fin.init tup) := by
      intro tup _
      have hdU_le : partialDerivU M N d y n j tup ≤ prefixProdB d y j (Fin.init tup) := by
        rw [partialDerivU_def]
        split_ifs
        · exact mul_le_of_le_one_right (prefixProdB_nonneg hy0 j _)
            (suffixSumA_le_one hnd hvsβ hy n j tup)
        · exact prefixProdB_nonneg hy0 j _
      have hdL_le : partialDerivL M N b d y j tup ≤
          ((M : ℝ) + 1) * prefixProdB d y j (Fin.init tup) := by
        rw [partialDerivL_def]
        have hterm : ∀ m ∈ Finset.Icc 0 (min M (N - b)),
            partialDerivU M N d y m j tup ≤ prefixProdB d y j (Fin.init tup) := fun m _ ↦ by
          rw [partialDerivU_def]
          split_ifs
          · exact mul_le_of_le_one_right (prefixProdB_nonneg hy0 j _)
              (suffixSumA_le_one hnd hvsβ hy m j tup)
          · exact prefixProdB_nonneg hy0 j _
        refine le_trans (Finset.sum_le_sum hterm) ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
        have hcard : ((min M (N - b) + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (min_le_left _ _) 1
        exact mul_le_mul_of_nonneg_right hcard (prefixProdB_nonneg hy0 j _)
      have hdU_nn : 0 ≤ partialDerivU M N d y n j tup := by
        rw [partialDerivU_def]
        split_ifs
        · exact mul_nonneg (prefixProdB_nonneg hy0 j _) (suffixSumA_nonneg hy0 n j tup)
        · exact le_rfl
      have hdL_nn : 0 ≤ partialDerivL M N b d y j tup := by
        rw [partialDerivL_def]
        refine Finset.sum_nonneg fun m _ ↦ ?_
        rw [partialDerivU_def]
        split_ifs
        · exact mul_nonneg (prefixProdB_nonneg hy0 j _) (suffixSumA_nonneg hy0 m j tup)
        · exact le_rfl
      have hL_le := recursionDenom_le_allowedUpper_add_one (N := N) (b := b) hnd hvsβ hy
      have hU_le := recursionNum_le_one hnd hvsβ hy n
      have hU_nn := recursionNum_nonneg hy0 n (M := M) (N := N) (d := d)
      have hterm1 : recursionDenom M N b d y * partialDerivU M N d y n j tup ≤
          ((M : ℝ) + 1) * prefixProdB d y j (Fin.init tup) :=
        mul_le_mul hL_le hdU_le hdU_nn hMpos.le
      have hterm2 : recursionNum M N d y n * partialDerivL M N b d y j tup ≤
          ((M : ℝ) + 1) * prefixProdB d y j (Fin.init tup) := by
        calc
          recursionNum M N d y n * partialDerivL M N b d y j tup
              ≤ 1 * partialDerivL M N b d y j tup := mul_le_mul_of_nonneg_right hU_le hdL_nn
          _ = partialDerivL M N b d y j tup := one_mul _
          _ ≤ ((M : ℝ) + 1) * prefixProdB d y j (Fin.init tup) := hdL_le
      have hdiff_abs :
          |recursionDenom M N b d y * partialDerivU M N d y n j tup -
              recursionNum M N d y n * partialDerivL M N b d y j tup| ≤
            ((M : ℝ) + 1) * prefixProdB d y j (Fin.init tup) := by
        rw [abs_le]
        have hp1 : 0 ≤ recursionDenom M N b d y * partialDerivU M N d y n j tup :=
          mul_nonneg hL_pos.le hdU_nn
        have hp2 : 0 ≤ recursionNum M N d y n * partialDerivL M N b d y j tup :=
          mul_nonneg hU_nn hdL_nn
        constructor <;> linarith
      rw [partialDerivF_def, abs_div, abs_of_pos (pow_pos hL_pos 2)]
      refine le_trans (div_le_div_of_nonneg_right hdiff_abs (pow_nonneg hL_pos.le 2)) ?_
      refine le_trans (div_le_div_of_nonneg_left (mul_nonneg hMpos.le
        (prefixProdB_nonneg hy0 j _)) (pow_pos hLmin_pos 2) hL2) ?_
      apply le_of_eq; ring
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [← Finset.mul_sum]
    have houter := sum_prefixProdB_outer_sdiff_le hα0 hα1 hβ hy j
    have hmul := mul_le_mul_of_nonneg_left houter
      (by positivity : 0 ≤ ((M : ℝ) + 1) / (Lmin : ℝ) ^ 2)
    refine le_trans hmul (le_of_eq ?_)
    ring
  rw [gradL1Norm_def]
  have hj_bound : ∀ j : Fin d,
      ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
        |partialDerivF M N b d y n j tup| ≤
      ((((A : ℝ) + (M : ℝ) + 2) * ((M : ℝ) - (A : ℝ))) / (Lmin : ℝ) ^ 2) * ((j.1 : ℝ) + 1) := by
    intro j
    let S_M := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)
    let S_A := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A)
    have hsub : S_A ⊆ S_M := fun tup htup ↦ by
      rw [Fintype.mem_piFinset] at htup ⊢
      exact fun i ↦ Finset.Icc_subset_Icc_right hAM (htup i)
    rw [← Finset.sum_sdiff hsub]
    have hsum := add_le_add (hloose_j j) (htight_j j)
    refine le_trans hsum (le_of_eq ?_)
    ring
  refine le_trans (Finset.sum_le_sum fun j _ ↦ hj_bound j) ?_
  rw [← Finset.mul_sum, sum_fin_succ_cast d]


end SharpGradBounds

end Papers.arxiv_2312_03906
