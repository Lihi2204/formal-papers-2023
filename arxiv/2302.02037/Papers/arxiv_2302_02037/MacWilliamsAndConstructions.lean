module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Santos, "Bounds on Binary
   Niederreiter-Rosenbloom-Tsfasman LCD codes", arXiv:2302.02037 (v1),
   https://arxiv.org/abs/2302.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02037.Basic

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# MacWilliams Shape Identity, LP Bound, and Constructions for Binary NRT-LCD Codes

This module formalizes Section 4.2 and Section 5 of Welington Santos,
*Bounds on Binary Niederreiter-Rosenbloom-Tsfasman LCD codes* (`arXiv:2302.02037v1`), under
standard Lean axioms:

* **Shape enumerator & combinatorics** (Definition 8, Section 4.2): `nrtShape2`, `shapeZeroCount`,
  `shapeSimplex2`, `nrtWeight_eq_shape_weight`, `multinomial3`, `card_nrtShape2_eq`, `shapeDist2`,
  `sum_shapeDist2_eq_two_pow`, and `shapeEnumerator2`.
* **MacWilliams shape identity for `s = 2`** (Theorem 11, Trinker 2009): `nrtShapeCoeff2` and
  `nrt_macWilliams_shape_two_col`, together with `erratum3_counterexample` documenting the
  corrected `t = 1` upper binomial argument `eStar₀ + eStar₁ - e₂` in place of the printed
  `eStar₀ + eStar₁ - eStar₂`.
* **Linear programming bound for binary `[n × 2, k]` NRT-LCD codes** (Theorem 12):
  `nrt_lcd_lp_bound_two_col`, together with `erratum4_counterexample` verifying the required
  `e ≠ (0, 0)` hypothesis and `2 ^ e₂` multinomial factor.
* **Recursive NRT-LCD constructions** (Section 5, Theorems 13 and 14): `extendGen1`,
  `extendGen1_mul_circMatrix`, `construction1_isNRTLCD`, `repeatBlockGen`,
  `repeatBlockGen_mul_daggerMatrix`, `construction2_isNRTLCD`, and concrete non-vacuity
  witnesses `construction1_witness_s3_k1` (`[1 × 5, 2]`) and `construction2_witness_n3_s3_k1`
  (`[3 × 5, 2]`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2302_02037

/-! ### 1. NRT shape, shape enumerator, and multinomial counting (`s = 2`) -/

section ShapeEnumerator

/-- The NRT shape `shape(v) = (e₁, e₂)` of `v : Matrix (Fin n) (Fin 2) F`, counting rows of NRT
weight `1` and `2` respectively (Definition 8). -/
noncomputable def nrtShape2 {F : Type*} [Zero F] {n : ℕ}
    (v : Matrix (Fin n) (Fin 2) F) : ℕ × ℕ := by
  classical
  exact ((Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 1).card,
   (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 2).card)

/-- The count `e₀ = n - (e₁ + e₂)` of zero rows for a shape `e = (e₁, e₂)` in length `n`. -/
def shapeZeroCount (n : ℕ) (e : ℕ × ℕ) : ℕ :=
  n - (e.1 + e.2)

/-- The shape simplex `Δ_{n,2} = { (e₁, e₂) : e₁ + e₂ ≤ n }`. -/
def shapeSimplex2 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun e ↦ e.1 + e.2 ≤ n

/-- Membership characterization for `shapeSimplex2 n`. -/
@[simp]
theorem mem_shapeSimplex2_iff {n : ℕ} {e : ℕ × ℕ} :
    e ∈ shapeSimplex2 n ↔ e.1 + e.2 ≤ n := by
  simp only [shapeSimplex2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Trinomial coefficient `n! / (e₀! * e₁! * e₂!)`. -/
def multinomial3 (n e₀ e₁ e₂ : ℕ) : ℕ :=
  Nat.factorial n / (Nat.factorial e₀ * Nat.factorial e₁ * Nat.factorial e₂)

private lemma rowNrtWeight_two_cases {F : Type*} [Zero F] (r : Fin 2 → F) :
    rowNrtWeight r = 0 ∨ rowNrtWeight r = 1 ∨ rowNrtWeight r = 2 := by
  have hle := rowNrtWeight_le r
  omega

private lemma card_row_partition {F : Type*} [Zero F] {n : ℕ} (v : Matrix (Fin n) (Fin 2) F) :
    (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0).card +
      (nrtShape2 v).1 + (nrtShape2 v).2 = n := by
  classical
  set S₀ := Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0
  set S₁ := Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 1
  set S₂ := Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 2
  have hunion : S₀ ∪ (S₁ ∪ S₂) = Finset.univ := by
    ext i
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact rowNrtWeight_two_cases (v i)
  have hdisj1 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi12
    simp only [S₀, S₁, S₂, Finset.mem_filter, Finset.mem_union] at hi0 hi12
    omega
  have hdisj2 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter] at hi1 hi2
    omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    Finset.card_univ, Fintype.card_fin] at hcard
  have hS1 : S₁.card = (nrtShape2 v).1 := by
    unfold nrtShape2
    congr 1
  have hS2 : S₂.card = (nrtShape2 v).2 := by
    unfold nrtShape2
    congr 1
  omega

/-- `nrtShape2 v` always lies in `shapeSimplex2 n`. -/
theorem nrtShape2_mem_shapeSimplex2 {F : Type*} [Zero F] {n : ℕ}
    (v : Matrix (Fin n) (Fin 2) F) :
    nrtShape2 v ∈ shapeSimplex2 n := by
  rw [mem_shapeSimplex2_iff]
  have h := card_row_partition v
  omega

/-- `shapeZeroCount n (nrtShape2 v)` equals the number of zero rows of `v`. -/
theorem shapeZeroCount_nrtShape2 {F : Type*} [Zero F] {n : ℕ}
    (v : Matrix (Fin n) (Fin 2) F) :
    shapeZeroCount n (nrtShape2 v) =
      (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0).card := by
  classical
  have h := card_row_partition v
  unfold shapeZeroCount
  have heq : (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0).card =
      (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0).card := rfl
  omega

/-- `nrtShape2 0 = (0, 0)`. -/
@[simp]
theorem nrtShape2_zero {F : Type*} [Zero F] {n : ℕ} :
    nrtShape2 (0 : Matrix (Fin n) (Fin 2) F) = (0, 0) := by
  have hrow : ∀ i : Fin n, (0 : Matrix (Fin n) (Fin 2) F) i = 0 := fun _ ↦ rfl
  ext <;> simp [nrtShape2, hrow]

/-- `nrtShape2 v = (0, 0)` if and only if `v = 0`. -/
@[simp]
theorem nrtShape2_eq_zero_iff {F : Type*} [Zero F] {n : ℕ} (v : Matrix (Fin n) (Fin 2) F) :
    nrtShape2 v = (0, 0) ↔ v = 0 := by
  classical
  constructor
  · intro h
    have h0 := shapeZeroCount_nrtShape2 v
    rw [h] at h0
    simp only [shapeZeroCount, add_zero] at h0
    have heq : (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h0.symm)
    ext i j
    have hi : rowNrtWeight (v i) = 0 := by
      have : i ∈ Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0 := by
        rw [heq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2
    exact congrFun ((rowNrtWeight_eq_zero_iff (v i)).mp hi) j
  · rintro rfl
    exact nrtShape2_zero

/-- NRT weight expressed via the NRT shape: `ρ(v) = e₁ + 2 e₂` (Section 4.2). -/
theorem nrtWeight_eq_shape_weight {F : Type*} [Zero F] {n : ℕ}
    (v : Matrix (Fin n) (Fin 2) F) :
    nrtWeight v = (nrtShape2 v).1 + 2 * (nrtShape2 v).2 := by
  classical
  rw [nrtWeight_def]
  set S₀ := Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 0
  set S₁ := Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 1
  set S₂ := Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 2
  have hunion : S₀ ∪ (S₁ ∪ S₂) = Finset.univ := by
    ext i
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact rowNrtWeight_two_cases (v i)
  have hdisj1 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi12
    simp only [S₀, S₁, S₂, Finset.mem_filter, Finset.mem_union] at hi0 hi12
    omega
  have hdisj2 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter] at hi1 hi2
    omega
  rw [← hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hs₀ : ∑ i ∈ S₀, rowNrtWeight (v i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hs₁ : ∑ i ∈ S₁, rowNrtWeight (v i) = S₁.card := by
    calc ∑ i ∈ S₁, rowNrtWeight (v i) = ∑ _i ∈ S₁, 1 :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = S₁.card := by simp
  have hs₂ : ∑ i ∈ S₂, rowNrtWeight (v i) = 2 * S₂.card := by
    calc ∑ i ∈ S₂, rowNrtWeight (v i) = ∑ _i ∈ S₂, 2 :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = 2 * S₂.card := by simp [Nat.mul_comm]
  have hS1 : S₁.card = (nrtShape2 v).1 := by
    unfold nrtShape2; congr 1
  have hS2 : S₂.card = (nrtShape2 v).2 := by
    unfold nrtShape2; congr 1
  rw [hs₀, hs₁, hs₂, hS1, hS2]
  omega

private lemma card_rowNrtWeight_zmod2 (w : Fin 3) :
    (Finset.univ.filter fun r : Fin 2 → ZMod 2 ↦ rowNrtWeight r = w.val).card =
      if w = 2 then 2 else 1 := by
  have hw0 : rowNrtWeight (![0, 0] : Fin 2 → ZMod 2) = 0 := by
    rw [rowNrtWeight_eq_zero_iff]; ext j; fin_cases j <;> rfl
  have hw1 : rowNrtWeight (![1, 0] : Fin 2 → ZMod 2) = 1 := by
    rw [rowNrtWeight_eq_iff _ (by decide) (by decide)]
    refine ⟨by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · simp at hj
    · rfl
  have hw2a : rowNrtWeight (![0, 1] : Fin 2 → ZMod 2) = 2 := by
    rw [rowNrtWeight_eq_iff _ (by decide) (by decide)]
    refine ⟨by decide, fun j hj ↦ ?_⟩; fin_cases j <;> simp at hj
  have hw2b : rowNrtWeight (![1, 1] : Fin 2 → ZMod 2) = 2 := by
    rw [rowNrtWeight_eq_iff _ (by decide) (by decide)]
    refine ⟨by decide, fun j hj ↦ ?_⟩; fin_cases j <;> simp at hj
  have hrow_cases : ∀ r : Fin 2 → ZMod 2,
      r = ![0, 0] ∨ r = ![1, 0] ∨ r = ![0, 1] ∨ r = ![1, 1] := by
    intro r
    fin_cases r <;> decide
  fin_cases w
  · have heq : (Finset.univ.filter fun r : Fin 2 → ZMod 2 ↦ rowNrtWeight r = 0) =
        {![0, 0]} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hrow_cases r with rfl | rfl | rfl | rfl <;> simp [hw0, hw1, hw2a, hw2b]
    rw [heq]; decide
  · have heq : (Finset.univ.filter fun r : Fin 2 → ZMod 2 ↦ rowNrtWeight r = 1) =
        {![1, 0]} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hrow_cases r with rfl | rfl | rfl | rfl <;> simp [hw0, hw1, hw2a, hw2b]
    rw [heq]; decide
  · have heq : (Finset.univ.filter fun r : Fin 2 → ZMod 2 ↦ rowNrtWeight r = 2) =
        {![0, 1], ![1, 1]} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases hrow_cases r with rfl | rfl | rfl | rfl <;> simp [hw0, hw1, hw2a, hw2b]
    rw [heq]; decide

private lemma choose_mul_choose_eq_multinomial3 {n e₀ e₁ e₂ : ℕ} (hsum : e₀ + e₁ + e₂ = n) :
    Nat.choose n e₀ * Nat.choose (n - e₀) e₁ = multinomial3 n e₀ e₁ e₂ := by
  have hle0 : e₀ ≤ n := by omega
  have hle1 : e₁ ≤ n - e₀ := by omega
  have hsub : n - e₀ - e₁ = e₂ := by omega
  rw [Nat.choose_eq_factorial_div_factorial hle0,
    Nat.choose_eq_factorial_div_factorial hle1, hsub]
  have hdiv1 : Nat.factorial e₀ * Nat.factorial (n - e₀) ∣ Nat.factorial n :=
    Nat.factorial_mul_factorial_dvd_factorial hle0
  have hdiv2 : Nat.factorial e₁ * Nat.factorial e₂ ∣ Nat.factorial (n - e₀) := by
    rw [← hsub]
    exact Nat.factorial_mul_factorial_dvd_factorial hle1
  obtain ⟨q, hq⟩ := id hdiv2
  have hdiv3 : Nat.factorial e₀ * (Nat.factorial e₁ * Nat.factorial e₂) ∣ Nat.factorial n :=
    dvd_trans ⟨q, by rw [hq]; ring⟩ hdiv1
  unfold multinomial3
  rw [Nat.mul_assoc]
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.factorial_pos e₀) (Nat.mul_pos (Nat.factorial_pos e₁) (Nat.factorial_pos e₂)))
  rw [Nat.mul_div_cancel' hdiv3]
  calc Nat.factorial e₀ * (Nat.factorial e₁ * Nat.factorial e₂) *
        (Nat.factorial n / (Nat.factorial e₀ * Nat.factorial (n - e₀)) *
          (Nat.factorial (n - e₀) / (Nat.factorial e₁ * Nat.factorial e₂)))
      = (Nat.factorial e₀ * (Nat.factorial n / (Nat.factorial e₀ * Nat.factorial (n - e₀)))) *
          (Nat.factorial e₁ * Nat.factorial e₂ *
            (Nat.factorial (n - e₀) / (Nat.factorial e₁ * Nat.factorial e₂))) := by ring
    _ = (Nat.factorial e₀ * (Nat.factorial n / (Nat.factorial e₀ * Nat.factorial (n - e₀)))) *
          Nat.factorial (n - e₀) := by rw [Nat.mul_div_cancel' hdiv2]
    _ = Nat.factorial e₀ * Nat.factorial (n - e₀) *
          (Nat.factorial n / (Nat.factorial e₀ * Nat.factorial (n - e₀))) := by ring
    _ = Nat.factorial n := Nat.mul_div_cancel' hdiv1

private lemma card_weight_profiles {n : ℕ} {e : ℕ × ℕ} (he : e ∈ shapeSimplex2 n) :
    (Finset.univ.filter fun w : Fin n → Fin 3 ↦
      (Finset.univ.filter fun i : Fin n ↦ w i = 1).card = e.1 ∧
      (Finset.univ.filter fun i : Fin n ↦ w i = 2).card = e.2).card =
      multinomial3 n (shapeZeroCount n e) e.1 e.2 := by
  classical
  have hle : e.1 + e.2 ≤ n := mem_shapeSimplex2_iff.mp he
  let e₀ := shapeZeroCount n e
  have hsum : e₀ + e.1 + e.2 = n := by dsimp [e₀, shapeZeroCount]; omega
  let U : Finset (Fin n) := Finset.univ
  let W := Finset.univ.filter fun w : Fin n → Fin 3 ↦
    (Finset.univ.filter fun i : Fin n ↦ w i = 1).card = e.1 ∧
    (Finset.univ.filter fun i : Fin n ↦ w i = 2).card = e.2
  let P := (U.powersetCard e₀).sigma fun S₀ ↦ (U \ S₀).powersetCard e.1
  have hbij : W.card = P.card := by
    refine Finset.card_bij (fun w _ ↦
      ⟨Finset.univ.filter fun i ↦ w i = 0, Finset.univ.filter fun i ↦ w i = 1⟩) ?_ ?_ ?_
    · intro w hw
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [P, U, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hpart : (Finset.univ.filter fun i : Fin n ↦ w i = 0).card +
          (Finset.univ.filter fun i : Fin n ↦ w i = 1).card +
          (Finset.univ.filter fun i : Fin n ↦ w i = 2).card = n := by
        set A₀ := Finset.univ.filter fun i : Fin n ↦ w i = 0
        set A₁ := Finset.univ.filter fun i : Fin n ↦ w i = 1
        set A₂ := Finset.univ.filter fun i : Fin n ↦ w i = 2
        have hu : A₀ ∪ (A₁ ∪ A₂) = Finset.univ := by
          ext i; simp only [A₀, A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          match hwi : w i with
          | 0 | 1 | 2 => simp
        have hd1 : Disjoint A₀ (A₁ ∪ A₂) := by
          rw [Finset.disjoint_left]; intro i hi0 hi12
          simp only [A₀, A₁, A₂, Finset.mem_filter, Finset.mem_union] at hi0 hi12; omega
        have hd2 : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [A₁, A₂, Finset.mem_filter] at hi1 hi2; omega
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          Finset.card_univ, Fintype.card_fin] at hc
        omega
      refine ⟨by dsimp [e₀, shapeZeroCount]; omega, ⟨?_, hw.1⟩⟩
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hi ⊢
      omega
    · intro w₁ _ w₂ _ heq
      have h0 : (Finset.univ.filter fun i : Fin n ↦ w₁ i = 0) =
          (Finset.univ.filter fun i : Fin n ↦ w₂ i = 0) := congrArg Sigma.fst heq
      have h1 : (Finset.univ.filter fun i : Fin n ↦ w₁ i = 1) =
          (Finset.univ.filter fun i : Fin n ↦ w₂ i = 1) := by
        simpa using congrArg Sigma.snd heq
      ext i
      have hi0 : w₁ i = 0 ↔ w₂ i = 0 := by simpa using Finset.ext_iff.mp h0 i
      have hi1 : w₁ i = 1 ↔ w₂ i = 1 := by simpa using Finset.ext_iff.mp h1 i
      match h_1 : w₁ i, h_2 : w₂ i with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp_all
    · rintro ⟨S₀, S₁⟩ hp
      simp only [P, U, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hp
      obtain ⟨hS₀, hsub, hS₁⟩ := hp
      let w : Fin n → Fin 3 := fun i ↦ if i ∈ S₀ then 0 else if i ∈ S₁ then 1 else 2
      have hw0 : (Finset.univ.filter fun i : Fin n ↦ w i = 0) = S₀ := by
        ext i; simp only [w, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp_all
      have hw1 : (Finset.univ.filter fun i : Fin n ↦ w i = 1) = S₁ := by
        ext i; simp only [w, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h0 h1
        · exact ⟨fun h ↦ by simp at h, fun h1 ↦ absurd (hsub h1) (by simp [h0])⟩
        · simp [h1]
        · simp [h1]
      have hw2 : (Finset.univ.filter fun i : Fin n ↦ w i = 2) = (Finset.univ \ S₀) \ S₁ := by
        ext i; simp only [w, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        split_ifs <;> simp_all
      refine ⟨w, ?_, Sigma.ext hw0 (heq_of_eq hw1)⟩
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, hw1, hw2, hS₁]
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset (Finset.subset_univ S₀),
        Finset.card_univ, Fintype.card_fin, hS₀, hS₁]
      dsimp [e₀, shapeZeroCount]
      omega
  rw [hbij]
  simp only [P, U, Finset.card_sigma, Finset.card_powersetCard]
  have hconst : ∀ S₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard e₀,
      (Finset.univ \ S₀).card.choose e.1 = Nat.choose (n - e₀) e.1 := by
    intro S₀ hS₀
    rw [Finset.mem_powersetCard] at hS₀
    rw [Finset.card_sdiff_of_subset hS₀.1, Finset.card_univ, Fintype.card_fin, hS₀.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact choose_mul_choose_eq_multinomial3 hsum

/-- The number of binary `n × 2` matrices of shape `e = (e₁, e₂) ∈ Δ_{n,2}` is
`n! / (e₀! e₁! e₂!) * 2^{e₂}` (Section 4.2, eq. (28)). -/
theorem card_nrtShape2_eq {n : ℕ} {e : ℕ × ℕ} (he : e ∈ shapeSimplex2 n) :
    (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ nrtShape2 v = e).card =
      multinomial3 n (shapeZeroCount n e) e.1 e.2 * 2 ^ e.2 := by
  classical
  let prof : Matrix (Fin n) (Fin 2) (ZMod 2) → (Fin n → Fin 3) :=
    fun v i ↦ ⟨rowNrtWeight (v i), by have := rowNrtWeight_le (v i); omega⟩
  let W := Finset.univ.filter fun w : Fin n → Fin 3 ↦
    (Finset.univ.filter fun i : Fin n ↦ w i = 1).card = e.1 ∧
    (Finset.univ.filter fun i : Fin n ↦ w i = 2).card = e.2
  have hfib : (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ nrtShape2 v = e) =
      W.biUnion fun w ↦ Finset.univ.filter fun v ↦ prof v = w := by
    ext v
    simp only [W, prof, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h
      dsimp only [nrtShape2] at h
      refine ⟨fun i ↦ ⟨rowNrtWeight (v i), by have := rowNrtWeight_le (v i); omega⟩, ?_, rfl⟩
      have h1 : (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 1).card = e.1 :=
        (Prod.ext_iff.mp h).1
      have h2 : (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (v i) = 2).card = e.2 :=
        (Prod.ext_iff.mp h).2
      refine ⟨?_, ?_⟩
      · convert h1 using 2; ext i; simp [Fin.ext_iff]
      · convert h2 using 2; ext i; simp [Fin.ext_iff]
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      dsimp only [nrtShape2]
      apply Prod.ext
      · convert hw1 using 2; ext i; simp [Fin.ext_iff]
      · convert hw2 using 2; ext i; simp [Fin.ext_iff]
  rw [hfib, Finset.card_biUnion]
  · have hterm : ∀ w ∈ W, (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦
        prof v = w).card = 2 ^ e.2 := by
      intro w hw
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      let Fset : Fin n → Finset (Fin 2 → ZMod 2) :=
        fun i ↦ Finset.univ.filter fun r ↦ rowNrtWeight r = (w i).val
      have hbij : (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ prof v = w).card =
          (Fintype.piFinset Fset).card := by
        refine Finset.card_bij (fun v _ i ↦ v i) ?_ ?_ ?_
        · intro v hv
          simp only [prof, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [Fintype.mem_piFinset]
          intro i
          simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact congrArg Fin.val (congrFun hv i)
        · intro v₁ _ v₂ _ heq
          ext i j; exact congrFun (congrFun heq i) j
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          refine ⟨Matrix.of f, ?_, by ext i j; rfl⟩
          simp only [prof, Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          exact (Finset.mem_filter.mp (hf i)).2
      rw [hbij, Fintype.card_piFinset]
      simp_rw [Fset, card_rowNrtWeight_zmod2]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hw.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_weight_profiles he]
  · intro w₁ _ w₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    exact hne (hv1.2.symm.trans hv2.2)

/-- The shape distribution `𝒜_e = |{ v ∈ C : shape(v) = e }|` of a binary code
`C ≤ Matrix (Fin n) (Fin 2) (ZMod 2)`. -/
noncomputable def shapeDist2 {n : ℕ}
    (C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2))) (e : ℕ × ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ v ∈ C ∧ nrtShape2 v = e).card

/-- The shape distribution of `C` sums to `|C| = 2^{dim C}` (eq. (30)). -/
theorem sum_shapeDist2_eq_two_pow {n : ℕ}
    (C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2))) :
    ∑ e ∈ shapeSimplex2 n, shapeDist2 C e = 2 ^ Module.finrank (ZMod 2) C := by
  classical
  have hpart : (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ v ∈ C) =
      (shapeSimplex2 n).biUnion fun e ↦
        Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ v ∈ C ∧ nrtShape2 v = e := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hv ↦ ⟨nrtShape2 v, nrtShape2_mem_shapeSimplex2 v, hv, rfl⟩,
      fun ⟨_, _, hv, _⟩ ↦ hv⟩
  have hcard : (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ v ∈ C).card =
      ∑ e ∈ shapeSimplex2 n, shapeDist2 C e := by
    rw [hpart, Finset.card_biUnion]
    · simp only [shapeDist2]
    · intro e₁ _ e₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      exact hne (hv1.2.2.symm.trans hv2.2.2)
  rw [← hcard]
  have hsub : (Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ v ∈ C).card =
      Fintype.card C := (Fintype.card_subtype _).symm
  rw [hsub, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- The shape enumerator `H_C(z₀, z₁, z₂) = ∑_{e ∈ Δ_{n,2}} 𝒜_e z₀^{e₀} z₁^{e₁} z₂^{e₂}`
(Section 4.2, eq. (29)). -/
noncomputable def shapeEnumerator2 {n : ℕ}
    (C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2))) (z₀ z₁ z₂ : ℚ) : ℚ :=
  ∑ e ∈ shapeSimplex2 n,
    (shapeDist2 C e : ℚ) * z₀ ^ (shapeZeroCount n e) * z₁ ^ e.1 * z₂ ^ e.2

end ShapeEnumerator

/-! ### 2. MacWilliams shape identity (`s = 2`, Theorem 11) and LP bound (Theorem 12) -/

section MacWilliamsAndLP

/-- The Krawtchouk-NRT coefficient `B_e(e★)` for binary `n × 2` codes (Theorem 11, Trinker 2009),
with the corrected `t = 1` upper binomial parameter `e★₀ + e★₁ - e₂`. -/
def nrtShapeCoeff2 (n : ℕ) (e eStar : ℕ × ℕ) : ℤ :=
  let eStar₀ := shapeZeroCount n eStar
  (2 : ℤ) ^ e.2 *
    (∑ j₁ ∈ Finset.range (e.1 + 1),
      (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
        (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)) *
    (∑ j₂ ∈ Finset.range (e.2 + 1),
      (-1 : ℤ) ^ j₂ * (Nat.choose eStar.1 j₂ : ℤ) *
        (Nat.choose eStar₀ (e.2 - j₂) : ℤ))

private def chi2 (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma chi2_zero : chi2 0 = 1 := rfl

private lemma chi2_add (a b : ZMod 2) : chi2 (a + b) = chi2 a * chi2 b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sum_chi2_code {n : ℕ}
    (C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2)))
    (v : Matrix (Fin n) (Fin 2) (ZMod 2))
    [Fintype C] [Decidable (v ∈ nrtDual C)] :
    ∑ u : C, chi2 (nrtInner u.1 v) =
      if v ∈ nrtDual C then (2 : ℤ) ^ Module.finrank (ZMod 2) C else 0 := by
  split_ifs with hv
  · have hterm : ∀ u : C, chi2 (nrtInner u.1 v) = 1 := by
      intro u
      have h0 : nrtInner u.1 v = 0 := (nrtInner_comm u.1 v).trans (mem_nrtDual.mp hv u.1 u.2)
      simp [h0, chi2_zero]
    simp only [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    norm_cast
  · rw [mem_nrtDual] at hv
    push Not at hv
    obtain ⟨u₀, hu₀, hne⟩ := hv
    rw [nrtInner_comm] at hne
    have hu₀_one : nrtInner u₀ v = 1 := by
      generalize hx : nrtInner u₀ v = x at hne ⊢
      fin_cases x
      · exact absurd rfl hne
      · rfl
    let u₀C : C := ⟨u₀, hu₀⟩
    have hshift : ∑ u : C, chi2 (nrtInner (u + u₀C).1 v) =
        ∑ u : C, chi2 (nrtInner u.1 v) :=
      Fintype.sum_equiv (Equiv.addRight u₀C) _ _ fun _ ↦ rfl
    have hneg : ∑ u : C, chi2 (nrtInner (u + u₀C).1 v) =
        -(∑ u : C, chi2 (nrtInner u.1 v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hlin : nrtInner (u + u₀C).1 v = nrtInner u.1 v + nrtInner u₀ v := by
        rw [nrtInner_def, nrtInner_def, nrtInner_def]
        simp [u₀C, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hlin, hu₀_one, chi2_add]
      have hchi1 : chi2 1 = -1 := rfl
      rw [hchi1]
      ring
    linarith

private noncomputable def rowWeightMonomial (w : ℕ) : MvPolynomial (Fin 3) ℤ :=
  if w = 0 then MvPolynomial.X 0 else if w = 1 then MvPolynomial.X 1 else MvPolynomial.X 2

private lemma row_generating_identity (r₀ : Fin 2 → ZMod 2) :
    (∑ r : Fin 2 → ZMod 2,
      chi2 (r 0 * r₀ 1 + r 1 * r₀ 0) • rowWeightMonomial (rowNrtWeight r)) =
      if rowNrtWeight r₀ = 0 then MvPolynomial.X 0 + MvPolynomial.X 1 + 2 * MvPolynomial.X 2
      else if rowNrtWeight r₀ = 1 then MvPolynomial.X 0 + MvPolynomial.X 1 - 2 * MvPolynomial.X 2
      else MvPolynomial.X 0 - MvPolynomial.X 1 := by
  classical
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) =
      {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
    ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases r <;> decide
  have hw00 : rowNrtWeight (![0, 0] : Fin 2 → ZMod 2) = 0 := by
    rw [rowNrtWeight_eq_zero_iff]; ext j; fin_cases j <;> rfl
  have hw10 : rowNrtWeight (![1, 0] : Fin 2 → ZMod 2) = 1 := by
    rw [rowNrtWeight_eq_iff _ (by decide) (by decide)]
    refine ⟨by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · simp at hj
    · rfl
  have hw01 : rowNrtWeight (![0, 1] : Fin 2 → ZMod 2) = 2 := by
    rw [rowNrtWeight_eq_iff _ (by decide) (by decide)]
    refine ⟨by decide, fun j hj ↦ ?_⟩; fin_cases j <;> simp at hj
  have hw11 : rowNrtWeight (![1, 1] : Fin 2 → ZMod 2) = 2 := by
    rw [rowNrtWeight_eq_iff _ (by decide) (by decide)]
    refine ⟨by decide, fun j hj ↦ ?_⟩; fin_cases j <;> simp at hj
  have hd1 : (![0, 0] : Fin 2 → ZMod 2) ≠ ![1, 0] := by decide
  have hd2 : (![0, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
  have hd3 : (![0, 0] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have hd4 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
  have hd5 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have hd6 : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have hr₀_cases : r₀ = ![0, 0] ∨ r₀ = ![1, 0] ∨ r₀ = ![0, 1] ∨ r₀ = ![1, 1] := by
    fin_cases r₀ <;> decide
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rcases hr₀_cases with rfl | rfl | rfl | rfl <;>
      simp [hw00, hw10, hw01, hw11, rowWeightMonomial, chi2,
        (by decide : (1 : ZMod 2) + 1 = 0)] <;> ring
  · simp [hd6]
  · simp [hd4, hd5]
  · simp [hd1, hd2, hd3]

private noncomputable def shapeMonomial (e₀ e₁ e₂ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂

private lemma shapeMonomial_inj {a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} :
    shapeMonomial a₀ a₁ a₂ = shapeMonomial b₀ b₁ b₂ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · intro h
    have h0 : shapeMonomial a₀ a₁ a₂ 0 = shapeMonomial b₀ b₁ b₂ 0 := DFunLike.congr_fun h 0
    have h1 : shapeMonomial a₀ a₁ a₂ 1 = shapeMonomial b₀ b₁ b₂ 1 := DFunLike.congr_fun h 1
    have h2 : shapeMonomial a₀ a₁ a₂ 2 = shapeMonomial b₀ b₁ b₂ 2 := DFunLike.congr_fun h 2
    simp only [shapeMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma X_pow_mul_eq_monomial (a₀ a₁ a₂ : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ a₀ *
      (MvPolynomial.X 1) ^ a₁ * (MvPolynomial.X 2) ^ a₂ =
      MvPolynomial.monomial (shapeMonomial a₀ a₁ a₂) 1 := by
  simp [shapeMonomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]

private lemma prod_rowWeightMonomial {n : ℕ} (v : Matrix (Fin n) (Fin 2) (ZMod 2)) :
    (∏ i : Fin n, rowWeightMonomial (rowNrtWeight (v i))) =
      MvPolynomial.monomial
        (shapeMonomial (shapeZeroCount n (nrtShape2 v)) (nrtShape2 v).1 (nrtShape2 v).2) 1 := by
  classical
  have h1 : ∀ i : Fin n, rowWeightMonomial (rowNrtWeight (v i)) =
      MvPolynomial.monomial (Finsupp.single (⟨rowNrtWeight (v i),
        by have := rowNrtWeight_le (v i); omega⟩ : Fin 3) 1) 1 := by
    intro i
    rcases rowNrtWeight_two_cases (v i) with h | h | h <;>
      simp [rowWeightMonomial, h, MvPolynomial.X]
  have hprod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, MvPolynomial.monomial (Finsupp.single (⟨rowNrtWeight (v i),
        by have := rowNrtWeight_le (v i); omega⟩ : Fin 3) 1) (1 : ℤ)) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (⟨rowNrtWeight (v i),
        by have := rowNrtWeight_le (v i); omega⟩ : Fin 3) 1) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul_monomial, mul_one,
        Finset.sum_insert hi]
  simp_rw [h1]
  rw [hprod]
  refine congrArg (fun m ↦ MvPolynomial.monomial m (1 : ℤ)) ?_
  have hsum_apply : ∀ (f : Fin n → Fin 3 →₀ ℕ) (k : Fin 3), (∑ i, f i) k = ∑ i, f i k := by
    intro f k
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
  ext k
  fin_cases k
  · rw [shapeZeroCount_nrtShape2, Finset.card_filter, hsum_apply]
    simp only [shapeMonomial, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp_all
  · rw [hsum_apply]
    simp only [shapeMonomial, nrtShape2, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff,
      Finset.card_filter, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
    split_ifs <;> simp_all
  · rw [hsum_apply]
    simp only [shapeMonomial, nrtShape2, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff,
      Finset.card_filter, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
    split_ifs <;> simp_all

private lemma sum_chi2_nrtInner_shape_eq {n : ℕ} (u : Matrix (Fin n) (Fin 2) (ZMod 2))
    {e : ℕ × ℕ} (he : e ∈ shapeSimplex2 n) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ nrtShape2 v = e), chi2 (nrtInner u v) =
      nrtShapeCoeff2 n e (nrtShape2 u) := by
  classical
  set e₀ := shapeZeroCount n e
  set eStar := nrtShape2 u
  set eStar₀ := shapeZeroCount n eStar
  have he_le : e.1 + e.2 ≤ n := mem_shapeSimplex2_iff.mp he
  have heStar_le : eStar.1 + eStar.2 ≤ n := mem_shapeSimplex2_iff.mp (nrtShape2_mem_shapeSimplex2 u)
  let Fpoly : MvPolynomial (Fin 3) ℤ :=
    ∏ i : Fin n, ∑ r : Fin 2 → ZMod 2,
      chi2 (r 0 * u i 1 + r 1 * u i 0) • rowWeightMonomial (rowNrtWeight r)
  have hF_expand : Fpoly = ∑ v : Matrix (Fin n) (Fin 2) (ZMod 2),
      chi2 (nrtInner u v) • MvPolynomial.monomial
        (shapeMonomial (shapeZeroCount n (nrtShape2 v)) (nrtShape2 v).1 (nrtShape2 v).2) 1 := by
    dsimp [Fpoly]
    have hpi : (∏ i : Fin n, ∑ r : Fin 2 → ZMod 2,
        chi2 (r 0 * u i 1 + r 1 * u i 0) • rowWeightMonomial (rowNrtWeight r)) =
        ∑ v : Matrix (Fin n) (Fin 2) (ZMod 2), ∏ i : Fin n,
          chi2 (v i 0 * u i 1 + v i 1 * u i 0) • rowWeightMonomial (rowNrtWeight (v i)) :=
      Fintype.prod_sum _
    rw [hpi]
    refine Finset.sum_congr rfl fun (v : Matrix (Fin n) (Fin 2) (ZMod 2)) _ ↦ ?_
    simp_rw [Algebra.smul_def]
    rw [Finset.prod_mul_distrib, ← map_prod, ← prod_rowWeightMonomial]
    congr 2
    have hinner : nrtInner u v = ∑ i : Fin n, (v i 0 * u i 1 + v i 1 * u i 0) := by
      rw [nrtInner_comm, nrtInner_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.sum_univ_two, Fin.rev]
    rw [hinner]
    clear hinner
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [chi2_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        chi2_add (v i 0 * u i 1 + v i 1 * u i 0), ih]
  have hcoeff_lhs : Fpoly.coeff (shapeMonomial e₀ e.1 e.2) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ nrtShape2 v = e), chi2 (nrtInner u v) := by
    rw [hF_expand, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
      mul_zero, shapeMonomial_inj, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h1, h2⟩; exact Prod.ext h1 h2
    · intro h; rw [h]; exact ⟨rfl, rfl, rfl⟩
  have hF_factored : Fpoly =
      ((MvPolynomial.X 0 + MvPolynomial.X 1) + 2 * MvPolynomial.X 2) ^ eStar₀ *
      ((MvPolynomial.X 0 + MvPolynomial.X 1) - 2 * MvPolynomial.X 2) ^ eStar.1 *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ eStar.2 := by
    dsimp [Fpoly]
    simp_rw [row_generating_identity]
    rw [Finset.prod_ite, Finset.prod_ite]
    simp only [Finset.prod_const]
    have hc0 : (Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (u i) = 0).card = eStar₀ :=
      (shapeZeroCount_nrtShape2 u).symm
    have hset1 : ((Finset.univ.filter fun i : Fin n ↦ ¬rowNrtWeight (u i) = 0).filter
        fun i : Fin n ↦ rowNrtWeight (u i) = 1) =
        Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (u i) = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hc1 : ((Finset.univ.filter fun i : Fin n ↦ ¬rowNrtWeight (u i) = 0).filter
        fun i : Fin n ↦ rowNrtWeight (u i) = 1).card = eStar.1 := by
      rw [hset1]; rfl
    have hset2 : ((Finset.univ.filter fun i : Fin n ↦ ¬rowNrtWeight (u i) = 0).filter
        fun i : Fin n ↦ ¬rowNrtWeight (u i) = 1) =
        Finset.univ.filter fun i : Fin n ↦ rowNrtWeight (u i) = 2 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases rowNrtWeight_two_cases (u i) with h | h | h <;> simp [h]
    have hc2 : ((Finset.univ.filter fun i : Fin n ↦ ¬rowNrtWeight (u i) = 0).filter
        fun i : Fin n ↦ ¬rowNrtWeight (u i) = 1).card = eStar.2 := by
      rw [hset2]; rfl
    rw [hc0, hc1, hc2, mul_assoc]
  rw [← hcoeff_lhs, hF_factored]
  set X₀ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  set X₁ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  set X₂ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hpow0 : ((X₀ + X₁) + 2 * X₂) ^ eStar₀ =
      ∑ a ∈ Finset.range (eStar₀ + 1),
        (X₀ + X₁) ^ (eStar₀ - a) * (2 * X₂) ^ a * (Nat.choose eStar₀ a : ℤ) := by
    rw [add_comm (X₀ + X₁), add_pow]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; push_cast; ring
  have hpow1 : ((X₀ + X₁) - 2 * X₂) ^ eStar.1 =
      ∑ b ∈ Finset.range (eStar.1 + 1),
        (X₀ + X₁) ^ (eStar.1 - b) * (-2 * X₂) ^ b * (Nat.choose eStar.1 b : ℤ) := by
    rw [sub_eq_add_neg, add_comm (X₀ + X₁), add_pow]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have : -(2 * X₂) = -2 * X₂ := by ring
    rw [this]; push_cast; ring
  have hpow2 : (X₀ - X₁) ^ eStar.2 =
      ∑ j₁ ∈ Finset.range (eStar.2 + 1),
        X₀ ^ (eStar.2 - j₁) * (-X₁) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) := by
    rw [sub_eq_add_neg, add_comm X₀, add_pow]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; push_cast; ring
  have hpowY : ∀ M : ℕ, (X₀ + X₁) ^ M =
      ∑ k ∈ Finset.range (M + 1), X₀ ^ (M - k) * X₁ ^ k * (Nat.choose M k : ℤ) := by
    intro M; rw [add_comm X₀, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
  rw [hpow0, hpow1, hpow2]
  simp only [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hrearr : ∀ (a b j₁ : ℕ),
      (X₀ + X₁) ^ (eStar₀ - a) * (2 * X₂) ^ a * (Nat.choose eStar₀ a : ℤ) *
        (X₀ + X₁) ^ (eStar.1 - b) * (-2 * X₂) ^ b * (Nat.choose eStar.1 b : ℤ) *
        X₀ ^ (eStar.2 - j₁) * (-X₁) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) =
      (((2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
        (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ)) •
        (X₀ ^ (eStar.2 - j₁) * X₁ ^ j₁ * X₂ ^ (a + b))) *
        (X₀ + X₁) ^ ((eStar₀ - a) + (eStar.1 - b)) := by
    intro a b j₁
    rw [pow_add (X₀ + X₁), mul_pow, mul_pow, neg_pow, neg_pow X₁, zsmul_eq_mul]; push_cast; ring
  have hrearr_sum :
      (∑ a ∈ Finset.range (eStar₀ + 1), ∑ b ∈ Finset.range (eStar.1 + 1),
        ∑ j₁ ∈ Finset.range (eStar.2 + 1),
          (X₀ + X₁) ^ (eStar₀ - a) * (2 * X₂) ^ a * (Nat.choose eStar₀ a : ℤ) *
          (X₀ + X₁) ^ (eStar.1 - b) * (-2 * X₂) ^ b * (Nat.choose eStar.1 b : ℤ) *
          X₀ ^ (eStar.2 - j₁) * (-X₁) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ)) =
      ∑ a ∈ Finset.range (eStar₀ + 1), ∑ b ∈ Finset.range (eStar.1 + 1),
        ∑ j₁ ∈ Finset.range (eStar.2 + 1),
          (((2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
            (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ)) •
            (X₀ ^ (eStar.2 - j₁) * X₁ ^ j₁ * X₂ ^ (a + b))) *
            (X₀ + X₁) ^ ((eStar₀ - a) + (eStar.1 - b)) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun j₁ _ ↦ hrearr a b j₁
  rw [hrearr_sum]
  have hcoeff_term : ∀ a ∈ Finset.range (eStar₀ + 1),
      ∀ b ∈ Finset.range (eStar.1 + 1),
      ∀ j₁ ∈ Finset.range (eStar.2 + 1),
      ((((2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
        (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ)) •
        (X₀ ^ (eStar.2 - j₁) * X₁ ^ j₁ * X₂ ^ (a + b))) *
        (X₀ + X₁) ^ ((eStar₀ - a) + (eStar.1 - b))).coeff (shapeMonomial e₀ e.1 e.2) =
      if a + b = e.2 ∧ j₁ ≤ e.1 then
        (2 : ℤ) ^ e.2 * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
          (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
          (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)
      else 0 := by
    intro a ha b hb j₁ hj₁
    rw [Finset.mem_range] at ha hb hj₁
    set M := (eStar₀ - a) + (eStar.1 - b)
    rw [hpowY M, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hsum_k :
        (∑ k ∈ Finset.range (M + 1),
          ((((2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
            (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ)) •
            (X₀ ^ (eStar.2 - j₁) * X₁ ^ j₁ * X₂ ^ (a + b))) *
            (X₀ ^ (M - k) * X₁ ^ k * (Nat.choose M k : ℤ))).coeff (shapeMonomial e₀ e.1 e.2)) =
        ∑ k ∈ Finset.range (M + 1),
          if a + b = e.2 ∧ j₁ + k = e.1 ∧ (eStar.2 - j₁) + (M - k) = e₀ then
            (2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
              (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
              (Nat.choose M k : ℤ)
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmon : (((2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
            (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ)) •
            (X₀ ^ (eStar.2 - j₁) * X₁ ^ j₁ * X₂ ^ (a + b))) *
            (X₀ ^ (M - k) * X₁ ^ k * (Nat.choose M k : ℤ)) =
          ((2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
            (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
            (Nat.choose M k : ℤ)) •
            (X₀ ^ ((eStar.2 - j₁) + (M - k)) * X₁ ^ (j₁ + k) * X₂ ^ (a + b)) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, pow_add X₀, pow_add X₁]; push_cast; ring
      rw [hmon, MvPolynomial.coeff_smul, X_pow_mul_eq_monomial, MvPolynomial.coeff_monomial,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [shapeMonomial_inj]
      congr 1
      exact propext ⟨fun h ↦ ⟨h.2.2, h.2.1, h.1⟩, fun h ↦ ⟨h.2.2, h.2.1, h.1⟩⟩
    rw [hsum_k]
    split_ifs with houter
    · obtain ⟨hab, hj1_le⟩ := houter
      have hM_eq : M = eStar₀ + eStar.1 - e.2 := by dsimp [M]; omega
      by_cases hM_ge : e.1 - j₁ ≤ M
      · rw [Finset.sum_eq_single (e.1 - j₁)]
        · have hdeg0 : (eStar.2 - j₁) + (M - (e.1 - j₁)) = e₀ := by
            dsimp [e₀, shapeZeroCount, eStar₀, M] at *; omega
          have hcond_eq : a + b = e.2 ∧ j₁ + (e.1 - j₁) = e.1 ∧
              (eStar.2 - j₁) + (M - (e.1 - j₁)) = e₀ := ⟨hab, by omega, hdeg0⟩
          rw [ite_eq_left_iff.mpr fun hnp ↦ absurd hcond_eq hnp, hab, hM_eq]
        · intro k _ hkne; rw [ite_eq_right_iff.mpr]; omega
        · intro hmem; simp only [Finset.mem_range] at hmem; omega
      · have hzero_sum : ∀ k ∈ Finset.range (M + 1),
            (if a + b = e.2 ∧ j₁ + k = e.1 ∧ (eStar.2 - j₁) + (M - k) = e₀ then
              (2 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
                (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
                (Nat.choose M k : ℤ)
            else 0) = 0 := by
          intro k hk; rw [Finset.mem_range] at hk; rw [ite_eq_right_iff.mpr]; omega
        rw [Finset.sum_congr rfl hzero_sum, Finset.sum_const_zero,
          Nat.choose_eq_zero_of_lt (show eStar₀ + eStar.1 - e.2 < e.1 - j₁ by rw [← hM_eq]; omega),
          Nat.cast_zero, mul_zero]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff.mpr]; omega
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
    Finset.sum_congr rfl fun j₁ hj₁ ↦ hcoeff_term a ha b hb j₁ hj₁]
  have hsum_a : ∀ b ∈ Finset.range (eStar.1 + 1),
      ∀ j₁ ∈ Finset.range (eStar.2 + 1),
      (∑ a ∈ Finset.range (eStar₀ + 1),
        if a + b = e.2 ∧ j₁ ≤ e.1 then
          (2 : ℤ) ^ e.2 * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
            (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
            (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)
        else 0) =
      if b ≤ e.2 ∧ j₁ ≤ e.1 then
        (2 : ℤ) ^ e.2 * (-1 : ℤ) ^ b * (Nat.choose eStar₀ (e.2 - b) : ℤ) *
          (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
          (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)
      else 0 := by
    intro b _ j₁ _
    split_ifs with hbj
    · by_cases ha_le : e.2 - b ≤ eStar₀
      · rw [Finset.sum_eq_single (e.2 - b)]
        · have hcond_a : (e.2 - b) + b = e.2 ∧ j₁ ≤ e.1 := ⟨by omega, hbj.2⟩
          rw [ite_eq_left_iff.mpr fun hnp ↦ absurd hcond_a hnp]
        · intro a _ hane; rw [ite_eq_right_iff.mpr]; omega
        · intro hmem; simp only [Finset.mem_range] at hmem; omega
      · have hz : ∀ a ∈ Finset.range (eStar₀ + 1),
            (if a + b = e.2 ∧ j₁ ≤ e.1 then
              (2 : ℤ) ^ e.2 * (-1 : ℤ) ^ b * (Nat.choose eStar₀ a : ℤ) *
                (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
                (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)
            else 0) = 0 := by
          intro a ha; rw [Finset.mem_range] at ha; rw [ite_eq_right_iff.mpr]; omega
        rw [Finset.sum_congr rfl hz, Finset.sum_const_zero,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]; ring
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [ite_eq_right_iff.mpr]; omega
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦ hsum_a b hb j₁ hj₁]
  have hsum_j1 : ∀ b : ℕ,
      (∑ j₁ ∈ Finset.range (eStar.2 + 1),
        if b ≤ e.2 ∧ j₁ ≤ e.1 then
          (2 : ℤ) ^ e.2 * (-1 : ℤ) ^ b * (Nat.choose eStar₀ (e.2 - b) : ℤ) *
            (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
            (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)
        else 0) =
      if b ≤ e.2 then
        (2 : ℤ) ^ e.2 * ((-1 : ℤ) ^ b * (Nat.choose eStar.1 b : ℤ) *
          (Nat.choose eStar₀ (e.2 - b) : ℤ)) *
          (∑ j₁ ∈ Finset.range (e.1 + 1),
            (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
              (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ))
      else 0 := by
    intro b
    split_ifs with hb2
    · have hite : ∀ j₁ : ℕ,
          (if b ≤ e.2 ∧ j₁ ≤ e.1 then
            (2 : ℤ) ^ e.2 * (-1 : ℤ) ^ b * (Nat.choose eStar₀ (e.2 - b) : ℤ) *
              (Nat.choose eStar.1 b : ℤ) * (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
              (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)
          else 0) =
          if j₁ ≤ e.1 then
            ((2 : ℤ) ^ e.2 * ((-1 : ℤ) ^ b * (Nat.choose eStar.1 b : ℤ) *
              (Nat.choose eStar₀ (e.2 - b) : ℤ))) *
              ((-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
                (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ))
          else 0 := by
        intro j₁
        by_cases hj1 : j₁ ≤ e.1
        · rw [ite_eq_left_iff.mpr fun hnp ↦ absurd (⟨hb2, hj1⟩ : b ≤ e.2 ∧ j₁ ≤ e.1) hnp,
            ite_eq_left_iff.mpr fun hnp ↦ absurd hj1 hnp]; ring
        · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp.2 hj1,
            ite_eq_right_iff.mpr fun hp ↦ absurd hp hj1]
      simp_rw [hite]
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      have hrange : (Finset.range (eStar.2 + 1)).filter (· ≤ e.1) =
          (Finset.range (e.1 + 1)).filter (· ≤ eStar.2) := by
        ext j₁; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hrange, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      split_ifs with hle
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]; ring
    · refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
      rw [ite_eq_right_iff.mpr]; omega
  simp_rw [hsum_j1]
  rw [← Finset.sum_filter]
  have hrange_b : (Finset.range (eStar.1 + 1)).filter (· ≤ e.2) =
      (Finset.range (e.2 + 1)).filter (· ≤ eStar.1) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hrange_b, Finset.sum_filter]
  have hrew : ∀ b ∈ Finset.range (e.2 + 1),
      (if b ≤ eStar.1 then
        (2 : ℤ) ^ e.2 * ((-1 : ℤ) ^ b * (Nat.choose eStar.1 b : ℤ) *
          (Nat.choose eStar₀ (e.2 - b) : ℤ)) *
          (∑ j₁ ∈ Finset.range (e.1 + 1),
            (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
              (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ))
      else 0) =
      (2 : ℤ) ^ e.2 *
        (∑ j₁ ∈ Finset.range (e.1 + 1),
          (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
            (Nat.choose (eStar₀ + eStar.1 - e.2) (e.1 - j₁) : ℤ)) *
        ((-1 : ℤ) ^ b * (Nat.choose eStar.1 b : ℤ) * (Nat.choose eStar₀ (e.2 - b) : ℤ)) := by
    intro b _
    split_ifs with hle
    · ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]; ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  rfl

/-- **Theorem 11** (`\label{MacWilliamsShape}`, Trinker 2009): MacWilliams shape identity for
binary `[n × 2, k]` NRT metric codes, relating the shape distribution `(𝒜'_e)` of `C^{⊥_N}` to
`(𝒜_{e★})` of `C`. -/
theorem nrt_macWilliams_shape_two_col {n : ℕ}
    (C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2)))
    {e : ℕ × ℕ} (he : e ∈ shapeSimplex2 n) :
    (2 ^ Module.finrank (ZMod 2) C : ℤ) * (shapeDist2 (nrtDual C) e : ℤ) =
      ∑ eStar ∈ shapeSimplex2 n, nrtShapeCoeff2 n e eStar * (shapeDist2 C eStar : ℤ) := by
  classical
  let V := Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ nrtShape2 v = e
  have h1 : ∑ u : C, ∑ v ∈ V, chi2 (nrtInner u.1 v) =
      (2 ^ Module.finrank (ZMod 2) C : ℤ) * (shapeDist2 (nrtDual C) e : ℤ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun v _ ↦ sum_chi2_code C v]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold shapeDist2 V
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have h2 : ∑ u : C, ∑ v ∈ V, chi2 (nrtInner u.1 v) =
      ∑ eStar ∈ shapeSimplex2 n, nrtShapeCoeff2 n e eStar * (shapeDist2 C eStar : ℤ) := by
    rw [Finset.sum_congr rfl fun u _ ↦ sum_chi2_nrtInner_shape_eq u.1 he]
    let U := Finset.univ.filter fun u : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ u ∈ C
    have hsub : ∑ u : C, nrtShapeCoeff2 n e (nrtShape2 u.1) =
        ∑ u ∈ U, nrtShapeCoeff2 n e (nrtShape2 u) := by
      rw [Finset.sum_subtype U (p := (· ∈ C)) (fun _ ↦ by simp [U])
        (fun u ↦ nrtShapeCoeff2 n e (nrtShape2 u))]
    rw [hsub]
    have hU_part : U = (shapeSimplex2 n).biUnion fun eStar ↦
        Finset.univ.filter fun u : Matrix (Fin n) (Fin 2) (ZMod 2) ↦
          u ∈ C ∧ nrtShape2 u = eStar := by
      ext u
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hu ↦ ⟨nrtShape2 u, nrtShape2_mem_shapeSimplex2 u, hu, rfl⟩,
        fun ⟨_, _, hu, _⟩ ↦ hu⟩
    rw [hU_part, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun eStar _ ↦ ?_
      have hconst : ∀ u ∈ Finset.univ.filter (fun u : Matrix (Fin n) (Fin 2) (ZMod 2) ↦
          u ∈ C ∧ nrtShape2 u = eStar),
          nrtShapeCoeff2 n e (nrtShape2 u) = nrtShapeCoeff2 n e eStar := by
        intro u hu
        rw [(Finset.mem_filter.mp hu).2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    · intro e₁ _ e₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter] at hu1 hu2
      exact hne (hu1.2.2.symm.trans hu2.2.2)
  exact h1.symm.trans h2

/-- **Erratum 3 counterexample** (`arXiv:2302.02037v1`, Section 4.2, Theorem 11): the printed
formula for `B_e(e★)` has upper binomial parameter `∑_{r=0}^{2-t} e★_r - ∑_{r=t+1}^{2} e★_r`, which
for `t = 1` evaluates to `e★₀ + e★₁ - e★₂` instead of `e★₀ + e★₁ - e₂`. For `n = 2`, `C = ⊥`
(`dim C = 0`, `C^{⊥_N} = ⊤`), and `e = (1, 1)`, `2^0 * 𝒜'_{(1,1)} = 4` matches the corrected
formula (`4`), whereas the printed formula gives `8`. -/
theorem erratum3_counterexample :
    let C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) := ⊥
    let printedCoeff := fun (n : ℕ) (e eStar : ℕ × ℕ) ↦
      let eStar₀ := shapeZeroCount n eStar
      (2 : ℤ) ^ e.2 *
        (∑ j₁ ∈ Finset.range (e.1 + 1),
          (-1 : ℤ) ^ j₁ * (Nat.choose eStar.2 j₁ : ℤ) *
            (Nat.choose (eStar₀ + eStar.1 - eStar.2) (e.1 - j₁) : ℤ)) *
        (∑ j₂ ∈ Finset.range (e.2 + 1),
          (-1 : ℤ) ^ j₂ * (Nat.choose eStar.1 j₂ : ℤ) *
            (Nat.choose eStar₀ (e.2 - j₂) : ℤ))
    (2 ^ Module.finrank (ZMod 2) C : ℤ) * (shapeDist2 (nrtDual C) (1, 1) : ℤ) = 4 ∧
      (∑ eStar ∈ shapeSimplex2 2,
        nrtShapeCoeff2 2 (1, 1) eStar * (shapeDist2 C eStar : ℤ)) = 4 ∧
      (∑ eStar ∈ shapeSimplex2 2,
        printedCoeff 2 (1, 1) eStar * (shapeDist2 C eStar : ℤ)) = 8 := by
  classical
  have hcard_dual : shapeDist2 (nrtDual (⊥ : Submodule (ZMod 2)
      (Matrix (Fin 2) (Fin 2) (ZMod 2)))) (1, 1) = 4 := by
    have hdual : nrtDual (⊥ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) = ⊤ := by
      ext v; simp [mem_nrtDual, nrtInner_def]
    rw [hdual]
    have heq : (Finset.univ.filter fun v : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
        v ∈ (⊤ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
        nrtShape2 v = (1, 1)) =
        Finset.univ.filter fun v : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ nrtShape2 v = (1, 1) := by
      ext v; simp
    unfold shapeDist2
    rw [heq, card_nrtShape2_eq (by decide)]
    decide
  have hcard_bot : ∀ eStar : ℕ × ℕ,
      shapeDist2 (⊥ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) eStar =
        if eStar = (0, 0) then 1 else 0 := by
    intro eStar
    unfold shapeDist2
    split_ifs with he0
    · subst he0
      have heq : (Finset.univ.filter fun v : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
          v ∈ (⊥ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
          nrtShape2 v = (0, 0)) = {0} := by
        ext v; simp
      rw [heq]; decide
    · have heq : (Finset.univ.filter fun v : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
          v ∈ (⊥ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
          nrtShape2 v = eStar) = ∅ := by
        ext v; simp only [Submodule.mem_bot, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl; rw [nrtShape2_zero]; exact Ne.symm he0
      rw [heq]; decide
  dsimp only
  rw [finrank_bot, pow_zero, one_mul, hcard_dual]
  simp only [hcard_bot]
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- **Theorem 12** (Section 4.2): linear programming inequality for a binary `[n × 2, k]` NRT-LCD
code `C` at any nonzero shape `e ∈ Δ_{n,2} \ {(0, 0)}`, corrected with the `2^{e₂}` factor on the
trinomial count and the `e ≠ (0, 0)` hypothesis. -/
theorem nrt_lcd_lp_bound_two_col {n : ℕ}
    {C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2))}
    (hlcd : IsNRTLCD C) {e : ℕ × ℕ} (he : e ∈ shapeSimplex2 n) (he0 : e ≠ (0, 0)) :
    (2 ^ Module.finrank (ZMod 2) C : ℤ) * (shapeDist2 C e : ℤ) ≤
      ∑ eStar ∈ shapeSimplex2 n,
        (shapeDist2 C eStar : ℤ) *
          ((multinomial3 n (shapeZeroCount n e) e.1 e.2 * 2 ^ e.2 : ℤ) -
            nrtShapeCoeff2 n e eStar) := by
  classical
  let SC := Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ v ∈ C ∧ nrtShape2 v = e
  let SD := Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦
    v ∈ nrtDual C ∧ nrtShape2 v = e
  let SAll := Finset.univ.filter fun v : Matrix (Fin n) (Fin 2) (ZMod 2) ↦ nrtShape2 v = e
  have hdisj : Disjoint SC SD := by
    rw [Finset.disjoint_left]
    intro v hvC hvD
    simp only [SC, SD, Finset.mem_filter] at hvC hvD
    have hmem : v ∈ C ⊓ nrtDual C := ⟨hvC.2.1, hvD.2.1⟩
    rw [(isNRTLCD_iff_inf_eq_bot C).mp hlcd, Submodule.mem_bot] at hmem
    have hshape0 : nrtShape2 v = (0, 0) := (nrtShape2_eq_zero_iff v).mpr hmem
    exact he0 (hvC.2.2.symm.trans hshape0)
  have hsub : SC ∪ SD ⊆ SAll := by
    intro v hv
    simp only [SC, SD, SAll, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with h | h
    · exact h.2
    · exact h.2
  have hcard_le : shapeDist2 C e + shapeDist2 (nrtDual C) e ≤
      multinomial3 n (shapeZeroCount n e) e.1 e.2 * 2 ^ e.2 := by
    have h1 : (SC ∪ SD).card ≤ SAll.card := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have hSC : SC.card = shapeDist2 C e := rfl
    have hSD : SD.card = shapeDist2 (nrtDual C) e := rfl
    rw [hSC, hSD, card_nrtShape2_eq he] at h1
    exact h1
  have hcard_int : (shapeDist2 C e : ℤ) + (shapeDist2 (nrtDual C) e : ℤ) ≤
      (multinomial3 n (shapeZeroCount n e) e.1 e.2 * 2 ^ e.2 : ℤ) := by
    exact_mod_cast hcard_le
  set k := Module.finrank (ZMod 2) C
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcard_int hpos
  have hmac := nrt_macWilliams_shape_two_col C he
  have hsum2k : (2 : ℤ) ^ k = ∑ eStar ∈ shapeSimplex2 n, (shapeDist2 C eStar : ℤ) := by
    exact_mod_cast (sum_shapeDist2_eq_two_pow C).symm
  calc (2 ^ k : ℤ) * (shapeDist2 C e : ℤ)
      ≤ (2 : ℤ) ^ k * (multinomial3 n (shapeZeroCount n e) e.1 e.2 * 2 ^ e.2 : ℤ) -
          ((2 ^ k : ℤ) * (shapeDist2 (nrtDual C) e : ℤ)) := by linarith
    _ = (∑ eStar ∈ shapeSimplex2 n, (shapeDist2 C eStar : ℤ)) *
          (multinomial3 n (shapeZeroCount n e) e.1 e.2 * 2 ^ e.2 : ℤ) -
          ∑ eStar ∈ shapeSimplex2 n, nrtShapeCoeff2 n e eStar * (shapeDist2 C eStar : ℤ) := by
        rw [hmac, ← hsum2k]
    _ = ∑ eStar ∈ shapeSimplex2 n,
          (shapeDist2 C eStar : ℤ) *
            ((multinomial3 n (shapeZeroCount n e) e.1 e.2 * 2 ^ e.2 : ℤ) -
              nrtShapeCoeff2 n e eStar) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun eStar _ ↦ ?_
        ring

/-- **Erratum 4 counterexample** (`arXiv:2302.02037v1`, Section 4.2, Theorem 12): on the
`[1 × 2, 2]` NRT-LCD code `C = ⊤`, (1) at `e = (0, 0)` (excluded by `e ≠ (0, 0)` since
`0 ∈ C ∩ C^{⊥_N}`), `2^2 * 𝒜_{(0,0)} = 4 > 0`; (2) at `e = (0, 1)`, omitting the `2^{e₂}` factor
on the multinomial count gives `2^2 * 𝒜_{(0,1)} = 8 > 4`. -/
theorem erratum4_counterexample :
    let C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2)) := ⊤
    IsNRTLCD C ∧
      ((2 ^ Module.finrank (ZMod 2) C : ℤ) * (shapeDist2 C (0, 0) : ℤ) = 4 ∧
        (∑ eStar ∈ shapeSimplex2 1,
          (shapeDist2 C eStar : ℤ) *
            ((multinomial3 1 (shapeZeroCount 1 (0, 0)) 0 0 * 2 ^ 0 : ℤ) -
              nrtShapeCoeff2 1 (0, 0) eStar)) = 0) ∧
      ((2 ^ Module.finrank (ZMod 2) C : ℤ) * (shapeDist2 C (0, 1) : ℤ) = 8 ∧
        (∑ eStar ∈ shapeSimplex2 1,
          (shapeDist2 C eStar : ℤ) *
            ((multinomial3 1 (shapeZeroCount 1 (0, 1)) 0 1 : ℤ) -
              nrtShapeCoeff2 1 (0, 1) eStar)) = 4) := by
  classical
  have hlcd : IsNRTLCD (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) := by
    rw [isNRTLCD_iff_inf_eq_bot, top_inf_eq]
    ext v
    simp only [mem_nrtDual, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
    constructor
    · intro hv
      ext i j
      fin_cases i
      fin_cases j
      · have h0 := hv (Matrix.of fun _ l ↦ if l = 1 then 1 else 0)
        simpa [nrtInner_def, Fin.rev] using h0
      · have h1 := hv (Matrix.of fun _ l ↦ if l = 0 then 1 else 0)
        simpa [nrtInner_def, Fin.rev] using h1
    · rintro rfl v; simp [nrtInner_def]
  have hdim : Module.finrank (ZMod 2)
      (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) = 2 := by
    rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self]
  have hdist : ∀ e ∈ shapeSimplex2 1,
      shapeDist2 (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) e =
        multinomial3 1 (shapeZeroCount 1 e) e.1 e.2 * 2 ^ e.2 := by
    intro e he
    have heq : (Finset.univ.filter fun v : Matrix (Fin 1) (Fin 2) (ZMod 2) ↦
        v ∈ (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) ∧ nrtShape2 v = e) =
        Finset.univ.filter fun v : Matrix (Fin 1) (Fin 2) (ZMod 2) ↦ nrtShape2 v = e := by
      ext v; simp
    unfold shapeDist2
    rw [heq, card_nrtShape2_eq he]
  have hsimp : shapeSimplex2 1 = {(0, 0), (1, 0), (0, 1)} := by decide
  dsimp only
  refine ⟨hlcd, ?_, ?_⟩
  · refine ⟨by rw [hdim, hdist (0, 0) (by decide)]; decide, ?_⟩
    rw [hsimp]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, and_false,
      or_self, not_false_eq_true, Finset.sum_insert, one_ne_zero, false_and, Finset.sum_singleton]
    rw [hdist (0, 0) (by decide), hdist (1, 0) (by decide), hdist (0, 1) (by decide)]
    decide
  · refine ⟨by rw [hdim, hdist (0, 1) (by decide)]; decide, ?_⟩
    rw [hsimp]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, and_false,
      or_self, not_false_eq_true, Finset.sum_insert, one_ne_zero, false_and, Finset.sum_singleton]
    rw [hdist (0, 0) (by decide), hdist (1, 0) (by decide), hdist (0, 1) (by decide)]
    decide

end MacWilliamsAndLP

/-! ### 3. Recursive constructions of binary NRT-LCD codes (Section 5, Theorems 13 & 14) -/

section Constructions

/-- Bordered row helper `[a | v | b] : Fin (s + 2) → ZMod 2`. -/
def extendCol {s : ℕ} (a : ZMod 2) (v : Fin s → ZMod 2) (b : ZMod 2)
    (j : Fin (s + 2)) : ZMod 2 :=
  if h0 : j.val = 0 then a
  else if hs : j.val < s + 1 then v ⟨j.val - 1, by omega⟩
  else b

private lemma extendCol_zero {s : ℕ} (a : ZMod 2) (v : Fin s → ZMod 2) (b : ZMod 2) :
    extendCol a v b 0 = a := by
  simp [extendCol]

private lemma extendCol_last {s : ℕ} (a : ZMod 2) (v : Fin s → ZMod 2) (b : ZMod 2) :
    extendCol a v b ⟨s + 1, by omega⟩ = b := by
  simp [extendCol]

private lemma extendCol_mid {s : ℕ} (a : ZMod 2) (v : Fin s → ZMod 2) (b : ZMod 2) (m : Fin s) :
    extendCol a v b ⟨m.val + 1, by omega⟩ = v m := by
  have hm : m.val + 1 < s + 1 := by omega
  simp [extendCol, hm]

private lemma sum_fin_add_two {M : Type*} [AddCommMonoid M] (s : ℕ) (f : Fin (s + 2) → M) :
    ∑ j : Fin (s + 2), f j =
      f 0 + (∑ m : Fin s, f ⟨m.val + 1, by omega⟩) + f ⟨s + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  abel

private lemma extendCol_inner {s : ℕ} (a₁ b₁ a₂ b₂ : ZMod 2) (v₁ v₂ : Fin s → ZMod 2) :
    ∑ j : Fin (s + 2), extendCol a₁ v₁ b₁ j * extendCol a₂ v₂ b₂ (Fin.rev j) =
      a₁ * b₂ + (∑ m : Fin s, v₁ m * v₂ (Fin.rev m)) + b₁ * a₂ := by
  rw [sum_fin_add_two s]
  have hrev0 : Fin.rev (0 : Fin (s + 2)) = ⟨s + 1, by omega⟩ := by ext; simp [Fin.rev]
  have hrev_last : Fin.rev (⟨s + 1, by omega⟩ : Fin (s + 2)) = 0 := by ext; simp [Fin.rev]
  have hrev_mid : ∀ m : Fin s,
      Fin.rev (⟨m.val + 1, by omega⟩ : Fin (s + 2)) = ⟨(Fin.rev m).val + 1, by omega⟩ := by
    intro m; ext; simp [Fin.rev]; omega
  rw [hrev0, hrev_last, extendCol_zero, extendCol_last, extendCol_last, extendCol_zero]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hrev_mid m, extendCol_mid, extendCol_mid]

/-- Extended generator matrix `G(x) : Matrix (Fin (k + 1)) (Fin (s + 2)) (ZMod 2)` of
Theorem 13. -/
def extendGen1 {k s : ℕ} (G : Matrix (Fin k) (Fin s) (ZMod 2)) (x : Fin s → ZMod 2) :
    Matrix (Fin (k + 1)) (Fin (s + 2)) (ZMod 2) :=
  Matrix.of fun r j ↦
    Fin.cases (extendCol 1 x 0 j)
      (fun i ↦
        let α := ∑ m : Fin s, x m * G i (Fin.rev m)
        extendCol α (G i) α j) r

private lemma self_nrtInner_odd_half {s : ℕ} (hs : Odd s) (x : Fin s → ZMod 2)
    (hx_mid : x ⟨s / 2, Nat.div_lt_self hs.pos (by decide)⟩ = 1)
    (hx_hi : ∀ j : Fin s, s / 2 < j.val → x j = 0) :
    ∑ m : Fin s, x m * x (Fin.rev m) = 1 := by
  obtain ⟨t, rfl⟩ := hs
  have hhalf : (2 * t + 1) / 2 = t := by omega
  let mid : Fin (2 * t + 1) := ⟨t, by omega⟩
  rw [Finset.sum_eq_single mid]
  · have hrev : Fin.rev mid = mid := by ext; simp [mid, Fin.rev]; omega
    have hmid' : x mid = 1 := by
      convert hx_mid using 2
      ext; simp [mid, hhalf]
    rw [hrev, hmid', mul_one]
  · intro m _ hmne
    by_cases hgt : t < m.val
    · have hxm : x m = 0 := hx_hi m (by omega)
      rw [hxm, zero_mul]
    · have hlt : m.val < t := by
        have hne : m.val ≠ t := fun h ↦ hmne (Fin.ext h)
        omega
      have hrev_gt : (2 * t + 1) / 2 < (Fin.rev m).val := by simp [Fin.rev]; omega
      rw [hx_hi (Fin.rev m) hrev_gt, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ mid) hmem

/-- Block-diagonal product identity `G(x) * G(x)^∘ = diag(1, G * G^∘)` (Theorem 13). -/
theorem extendGen1_mul_circMatrix {k s : ℕ} (hs : Odd s)
    (G : Matrix (Fin k) (Fin s) (ZMod 2)) (x : Fin s → ZMod 2)
    (hx_mid : x ⟨s / 2, Nat.div_lt_self hs.pos (by decide)⟩ = 1)
    (hx_hi : ∀ j : Fin s, s / 2 < j.val → x j = 0) :
    extendGen1 G x * circMatrix (extendGen1 G x) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k)))
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k)))
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0 (G * circMatrix G)) := by
  let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
  have he_inr : ∀ i : Fin k, e (Sum.inr i) = i.succ := by intro i; ext; simp [e]
  suffices hsub : Matrix.submatrix (extendGen1 G x * circMatrix (extendGen1 G x)) e e =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0 (G * circMatrix G) by
    calc extendGen1 G x * circMatrix (extendGen1 G x)
        = Matrix.reindex e e
            (Matrix.submatrix (extendGen1 G x * circMatrix (extendGen1 G x)) e e) := by
          ext i j
          simp [Matrix.reindex_apply]
      _ = Matrix.reindex e e
            (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0 (G * circMatrix G)) := by
          rw [hsub]
  ext a b
  rcases a with ⟨a₀, ha₀⟩ | i₁ <;> rcases b with ⟨b₀, hb₀⟩ | i₂
  · have ha : (⟨a₀, ha₀⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    have hb : (⟨b₀, hb₀⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [ha, hb]
    simp only [Matrix.submatrix_apply, he0, Matrix.mul_apply, extendGen1, circMatrix_apply,
      Matrix.of_apply, Fin.cases_zero, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
    rw [extendCol_inner, self_nrtInner_odd_half hs x hx_mid hx_hi]
    ring
  · have ha : (⟨a₀, ha₀⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [ha]
    simp only [Matrix.submatrix_apply, he0, he_inr, Matrix.mul_apply, extendGen1, circMatrix_apply,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [extendCol_inner]
    set α := ∑ m : Fin s, x m * G i₂ (Fin.rev m)
    have h2 : α + α = 0 := CharTwo.add_self_eq_zero α
    calc 1 * α + α + 0 * α = α + α := by ring
      _ = 0 := h2
  · have hb : (⟨b₀, hb₀⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [hb]
    simp only [Matrix.submatrix_apply, he0, he_inr, Matrix.mul_apply, extendGen1, circMatrix_apply,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [extendCol_inner]
    have hcomm : ∑ m : Fin s, G i₁ m * x (Fin.rev m) = ∑ m : Fin s, x m * G i₁ (Fin.rev m) := by
      refine Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun m ↦ ?_
      simp [mul_comm]
    rw [hcomm]
    set α := ∑ m : Fin s, x m * G i₁ (Fin.rev m)
    have h2 : α + α = 0 := CharTwo.add_self_eq_zero α
    calc α * 0 + α + α * 1 = α + α := by ring
      _ = 0 := h2
  · simp only [Matrix.submatrix_apply, he_inr, Matrix.mul_apply, extendGen1, circMatrix_apply,
      Matrix.of_apply, Fin.cases_succ, Matrix.fromBlocks_apply₂₂]
    rw [extendCol_inner]
    set α₁ := ∑ m : Fin s, x m * G i₁ (Fin.rev m)
    set α₂ := ∑ m : Fin s, x m * G i₂ (Fin.rev m)
    have h2 : α₁ * α₂ + α₁ * α₂ = 0 := CharTwo.add_self_eq_zero _
    calc α₁ * α₂ + (∑ m : Fin s, G i₁ m * G i₂ (Fin.rev m)) + α₁ * α₂
        = (α₁ * α₂ + α₁ * α₂) + ∑ m : Fin s, G i₁ m * G i₂ (Fin.rev m) := by ring
      _ = ∑ m : Fin s, G i₁ m * G i₂ (Fin.rev m) := by rw [h2, zero_add]

/-- **Theorem 13**: if `G` generates a binary `[1 × s, k]` NRT-LCD code
with `s` odd and `x ∈ 𝔽₂^s` satisfies `x_{(s+1)/2} = 1` and `x_j = 0` for `j > (s+1)/2`, then
`G(x)` has linearly independent rows and generates a binary `[1 × (s + 2), k + 1]` NRT-LCD code. -/
theorem construction1_isNRTLCD {k s : ℕ} (hs : Odd s)
    {G : Matrix (Fin k) (Fin s) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) G.row)
    (hlcd : IsNRTLCD (blockCode (oneRowBlockMatrix G)))
    (x : Fin s → ZMod 2)
    (hx_mid : x ⟨s / 2, Nat.div_lt_self hs.pos (by decide)⟩ = 1)
    (hx_hi : ∀ j : Fin s, s / 2 < j.val → x j = 0) :
    LinearIndependent (ZMod 2) (extendGen1 G x).row ∧
      IsNRTLCD (blockCode (oneRowBlockMatrix (extendGen1 G x))) ∧
      Module.finrank (ZMod 2) (blockCode (oneRowBlockMatrix (extendGen1 G x))) = k + 1 := by
  have hli1 : LinearIndependent (ZMod 2) (oneRowBlockMatrix G).row := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha
    refine hli a ?_
    ext j
    simpa [Matrix.vecMul, dotProduct] using congrFun ha (0, j)
  have huG : IsUnit (G * circMatrix G) := by
    rw [← oneRowBlockMatrix_mul_daggerMatrix]
    exact (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mpr ⟨hli1, hlcd⟩
  have huGx : IsUnit (extendGen1 G x * circMatrix (extendGen1 G x)) := by
    rw [extendGen1_mul_circMatrix hs G x hx_mid hx_hi, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      ← Matrix.isUnit_iff_isUnit_det]
    exact huG
  rw [← oneRowBlockMatrix_mul_daggerMatrix] at huGx
  obtain ⟨hli2, hlcd2⟩ := (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix (extendGen1 G x))).mp huGx
  have hdim2 : Module.finrank (ZMod 2) (blockCode (oneRowBlockMatrix (extendGen1 G x))) = k + 1 :=
    (finrank_blockCode hli2).trans (Fintype.card_fin (k + 1))
  refine ⟨?_, hlcd2, hdim2⟩
  rw [Fintype.linearIndependent_iff] at hli2 ⊢
  intro a ha
  refine hli2 a ?_
  ext ⟨i, j⟩
  fin_cases i
  simpa [Matrix.vecMul, dotProduct] using congrFun ha j

/-- Non-vacuity witness for Theorem 13: extending the `[1 × 3, 1]` binary NRT-LCD code generated by
`G = [0 1 0]` with `x = (0, 1, 0)` yields a `[1 × 5, 2]` binary NRT-LCD code. -/
theorem construction1_witness_s3_k1 :
    let G : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0
    let x : Fin 3 → ZMod 2 := fun j ↦ if j.val = 1 then 1 else 0
    LinearIndependent (ZMod 2) (extendGen1 G x).row ∧
      IsNRTLCD (blockCode (oneRowBlockMatrix (extendGen1 G x))) ∧
      Module.finrank (ZMod 2) (blockCode (oneRowBlockMatrix (extendGen1 G x))) = 2 := by
  let G : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0
  let x : Fin 3 → ZMod 2 := fun j ↦ if j.val = 1 then 1 else 0
  have huG : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)).det = 1 := by decide
    rw [hdet]
    exact isUnit_one
  obtain ⟨hli1, hlcd1⟩ := (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp huG
  have hliG : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff] at hli1 ⊢
    intro a ha; refine hli1 a ?_; ext ⟨i, j⟩; fin_cases i
    simpa [Matrix.vecMul, dotProduct] using congrFun ha j
  obtain ⟨hli2, hlcd2, hdim2⟩ := construction1_isNRTLCD (by decide : Odd 3) hliG hlcd1 x
    (by decide) (by intro j hj; fin_cases j <;> simp at hj; decide)
  exact ⟨hli2, hlcd2, hdim2⟩

/-- `n`-fold horizontal block repetition `G_{(n)} = [M | M | ⋯ | M]` of Theorem 14. -/
def repeatBlockGen (n : ℕ) {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) :
    Matrix (Fin r) (Fin n × Fin c) (ZMod 2) :=
  Matrix.of fun i p ↦ M i p.2

/-- Block Gram-dagger product identity `G_{(n)} * G_{(n)}^† = n • (M * M^∘)` (Theorem 14). -/
theorem repeatBlockGen_mul_daggerMatrix (n : ℕ) {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (ZMod 2)) :
    repeatBlockGen n M * daggerMatrix (repeatBlockGen n M) =
      (n : ZMod 2) • (M * circMatrix M) := by
  ext i j
  simp only [Matrix.mul_apply, repeatBlockGen, daggerMatrix_apply, circMatrix_apply,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 14**: under the hypotheses of Theorem 13 and `Odd n`,
the repeated block generator matrix `G_{(n)} = [G(x) | ⋯ | G(x)]` has linearly independent rows
and generates a binary `[n × (s + 2), k + 1]` NRT-LCD code. -/
theorem construction2_isNRTLCD {n k s : ℕ} (hn : Odd n) (hs : Odd s)
    {G : Matrix (Fin k) (Fin s) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) G.row)
    (hlcd : IsNRTLCD (blockCode (oneRowBlockMatrix G)))
    (x : Fin s → ZMod 2)
    (hx_mid : x ⟨s / 2, Nat.div_lt_self hs.pos (by decide)⟩ = 1)
    (hx_hi : ∀ j : Fin s, s / 2 < j.val → x j = 0) :
    LinearIndependent (ZMod 2) (repeatBlockGen n (extendGen1 G x)).row ∧
      IsNRTLCD (blockCode (repeatBlockGen n (extendGen1 G x))) ∧
      Module.finrank (ZMod 2) (blockCode (repeatBlockGen n (extendGen1 G x))) = k + 1 := by
  have hli1 : LinearIndependent (ZMod 2) (oneRowBlockMatrix G).row := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha; refine hli a ?_; ext j
    simpa [Matrix.vecMul, dotProduct] using congrFun ha (0, j)
  have huG : IsUnit (G * circMatrix G) := by
    rw [← oneRowBlockMatrix_mul_daggerMatrix]
    exact (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mpr ⟨hli1, hlcd⟩
  have huGx : IsUnit (extendGen1 G x * circMatrix (extendGen1 G x)) := by
    rw [extendGen1_mul_circMatrix hs G x hx_mid hx_hi, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      ← Matrix.isUnit_iff_isUnit_det]
    exact huG
  have hn_cast : (n : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hn
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2]
    ring
  have huGn : IsUnit (repeatBlockGen n (extendGen1 G x) *
      daggerMatrix (repeatBlockGen n (extendGen1 G x))) := by
    rw [repeatBlockGen_mul_daggerMatrix, hn_cast, one_smul]
    exact huGx
  obtain ⟨hli2, hlcd2⟩ := (isUnit_mul_daggerMatrix_iff (repeatBlockGen n (extendGen1 G x))).mp huGn
  exact ⟨hli2, hlcd2, (finrank_blockCode hli2).trans (Fintype.card_fin (k + 1))⟩

/-- Non-vacuity witness for Theorem 14: repeating `G(x)` `n = 3` times for `s = 3, k = 1` yields a
binary `[3 × 5, 2]` NRT-LCD code. -/
theorem construction2_witness_n3_s3_k1 :
    let G : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0
    let x : Fin 3 → ZMod 2 := fun j ↦ if j.val = 1 then 1 else 0
    LinearIndependent (ZMod 2) (repeatBlockGen 3 (extendGen1 G x)).row ∧
      IsNRTLCD (blockCode (repeatBlockGen 3 (extendGen1 G x))) ∧
      Module.finrank (ZMod 2) (blockCode (repeatBlockGen 3 (extendGen1 G x))) = 2 := by
  let G : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0
  let x : Fin 3 → ZMod 2 := fun j ↦ if j.val = 1 then 1 else 0
  have huG : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)).det = 1 := by decide
    rw [hdet]
    exact isUnit_one
  obtain ⟨hli1, hlcd1⟩ := (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp huG
  have hliG : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff] at hli1 ⊢
    intro a ha; refine hli1 a ?_; ext ⟨i, j⟩; fin_cases i
    simpa [Matrix.vecMul, dotProduct] using congrFun ha j
  obtain ⟨hli2, hlcd2, hdim2⟩ := construction2_isNRTLCD (by decide : Odd 3) (by decide : Odd 3)
    hliG hlcd1 x (by decide) (by intro j hj; fin_cases j <;> simp at hj; decide)
  exact ⟨hli2, hlcd2, hdim2⟩

end Constructions

end Papers.arxiv_2302_02037
