/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06739.HoughLemmas

/-!
# Hough's Ratio Lemma and Diagonal Error-to-Main Dominance

Formalizes under standard Lean axioms Hough's Ratio Lemma (`\label{lem: ratio}`, lines 239–244
and 249 of `main.tex`) and the asymptotic dominance $E / M \to 0$
between `Papers.arxiv_2303_06739.diagonalErrorTerm` and
`Papers.arxiv_2303_06739.diagonalMainTerm` for Max Wenqiang Xu and Daodao Yang,
*Extreme values of Dirichlet polynomials with multiplicative coefficients*
(`main.tex`).

## Main declarations

- **Hough's ratio estimate `\label{lem: ratio}` and $E / M \to 0$**:
  - `Papers.arxiv_2303_06739.hough_ratio_le_exp`
  - `Papers.arxiv_2303_06739.hough_ratio_le_exp_thirty_two`
  - `Papers.arxiv_2303_06739.diagonalErrorTerm_le_mul_diagonalMainTerm`

## Source correspondence

- `main.tex` (Section 2, lines 239–244 and 249):
  - Lines 239–244:
    `Papers.arxiv_2303_06739.hough_ratio_le_exp`,
    `Papers.arxiv_2303_06739.hough_ratio_le_exp_thirty_two`.
  - Line 249:
    `Papers.arxiv_2303_06739.diagonalErrorTerm_le_mul_diagonalMainTerm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory Filter Finset
open scoped Topology

/-! ### Hough's Ratio Lemma and $E / M \to 0$ -/

section RatioLemma

private lemma sum_coprime_triple_F_eq_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (u v : ℕ → ℝ) :
    let S := sqfreeNumbersOfPrimes P
    ∑ m₁ ∈ S, ∑ m₂ ∈ S, (if Nat.Coprime m₁ m₂ then sqfreeMultR v m₁ * sqfreeMultR v m₂ *
      ∑ g ∈ S.filter (fun g ↦ Nat.Coprime g (m₁ * m₂)), sqfreeMultR u g else 0) =
      ∏ p ∈ P, (1 + u p + 2 * v p) := by
  classical
  dsimp only
  let S := sqfreeNumbersOfPrimes P
  have hF_sum : ∀ m₁ m₂ : ℕ, (if Nat.Coprime m₁ m₂ then sqfreeMultR v m₁ * sqfreeMultR v m₂ *
      ∑ g ∈ S.filter (fun g ↦ Nat.Coprime g (m₁ * m₂)), sqfreeMultR u g else 0) =
      ∑ g ∈ S, if Nat.Coprime m₁ m₂ ∧ Nat.Coprime g (m₁ * m₂) then
        sqfreeMultR u g * (sqfreeMultR v m₁ * sqfreeMultR v m₂) else 0 := fun m₁ m₂ ↦ by
    split_ifs with hcop
    · rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      split_ifs with hg hpair hpair
      · ring
      · exact absurd ⟨hcop, hg⟩ hpair
      · exact absurd hpair.2 hg
      · rfl
    · refine (Finset.sum_eq_zero fun g _ ↦ ?_).symm
      split_ifs with hpair
      · exact absurd hpair.1 hcop
      · rfl
  have h_rewrite : ∑ m₁ ∈ S, ∑ m₂ ∈ S, (if Nat.Coprime m₁ m₂ then
        sqfreeMultR v m₁ * sqfreeMultR v m₂ *
          ∑ g ∈ S.filter (fun g ↦ Nat.Coprime g (m₁ * m₂)), sqfreeMultR u g else 0) =
      ∑ g ∈ S, sqfreeMultR u g * ∑ m₁ ∈ S.filter (Nat.Coprime · g),
        ∑ m₂ ∈ S.filter (fun m₂ ↦ Nat.Coprime m₂ g ∧ Nat.Coprime m₂ m₁),
          sqfreeMultR v m₁ * sqfreeMultR v m₂ := by
    simp_rw [hF_sum]
    calc ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ g ∈ S,
            (if Nat.Coprime m₁ m₂ ∧ Nat.Coprime g (m₁ * m₂) then
              sqfreeMultR u g * (sqfreeMultR v m₁ * sqfreeMultR v m₂) else 0)
        = ∑ m₁ ∈ S, ∑ g ∈ S, ∑ m₂ ∈ S, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ g ∈ S, ∑ m₁ ∈ S, ∑ m₂ ∈ S, _ := Finset.sum_comm
      _ = ∑ g ∈ S, sqfreeMultR u g * ∑ m₁ ∈ S.filter (Nat.Coprime · g),
            ∑ m₂ ∈ S.filter (fun m₂ ↦ Nat.Coprime m₂ g ∧ Nat.Coprime m₂ m₁),
              sqfreeMultR v m₁ * sqfreeMultR v m₂ := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          have hiff : ∀ m₂, Nat.Coprime m₁ m₂ ∧ Nat.Coprime g (m₁ * m₂) ↔
              Nat.Coprime m₁ g ∧ (Nat.Coprime m₂ g ∧ Nat.Coprime m₂ m₁) := fun m₂ ↦ by
            rw [Nat.coprime_mul_iff_right]
            exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2.symm, h3.symm, h1.symm⟩,
              fun ⟨h1, h2, h3⟩ ↦ ⟨h3.symm, h1.symm, h2.symm⟩⟩
          by_cases hm₁ : Nat.Coprime m₁ g
          · rw [ite_eq_left hm₁, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd ((hiff m₂).mp h1).2 h2
            · exact absurd ((hiff m₂).mpr ⟨hm₁, h2⟩) h1
            · rw [mul_zero]
          · rw [ite_eq_right hm₁, mul_zero]
            refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
            split_ifs with h1
            · exact absurd ((hiff m₂).mp h1).1 hm₁
            · rfl
  rw [h_rewrite, sum_coprime_pairs_sqfreeMultR hP u v v]
  exact Finset.prod_congr rfl fun p _ ↦ by ring

private lemma hough_ratio_num_le {X z α : ℝ} :
    (∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
      if Nat.Coprime m₁ m₂ then
        resonatorCoeff X m₁ * resonatorCoeff X m₂ /
            (((m₁ : ℝ) * (m₂ : ℝ)) ^ (1 / 2 - α)) *
          ∑' g : ℕ, if Nat.Coprime g (m₁ * m₂) then
            (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α
          else 0
      else 0) ≤
      ∏ p ∈ resonatorPrimes X,
        (1 + (resonatorPrimeCoeff X p) ^ 2 * (p : ℝ) ^ α +
          2 * (resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α))) := by
  classical
  let P := resonatorPrimes X; let S := sqfreeNumbersOfPrimes P
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ prime_of_mem_resonatorPrimes hp
  let u : ℕ → ℝ := fun p ↦ (resonatorPrimeCoeff X p) ^ 2 * (p : ℝ) ^ α
  let v : ℕ → ℝ := fun p ↦ resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α)
  let F : ℕ → ℕ → ℝ := fun m₁ m₂ ↦ if Nat.Coprime m₁ m₂ then
    sqfreeMultR v m₁ * sqfreeMultR v m₂ *
      ∑ g ∈ S.filter (fun g ↦ Nat.Coprime g (m₁ * m₂)), sqfreeMultR u g else 0
  have hF_nn : ∀ m₁ m₂ : ℕ, 0 ≤ F m₁ m₂ := fun m₁ m₂ ↦ by
    dsimp [F]; split_ifs
    · refine mul_nonneg (mul_nonneg ?_ ?_) (Finset.sum_nonneg fun g _ ↦ ?_) <;>
        exact sqfreeMultR_nonneg (fun p _ ↦ by positivity [resonatorPrimeCoeff_nonneg X p]) _
    · exact le_rfl
  have h_tsum_eq : ∀ m₁ m₂ : ℕ,
      (∑' g : ℕ, if Nat.Coprime g (m₁ * m₂) then (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0) =
        ∑ g ∈ S.filter (fun g ↦ Nat.Coprime g (m₁ * m₂)), sqfreeMultR u g := fun m₁ m₂ ↦ by
    have hfin : (∑' g : ℕ, if Nat.Coprime g (m₁ * m₂) then
          (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0) =
        ∑ g ∈ S.filter (fun g ↦ Nat.Coprime g (m₁ * m₂)),
          if Nat.Coprime g (m₁ * m₂) then (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0 := by
      refine tsum_eq_sum fun g hg ↦ ?_
      rw [Finset.mem_filter, not_and] at hg
      by_cases hg_mem : g ∈ S
      · rw [ite_eq_right (hg hg_mem)]
      · simp [resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X hg_mem]
    rw [hfin]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [ite_eq_left (Finset.mem_filter.mp hg).2, resonatorCoeff_def, sqfreeMultR_sq_mul_rpow]
  have h_term_eq : ∀ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∀ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
      (if Nat.Coprime m₁ m₂ then resonatorCoeff X m₁ * resonatorCoeff X m₂ /
          (((m₁ : ℝ) * (m₂ : ℝ)) ^ (1 / 2 - α)) *
        ∑' g : ℕ, if Nat.Coprime g (m₁ * m₂) then (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0
      else 0) = if m₁ ∈ S ∧ m₂ ∈ S then F m₁ m₂ else 0 := fun m₁ _ m₂ _ ↦ by
    by_cases hmem : m₁ ∈ S ∧ m₂ ∈ S
    · rw [ite_eq_left hmem]; dsimp [F]; split_ifs
      · rw [h_tsum_eq m₁ m₂, Real.mul_rpow (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂),
          ← div_mul_div_comm]
        simp_rw [resonatorCoeff_def, sqfreeMultR_div_rpow]; rfl
      · rfl
    · rw [ite_eq_right hmem]; split_ifs
      · rcases not_and_or.mp hmem with hm₁ | hm₂ <;>
          simp [resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X ‹_›]
      · rfl
  have h_sub_sum :
      (∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
        if m₁ ∈ S ∧ m₂ ∈ S then F m₁ m₂ else 0) ≤ ∑ m₁ ∈ S, ∑ m₂ ∈ S, F m₁ m₂ := by
    have h_inner_le : ∀ m₁ ∈ Finset.Icc 1 ⌊z⌋₊,
        (∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊, if m₁ ∈ S ∧ m₂ ∈ S then F m₁ m₂ else 0) ≤
          if m₁ ∈ S then ∑ m₂ ∈ S, F m₁ m₂ else 0 := fun m₁ _ ↦ by
      by_cases hm₁ : m₁ ∈ S
      · rw [ite_eq_left hm₁]
        have h_eq : ∑ m₂ ∈ (Finset.Icc 1 ⌊z⌋₊) ∩ S, F m₁ m₂ =
            ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊, if m₁ ∈ S ∧ m₂ ∈ S then F m₁ m₂ else 0 := by
          refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left ?_ ?_
          · intro m₂ hm₂; rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hm₂
            split_ifs with h
            · exact absurd h.2 (hm₂.2 hm₂.1)
            · rfl
          · intro m₂ hm₂; split_ifs with h
            · rfl
            · exact absurd ⟨hm₁, (Finset.mem_inter.mp hm₂).2⟩ h
        rw [← h_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun m₂ _ _ ↦ hF_nn m₁ m₂
      · rw [ite_eq_right hm₁]; simp [hm₁]
    have h_outer_eq : ∑ m₁ ∈ (Finset.Icc 1 ⌊z⌋₊) ∩ S, ∑ m₂ ∈ S, F m₁ m₂ =
        ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, if m₁ ∈ S then ∑ m₂ ∈ S, F m₁ m₂ else 0 := by
      refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left ?_ ?_
      · intro m₁ hm₁; rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hm₁
        split_ifs with h
        · exact absurd h (hm₁.2 hm₁.1)
        · rfl
      · intro m₁ hm₁; split_ifs with h
        · rfl
        · exact absurd (Finset.mem_inter.mp hm₁).2 h
    calc (∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
            (if m₁ ∈ S ∧ m₂ ∈ S then F m₁ m₂ else 0))
        ≤ ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, (if m₁ ∈ S then ∑ m₂ ∈ S, F m₁ m₂ else 0) :=
          Finset.sum_le_sum h_inner_le
      _ = ∑ m₁ ∈ (Finset.Icc 1 ⌊z⌋₊) ∩ S, ∑ m₂ ∈ S, F m₁ m₂ := h_outer_eq.symm
      _ ≤ ∑ m₁ ∈ S, ∑ m₂ ∈ S, F m₁ m₂ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun m₁ _ _ ↦ Finset.sum_nonneg fun m₂ _ ↦ hF_nn m₁ m₂
  calc ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊, _
      = ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
          if m₁ ∈ S ∧ m₂ ∈ S then F m₁ m₂ else 0 :=
        Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦
          h_term_eq m₁ hm₁ m₂ hm₂
    _ ≤ ∑ m₁ ∈ S, ∑ m₂ ∈ S, F m₁ m₂ := h_sub_sum
    _ = ∏ p ∈ P, (1 + u p + 2 * v p) := sum_coprime_triple_F_eq_prod hP u v

private lemma hough_ratio_den_ge {X : ℝ}
    (h_half_X : (1 / 2 : ℝ) *
        ∏ p ∈ resonatorPrimes X, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) :
    (1 / 4 : ℝ) * ∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2 +
        2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) ≤
      (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 *
        ∑' d : ℕ, (resonatorCoeff X d) ^ 2 := by
  let P := resonatorPrimes X
  have hprod_nn :
      0 ≤ (1 / 2 : ℝ) * ∏ p ∈ P, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun p _ ↦ by
      linarith [div_nonneg (resonatorTiltedPrimeCoeff_nonneg X p) (Real.sqrt_nonneg (p : ℝ))])
  have hsq_ge :
      (1 / 4 : ℝ) * ∏ p ∈ P, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2 ≤
        (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ hprod_nn h_half_X 2
    rwa [mul_pow, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, ← Finset.prod_pow] at h1
  have h_prod_mul :
      (∏ p ∈ P, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2) *
          ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2) =
        ∏ p ∈ P, ((1 + (resonatorPrimeCoeff X p) ^ 2) *
          (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ ↦ by ring
  have h_fac_ge : ∀ p ∈ P,
      1 + (resonatorPrimeCoeff X p) ^ 2 + 2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ≤
        (1 + (resonatorPrimeCoeff X p) ^ 2) *
          (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2 := fun p _ ↦ by
    let t_div := resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)
    have hsq_ge1 : 1 + 2 * t_div ≤ (1 + t_div) ^ 2 := by nlinarith [sq_nonneg t_div]
    have hne : 1 + (resonatorPrimeCoeff X p) ^ 2 ≠ 0 := by positivity
    have hcancel : (1 + (resonatorPrimeCoeff X p) ^ 2) * resonatorTiltedPrimeCoeff X p =
        resonatorPrimeCoeff X p := by rw [resonatorTiltedPrimeCoeff_def]; field_simp [hne]
    have h_term : 2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) =
        (1 + (resonatorPrimeCoeff X p) ^ 2) * (2 * t_div) :=
      calc 2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))
          = 2 * (((1 + (resonatorPrimeCoeff X p) ^ 2) * resonatorTiltedPrimeCoeff X p) /
              Real.sqrt (p : ℝ)) := by rw [hcancel]
        _ = (1 + (resonatorPrimeCoeff X p) ^ 2) * (2 * t_div) := by dsimp [t_div]; ring
    calc 1 + (resonatorPrimeCoeff X p) ^ 2 + 2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))
        = (1 + (resonatorPrimeCoeff X p) ^ 2) * (1 + 2 * t_div) := by rw [h_term]; ring
      _ ≤ (1 + (resonatorPrimeCoeff X p) ^ 2) * (1 + t_div) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge1 (by positivity)
  calc (1 / 4 : ℝ) * ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2 +
          2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)))
      ≤ (1 / 4 : ℝ) * ∏ p ∈ P, ((1 + (resonatorPrimeCoeff X p) ^ 2) *
          (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p _ ↦ add_nonneg (by positivity)
          (mul_nonneg (by norm_num) (div_nonneg (resonatorPrimeCoeff_nonneg X p)
            (Real.sqrt_nonneg _)))) h_fac_ge) (by norm_num)
    _ = ((1 / 4 : ℝ) * ∏ p ∈ P,
          (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2) *
          ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2) := by rw [← h_prod_mul]; ring
    _ ≤ (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 *
          ∑' d : ℕ, (resonatorCoeff X d) ^ 2 := by
        rw [tsum_resonatorCoeff_sq X]
        exact mul_le_mul_of_nonneg_right hsq_ge (Finset.prod_nonneg fun p _ ↦ by positivity)

private lemma hough_ratio_euler_le {X : ℝ} (hℓ : 2 ≤ Real.log (lambdaParam X))
    (h4 : 4 ≤ (lambdaParam X) ^ 2)
    (hle : (lambdaParam X) ^ 2 ≤ Real.exp ((Real.log (lambdaParam X)) ^ 2))
    (h31 : 31 / (2 * Real.log (lambdaParam X)) ≤ Real.log 2) :
    let L := lambdaParam X;
    let ℓ := Real.log L;
    let α := ℓ ^ (-3 : ℝ);
    (∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2 * (p : ℝ) ^ α +
          2 * (resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α)))) /
        ∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2 +
          2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) ≤
      Real.exp (α * L ^ 2 * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ + 22 / (2 * ℓ) ^ 2) +
        α ^ 2 * L ^ 2 * Real.log ℓ + 4 * α * L * Real.log ℓ) := by
  dsimp only
  let P := resonatorPrimes X; let L := lambdaParam X; let ℓ := Real.log L; let α := ℓ ^ (-3 : ℝ)
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ prime_of_mem_resonatorPrimes hp
  have hL_nn : 0 ≤ L := lambdaParam_nonneg X
  have hℓ_pos : 0 < ℓ := by linarith
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hℓ_pos (-3)
  have hα_eq : α = (ℓ ^ 3)⁻¹ := by
    rw [show α = ℓ ^ (-3 : ℝ) from rfl, Real.rpow_neg hℓ_pos.le]; norm_cast
  rw [← Finset.prod_div_distrib]
  have h_fac : ∀ p ∈ P,
      (1 + (resonatorPrimeCoeff X p) ^ 2 * (p : ℝ) ^ α +
          2 * (resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α))) /
          (1 + (resonatorPrimeCoeff X p) ^ 2 +
            2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) ≤
        Real.exp (((resonatorPrimeCoeff X p) ^ 2 +
          2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) * ((p : ℝ) ^ α - 1)) := fun p hp ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).pos
    have hpα_ge : 1 ≤ (p : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast (hP p hp).one_le) hα_pos.le
    have hv_eq : resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α) =
        (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) * (p : ℝ) ^ α := by
      have hp_pow : (p : ℝ) ^ (1 / 2 - α) = Real.sqrt (p : ℝ) / (p : ℝ) ^ α := by
        rw [Real.rpow_sub hp_pos, Real.sqrt_eq_rpow]
      rw [hp_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
    let a := (resonatorPrimeCoeff X p) ^ 2 + 2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))
    have ha_nn : 0 ≤ a := add_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (div_nonneg (resonatorPrimeCoeff_nonneg X p) (Real.sqrt_nonneg _)))
    have hnum_eq : 1 + (resonatorPrimeCoeff X p) ^ 2 * (p : ℝ) ^ α +
        2 * (resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α)) = 1 + a + a * ((p : ℝ) ^ α - 1) := by
      dsimp [a]; rw [hv_eq]; ring
    have hden_eq : 1 + (resonatorPrimeCoeff X p) ^ 2 +
        2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) = 1 + a := by dsimp [a]; ring
    rw [hnum_eq, hden_eq, add_div, div_self (by linarith : 1 + a ≠ 0)]
    have h_le : 1 + a * ((p : ℝ) ^ α - 1) / (1 + a) ≤ 1 + a * ((p : ℝ) ^ α - 1) := by
      gcongr; exact div_le_self (mul_nonneg ha_nn (sub_nonneg.mpr hpα_ge)) (by linarith)
    exact h_le.trans (by simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp _)
  have h_prod_exp :
      ∏ p ∈ P, ((1 + (resonatorPrimeCoeff X p) ^ 2 * (p : ℝ) ^ α +
          2 * (resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α))) /
          (1 + (resonatorPrimeCoeff X p) ^ 2 +
            2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)))) ≤
        Real.exp (∑ p ∈ P, ((resonatorPrimeCoeff X p) ^ 2 +
          2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) * ((p : ℝ) ^ α - 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p _ ↦ div_nonneg ?_ ?_) h_fac
    · exact add_nonneg (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg p) _))) (mul_nonneg (by norm_num)
        (div_nonneg (resonatorPrimeCoeff_nonneg X p) (Real.rpow_nonneg (Nat.cast_nonneg p) _)))
    · exact add_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (mul_nonneg (by norm_num)
        (div_nonneg (resonatorPrimeCoeff_nonneg X p) (Real.sqrt_nonneg _)))
  have hterm_bd : ∀ p ∈ P,
      ((resonatorPrimeCoeff X p) ^ 2 +
          2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) * ((p : ℝ) ^ α - 1) ≤
        α * L ^ 2 * ((p : ℝ) * Real.log (p : ℝ))⁻¹ + (α ^ 2 * L ^ 2 + 4 * α * L) * (p : ℝ)⁻¹ :=
      fun p hp ↦ by
    have hp_mem := mem_resonatorPrimes_iff.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.2.2.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.2.one_lt)
    have hlogp_le : Real.log (p : ℝ) ≤ ℓ ^ 2 := by
      simpa [Real.log_exp] using Real.log_le_log hp_pos hp_mem.2.1
    have hy1 : α * Real.log (p : ℝ) ≤ 1 := by
      rw [hα_eq]
      calc (ℓ ^ 3)⁻¹ * Real.log (p : ℝ) ≤ (ℓ ^ 3)⁻¹ * ℓ ^ 2 := by gcongr
        _ = ℓ⁻¹ := by field_simp [hℓ_pos.ne']
        _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpα_sub : (p : ℝ) ^ α - 1 ≤ α * Real.log (p : ℝ) + (α * Real.log (p : ℝ)) ^ 2 := by
      rw [Real.rpow_def_of_pos hp_pos, mul_comm]
      exact exp_sub_one_le_add_sq (mul_nonneg hα_pos.le hlogp_pos.le) hy1
    have hpα_sub2 : (p : ℝ) ^ α - 1 ≤ 2 * (α * Real.log (p : ℝ)) := by
      have hy_sq : (α * Real.log (p : ℝ)) ^ 2 ≤ α * Real.log (p : ℝ) := by
        nlinarith [mul_nonneg hα_pos.le hlogp_pos.le]
      linarith
    have hr_sq_eq : (resonatorPrimeCoeff X p) ^ 2 = L ^ 2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
      rw [resonatorPrimeCoeff_of_mem hp, div_pow, mul_pow, Real.sq_sqrt hp_pos.le]
    have h1 : (resonatorPrimeCoeff X p) ^ 2 * ((p : ℝ) ^ α - 1) ≤
        α * L ^ 2 * ((p : ℝ) * Real.log (p : ℝ))⁻¹ + α ^ 2 * L ^ 2 * (p : ℝ)⁻¹ := by
      calc _ ≤ (resonatorPrimeCoeff X p) ^ 2 *
            (α * Real.log (p : ℝ) + (α * Real.log (p : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hpα_sub (sq_nonneg _)
        _ = _ := by rw [hr_sq_eq]; field_simp [hp_pos.ne', hlogp_pos.ne']
    have h2 : (2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) * ((p : ℝ) ^ α - 1) ≤
        4 * α * L * (p : ℝ)⁻¹ := by
      calc _ ≤ (2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) * (2 * (α * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hpα_sub2 (mul_nonneg (by norm_num)
              (div_nonneg (resonatorPrimeCoeff_nonneg X p) (Real.sqrt_nonneg _)))
        _ = _ := by
            dsimp [L]; rw [resonatorPrimeCoeff_div_sqrt_eq hp]
            field_simp [hp_pos.ne', hlogp_pos.ne']; norm_num; ring
    rw [add_mul]; linarith
  have h_sum1 : ∑ p ∈ P, ((p : ℝ) * Real.log (p : ℝ))⁻¹ ≤
      (2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ + 22 / (2 * ℓ) ^ 2 := by
    have h := (abs_le.mp (resonatorPrimes_one_div_mul_log_abs_le h4 hle)).2
    dsimp [P, L, ℓ]; linarith
  have h_sum2 : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ Real.log ℓ := resonatorPrimes_inv_le h4 hle hℓ_pos h31
  have h_sum_bd :
      ∑ p ∈ P, ((resonatorPrimeCoeff X p) ^ 2 +
          2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) * ((p : ℝ) ^ α - 1) ≤
        α * L ^ 2 * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ + 22 / (2 * ℓ) ^ 2) +
          α ^ 2 * L ^ 2 * Real.log ℓ + 4 * α * L * Real.log ℓ :=
    calc _ ≤ ∑ p ∈ P, (α * L ^ 2 * ((p : ℝ) * Real.log (p : ℝ))⁻¹ +
            (α ^ 2 * L ^ 2 + 4 * α * L) * (p : ℝ)⁻¹) := Finset.sum_le_sum hterm_bd
      _ = α * L ^ 2 * (∑ p ∈ P, ((p : ℝ) * Real.log (p : ℝ))⁻¹) +
            (α ^ 2 * L ^ 2 + 4 * α * L) * (∑ p ∈ P, (p : ℝ)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ α * L ^ 2 * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ + 22 / (2 * ℓ) ^ 2) +
            (α ^ 2 * L ^ 2 + 4 * α * L) * Real.log ℓ :=
          add_le_add (mul_le_mul_of_nonneg_left h_sum1 (mul_nonneg hα_pos.le (sq_nonneg _)))
            (mul_le_mul_of_nonneg_left h_sum2 (by positivity))
      _ = _ := by ring
  exact h_prod_exp.trans (Real.exp_le_exp.mpr h_sum_bd)

private lemma eventually_log4_le_log_div_log_log_pow :
    ∀ᶠ X : ℝ in atTop, Real.log 4 ≤ Real.log X / (Real.log (Real.log X)) ^ 4 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_log_le_rpow (r := 1 / 8) (by norm_num)),
    Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4) ^ 2)] with
    X hu1 hlog_u_pos h_log_le hu_sq
  dsimp only [Function.comp_apply] at hlog_u_pos
  set u := Real.log X
  have hu_pos : 0 < u := zero_lt_one.trans hu1
  have hpow4 : (Real.log u) ^ 4 ≤ u ^ (1 / 2 : ℝ) := by
    calc (Real.log u) ^ 4 ≤ (u ^ (1 / 8 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_u_pos.le h_log_le 4
      _ = u ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hu_pos.le]; norm_num
  have hdiv_ge : u ^ (1 / 2 : ℝ) ≤ u / (Real.log u) ^ 4 := by
    rw [le_div_iff₀ (pow_pos hlog_u_pos 4)]
    calc u ^ (1 / 2 : ℝ) * (Real.log u) ^ 4 ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by gcongr
      _ = u := by rw [← Real.rpow_add hu_pos]; norm_num
  exact ((Real.sqrt_sq (Real.log_nonneg (by norm_num))).symm.trans_le
    (Real.sqrt_le_sqrt hu_sq)).trans (by simpa only [Real.sqrt_eq_rpow] using hdiv_ge)

/-- Hough's ratio bound for an arbitrary constant $C \in \mathbb{R}$:
eventually as $X \to \infty$, for every $z > \exp(3 \lambda(X) \log \log \lambda(X))$ and
$\alpha = (\log \lambda(X))^{-3}$, the normalized error ratio is bounded above by
$\exp(-C \log X / (\log \log X)^4)$. -/
theorem hough_ratio_le_exp (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℝ},
      Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < z →
      let α := (Real.log (lambdaParam X)) ^ (-3 : ℝ);
      X ^ (-α) *
          (∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
            if Nat.Coprime m₁ m₂ then
              resonatorCoeff X m₁ * resonatorCoeff X m₂ /
                  (((m₁ : ℝ) * (m₂ : ℝ)) ^ (1 / 2 - α)) *
                ∑' g : ℕ, if Nat.Coprime g (m₁ * m₂) then
                  (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α
                else 0
            else 0) /
          ((∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 *
            ∑' d : ℕ, (resonatorCoeff X d) ^ 2) ≤
        Real.exp (-C * Real.log X / (Real.log (Real.log X)) ^ 4) := by
  filter_upwards [eventually_lambda_interval_valid, half_prod_le_sum_Icc_tilted_div_sqrt,
    eventually_exp_three_lambda_lt_X, eventually_gt_atTop (0 : ℝ),
    eventually_log4_le_log_div_log_log_pow,
    eventually_alpha_log_sub_primes_excess_ge (C + 1)] with
    X ⟨hℓ, h4, hle, h31⟩ h_half hX_gt hX_pos hlog4 h_exc
  dsimp only at h_exc; rw [← lambdaParam_def X] at h_exc; intro z _; dsimp only
  let P := resonatorPrimes X; let L := lambdaParam X; let ℓ := Real.log L; let α := ℓ ^ (-3 : ℝ)
  have hℓ_pos : 0 < ℓ := by linarith
  have hα_eq : α = (ℓ ^ 3)⁻¹ := by
    rw [show α = ℓ ^ (-3 : ℝ) from rfl, Real.rpow_neg hℓ_pos.le]; norm_cast
  have h_num_le := hough_ratio_num_le (X := X) (z := z) (α := α)
  have h_den_ge := hough_ratio_den_ge (X := X) (h_half hX_gt.le)
  have h_den_lb_pos : 0 < (1 / 4 : ℝ) * ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2 +
      2 * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))) :=
    mul_pos (by norm_num) (Finset.prod_pos fun p _ ↦ by
      linarith [sq_nonneg (resonatorPrimeCoeff X p),
        div_nonneg (resonatorPrimeCoeff_nonneg X p) (Real.sqrt_nonneg (p : ℝ))])
  have h_prod_ratio := hough_ratio_euler_le hℓ h4 hle h31
  have h_final_exp : 4 * X ^ (-α) * Real.exp (α * L ^ 2 * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ + 22 / (2 * ℓ) ^ 2)
      + α ^ 2 * L ^ 2 * Real.log ℓ + 4 * α * L * Real.log ℓ) ≤
      Real.exp (-C * Real.log X / (Real.log (Real.log X)) ^ 4) := by
    have h4_eq : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    have hX_eq : X ^ (-α) = Real.exp (-(α * Real.log X)) := by
      rw [Real.rpow_def_of_pos hX_pos, mul_neg, mul_comm]
    rw [← hα_eq] at h_exc
    conv_lhs => lhs; lhs; rw [h4_eq]
    conv_lhs => lhs; rhs; rw [hX_eq]
    conv_lhs => rw [← Real.exp_add, ← Real.exp_add]
    rw [Real.exp_le_exp]
    have h_step2 : Real.log 4 - (C + 1) * (Real.log X / (Real.log (Real.log X)) ^ 4) ≤
        -C * Real.log X / (Real.log (Real.log X)) ^ 4 := by
      rw [show -C * Real.log X / (Real.log (Real.log X)) ^ 4 =
        -C * (Real.log X / (Real.log (Real.log X)) ^ 4) by ring]; linarith
    linarith
  have h_prod_num_nn : 0 ≤ X ^ (-α) * ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2 * (p : ℝ) ^ α +
      2 * (resonatorPrimeCoeff X p / (p : ℝ) ^ (1 / 2 - α))) :=
    mul_nonneg (Real.rpow_nonneg hX_pos.le (-α)) (Finset.prod_nonneg fun p _ ↦
      add_nonneg (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg p) _))) (mul_nonneg (by norm_num)
        (div_nonneg (resonatorPrimeCoeff_nonneg X p) (Real.rpow_nonneg (Nat.cast_nonneg p) _))))
  have h_div := div_le_div₀ h_prod_num_nn
    (mul_le_mul_of_nonneg_left h_num_le (Real.rpow_nonneg hX_pos.le (-α))) h_den_lb_pos h_den_ge
  have h_prod_le := mul_le_mul_of_nonneg_left h_prod_ratio
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hX_pos.le (-α)))
  exact ((h_div.trans_eq (by ring)).trans h_prod_le).trans h_final_exp

/-- Specialization of `hough_ratio_le_exp` at $C = 32$ matching `\label{lem: ratio}` in the source.
-/
theorem hough_ratio_le_exp_thirty_two :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℝ},
      Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < z →
      let α := (Real.log (lambdaParam X)) ^ (-3 : ℝ);
      X ^ (-α) *
          (∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
            if Nat.Coprime m₁ m₂ then
              resonatorCoeff X m₁ * resonatorCoeff X m₂ /
                  (((m₁ : ℝ) * (m₂ : ℝ)) ^ (1 / 2 - α)) *
                ∑' g : ℕ, if Nat.Coprime g (m₁ * m₂) then
                  (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α
                else 0
            else 0) /
          ((∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 *
            ∑' d : ℕ, (resonatorCoeff X d) ^ 2) ≤
        Real.exp (-32 * Real.log X / (Real.log (Real.log X)) ^ 4) := by
  simpa using hough_ratio_le_exp 32

private lemma eventually_log_mul_exp_decay_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      2 * (4 + 3 * Real.log X) * Real.exp (-32 * Real.log X / (Real.log (Real.log X)) ^ 4) ≤ ε := by
  have hv_lim : Tendsto (fun v : ℝ ↦ 14 * (v ^ (5 : ℝ) * Real.exp (-32 * v))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 32
      (by norm_num : (0 : ℝ) < 32)).const_mul 14
  have hv_atTop : Tendsto (fun X : ℝ ↦ (Real.log X) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_log_le_rpow (r := 1 / 5) (by norm_num)),
    (hv_lim.comp hv_atTop).eventually_le_const hε] with
    X hu1 hlog_u_pos h_log_le hv_eps
  dsimp only [Function.comp_apply] at hlog_u_pos hv_eps
  set u := Real.log X; have hu_pos : 0 < u := zero_lt_one.trans hu1; set v := u ^ (1 / 5 : ℝ)
  have hpow4 : (Real.log u) ^ 4 ≤ u ^ (4 / 5 : ℝ) :=
    calc (Real.log u) ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ hlog_u_pos.le h_log_le 4
      _ = u ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_natCast v 4, show v = u ^ (1 / 5 : ℝ) from rfl,
            ← Real.rpow_mul hu_pos.le]; norm_num
  have hdiv_ge : v ≤ u / (Real.log u) ^ 4 := by
    rw [le_div_iff₀ (pow_pos hlog_u_pos 4)]
    calc v * (Real.log u) ^ 4 ≤ u ^ (1 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := by gcongr
      _ = u := by rw [← Real.rpow_add hu_pos]; norm_num
  have hu_eq : u = v ^ (5 : ℝ) := by dsimp [v]; rw [← Real.rpow_mul hu_pos.le]; norm_num
  have hexp_le : Real.exp (-32 * u / (Real.log u) ^ 4) ≤ Real.exp (-32 * v) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -32 * u / (Real.log u) ^ 4 = -(32 * (u / (Real.log u) ^ 4)) by ring,
      show -32 * v = -(32 * v) by ring]; gcongr
  calc 2 * (4 + 3 * u) * Real.exp (-32 * u / (Real.log u) ^ 4)
      ≤ 2 * (7 * u) * Real.exp (-32 * v) :=
        mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
    _ = 14 * (v ^ (5 : ℝ) * Real.exp (-32 * v)) := by rw [hu_eq]; ring
    _ ≤ ε := hv_eps

/-- Diagonal error-to-main dominance ($E / M \to 0$): for every $\varepsilon > 0$, eventually as
$X \to \infty$, for every $z$ with $\exp(3 \lambda(X) \log \log \lambda(X)) < z \le X$, we have
$0 < \mathrm{diagonalMainTerm}(X, z)$ and
$\mathrm{diagonalErrorTerm}(X, z, (\log \lambda(X))^{-3}) \le \varepsilon \cdot
\mathrm{diagonalMainTerm}(X, z)$. -/
theorem diagonalErrorTerm_le_mul_diagonalMainTerm {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℝ},
      Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < z →
      z ≤ X →
      0 < diagonalMainTerm X z ∧
        diagonalErrorTerm X z ((Real.log (lambdaParam X)) ^ (-3 : ℝ)) ≤
          ε * diagonalMainTerm X z := by
  filter_upwards [diagonalMainTerm_ge_exp (show (0 : ℝ) < 1 by norm_num),
    hough_ratio_le_exp_thirty_two, half_prod_le_sum_Icc_tilted_div_sqrt,
    tendsto_prod_one_add_tilted_sq_div.eventually_le_const one_lt_two,
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_lambdaParam_atTop)).eventually_ge_atTop 0,
    eventually_log_mul_exp_decay_le hε] with
    X h_main_exp h_ratio h_half hProd_le2 hlogℓ_nn h_eps_bd
  dsimp only [Function.comp_apply] at hlogℓ_nn; intro z hz hzX
  have h_main_pos : 0 < diagonalMainTerm X z := lt_of_lt_of_le (Real.exp_pos _) (h_main_exp hz)
  refine ⟨h_main_pos, ?_⟩
  let α := (Real.log (lambdaParam X)) ^ (-3 : ℝ)
  have hz1 : 1 ≤ z := (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num)
    (lambdaParam_nonneg X)) hlogℓ_nn)).trans hz.le
  have hB_pos : 0 < ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) := by
    have h1_mem : 1 ∈ Finset.Icc 1 ⌊X⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl,
      (Nat.le_floor_iff (zero_le_one.trans (hz1.trans hzX))).mpr (by exact_mod_cast hz1.trans hzX)⟩
    have h_le := Finset.single_le_sum (f := fun m ↦ resonatorTiltedCoeff X m / Real.sqrt (m : ℝ))
      (fun m _ ↦ div_nonneg (resonatorTiltedCoeff_nonneg X m) (Real.sqrt_nonneg _)) h1_mem
    have h1_term : (1 : ℝ) ≤ resonatorTiltedCoeff X 1 / Real.sqrt ((1 : ℕ) : ℝ) := by
      simp [resonatorTiltedCoeff_one]
    linarith
  have hE_eq : diagonalErrorTerm X z α =
      (X ^ (-α) * ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
          if Nat.Coprime m₁ m₂ then resonatorCoeff X m₁ * resonatorCoeff X m₂ /
              (((m₁ : ℝ) * (m₂ : ℝ)) ^ (1 / 2 - α)) *
            ∑' g : ℕ, if Nat.Coprime g (m₁ * m₂) then (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0
          else 0) / ∑' d : ℕ, (resonatorCoeff X d) ^ 2 := by
    rw [diagonalErrorTerm_def, min_eq_right hzX, ← tsum_resonatorCoeff_sq X,
      mul_assoc, mul_comm ((∑' d : ℕ, (resonatorCoeff X d) ^ 2)⁻¹), ← div_eq_mul_inv]
    refine congrArg (· / _) (congrArg (X ^ (-α) * ·)
      (Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_))
    split_ifs with hcop
    · have hu_pos : 0 < (m₁ : ℝ) * (m₂ : ℝ) := mul_pos
        (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm₁).1) (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm₂).1)
      have hpow_eq : ((m₁ : ℝ) * (m₂ : ℝ)) ^ (1 + α) / ((m₁ : ℝ) * (m₂ : ℝ)) ^ (3 / 2 : ℝ) =
          (((m₁ : ℝ) * (m₂ : ℝ)) ^ (1 / 2 - α))⁻¹ := by
        rw [← Real.rpow_sub hu_pos, ← Real.rpow_neg hu_pos.le]; congr 1; ring
      rw [hpow_eq, ← div_eq_mul_inv]
    · rfl
  have hE_le : diagonalErrorTerm X z α ≤
      Real.exp (-32 * Real.log X / (Real.log (Real.log X)) ^ 4) *
        (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 := by
    have hr := h_ratio hz; dsimp only at hr
    have hmul := mul_le_mul_of_nonneg_right hr (sq_nonneg
      (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)))
    rw [hE_eq]
    have hden_ne :
        (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≠ 0 :=
      (sq_pos_of_pos hB_pos).ne'
    calc (X ^ (-α) * _) / ∑' d : ℕ, (resonatorCoeff X d) ^ 2
        = ((X ^ (-α) * _) /
            ((∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 *
              ∑' d : ℕ, (resonatorCoeff X d) ^ 2)) *
            (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 := by
          dsimp only [α]; field_simp [hden_ne]
      _ ≤ _ := hmul
  have h_sum_cmp : (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≤
      4 * (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 := by
    have h_lin : ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) ≤
        2 * ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) := by
      have h1 := sum_Icc_tilted_div_sqrt_le_prod X X; have h2 := h_half hz.le; linarith
    have h_sq := pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦
      div_nonneg (resonatorTiltedCoeff_nonneg X m) (Real.sqrt_nonneg _)) h_lin 2
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h_sq
  have h_z_to_M : (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≤
      ((4 + 3 * Real.log X) / 2) * diagonalMainTerm X z := by
    have h_univ := sum_coprime_tilted_max_cube_inv_ge_universal (X := X) hz1
    have h_main_eq : diagonalMainTerm X z =
        ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
          if Nat.Coprime m₁ m₂ then
            resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
              ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
          else 0 := by rw [diagonalMainTerm_eq_sum_tilted, min_eq_right hzX]
    rw [← h_main_eq] at h_univ
    have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (hz1.trans hzX)
    have h43z_pos : 0 < 4 + 3 * Real.log z := by linarith
    have h43z_le : 4 + 3 * Real.log z ≤ 4 + 3 * Real.log X := by
      have : Real.log z ≤ Real.log X := Real.log_le_log (zero_lt_one.trans_le hz1) hzX; linarith
    have h_coeff_ge : 2 / (4 + 3 * Real.log X) ≤ (4 / (4 + 3 * Real.log z)) *
        (∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ :=
      calc 2 / (4 + 3 * Real.log X) = (4 / (4 + 3 * Real.log X)) * 2⁻¹ := by ring
        _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (by norm_num) h43z_pos h43z_le)
            (inv_anti₀ (prod_tilted_sq_div_pos X) hProd_le2) (by norm_num) (by positivity)
    have h1 : (2 / (4 + 3 * Real.log X)) *
        (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≤
        diagonalMainTerm X z :=
      (mul_le_mul_of_nonneg_right h_coeff_ge (sq_nonneg _)).trans h_univ
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4 + 3 * Real.log X) / 2 by linarith)
    rwa [← mul_assoc, show ((4 + 3 * Real.log X) / 2) * (2 / (4 + 3 * Real.log X)) = 1 by
      field_simp [(show 0 < 4 + 3 * Real.log X by linarith).ne'], one_mul] at hmul
  have hB_to_M : (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≤
      2 * (4 + 3 * Real.log X) * diagonalMainTerm X z :=
    calc _ ≤ 4 * (((4 + 3 * Real.log X) / 2) * diagonalMainTerm X z) :=
          h_sum_cmp.trans (mul_le_mul_of_nonneg_left h_z_to_M (by norm_num))
      _ = 2 * (4 + 3 * Real.log X) * diagonalMainTerm X z := by ring
  calc diagonalErrorTerm X z α
      ≤ Real.exp (-32 * Real.log X / (Real.log (Real.log X)) ^ 4) *
          (2 * (4 + 3 * Real.log X) * diagonalMainTerm X z) :=
        hE_le.trans (mul_le_mul_of_nonneg_left hB_to_M (Real.exp_pos _).le)
    _ = (2 * (4 + 3 * Real.log X) *
          Real.exp (-32 * Real.log X / (Real.log (Real.log X)) ^ 4)) * diagonalMainTerm X z := by
        ring
    _ ≤ ε * diagonalMainTerm X z := mul_le_mul_of_nonneg_right h_eps_bd h_main_pos.le

end RatioLemma

end Papers.arxiv_2303_06739
