module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.RationalIdentity
public import Papers.arxiv_2303_07350.EllipticIdentity
public import Papers.arxiv_2303_07350.KernelIdentity

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Ruijsenaars Single-Tuple Identity and Principal Specialization

This module formalizes the Ruijsenaars single-tuple identity `\label{I6}` (`main.tex:243-246`,
Section 1.1) responsible for the commutativity of Ruijsenaars–Macdonald difference operators,
together with its principal specialization bridge to the rational, trigonometric, and elliptic
hypergeometric identities in N. Belousov,
S. Derkachov, S. Kharchev, and S. Khoroshkin, *Hypergeometric identities related to Ruijsenaars
systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.ruijsenaarsSingleLHS`,
  `Papers.arxiv_2303_07350.ruijsenaarsSingleRHS`: left- and right-hand sides of `\label{I6}`.
- `Papers.arxiv_2303_07350.ruijsenaarsSingleRHS_eq_neg`,
  `Papers.arxiv_2303_07350.ruijsenaarsSingleLHS_sub_card`: variable-negation and complement
  symmetries.
- `Papers.arxiv_2303_07350.ratSumLHS_principalSpec`,
  `Papers.arxiv_2303_07350.trigSumLHS_principalSpec`,
  `ellSumU_principalSpec`: exact specialization collapse of `\label{I2}`, and `\label{A6}` at `K
  = r` when `v_a = t q u_a` (`y_a = u_a + t + 1`).
- `Papers.arxiv_2303_07350.ruijsenaars_single_tuple_rational`,
  `Papers.arxiv_2303_07350.ruijsenaars_single_tuple_trig`,
  `Papers.arxiv_2303_07350.ruijsenaars_single_tuple_elliptic`: Ruijsenaars's single-tuple
  identity `\label{I6}` in the rational, trigonometric, and elliptic regimes.

## Source correspondence

Source file: `main.tex`, Section 1.1 (`\label{I6}`, lines 241–248).
-/

@[expose] public section

open scoped Finset Polynomial Real Topology
open Complex Filter

namespace Papers.arxiv_2303_07350

/-! ### Definitions and symmetries of `\label{I6}` -/

/-- Left-hand side of Ruijsenaars's single-tuple identity `\label{I6}` (`main.tex:243-246`). -/
def ruijsenaarsSingleLHS {K : Type*} [Field K] (s : K → K) (n r : ℕ) (x : Fin n → K)
    (α β : K) : K :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
      (s (x i - x j - α) * s (x i - x j + α - β)) / (s (x i - x j) * s (x i - x j - β))

/-- Right-hand side of Ruijsenaars's single-tuple identity `\label{I6}` (`main.tex:243-246`). -/
def ruijsenaarsSingleRHS {K : Type*} [Field K] (s : K → K) (n r : ℕ) (x : Fin n → K)
    (α β : K) : K :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
      (s (-x i + x j - α) * s (-x i + x j + α - β)) / (s (-x i + x j) * s (-x i + x j - β))

/-- Definitional unfolding of `ruijsenaarsSingleLHS`. -/
theorem ruijsenaarsSingleLHS_def {K : Type*} [Field K] (s : K → K) (n r : ℕ) (x : Fin n → K)
    (α β : K) :
    ruijsenaarsSingleLHS s n r x α β =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          (s (x i - x j - α) * s (x i - x j + α - β)) / (s (x i - x j) * s (x i - x j - β)) :=
  rfl

/-- Definitional unfolding of `ruijsenaarsSingleRHS`. -/
theorem ruijsenaarsSingleRHS_def {K : Type*} [Field K] (s : K → K) (n r : ℕ) (x : Fin n → K)
    (α β : K) :
    ruijsenaarsSingleRHS s n r x α β =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          (s (-x i + x j - α) * s (-x i + x j + α - β)) /
            (s (-x i + x j) * s (-x i + x j - β)) :=
  rfl

/-- Variable-negation symmetry `RHS(x) = LHS(-x)` of `\label{I6}`. -/
theorem ruijsenaarsSingleRHS_eq_neg {K : Type*} [Field K] (s : K → K) (n r : ℕ) (x : Fin n → K)
    (α β : K) :
    ruijsenaarsSingleRHS s n r x α β = ruijsenaarsSingleLHS s n r (-x) α β := by
  rw [ruijsenaarsSingleRHS_def, ruijsenaarsSingleLHS_def]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply, sub_neg_eq_add]

/-- Complement symmetry `LHS(n - r, x) = RHS(r, x)` for `r ≤ n`. -/
theorem ruijsenaarsSingleLHS_sub_card {K : Type*} [Field K] (s : K → K) {n r : ℕ} (hr : r ≤ n)
    (x : Fin n → K) (α β : K) :
    ruijsenaarsSingleLHS s n (n - r) x α β = ruijsenaarsSingleRHS s n r x α β := by
  rw [ruijsenaarsSingleLHS_def, ruijsenaarsSingleRHS_def]
  refine (Finset.sum_bij (fun I _ ↦ Finset.univ \ I) (fun I hI ↦ ?_)
    (fun I₁ _ I₂ _ h ↦ ?_) (fun J hJ ↦ ?_) (fun I _ ↦ ?_)).symm
  · rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by simp [Finset.card_sdiff, hI.2]⟩
  · ext i
    have h1 := Finset.ext_iff.mp h i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not] at h1
    exact h1
  · rw [Finset.mem_powersetCard] at hJ
    refine ⟨Finset.univ \ J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have hcard : (Finset.univ \ J).card = n - (n - r) := by simp [Finset.card_sdiff, hJ.2]
      omega
    · ext i; simp
  · have hsdiff : Finset.univ \ (Finset.univ \ I) = I := by ext i; simp
    rw [hsdiff, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have heq : -x j + x i = x i - x j := by ring
    rw [heq]

/-- At `r = 0`, `ruijsenaarsSingleLHS` equals `1`. -/
@[simp]
theorem ruijsenaarsSingleLHS_zero_right {K : Type*} [Field K] (s : K → K) (n : ℕ) (x : Fin n → K)
    (α β : K) : ruijsenaarsSingleLHS s n 0 x α β = 1 := by
  simp [ruijsenaarsSingleLHS_def]

/-- At `r = 0`, `ruijsenaarsSingleRHS` equals `1`. -/
@[simp]
theorem ruijsenaarsSingleRHS_zero_right {K : Type*} [Field K] (s : K → K) (n : ℕ) (x : Fin n → K)
    (α β : K) : ruijsenaarsSingleRHS s n 0 x α β = 1 := by
  simp [ruijsenaarsSingleRHS_def]

/-- For `n < r`, `ruijsenaarsSingleLHS` vanishes. -/
theorem ruijsenaarsSingleLHS_of_gt {K : Type*} [Field K] (s : K → K) {n r : ℕ} (h : n < r)
    (x : Fin n → K) (α β : K) : ruijsenaarsSingleLHS s n r x α β = 0 := by
  rw [ruijsenaarsSingleLHS_def, Finset.powersetCard_eq_empty.mpr (by simpa using h)]
  simp

/-- For `n < r`, `ruijsenaarsSingleRHS` vanishes. -/
theorem ruijsenaarsSingleRHS_of_gt {K : Type*} [Field K] (s : K → K) {n r : ℕ} (h : n < r)
    (x : Fin n → K) (α β : K) : ruijsenaarsSingleRHS s n r x α β = 0 := by
  rw [ruijsenaarsSingleRHS_def, Finset.powersetCard_eq_empty.mpr (by simpa using h)]
  simp

private theorem ruijsenaarsSingle_of_le_one {K : Type*} [Field K] (s : K → K) {n : ℕ} (hn : n ≤ 1)
    (r : ℕ) (x : Fin n → K) (α β : K) :
    ruijsenaarsSingleLHS s n r x α β = ruijsenaarsSingleRHS s n r x α β := by
  rw [ruijsenaarsSingleLHS_def, ruijsenaarsSingleRHS_def]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i hi ↦
    Finset.prod_congr rfl fun j hj ↦ ?_
  exfalso
  have hji : j ≠ i := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
  have hlt1 : i.1 < 1 := lt_of_lt_of_le i.2 hn
  have hlt2 : j.1 < 1 := lt_of_lt_of_le j.2 hn
  exact hji (Fin.ext (by omega))

/-! ### Unified principal-specialization collapse (`K = r`, `v_a = t q u_a`) -/

section PrincipalSpecialization

private def indicatorComp {n : ℕ} (I : Finset (Fin n)) : Fin n → ℕ :=
  fun i ↦ if i ∈ I then 1 else 0

private theorem principalSpec_collapse {n r : ℕ} (P : ℕ → ℂ → ℂ)
    (c_num c_den c₀ z_zero : ℂ) (f₂ g₂ : Fin n → Fin n → ℕ → ℂ) (f₃ g₃ : Fin n → Fin n → ℂ)
    (hP0 : ∀ z, P 0 z = 1)
    (hP_ge2 : ∀ m, 2 ≤ m → P m z_zero = 0)
    (hf3_diag : ∀ i : Fin n, f₃ i i = z_zero)
    (hdiag_val : ∀ i : Fin n, (P 1 c_num / P 1 c_den) * (P 1 (f₃ i i) / P 1 (g₃ i i)) = c₀)
    (hpair_cancel : ∀ i j : Fin n, i ≠ j →
      (P 1 (f₂ i j 1) / P 1 (g₂ i j 1)) * (P 1 (f₃ j i) / P 1 (g₃ j i)) = 1) :
    (∑ k ∈ weakCompositions n r,
      (∏ i : Fin n, P (k i) c_num / P (k i) c_den) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          P (k i) (f₂ i j (k j)) / P (k i) (g₂ i j (k j))) *
        (∏ a : Fin n, ∏ j : Fin n, P (k j) (f₃ a j) / P (k j) (g₃ a j))) =
      c₀ ^ r *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (P 1 (f₂ i j 0) * P 1 (f₃ j i)) / (P 1 (g₂ i j 0) * P 1 (g₃ j i)) := by
  let term (k : Fin n → ℕ) : ℂ :=
    (∏ i : Fin n, P (k i) c_num / P (k i) c_den) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        P (k i) (f₂ i j (k j)) / P (k i) (g₂ i j (k j))) *
      (∏ a : Fin n, ∏ j : Fin n, P (k j) (f₃ a j) / P (k j) (g₃ a j))
  let W01 := (weakCompositions n r).filter (fun k ↦ ∀ i, k i ≤ 1)
  have hvanish : ∑ k ∈ weakCompositions n r, term k = ∑ k ∈ W01, term k := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hkW hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot hkW
    have hp3_zero : (∏ a : Fin n, ∏ j : Fin n, P (k j) (f₃ a j) / P (k j) (g₃ a j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
      rw [hf3_diag i₀, hP_ge2 (k i₀) (by omega), zero_div]
    dsimp only [term]; rw [hp3_zero, mul_zero]
  rw [hvanish, Finset.mul_sum]
  refine (Finset.sum_bij (fun I _ ↦ indicatorComp I) (fun I hI ↦ ?_)
    (fun I₁ _ I₂ _ h ↦ ?_) (fun k hk ↦ ?_) (fun I hI ↦ ?_)).symm
  · have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    refine Finset.mem_filter.mpr ⟨mem_weakCompositions.mpr ?_, fun i ↦ ?_⟩
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
      have h1 : ∑ x ∈ Finset.univ.filter (· ∈ I), indicatorComp I x = I.card := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        calc ∑ x ∈ I, indicatorComp I x = ∑ _x ∈ I, 1 :=
              Finset.sum_congr rfl fun x hx ↦ by simp [indicatorComp, hx]
          _ = I.card := by simp
      have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ I), indicatorComp I x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [indicatorComp, (Finset.mem_filter.mp hx).2]
      rw [h1, h2, add_zero, hIcard]
    · by_cases hi : i ∈ I <;> simp [indicatorComp, hi]
  · ext i
    have hi := congrFun h i
    by_cases h1 : i ∈ I₁ <;> by_cases h2 : i ∈ I₂ <;> simp [indicatorComp, h1, h2] at hi ⊢
  · obtain ⟨hkW, hk01⟩ := Finset.mem_filter.mp hk
    let I := Finset.univ.filter (fun i ↦ k i = 1)
    have hk_eq : indicatorComp I = k := by
      ext i; have hle := hk01 i
      rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
      · simp [indicatorComp, I, h0]
      · have h1 : k i = 1 := by omega
        simp [indicatorComp, I, h1]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hk_eq⟩
    have hsum := mem_weakCompositions.mp hkW
    rw [← hk_eq] at hsum
    have hcard : ∑ i : Fin n, indicatorComp I i = I.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
      have h1 : ∑ x ∈ Finset.univ.filter (· ∈ I), indicatorComp I x = I.card := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        calc ∑ x ∈ I, indicatorComp I x = ∑ _x ∈ I, 1 :=
              Finset.sum_congr rfl fun x hx ↦ by simp [indicatorComp, hx]
          _ = I.card := by simp
      have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ I), indicatorComp I x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [indicatorComp, (Finset.mem_filter.mp hx).2]
      rw [h1, h2, add_zero]
    omega
  · have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    dsimp only [term]
    have hp1 : (∏ i : Fin n,
          P (indicatorComp I i) c_num / P (indicatorComp I i) c_den) =
        ∏ _i ∈ I, (P 1 c_num / P 1 c_den) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ I)]
      have hnot : (∏ i ∈ Finset.univ \ I,
          P (indicatorComp I i) c_num / P (indicatorComp I i) c_den) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          simp [indicatorComp, (Finset.mem_sdiff.mp hi).2, hP0]
      rw [hnot, one_mul]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [indicatorComp, hi]
    have hp2 : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          P (indicatorComp I i) (f₂ i j (indicatorComp I j)) /
            P (indicatorComp I i) (g₂ i j (indicatorComp I j))) =
        (∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₂ i j 1) / P 1 (g₂ i j 1)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₂ i j 0) / P 1 (g₂ i j 0)) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ I)]
      have hnot : (∏ i ∈ Finset.univ \ I, ∏ j ∈ Finset.univ.erase i,
          P (indicatorComp I i) (f₂ i j (indicatorComp I j)) /
            P (indicatorComp I i) (g₂ i j (indicatorComp I j))) = 1 :=
        Finset.prod_eq_one fun i hi ↦ Finset.prod_eq_one fun _ _ ↦ by
          simp [indicatorComp, (Finset.mem_sdiff.mp hi).2, hP0]
      rw [hnot, one_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpart : Finset.univ.erase i = I.erase i ∪ (Finset.univ \ I) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨hji, _⟩ ↦ if hj : j ∈ I then Or.inl ⟨hji, hj⟩ else Or.inr ⟨trivial, hj⟩,
          fun h ↦ h.elim (fun ⟨hji, _⟩ ↦ ⟨hji, trivial⟩)
            (fun ⟨_, hj⟩ ↦ ⟨fun heq ↦ hj (heq ▸ hi), trivial⟩)⟩
      have hdisj : Disjoint (I.erase i) (Finset.univ \ I) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
      rw [hpart, Finset.prod_union hdisj]
      congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by
          simp [indicatorComp, hi, Finset.mem_of_mem_erase hj]
      · exact Finset.prod_congr rfl fun j hj ↦ by
          simp [indicatorComp, hi, (Finset.mem_sdiff.mp hj).2]
    have hp3 : (∏ a : Fin n, ∏ j : Fin n,
          P (indicatorComp I j) (f₃ a j) / P (indicatorComp I j) (g₃ a j)) =
        (∏ i ∈ I, P 1 (f₃ i i) / P 1 (g₃ i i)) *
          (∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₃ j i) / P 1 (g₃ j i)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₃ j i) / P 1 (g₃ j i)) := by
      rw [Finset.prod_comm, ← Finset.prod_sdiff (Finset.subset_univ I)]
      have hnot : (∏ j ∈ Finset.univ \ I, ∏ a : Fin n,
          P (indicatorComp I j) (f₃ a j) / P (indicatorComp I j) (g₃ a j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ Finset.prod_eq_one fun _ _ ↦ by
          simp [indicatorComp, (Finset.mem_sdiff.mp hj).2, hP0]
      rw [hnot, one_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hpart : Finset.univ.erase i = I.erase i ∪ (Finset.univ \ I) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨hji, _⟩ ↦ if hj : j ∈ I then Or.inl ⟨hji, hj⟩ else Or.inr ⟨trivial, hj⟩,
          fun h ↦ h.elim (fun ⟨hji, _⟩ ↦ ⟨hji, trivial⟩)
            (fun ⟨_, hj⟩ ↦ ⟨fun heq ↦ hj (heq ▸ hi), trivial⟩)⟩
      have hdisj : Disjoint (I.erase i) (Finset.univ \ I) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
      rw [hpart, Finset.prod_union hdisj, ← mul_assoc]
      simp [indicatorComp, hi]
    have hdiag_p : (∏ _i ∈ I, (P 1 c_num / P 1 c_den)) *
          (∏ i ∈ I, P 1 (f₃ i i) / P 1 (g₃ i i)) = c₀ ^ r := by
      rw [← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun i _ ↦ hdiag_val i, Finset.prod_const, hIcard]
    have hpair_p : (∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₂ i j 1) / P 1 (g₂ i j 1)) *
          (∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₃ j i) / P 1 (g₃ j i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j hj ↦ hpair_cancel i j (Finset.ne_of_mem_erase hj).symm
    have hext_p : (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₂ i j 0) / P 1 (g₂ i j 0)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₃ j i) / P 1 (g₃ j i)) =
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          (P 1 (f₂ i j 0) * P 1 (f₃ j i)) / (P 1 (g₂ i j 0) * P 1 (g₃ j i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ div_mul_div_comm _ _ _ _
    rw [hp1, hp2, hp3]
    exact (calc (∏ _i ∈ I, (P 1 c_num / P 1 c_den)) *
          ((∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₂ i j 1) / P 1 (g₂ i j 1)) *
            ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₂ i j 0) / P 1 (g₂ i j 0)) *
          ((∏ i ∈ I, P 1 (f₃ i i) / P 1 (g₃ i i)) *
            (∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₃ j i) / P 1 (g₃ j i)) *
            ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₃ j i) / P 1 (g₃ j i))
        = ((∏ _i ∈ I, (P 1 c_num / P 1 c_den)) * (∏ i ∈ I, P 1 (f₃ i i) / P 1 (g₃ i i))) *
            ((∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₂ i j 1) / P 1 (g₂ i j 1)) *
              (∏ i ∈ I, ∏ j ∈ I.erase i, P 1 (f₃ j i) / P 1 (g₃ j i))) *
            ((∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₂ i j 0) / P 1 (g₂ i j 0)) *
              (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, P 1 (f₃ j i) / P 1 (g₃ j i))) := by ring
      _ = _ := by rw [hdiag_p, hpair_p, hext_p, mul_one]).symm

/-- **Principal specialization of `ratSumLHS` (`main.tex:242-247`)**: setting `y_a = u_a + t + 1`
at degree `K = r` collapses `ratSumLHS t r u (fun a ↦ u a + t + 1)` to a `r`-subset sum. -/
theorem ratSumLHS_principalSpec {n r : ℕ} {t : ℂ} (ht1 : 1 + t ≠ 0) {u : Fin n → ℂ}
    (hu_shift : ∀ i j, i ≠ j → u i - u j - 1 ≠ 0)
    (hu_t : ∀ i j, i ≠ j → u i - u j - 1 - t ≠ 0) :
    ratSumLHS t r u (fun a ↦ u a + t + 1) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          ((u i - u j - t) * (u i - u j - 1)) / ((u i - u j) * (u i - u j - t - 1)) := by
  let P : ℕ → ℂ → ℂ := fun m z ↦ (ascPochhammer ℂ m).eval z
  have hfact_eq : ∀ k : Fin n → ℕ,
      (∏ i : Fin n, P (k i) (1 + t) / ((k i).factorial : ℂ)) =
        ∏ i : Fin n, P (k i) (1 + t) / P (k i) 1 := fun k ↦
    Finset.prod_congr rfl fun i _ ↦ by
      have h1 : P (k i) 1 = ((k i).factorial : ℂ) := by
        dsimp only [P]
        induction k i with
        | zero => simp
        | succ m ih =>
          rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          ring
      rw [h1]
  have hsum_eq : ratSumLHS t r u (fun a ↦ u a + t + 1) =
      ∑ k ∈ weakCompositions n r,
        (∏ i : Fin n, P (k i) (1 + t) / P (k i) 1) *
          (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            P (k i) (u i - u j - (k j : ℂ) - t) / P (k i) (u i - u j - (k j : ℂ))) *
          (∏ a : Fin n, ∏ j : Fin n,
            P (k j) (u j - (u a + t + 1) + t) / P (k j) (u j - (u a + t + 1))) := by
    rw [ratSumLHS_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ratTermLHS_def, hfact_eq k]
  rw [hsum_eq]
  have hP1 : ∀ z : ℂ, P 1 z = z := fun z ↦ by simp [P, ascPochhammer_one]
  have hcol := principalSpec_collapse (r := r) P (1 + t) 1 1 (-1)
    (fun i j m ↦ u i - u j - (m : ℂ) - t) (fun i j m ↦ u i - u j - (m : ℂ))
    (fun a j ↦ u j - (u a + t + 1) + t) (fun a j ↦ u j - (u a + t + 1))
    (fun z ↦ by simp [P])
    (fun m hm ↦ by
      dsimp only [P]; rw [ascPochhammer_eval_eq_prod_range]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < m)) (by norm_num))
    (fun i ↦ by ring)
    (fun i ↦ by
      simp only [hP1]
      have hneg : u i - (u i + t + 1) = -(1 + t) := by ring
      have hneg1 : u i - (u i + t + 1) + t = -1 := by ring
      rw [hneg1, hneg]; field_simp [ht1])
    (fun i j hij ↦ by
      simp only [hP1, Nat.cast_one]
      have h1 : u i - (u j + t + 1) + t = u i - u j - 1 := by ring
      have h2 : u i - (u j + t + 1) = u i - u j - 1 - t := by ring
      rw [h1, h2]
      have hd1 := hu_shift i j hij
      have hd2 := hu_t i j hij
      field_simp [hd1, hd2])
  rw [hcol, one_pow, one_mul]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [hP1, Nat.cast_zero, sub_zero]
  congr 1 <;> ring

/-- **Principal specialization of `trigSumLHS` (`main.tex:242-247`)**: setting `v_a = t * q * u_a`
at degree `M = r` collapses `trigSumLHS q t r u (fun a ↦ t * q * u a)` to `t ^ r` times the
`r`-subset product sum. -/
theorem trigSumLHS_principalSpec {n r : ℕ} {q t : ℂ} (hq0 : q ≠ 0) (ht0 : t ≠ 0)
    (hq1 : 1 - q ≠ 0) (htq1 : 1 - q * t ≠ 0) {u : Fin n → ℂ} (hu0 : ∀ i, u i ≠ 0)
    (hu_q : ∀ i j, i ≠ j → 1 - q⁻¹ * (u i / u j) ≠ 0)
    (hu_tq : ∀ i j, i ≠ j → 1 - t⁻¹ * q⁻¹ * (u i / u j) ≠ 0) :
    trigSumLHS q t r u (fun a ↦ t * q * u a) =
      t ^ r *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            ((1 - t⁻¹ * (u i / u j)) * (1 - q⁻¹ * (u i / u j))) /
              ((1 - u i / u j) * (1 - t⁻¹ * q⁻¹ * (u i / u j))) := by
  let P : ℕ → ℂ → ℂ := fun m z ↦ TauCeti.qPochhammer z q m
  have hP1 : ∀ z : ℂ, P 1 z = 1 - z := fun z ↦ by simp [P, TauCeti.qPochhammer_def]
  rw [trigSumLHS_def]
  have hcol := principalSpec_collapse (r := r) P (q * t) q t q⁻¹
    (fun i j m ↦ t⁻¹ * q ^ (-(m : ℤ)) * (u i / u j))
    (fun i j m ↦ q ^ (-(m : ℤ)) * (u i / u j))
    (fun a j ↦ t * (u j / (t * q * u a)))
    (fun a j ↦ u j / (t * q * u a))
    (fun z ↦ by simp [P, TauCeti.qPochhammer_def])
    (fun m hm ↦ by
      dsimp only [P]; rw [TauCeti.qPochhammer_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < m)) ?_
      rw [pow_one, inv_mul_cancel₀ hq0, sub_self])
    (fun i ↦ by field_simp [hq0, ht0, hu0 i])
    (fun i ↦ by
      simp only [hP1]
      have h1 : t * (u i / (t * q * u i)) = q⁻¹ := by field_simp [hq0, ht0, hu0 i]
      have h2 : u i / (t * q * u i) = (q * t)⁻¹ := by field_simp [hq0, ht0, hu0 i]
      have hd_inv : 1 - (q * t)⁻¹ ≠ 0 := by
        intro h0
        have heq : q * t = 1 := inv_eq_one.mp (sub_eq_zero.mp h0).symm
        exact htq1 (by rw [heq, sub_self])
      rw [h1, h2, div_mul_div_comm]
      have hnum : (1 - q * t) * (1 - q⁻¹) = t * ((1 - q) * (1 - (q * t)⁻¹)) := by
        field_simp [hq0, ht0]; ring
      rw [hnum, mul_div_cancel_right₀ _ (mul_ne_zero hq1 hd_inv)])
    (fun i j hij ↦ by
      simp only [hP1, Nat.cast_one, zpow_neg_one]
      have h1 : t * (u i / (t * q * u j)) = q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
      have h2 : u i / (t * q * u j) = t⁻¹ * q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
      rw [h1, h2, div_mul_div_cancel₀ (hu_q i j hij), div_self (hu_tq i j hij)])
  simp_rw [trigTermLHS_def]
  rw [hcol]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [hP1, Nat.cast_zero, neg_zero, zpow_zero, one_mul, mul_one]
  have h1 : t * (u i / (t * q * u j)) = q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
  have h2 : u i / (t * q * u j) = t⁻¹ * q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
  rw [h1, h2]

/-- **Principal specialization of `ellSumU` (`main.tex:242-247`)**: setting `v_a = t * q * u_a`
at degree `K = r` collapses `ellSumU p q t n r u (fun a ↦ t * q * u a)` to `t ^ r` times the
`r`-subset theta-product sum. -/
theorem ellSumU_principalSpec {n r : ℕ} {p q t : ℂ} (hq0 : q ≠ 0) (ht0 : t ≠ 0)
    (hq1 : TauCeti.qTheta p q ≠ 0) (htq1 : TauCeti.qTheta p (q * t) ≠ 0)
    {u : Fin n → ℂ} (hu0 : ∀ i, u i ≠ 0)
    (hu_q : ∀ i j, i ≠ j → TauCeti.qTheta p (q⁻¹ * (u i / u j)) ≠ 0)
    (hu_tq : ∀ i j, i ≠ j → TauCeti.qTheta p (t⁻¹ * q⁻¹ * (u i / u j)) ≠ 0) :
    ellSumU p q t n r u (fun a ↦ t * q * u a) =
      t ^ r *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (TauCeti.qTheta p (t⁻¹ * (u i / u j)) * TauCeti.qTheta p (q⁻¹ * (u i / u j))) /
              (TauCeti.qTheta p (u i / u j) * TauCeti.qTheta p (t⁻¹ * q⁻¹ * (u i / u j))) := by
  let P : ℕ → ℂ → ℂ := fun m z ↦ ellipticQPochhammer z p q m
  have hP1 : ∀ z : ℂ, P 1 z = TauCeti.qTheta p z := fun z ↦ by simp [P, ellipticQPochhammer_def]
  rw [ellSumU_def]
  have hcol := principalSpec_collapse (r := r) P (q * t) q t q⁻¹
    (fun i j m ↦ t⁻¹ * q ^ (-(m : ℤ)) * (u i / u j))
    (fun i j m ↦ q ^ (-(m : ℤ)) * (u i / u j))
    (fun a j ↦ t * (u j / (t * q * u a)))
    (fun a j ↦ u j / (t * q * u a))
    (fun z ↦ by simp [P])
    (fun m hm ↦ by
      dsimp only [P]; rw [ellipticQPochhammer_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < m)) ?_
      rw [pow_one, mul_inv_cancel₀ hq0, TauCeti.qTheta_one])
    (fun i ↦ by field_simp [hq0, ht0, hu0 i])
    (fun i ↦ by
      simp only [hP1]
      have h1 : t * (u i / (t * q * u i)) = q⁻¹ := by field_simp [hq0, ht0, hu0 i]
      have h2 : u i / (t * q * u i) = (q * t)⁻¹ := by field_simp [hq0, ht0, hu0 i]
      rw [h1, h2, qTheta_inv hq0, qTheta_inv (mul_ne_zero hq0 ht0)]
      field_simp [hq0, ht0, hq1, htq1])
    (fun i j hij ↦ by
      simp only [hP1, Nat.cast_one, zpow_neg_one]
      have h1 : t * (u i / (t * q * u j)) = q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
      have h2 : u i / (t * q * u j) = t⁻¹ * q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
      rw [h1, h2, div_mul_div_cancel₀ (hu_q i j hij), div_self (hu_tq i j hij)])
  simp_rw [ellTermU_def]
  rw [hcol]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [hP1, Nat.cast_zero, neg_zero, zpow_zero, one_mul, mul_one]
  have h1 : t * (u i / (t * q * u j)) = q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
  have h2 : u i / (t * q * u j) = t⁻¹ * q⁻¹ * (u i / u j) := by field_simp [hq0, ht0, hu0 j]
  rw [h1, h2]

end PrincipalSpecialization

/-! ### Density helper on `ℂ` and main theorems -/

section MainRuijsenaarsIdentity

private theorem eq_zero_of_countable_compl {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hg : ContinuousAt g z₀) {B : Set ℂ} (hB : B.Countable)
    (hzero : ∀ z ∈ U, z ∉ B → g z = 0) : g z₀ = 0 := by
  refine by_contra fun hne ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (hg.tendsto.eventually_ne hne) (hU.mem_nhds hz₀))
  let ψ : ℝ → ℂ := fun r ↦ z₀ + (((ε / 2) / (1 + Real.exp r) : ℝ) : ℂ)
  have hψ_inj : Function.Injective ψ := fun r₁ r₂ heq ↦ by
    have h1 : (ε / 2) / (1 + Real.exp r₁) = (ε / 2) / (1 + Real.exp r₂) :=
      Complex.ofReal_injective (add_left_cancel heq)
    have hd1 : 0 < 1 + Real.exp r₁ := by linarith [Real.exp_pos r₁]
    have hd2 : 0 < 1 + Real.exp r₂ := by linarith [Real.exp_pos r₂]
    have h2 : (ε / 2) * (1 + Real.exp r₂) = (ε / 2) * (1 + Real.exp r₁) := by
      rwa [div_eq_div_iff hd1.ne' hd2.ne'] at h1
    exact Real.exp_injective (by linarith [mul_left_cancel₀ (by positivity : ε / 2 ≠ 0) h2])
  have hψ_mem : ∀ r : ℝ, ψ r ∈ B := fun r ↦ by
    have hd : 1 < 1 + Real.exp r := by linarith [Real.exp_pos r]
    have hpos : 0 < (ε / 2) / (1 + Real.exp r) := by positivity
    have hdist : dist (ψ r) z₀ < ε := by
      rw [show dist (ψ r) z₀ = ‖(((ε / 2) / (1 + Real.exp r) : ℝ) : ℂ)‖ by
          simp [ψ, dist_eq_norm],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      have : (ε / 2) / (1 + Real.exp r) < (ε / 2) / 1 :=
        div_lt_div_of_pos_left (by positivity) zero_lt_one hd
      linarith
    obtain ⟨hgnz, hzU⟩ := hball hdist
    exact by_contra fun hnotB ↦ hgnz (hzero (ψ r) hzU hnotB)
  exact Cardinal.not_countable_real ((hB.preimage hψ_inj).mono fun r _ ↦ hψ_mem r)

private theorem continuousAt_ruijsenaarsDiff {s : ℂ → ℂ} (hs : Continuous s)
    (hs_odd : ∀ w, s (-w) = -s w) {n : ℕ} (r : ℕ) {x : Fin n → ℂ}
    (hx0 : ∀ i j, i ≠ j → s (x i - x j) ≠ 0) {p₀ : ℂ × ℂ}
    (hxβ : ∀ i j, i ≠ j → s (x i - x j - p₀.2) ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ ↦
      ruijsenaarsSingleLHS s n r x p.1 p.2 - ruijsenaarsSingleRHS s n r x p.1 p.2) p₀ := by
  have hc_mul : ∀ {f g : ℂ × ℂ → ℂ},
      ContinuousAt f p₀ → ContinuousAt g p₀ → ContinuousAt (fun p ↦ f p * g p) p₀ :=
    fun hf hg ↦ hf.mul hg
  have hc_div : ∀ {f g : ℂ × ℂ → ℂ},
      ContinuousAt f p₀ → ContinuousAt g p₀ → g p₀ ≠ 0 →
      ContinuousAt (fun p ↦ f p / g p) p₀ := fun hf hg hg0 ↦ hf.div hg hg0
  have hc_prod : ∀ {ι : Type} (S : Finset ι) {f : ι → ℂ × ℂ → ℂ},
      (∀ i ∈ S, ContinuousAt (f i) p₀) → ContinuousAt (fun p ↦ ∏ i ∈ S, f i p) p₀ := by
    intro ι S f hf; classical
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a S ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact hc_mul (hf a (Finset.mem_insert_self a S))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hc_sum : ∀ {ι : Type} (S : Finset ι) {f : ι → ℂ × ℂ → ℂ},
      (∀ i ∈ S, ContinuousAt (f i) p₀) → ContinuousAt (fun p ↦ ∑ i ∈ S, f i p) p₀ := by
    intro ι S f hf; classical
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hc_s : ∀ {f : ℂ × ℂ → ℂ}, ContinuousAt f p₀ → ContinuousAt (fun p ↦ s (f p)) p₀ :=
    fun hf ↦ hs.continuousAt.comp hf
  have hL : ContinuousAt (fun p : ℂ × ℂ ↦ ruijsenaarsSingleLHS s n r x p.1 p.2) p₀ := by
    simp_rw [ruijsenaarsSingleLHS_def]
    refine hc_sum _ fun I _ ↦ hc_prod I fun i hi ↦ hc_prod (Finset.univ \ I) fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    exact hc_div
      (hc_mul (hc_s (continuousAt_const.sub continuous_fst.continuousAt))
        (hc_s ((continuousAt_const.add continuous_fst.continuousAt).sub
          continuous_snd.continuousAt)))
      (hc_mul continuousAt_const (hc_s (continuousAt_const.sub continuous_snd.continuousAt)))
      (mul_ne_zero (hx0 i j hij) (hxβ i j hij))
  have hR : ContinuousAt (fun p : ℂ × ℂ ↦ ruijsenaarsSingleRHS s n r x p.1 p.2) p₀ := by
    simp_rw [ruijsenaarsSingleRHS_def]
    refine hc_sum _ fun I _ ↦ hc_prod I fun i hi ↦ hc_prod (Finset.univ \ I) fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    have hd1 : s (-x i + x j) ≠ 0 := by
      rw [show -x i + x j = -(x i - x j) by ring, hs_odd]
      exact neg_ne_zero.mpr (hx0 i j hij)
    have hd2 : s (-x i + x j - p₀.2) ≠ 0 := by
      rw [show -x i + x j - p₀.2 = x j - x i - p₀.2 by ring]
      exact hxβ j i hij.symm
    exact hc_div
      (hc_mul (hc_s (continuousAt_const.sub continuous_fst.continuousAt))
        (hc_s ((continuousAt_const.add continuous_fst.continuousAt).sub
          continuous_snd.continuousAt)))
      (hc_mul continuousAt_const (hc_s (continuousAt_const.sub continuous_snd.continuousAt)))
      (mul_ne_zero hd1 hd2)
  exact hL.sub hR

private theorem continuousAt_ruijsenaarsDiff_fst {s : ℂ → ℂ} (hs : Continuous s)
    (hs_odd : ∀ w, s (-w) = -s w) {n : ℕ} (r : ℕ) {x : Fin n → ℂ}
    (hx0 : ∀ i j, i ≠ j → s (x i - x j) ≠ 0) {α β : ℂ}
    (hxβ : ∀ i j, i ≠ j → s (x i - x j - β) ≠ 0) :
    ContinuousAt (fun z : ℂ ↦
      ruijsenaarsSingleLHS s n r x z β - ruijsenaarsSingleRHS s n r x z β) α :=
  ContinuousAt.comp (g := fun p : ℂ × ℂ ↦
      ruijsenaarsSingleLHS s n r x p.1 p.2 - ruijsenaarsSingleRHS s n r x p.1 p.2)
    (f := fun z : ℂ ↦ (z, β))
    (continuousAt_ruijsenaarsDiff hs hs_odd r hx0 (p₀ := (α, β)) hxβ)
    (continuousAt_id.prodMk continuousAt_const)

private theorem continuousAt_ruijsenaarsDiff_snd {s : ℂ → ℂ} (hs : Continuous s)
    (hs_odd : ∀ w, s (-w) = -s w) {n : ℕ} (r : ℕ) {x : Fin n → ℂ}
    (hx0 : ∀ i j, i ≠ j → s (x i - x j) ≠ 0) (α : ℂ) {β : ℂ}
    (hxβ : ∀ i j, i ≠ j → s (x i - x j - β) ≠ 0) :
    ContinuousAt (fun z : ℂ ↦
      ruijsenaarsSingleLHS s n r x α z - ruijsenaarsSingleRHS s n r x α z) β :=
  ContinuousAt.comp (g := fun p : ℂ × ℂ ↦
      ruijsenaarsSingleLHS s n r x p.1 p.2 - ruijsenaarsSingleRHS s n r x p.1 p.2)
    (f := fun z : ℂ ↦ (α, z))
    (continuousAt_ruijsenaarsDiff hs hs_odd r hx0 (p₀ := (α, β)) hxβ)
    (continuousAt_const.prodMk continuousAt_id)

private theorem isOpen_den_beta {s : ℂ → ℂ} (hs : Continuous s) {n : ℕ} (x : Fin n → ℂ) :
    IsOpen {β : ℂ | ∀ i j : Fin n, i ≠ j → s (x i - x j - β) ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro β₀ hβ₀
  have hev : ∀ᶠ β in 𝓝 β₀, ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, s (x i - x j - β) ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all_finset (Finset.univ.erase i) |>.mpr fun j hj ↦
        (hs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.eventually_ne
          (hβ₀ i j (Finset.ne_of_mem_erase hj).symm)
  exact hev.mono fun β h i j hij ↦ h i j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

private theorem ratSumRHS_eq_neg_swap {n : ℕ} (t : ℂ) (M : ℕ) (u v : Fin n → ℂ) :
    ratSumRHS t M u v = ratSumLHS t M (-v) (-u) := by
  rw [ratSumRHS_def, ratSumLHS_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ratTermRHS_def, ratTermLHS_def]
  congr 1
  · congr 1
    have hcomm : ∀ (f : Fin n → Fin n → ℂ),
        (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a, f a b) =
          ∏ b : Fin n, ∏ a ∈ Finset.univ.erase b, f a b := fun f ↦ by
      have h1 : ∀ (a : Fin n) (g : Fin n → ℂ),
          (∏ b ∈ Finset.univ.erase a, g b) = ∏ b : Fin n, if b = a then 1 else g b := fun a g ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ if b = a then 1 else g b)
          (Finset.mem_univ a)]
        simp only [↓reduceIte, one_mul]
        exact (Finset.prod_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]).symm
      simp_rw [h1]; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun a _ ↦ by
        by_cases h : a = b
        · subst h; simp
        · simp [h, Ne.symm h]
    rw [hcomm]
    refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [Pi.neg_apply]
    have h1 : -v b - -v a - (k a : ℂ) - t = v a - v b - (k a : ℂ) - t := by ring
    have h2 : -v b - -v a - (k a : ℂ) = v a - v b - (k a : ℂ) := by ring
    rw [h1, h2]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [Pi.neg_apply]
    have h1 : -v a - -u j + t = u j - v a + t := by ring
    have h2 : -v a - -u j = u j - v a := by ring
    rw [h1, h2]

/-- **Ruijsenaars's single-tuple identity (`\label{I6}`, rational case `s = id`)**: deduced from
`rationalHypergeometricIdentity` via `ratSumLHS_principalSpec`. -/
theorem ruijsenaars_single_tuple_rational (n r : ℕ) (x : Fin n → ℂ) (α β : ℂ)
    (hx0 : ∀ i j, i ≠ j → x i - x j ≠ 0)
    (hxβ : ∀ i j, i ≠ j → x i - x j - β ≠ 0) :
    ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x α β =
      ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x α β := by
  have hstep_α : ∀ {β' : ℂ}, β' ≠ 0 → (∀ i j, i ≠ j → x i - x j - β' ≠ 0) →
      ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x α β' -
        ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x α β' = 0 := by
    intro β' hβ0 hxβ'
    let Bα : Set ℂ := {β'} ∪
      (⋃ (i : Fin n) (j : Fin n) (p : ℤ) (_ : p ≠ 0), {β' - (x i - x j) / (p : ℂ)}) ∪
      (⋃ (j : Fin n) (a : Fin n) (s : ℕ) (_ : s ≠ 0), {β' + (x j - x a - β') / (s : ℂ)}) ∪
      (⋃ (i : Fin n) (j : Fin n), {β' - (x i - x j - β')})
    have hBα : Bα.Countable :=
      (((Set.countable_singleton _).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
    have hc_α : ContinuousAt (fun z : ℂ ↦
        ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x z β' -
          ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x z β') α :=
      continuousAt_ruijsenaarsDiff_fst continuous_id (fun _ ↦ rfl) r hx0 hxβ'
    refine eq_zero_of_countable_compl (g := fun z ↦
        ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x z β' -
          ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x z β')
      isOpen_univ (Set.mem_univ α) hc_α hBα fun α' _ hnot ↦ ?_
    simp only [Bα, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨⟨hαβ, hne_xx⟩, hne_xy⟩, hne_t⟩
    let d := β' - α'
    have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
    let t := α' / d
    let u : Fin n → ℂ := fun i ↦ x i / d
    let v : Fin n → ℂ := fun a ↦ u a + t + 1
    have ht1 : 1 + t ≠ 0 := by
      have heq : 1 + t = β' / d := by dsimp only [t, d]; field_simp [hd0]; ring
      rw [heq]; exact div_ne_zero hβ0 hd0
    have hv_eq : ∀ a, v a = (x a + β') / d := fun a ↦ by
      dsimp only [v, u, t, d]; field_simp [hd0]; ring
    have hden : RatDenNeZero r u v :=
      { hxx := fun i j hij p _ _ heq ↦ by
          by_cases hp0 : p = 0
          · subst hp0; simp only [Int.cast_zero] at heq
            exact hx0 i j hij (by dsimp only [u] at heq; exact (div_eq_zero_iff.mp
              (by rwa [← sub_div] at heq)).resolve_right hd0)
          · refine hne_xx i j p hp0 ?_
            have h1 : x i - x j = (p : ℂ) * (β' - α') := by
              dsimp only [u, d] at heq; rw [← sub_div, div_eq_iff hd0] at heq; exact heq
            have hp_c : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp0
            field_simp [hp_c]; linear_combination h1
        hyy := fun a b hab p hlo hhi heq ↦ by
          have huv_sub : v a - v b = u a - u b := by dsimp only [v]; ring
          rw [huv_sub] at heq
          by_cases hp0 : p = 0
          · subst hp0; simp only [Int.cast_zero] at heq
            exact hx0 a b hab (by dsimp only [u] at heq; exact (div_eq_zero_iff.mp
              (by rwa [← sub_div] at heq)).resolve_right hd0)
          · refine hne_xx a b p hp0 ?_
            have h1 : x a - x b = (p : ℂ) * (β' - α') := by
              dsimp only [u, d] at heq; rw [← sub_div, div_eq_iff hd0] at heq; exact heq
            have hp_c : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp0
            field_simp [hp_c]; linear_combination h1
        hxy := fun j a s _ heq ↦ by
          have hsub : u j - v a = (x j - x a - β') / d := by
            rw [hv_eq a]; dsimp only [u]; field_simp [hd0]; ring
          rw [hsub] at heq
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · simp only [Nat.cast_zero, neg_zero] at heq
            have h0 : x j - x a - β' = 0 := (div_eq_zero_iff.mp heq).resolve_right hd0
            by_cases hja : j = a
            · subst hja; simp [hβ0] at h0
            · exact hxβ' j a hja h0
          · refine hne_xy j a s hs_pos.ne' ?_
            have h1 : x j - x a - β' = -(s : ℂ) * (β' - α') := by
              dsimp only [d] at heq; rw [div_eq_iff hd0] at heq; exact heq
            have hs_c : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
            field_simp [hs_c]; linear_combination -h1 }
    have hu_shift : ∀ i j, i ≠ j → u i - u j - 1 ≠ 0 := fun i j hij h0 ↦
      hne_xx i j 1 one_ne_zero (by
        have h1 : x i - x j = β' - α' := by
          dsimp only [u, d] at h0
          have h2 : (x i - x j) / (β' - α') = 1 := by rw [sub_div]; exact sub_eq_zero.mp h0
          exact (div_eq_one_iff_eq hd0).mp h2
        simp [h1])
    have hu_t : ∀ i j, i ≠ j → u i - u j - 1 - t ≠ 0 := fun i j hij h0 ↦
      hxβ' i j hij (by
        have h1 : (x i - x j - β') / d = 0 := by
          have heq : (x i - x j - β') / d = u i - u j - 1 - t := by
            dsimp only [u, t, d]; field_simp [hd0]; ring
          rw [heq, h0]
        exact (div_eq_zero_iff.mp h1).resolve_right hd0)
    have hid_rat := rationalHypergeometricIdentity t hden
    have hL_spec := ratSumLHS_principalSpec (r := r) ht1 hu_shift hu_t
    have hv_neg : (fun a ↦ (-v a) + t + 1) = -u := by
      ext a; simp only [Pi.neg_apply]; dsimp only [v]; ring
    have hR_spec : ratSumRHS t r u v =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            ((-v i - -v j - t) * (-v i - -v j - 1)) /
              ((-v i - -v j) * (-v i - -v j - t - 1)) := by
      rw [ratSumRHS_eq_neg_swap, ← hv_neg]
      exact ratSumLHS_principalSpec ht1
        (fun i j hij ↦ by
          simp only [Pi.neg_apply]
          have heq : (-v i) - (-v j) - 1 = u j - u i - 1 := by dsimp only [v]; ring
          rw [heq]; exact hu_shift j i hij.symm)
        (fun i j hij ↦ by
          simp only [Pi.neg_apply]
          have heq : (-v i) - (-v j) - 1 - t = u j - u i - 1 - t := by dsimp only [v]; ring
          rw [heq]; exact hu_t j i hij.symm)
    have hL_match : (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            ((u i - u j - t) * (u i - u j - 1)) / ((u i - u j) * (u i - u j - t - 1))) =
        ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x α' β' := by
      rw [ruijsenaarsSingleLHS_def]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
        Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [id, u, t, d]
      have hd2 : (β' - α') * (β' - α') ≠ 0 := mul_ne_zero hd0 hd0
      have hn1 : (x i / (β' - α') - x j / (β' - α') - α' / (β' - α')) *
          (x i / (β' - α') - x j / (β' - α') - 1) =
          ((x i - x j - α') * (x i - x j + α' - β')) / ((β' - α') * (β' - α')) := by
        field_simp [hd0]; ring
      have hn2 : (x i / (β' - α') - x j / (β' - α')) *
          (x i / (β' - α') - x j / (β' - α') - α' / (β' - α') - 1) =
          ((x i - x j) * (x i - x j - β')) / ((β' - α') * (β' - α')) := by
        field_simp [hd0]; ring
      rw [hn1, hn2, div_div_div_cancel_right₀ hd2]
    have hR_match : (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            ((-v i - -v j - t) * (-v i - -v j - 1)) /
              ((-v i - -v j) * (-v i - -v j - t - 1))) =
        ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x α' β' := by
      rw [ruijsenaarsSingleRHS_def]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
        Finset.prod_congr rfl fun j _ ↦ ?_
      have hv_diff : -v i - -v j = (-x i + x j) / (β' - α') := by
        dsimp only [v, u, d]; field_simp [hd0]; ring
      rw [hv_diff]
      dsimp only [id, t, d]
      have hd2 : (β' - α') * (β' - α') ≠ 0 := mul_ne_zero hd0 hd0
      have hn1 : ((-x i + x j) / (β' - α') - α' / (β' - α')) *
          ((-x i + x j) / (β' - α') - 1) =
          ((-x i + x j - α') * (-x i + x j + α' - β')) / ((β' - α') * (β' - α')) := by
        field_simp [hd0]; ring
      have hn2 : ((-x i + x j) / (β' - α')) *
          ((-x i + x j) / (β' - α') - α' / (β' - α') - 1) =
          ((-x i + x j) * (-x i + x j - β')) / ((β' - α') * (β' - α')) := by
        field_simp [hd0]; ring
      rw [hn1, hn2, div_div_div_cancel_right₀ hd2]
    have heq_main : ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x α' β' =
        ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x α' β' := by
      rw [← hL_match, ← hR_match, ← hL_spec, ← hR_spec]
      exact hid_rat
    exact sub_eq_zero.mpr heq_main
  have hc_β : ContinuousAt (fun z : ℂ ↦
      ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x α z -
        ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x α z) β :=
    continuousAt_ruijsenaarsDiff_snd continuous_id (fun _ ↦ rfl) r hx0 α hxβ
  exact sub_eq_zero.mp (eq_zero_of_countable_compl
    (g := fun z ↦ ruijsenaarsSingleLHS (id : ℂ → ℂ) n r x α z -
      ruijsenaarsSingleRHS (id : ℂ → ℂ) n r x α z) (z₀ := β)
    (isOpen_den_beta continuous_id x) hxβ hc_β
    (Set.countable_singleton 0) fun β' hβ'_open hβ'0 ↦
      hstep_α (Set.mem_singleton_iff.mp.mt hβ'0) hβ'_open)


private theorem one_sub_exp_two_I_mul (z : ℂ) :
    1 - cexp (2 * I * z) = (-2 * I) * cexp (I * z) * Complex.sin z := by
  have he1 : cexp (I * z) = Complex.cos z + Complex.sin z * I := by
    rw [mul_comm I z, Complex.exp_mul_I]
  have he2 : cexp (2 * I * z) = (Complex.cos z + Complex.sin z * I) ^ 2 := by
    rw [show 2 * I * z = I * z + I * z by ring, Complex.exp_add, he1, sq]
  rw [he1, he2]
  linear_combination -(Complex.sin_sq_add_cos_sq z) + Complex.sin z ^ 2 * Complex.I_mul_I

private theorem exp_two_I_mul_eq_one_iff {β₀ w : ℂ} (hβ₀ : β₀ ≠ 0) :
    cexp (2 * I * β₀ * w) = 1 ↔ ∃ m : ℤ, w = (m : ℂ) * π / β₀ := by
  constructor
  · intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h1.trans Complex.exp_zero.symm)
    refine ⟨m, ?_⟩
    rw [eq_div_iff hβ₀]
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination hm)
  · rintro ⟨m, rfl⟩
    have hexp : 2 * I * β₀ * ((m : ℂ) * π / β₀) = (m : ℂ) * (2 * π * I) := by
      field_simp [hβ₀]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

private theorem exp_two_I_mul_eq_one_iff_sin_zero (β₀ w : ℂ) :
    cexp (2 * I * β₀ * w) = 1 ↔ Complex.sin (β₀ * w) = 0 := by
  have h1 := one_sub_exp_two_I_mul (β₀ * w)
  rw [show 2 * I * (β₀ * w) = 2 * I * β₀ * w by ring] at h1
  have hnz : (-2 * I) * cexp (I * (β₀ * w)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero) (Complex.exp_ne_zero _)
  constructor
  · intro heq
    have h0 : 1 - cexp (2 * I * β₀ * w) = 0 := by rw [heq, sub_self]
    rw [h1] at h0
    exact (mul_eq_zero.mp h0).resolve_left hnz
  · intro hs0
    have h0 : 1 - cexp (2 * I * β₀ * w) = 0 := by rw [h1, hs0, mul_zero]
    exact (sub_eq_zero.mp h0).symm

private theorem exp_sub_ratio_eq_sin_ratio (β₀ : ℂ) {a b c d : ℂ} (hab : a + b = c + d) :
    ((1 - cexp (2 * I * β₀ * a)) * (1 - cexp (2 * I * β₀ * b))) /
      ((1 - cexp (2 * I * β₀ * c)) * (1 - cexp (2 * I * β₀ * d))) =
    (Complex.sin (β₀ * a) * Complex.sin (β₀ * b)) /
      (Complex.sin (β₀ * c) * Complex.sin (β₀ * d)) := by
  let C := (-2 * I) ^ 2 * cexp (I * β₀ * (c + d))
  have hC : C ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero))
      (Complex.exp_ne_zero _)
  have hpair : ∀ x y : ℂ, x + y = c + d →
      (1 - cexp (2 * I * β₀ * x)) * (1 - cexp (2 * I * β₀ * y)) =
        C * (Complex.sin (β₀ * x) * Complex.sin (β₀ * y)) := fun x y hxy ↦ by
    have hx := one_sub_exp_two_I_mul (β₀ * x)
    have hy := one_sub_exp_two_I_mul (β₀ * y)
    rw [show 2 * I * (β₀ * x) = 2 * I * β₀ * x by ring] at hx
    rw [show 2 * I * (β₀ * y) = 2 * I * β₀ * y by ring] at hy
    rw [hx, hy]
    have hexp : cexp (I * (β₀ * x)) * cexp (I * (β₀ * y)) = cexp (I * β₀ * (c + d)) := by
      rw [← Complex.exp_add]; congr 1; linear_combination I * β₀ * hxy
    calc ((-2 * I) * cexp (I * (β₀ * x)) * Complex.sin (β₀ * x)) *
          ((-2 * I) * cexp (I * (β₀ * y)) * Complex.sin (β₀ * y))
        = (-2 * I) ^ 2 * (cexp (I * (β₀ * x)) * cexp (I * (β₀ * y))) *
            (Complex.sin (β₀ * x) * Complex.sin (β₀ * y)) := by ring
      _ = C * (Complex.sin (β₀ * x) * Complex.sin (β₀ * y)) := by rw [hexp]
  rw [hpair a b hab, hpair c d rfl, mul_div_mul_left _ _ hC]

/-- **Ruijsenaars's single-tuple identity (`\label{I6}`, trigonometric case
`s = fun w ↦ Complex.sin (β₀ * w)`)**: deduced from `trigHypergeometricIdentity`
via `trigSumLHS_principalSpec` and `trigSumLHS_inv_swap`. -/
theorem ruijsenaars_single_tuple_trig (β₀ : ℂ) (n r : ℕ) (x : Fin n → ℂ) (α β : ℂ)
    (hx0 : ∀ i j, i ≠ j → Complex.sin (β₀ * (x i - x j)) ≠ 0)
    (hxβ : ∀ i j, i ≠ j → Complex.sin (β₀ * (x i - x j - β)) ≠ 0) :
    ruijsenaarsSingleLHS (fun w ↦ Complex.sin (β₀ * w)) n r x α β =
      ruijsenaarsSingleRHS (fun w ↦ Complex.sin (β₀ * w)) n r x α β := by
  by_cases hn : n ≤ 1
  · exact ruijsenaarsSingle_of_le_one _ hn r x α β
  have hβ₀ : β₀ ≠ 0 := fun h0 ↦
    hx0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) (by simp [h0])
  let sTrig : ℂ → ℂ := fun w ↦ Complex.sin (β₀ * w)
  have hs_cont : Continuous sTrig :=
    Complex.continuous_sin.comp (continuous_const.mul continuous_id)
  have hs_odd : ∀ w, sTrig (-w) = -sTrig w := fun w ↦ by simp [sTrig, mul_neg, Complex.sin_neg]
  let κ := 2 * I * β₀
  have hstep_α : ∀ {β' : ℂ}, (∀ m : ℤ, β' ≠ (m : ℂ) * π / β₀) →
      (∀ i j, i ≠ j → sTrig (x i - x j - β') ≠ 0) →
      ruijsenaarsSingleLHS sTrig n r x α β' - ruijsenaarsSingleRHS sTrig n r x α β' = 0 := by
    intro β' hβ'_lat hxβ'
    let Bα : Set ℂ :=
      (⋃ (p : ℤ) (_ : p ≠ 0) (m : ℤ), {β' - ((m : ℂ) * π / β₀) / (p : ℂ)}) ∪
      (⋃ (i : Fin n) (j : Fin n) (p : ℤ) (_ : p ≠ 0) (m : ℤ),
        {β' - (x i - x j - (m : ℂ) * π / β₀) / (p : ℂ)}) ∪
      (⋃ (j : Fin n) (a : Fin n) (s : ℕ) (_ : s ≠ 0) (m : ℤ),
        {β' + (x j - x a - β' - (m : ℂ) * π / β₀) / (s : ℂ)})
    have hBα : Bα.Countable :=
      ((Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
    have hc_α : ContinuousAt (fun z : ℂ ↦
        ruijsenaarsSingleLHS sTrig n r x z β' - ruijsenaarsSingleRHS sTrig n r x z β') α :=
      continuousAt_ruijsenaarsDiff_fst hs_cont hs_odd r hx0 hxβ'
    refine eq_zero_of_countable_compl
      (g := fun z ↦ ruijsenaarsSingleLHS sTrig n r x z β' - ruijsenaarsSingleRHS sTrig n r x z β')
      isOpen_univ (Set.mem_univ α) hc_α hBα fun α' _ hnot ↦ ?_
    simp only [Bα, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨hne_q, hne_uu⟩, hne_uv⟩
    let q := cexp (κ * (β' - α'))
    let t := cexp (κ * α')
    let u : Fin n → ℂ := fun i ↦ cexp (κ * x i)
    let v : Fin n → ℂ := fun a ↦ t * q * u a
    have hq0 : q ≠ 0 := Complex.exp_ne_zero _
    have ht0 : t ≠ 0 := Complex.exp_ne_zero _
    have hu0 : ∀ i, u i ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
    have hv_exp : ∀ a, v a = cexp (κ * (x a + β')) := fun a ↦ by
      dsimp only [v, u, t, q]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hq_nontors : ∀ p : ℤ, p ≠ 0 → q ^ p ≠ 1 := fun p hp0 heq ↦ by
      have hexp : cexp (2 * I * β₀ * ((p : ℂ) * (β' - α'))) = 1 := by
        rw [show 2 * I * β₀ * ((p : ℂ) * (β' - α')) = (p : ℂ) * (κ * (β' - α')) by
          dsimp only [κ]; ring, Complex.exp_int_mul]
        exact heq
      obtain ⟨m, hm⟩ := (exp_two_I_mul_eq_one_iff hβ₀).mp hexp
      refine hne_q p hp0 m ?_
      have hp_c : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp0
      have h1 : ((m : ℂ) * π / β₀) / (p : ℂ) = β' - α' :=
        (div_eq_iff hp_c).mpr (by linear_combination -hm)
      rw [h1]; ring
    have huu_all : ∀ i j, i ≠ j → ∀ p : ℤ, u i ≠ q ^ p * u j := fun i j hij p heq ↦ by
      have hexp : cexp (2 * I * β₀ * ((x i - x j) - (p : ℂ) * (β' - α'))) = 1 := by
        have h1 : u i / (q ^ p * u j) = 1 := div_eq_one_iff_eq
          (mul_ne_zero (zpow_ne_zero p hq0) (hu0 j)) |>.mpr heq
        rw [← h1]; dsimp only [u, q]
        rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_sub]; congr 1
        dsimp only [κ]; ring
      by_cases hp0 : p = 0
      · subst hp0
        simp only [Int.cast_zero, zero_mul, sub_zero] at hexp
        exact hx0 i j hij ((exp_two_I_mul_eq_one_iff_sin_zero β₀ (x i - x j)).mp hexp)
      · obtain ⟨m, hm⟩ := (exp_two_I_mul_eq_one_iff hβ₀).mp hexp
        refine hne_uu i j p hp0 m ?_
        have hp_c : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp0
        have h1 : (x i - x j - (m : ℂ) * π / β₀) / (p : ℂ) = β' - α' :=
          (div_eq_iff hp_c).mpr (by linear_combination hm)
        rw [h1]; ring
    have hden : TrigDenNeZero r q t u v :=
      { hq0 := hq0, ht0 := ht0, hu0 := hu0
        hv0 := fun a ↦ mul_ne_zero (mul_ne_zero ht0 hq0) (hu0 a)
        hq := fun s hs1 _ ↦ by
          rw [← zpow_natCast]; exact hq_nontors (s : ℤ) (by omega)
        huu := fun i j hij p _ _ ↦ huu_all i j hij p
        hvv := fun a b hab p _ _ heq ↦ huu_all a b hab p (by
          have h1 : t * q * u a = t * q * (q ^ p * u b) := by
            dsimp only [v] at heq; linear_combination heq
          exact mul_left_cancel₀ (mul_ne_zero ht0 hq0) h1)
        huv := fun j a s _ heq ↦ by
          have hexp : cexp (2 * I * β₀ * ((s : ℂ) * (β' - α') + (x j - x a - β'))) = 1 := by
            have h1 : (q ^ s * u j) / v a = 1 := (div_eq_one_iff_eq
              (by rw [hv_exp]; exact Complex.exp_ne_zero _)).mpr heq
            rw [← h1, hv_exp]; dsimp only [u, q]
            rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]; congr 1
            dsimp only [κ]; ring
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · simp only [Nat.cast_zero, zero_mul, zero_add] at hexp
            by_cases hja : j = a
            · subst hja
              obtain ⟨m, hm⟩ := (exp_two_I_mul_eq_one_iff hβ₀).mp hexp
              exact hβ'_lat (-m) (by push_cast; linear_combination -hm)
            · exact hxβ' j a hja
                ((exp_two_I_mul_eq_one_iff_sin_zero β₀ (x j - x a - β')).mp hexp)
          · obtain ⟨m, hm⟩ := (exp_two_I_mul_eq_one_iff hβ₀).mp hexp
            refine hne_uv j a s hs_pos.ne' m ?_
            have hs_c : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
            have h1 : (x j - x a - β' - (m : ℂ) * π / β₀) / (s : ℂ) = α' - β' :=
              (div_eq_iff hs_c).mpr (by linear_combination hm)
            linear_combination -h1 }
    have hq1 : 1 - q ≠ 0 := fun h0 ↦
      hq_nontors 1 one_ne_zero (by simpa using (sub_eq_zero.mp h0).symm)
    have htq1 : 1 - q * t ≠ 0 := fun h0 ↦ by
      have hexp : cexp (2 * I * β₀ * β') = 1 := by
        have hqt : q * t = cexp (2 * I * β₀ * β') := by
          dsimp only [q, t, κ]; rw [← Complex.exp_add]; congr 1; ring
        rw [← hqt]; exact (sub_eq_zero.mp h0).symm
      obtain ⟨m, hm⟩ := (exp_two_I_mul_eq_one_iff hβ₀).mp hexp
      exact hβ'_lat m hm
    have hu_q : ∀ i j, i ≠ j → 1 - q⁻¹ * (u i / u j) ≠ 0 := fun i j hij h0 ↦
      huu_all i j hij 1 (by
        have h1 : q⁻¹ * (u i / u j) = 1 := (sub_eq_zero.mp h0).symm
        rw [zpow_one]; field_simp [hq0, hu0 j] at h1 ⊢; linear_combination h1)
    have hu_tq : ∀ i j, i ≠ j → 1 - t⁻¹ * q⁻¹ * (u i / u j) ≠ 0 := fun i j hij h0 ↦ by
      have hexp : cexp (2 * I * β₀ * (x i - x j - β')) = 1 := by
        have heq : t⁻¹ * q⁻¹ * (u i / u j) = cexp (2 * I * β₀ * (x i - x j - β')) := by
          dsimp only [t, q, u, κ]
          rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_sub,
            ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        rw [← heq]; exact (sub_eq_zero.mp h0).symm
      exact hxβ' i j hij ((exp_two_I_mul_eq_one_iff_sin_zero β₀ (x i - x j - β')).mp hexp)
    have hid_trig := trigHypergeometricIdentity hden
    have hL_spec := trigSumLHS_principalSpec (r := r) hq0 ht0 hq1 htq1 hu0 hu_q hu_tq
    have hv_inv_spec : (fun a ↦ t * q * (v a)⁻¹) = fun a ↦ (u a)⁻¹ := by
      ext a; dsimp only [v]; field_simp [ht0, hq0, hu0 a]
    have hR_spec : trigSumRHS q t r u v =
        t ^ r * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            ((1 - t⁻¹ * ((v i)⁻¹ / (v j)⁻¹)) * (1 - q⁻¹ * ((v i)⁻¹ / (v j)⁻¹))) /
              ((1 - (v i)⁻¹ / (v j)⁻¹) * (1 - t⁻¹ * q⁻¹ * ((v i)⁻¹ / (v j)⁻¹))) := by
      rw [← trigSumLHS_inv_swap, ← hv_inv_spec]
      have hv_div : ∀ i j, (v i)⁻¹ / (v j)⁻¹ = u j / u i := fun i j ↦ by
        dsimp only [v]; field_simp [ht0, hq0, hu0 i, hu0 j]
      exact trigSumLHS_principalSpec hq0 ht0 hq1 htq1
        (fun i ↦ inv_ne_zero (mul_ne_zero (mul_ne_zero ht0 hq0) (hu0 i)))
        (fun i j hij ↦ by rw [hv_div]; exact hu_q j i hij.symm)
        (fun i j hij ↦ by rw [hv_div]; exact hu_tq j i hij.symm)
    have hL_match : (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ J, ∏ j ∈ Finset.univ \ J,
            ((1 - t⁻¹ * (u i / u j)) * (1 - q⁻¹ * (u i / u j))) /
              ((1 - u i / u j) * (1 - t⁻¹ * q⁻¹ * (u i / u j)))) =
        ruijsenaarsSingleLHS sTrig n r x α' β' := by
      rw [ruijsenaarsSingleLHS_def]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.prod_congr rfl fun i _ ↦
        Finset.prod_congr rfl fun j _ ↦ ?_
      have e1 : t⁻¹ * (u i / u j) = cexp (2 * I * β₀ * (x i - x j - α')) := by
        dsimp only [t, u, κ]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e2 : q⁻¹ * (u i / u j) = cexp (2 * I * β₀ * (x i - x j + α' - β')) := by
        dsimp only [q, u, κ]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e3 : u i / u j = cexp (2 * I * β₀ * (x i - x j)) := by
        dsimp only [u, κ]; rw [← Complex.exp_sub]; congr 1; ring
      have e4 : t⁻¹ * q⁻¹ * (u i / u j) = cexp (2 * I * β₀ * (x i - x j - β')) := by
        dsimp only [t, q, u, κ]
        rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_sub,
          ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [e4, e1, e2, e3]
      exact exp_sub_ratio_eq_sin_ratio β₀ (by ring)
    have hR_match : (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ J, ∏ j ∈ Finset.univ \ J,
            ((1 - t⁻¹ * ((v i)⁻¹ / (v j)⁻¹)) * (1 - q⁻¹ * ((v i)⁻¹ / (v j)⁻¹))) /
              ((1 - (v i)⁻¹ / (v j)⁻¹) * (1 - t⁻¹ * q⁻¹ * ((v i)⁻¹ / (v j)⁻¹)))) =
        ruijsenaarsSingleRHS sTrig n r x α' β' := by
      rw [ruijsenaarsSingleRHS_def]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.prod_congr rfl fun i _ ↦
        Finset.prod_congr rfl fun j _ ↦ ?_
      have hv_div : (v i)⁻¹ / (v j)⁻¹ = u j / u i := by
        dsimp only [v]; field_simp [ht0, hq0, hu0 i, hu0 j]
      rw [hv_div]
      have e1 : t⁻¹ * (u j / u i) = cexp (2 * I * β₀ * (-x i + x j - α')) := by
        dsimp only [t, u, κ]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e2 : q⁻¹ * (u j / u i) = cexp (2 * I * β₀ * (-x i + x j + α' - β')) := by
        dsimp only [q, u, κ]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e3 : u j / u i = cexp (2 * I * β₀ * (-x i + x j)) := by
        dsimp only [u, κ]; rw [← Complex.exp_sub]; congr 1; ring
      have e4 : t⁻¹ * q⁻¹ * (u j / u i) = cexp (2 * I * β₀ * (-x i + x j - β')) := by
        dsimp only [t, q, u, κ]
        rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_sub,
          ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [e4, e1, e2, e3]
      exact exp_sub_ratio_eq_sin_ratio β₀ (by ring)
    rw [hL_spec, hR_spec, hL_match, hR_match] at hid_trig
    exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero r ht0) hid_trig)
  let Bβ : Set ℂ := ⋃ m : ℤ, {(m : ℂ) * π / β₀}
  have hBβ : Bβ.Countable := Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have hc_β : ContinuousAt (fun z : ℂ ↦
      ruijsenaarsSingleLHS sTrig n r x α z - ruijsenaarsSingleRHS sTrig n r x α z) β :=
    continuousAt_ruijsenaarsDiff_snd hs_cont hs_odd r hx0 α hxβ
  exact sub_eq_zero.mp (eq_zero_of_countable_compl
    (g := fun z ↦ ruijsenaarsSingleLHS sTrig n r x α z - ruijsenaarsSingleRHS sTrig n r x α z)
    (z₀ := β) (isOpen_den_beta hs_cont x) hxβ hc_β hBβ
    fun β' hβ'_open hβ'B ↦ hstep_α
      (fun m hm ↦ hβ'B (Set.mem_iUnion.mpr ⟨m, Set.mem_singleton_iff.mpr hm⟩)) hβ'_open)

private theorem qTheta_exp_eq_zero_iff_oddTheta {r₀ τ : ℂ} (hr₀ : r₀ ≠ 0) (hτ : 0 < τ.im)
    (w : ℂ) :
    TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * w)) = 0 ↔
      EllipticGamma.oddTheta r₀ τ w = 0 := by
  have hp_dual : ‖cexp (-2 * π * I / τ)‖ < 1 := by
    have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨-1 / τ, by
      simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩⟩
    simpa [show 2 * π * I * (-1 / τ) = -2 * π * I / τ by ring] using h
  have hmod := EllipticGamma.oddTheta_eq_qTheta hr₀ hτ w
  rw [show -2 * π * I * w / r₀ = (-2 * π * I / r₀) * w by ring] at hmod
  have hpref : -I * cexp (π * I * (1 / 6 / τ + τ / 6)) *
      (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) * cexp (π * I * w / r₀) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _))
        (TauCeti.tprod_one_sub_pow_ne_zero hp_dual))
      (Complex.exp_ne_zero _)
  rw [hmod]
  exact ⟨fun h0 ↦ by rw [h0, mul_zero], fun h0 ↦ (mul_eq_zero.mp h0).resolve_left hpref⟩

private theorem qTheta_exp_ratio_eq_oddTheta_ratio {r₀ τ : ℂ} (hr₀ : r₀ ≠ 0) (hτ : 0 < τ.im)
    {a b c d : ℂ} (hab : a + b = c + d) :
    (TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * a)) *
      TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * b))) /
    (TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * c)) *
      TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * d))) =
    (EllipticGamma.oddTheta r₀ τ a * EllipticGamma.oddTheta r₀ τ b) /
      (EllipticGamma.oddTheta r₀ τ c * EllipticGamma.oddTheta r₀ τ d) := by
  have hp_dual : ‖cexp (-2 * π * I / τ)‖ < 1 := by
    have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨-1 / τ, by
      simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩⟩
    simpa [show 2 * π * I * (-1 / τ) = -2 * π * I / τ by ring] using h
  let C_mod := -I * cexp (π * I * (1 / 6 / τ + τ / 6)) *
    (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1)))
  have hC_mod : C_mod ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _))
      (TauCeti.tprod_one_sub_pow_ne_zero hp_dual)
  let C := C_mod ^ 2 * cexp (π * I * (c + d) / r₀)
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC_mod) (Complex.exp_ne_zero _)
  have hpair : ∀ x y : ℂ, x + y = c + d →
      EllipticGamma.oddTheta r₀ τ x * EllipticGamma.oddTheta r₀ τ y =
        C * (TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * x)) *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * y))) :=
    fun x y hxy ↦ by
      have hx := EllipticGamma.oddTheta_eq_qTheta hr₀ hτ x
      have hy := EllipticGamma.oddTheta_eq_qTheta hr₀ hτ y
      rw [show -2 * π * I * x / r₀ = (-2 * π * I / r₀) * x by ring] at hx
      rw [show -2 * π * I * y / r₀ = (-2 * π * I / r₀) * y by ring] at hy
      rw [hx, hy]
      have hexp : cexp (π * I * x / r₀) * cexp (π * I * y / r₀) =
          cexp (π * I * (c + d) / r₀) := by
        rw [← Complex.exp_add]; congr 1
        rw [← add_div, ← mul_add, hxy]
      calc (C_mod * cexp (π * I * x / r₀) *
              TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * x))) *
            (C_mod * cexp (π * I * y / r₀) *
              TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * y)))
          = C_mod ^ 2 * (cexp (π * I * x / r₀) * cexp (π * I * y / r₀)) *
              (TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * x)) *
                TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp ((-2 * π * I / r₀) * y))) := by ring
        _ = _ := by rw [hexp]
  rw [hpair a b hab, hpair c d rfl, mul_div_mul_left _ _ hC]

/-- **Ruijsenaars's single-tuple identity (`\label{I6}`, elliptic case
`s = EllipticGamma.oddTheta r₀ τ`)**: deduced from `ellipticHypergeometricIdentity`
via `ellSumU_principalSpec`, `ellSumU_inv_swap`, and `EllipticGamma.oddTheta_eq_qTheta`. -/
theorem ruijsenaars_single_tuple_elliptic {r₀ τ : ℂ} (hr₀ : r₀ ≠ 0) (hτ : 0 < τ.im)
    (n r : ℕ) (x : Fin n → ℂ) (α β : ℂ)
    (hx0 : ∀ i j, i ≠ j → EllipticGamma.oddTheta r₀ τ (x i - x j) ≠ 0)
    (hxβ : ∀ i j, i ≠ j → EllipticGamma.oddTheta r₀ τ (x i - x j - β) ≠ 0) :
    ruijsenaarsSingleLHS (EllipticGamma.oddTheta r₀ τ) n r x α β =
      ruijsenaarsSingleRHS (EllipticGamma.oddTheta r₀ τ) n r x α β := by
  by_cases hn : n ≤ 1
  · exact ruijsenaarsSingle_of_le_one _ hn r x α β
  let sEll := EllipticGamma.oddTheta r₀ τ
  have hs_cont : Continuous sEll := EllipticGamma.continuous_oddTheta hr₀ hτ
  have hs_odd : ∀ w, sEll (-w) = -sEll w := EllipticGamma.oddTheta_neg r₀ τ
  let p := cexp (2 * π * I * τ)
  have hp : ‖p‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  let κ := -2 * π * I / r₀
  let lat (m l : ℤ) : ℂ := (m : ℂ) * r₀ + (l : ℂ) * r₀ * τ
  have hlat_iff : ∀ w : ℂ, (∃ m' : ℤ, cexp (κ * w) = p ^ m') ↔ ∃ m l : ℤ, w = lat m l :=
    fun w ↦ (qTheta_eq_zero_iff hp hp0 (cexp (κ * w))).symm.trans
      ((qTheta_exp_eq_zero_iff_oddTheta hr₀ hτ w).trans
        (EllipticGamma.oddTheta_eq_zero_iff hr₀ hτ w))
  have hstep_α : ∀ {β' : ℂ}, (∀ m l : ℤ, β' ≠ lat m l) →
      (∀ i j, i ≠ j → sEll (x i - x j - β') ≠ 0) →
      ruijsenaarsSingleLHS sEll n r x α β' - ruijsenaarsSingleRHS sEll n r x α β' = 0 := by
    intro β' hβ'_lat hxβ'
    let Bα : Set ℂ :=
      (⋃ (s : ℤ) (_ : s ≠ 0) (m : ℤ) (l : ℤ), {β' - lat m l / (s : ℂ)}) ∪
      (⋃ (i : Fin n) (j : Fin n) (s : ℤ) (_ : s ≠ 0) (m : ℤ) (l : ℤ),
        {β' - (lat m l - (x i - x j)) / (s : ℂ)}) ∪
      (⋃ (j : Fin n) (a : Fin n) (s : ℕ) (_ : s ≠ 0) (m : ℤ) (l : ℤ),
        {β' - (lat m l - (x j - x a - β')) / (s : ℂ)})
    have hBα : Bα.Countable :=
      ((Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_singleton _).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
              Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
              Set.countable_singleton _)
    have hc_α : ContinuousAt (fun z : ℂ ↦
        ruijsenaarsSingleLHS sEll n r x z β' - ruijsenaarsSingleRHS sEll n r x z β') α :=
      continuousAt_ruijsenaarsDiff_fst hs_cont hs_odd r hx0 hxβ'
    refine eq_zero_of_countable_compl
      (g := fun z ↦ ruijsenaarsSingleLHS sEll n r x z β' - ruijsenaarsSingleRHS sEll n r x z β')
      isOpen_univ (Set.mem_univ α) hc_α hBα fun α' _ hnot ↦ ?_
    simp only [Bα, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨hne_q, hne_uu⟩, hne_uv⟩
    let q := cexp (κ * (β' - α'))
    let t := cexp (κ * α')
    let u : Fin n → ℂ := fun i ↦ cexp (κ * x i)
    let v : Fin n → ℂ := fun a ↦ t * q * u a
    have hq0 : q ≠ 0 := Complex.exp_ne_zero _
    have ht0 : t ≠ 0 := Complex.exp_ne_zero _
    have hu0 : ∀ i, u i ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
    have hv_exp : ∀ a, v a = cexp (κ * (x a + β')) := fun a ↦ by
      dsimp only [v, u, t, q]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m' : ℤ, q ^ s ≠ p ^ m' := fun s hs0 m' heq ↦ by
      have hexp : cexp (κ * ((s : ℂ) * (β' - α'))) = p ^ m' := by
        rw [show κ * ((s : ℂ) * (β' - α')) = (s : ℂ) * (κ * (β' - α')) by ring, Complex.exp_int_mul]
        exact heq
      obtain ⟨m, l, hml⟩ := (hlat_iff _).mp ⟨m', hexp⟩
      refine hne_q s hs0 m l ?_
      have hs_c : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs0
      have h1 : lat m l / (s : ℂ) = β' - α' :=
        (div_eq_iff hs_c).mpr (by linear_combination -hml)
      rw [h1]; ring
    have huu_all : ∀ i j, i ≠ j → ∀ s m' : ℤ, q ^ s * (u i / u j) ≠ p ^ m' :=
      fun i j hij s m' heq ↦ by
        have hexp : cexp (κ * ((s : ℂ) * (β' - α') + (x i - x j))) = p ^ m' := by
          rw [← heq]; dsimp only [q, u]
          rw [← Complex.exp_int_mul, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
        by_cases hs0 : s = 0
        · subst hs0
          simp only [Int.cast_zero, zero_mul, zero_add] at hexp
          exact hx0 i j hij ((qTheta_exp_eq_zero_iff_oddTheta hr₀ hτ (x i - x j)).mp
            ((qTheta_eq_zero_iff hp hp0 _).mpr ⟨m', hexp⟩))
        · obtain ⟨m, l, hml⟩ := (hlat_iff _).mp ⟨m', hexp⟩
          refine hne_uu i j s hs0 m l ?_
          have hs_c : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs0
          have h1 : (lat m l - (x i - x j)) / (s : ℂ) = β' - α' :=
            (div_eq_iff hs_c).mpr (by linear_combination -hml)
          rw [h1]; ring
    have hden : EllDenNeZero r p q t u v :=
      { hp := hp, hp0 := hp0, hq0 := hq0, ht0 := ht0, hu0 := hu0
        hv0 := fun a ↦ mul_ne_zero (mul_ne_zero ht0 hq0) (hu0 a)
        hq := fun s hs1 _ m' ↦ by rw [← zpow_natCast]; exact hq_pow (s : ℤ) (by omega) m'
        huu := fun i j hij s _ _ m' ↦ huu_all i j hij s m'
        hvv := fun a b hab s _ _ m' ↦ by
          have hv_div : v a / v b = u a / u b := by
            dsimp only [v]; field_simp [ht0, hq0, hu0 a, hu0 b]
          rw [hv_div]; exact huu_all a b hab s m'
        huv := fun j a s _ m' heq ↦ by
          have hexp : cexp (κ * ((s : ℂ) * (β' - α') + (x j - x a - β'))) = p ^ m' := by
            rw [← heq, hv_exp]; dsimp only [q, u]
            rw [← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · simp only [Nat.cast_zero, zero_mul, zero_add] at hexp
            by_cases hja : j = a
            · subst hja
              obtain ⟨m, l, hml⟩ := (hlat_iff _).mp ⟨m', hexp⟩
              exact hβ'_lat (-m) (-l)
                (by dsimp only [lat] at hml ⊢; push_cast; linear_combination -hml)
            · exact hxβ' j a hja ((qTheta_exp_eq_zero_iff_oddTheta hr₀ hτ (x j - x a - β')).mp
                ((qTheta_eq_zero_iff hp hp0 _).mpr ⟨m', hexp⟩))
          · obtain ⟨m, l, hml⟩ := (hlat_iff _).mp ⟨m', hexp⟩
            refine hne_uv j a s hs_pos.ne' m l ?_
            have hs_c : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
            have h1 : (lat m l - (x j - x a - β')) / (s : ℂ) = β' - α' :=
              (div_eq_iff hs_c).mpr (by linear_combination -hml)
            rw [h1]; ring }
    have hq1 : TauCeti.qTheta p q ≠ 0 :=
      TauCeti.qTheta_ne_zero hp fun m' ↦ by simpa using hq_pow 1 one_ne_zero m'
    have htq1 : TauCeti.qTheta p (q * t) ≠ 0 := fun h0 ↦ by
      have hqt : q * t = cexp (κ * β') := by
        dsimp only [q, t]; rw [← Complex.exp_add]; congr 1; ring
      rw [hqt] at h0
      obtain ⟨m, l, hml⟩ := (EllipticGamma.oddTheta_eq_zero_iff hr₀ hτ β').mp
        ((qTheta_exp_eq_zero_iff_oddTheta hr₀ hτ β').mp h0)
      exact hβ'_lat m l hml
    have hu_q : ∀ i j, i ≠ j → TauCeti.qTheta p (q⁻¹ * (u i / u j)) ≠ 0 := fun i j hij ↦
      TauCeti.qTheta_ne_zero hp fun m' ↦ by simpa using huu_all i j hij (-1) m'
    have hu_tq : ∀ i j, i ≠ j → TauCeti.qTheta p (t⁻¹ * q⁻¹ * (u i / u j)) ≠ 0 :=
      fun i j hij h0 ↦ by
        have heq : t⁻¹ * q⁻¹ * (u i / u j) = cexp (κ * (x i - x j - β')) := by
          dsimp only [t, q, u]
          rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_sub,
            ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        rw [heq] at h0
        exact hxβ' i j hij ((qTheta_exp_eq_zero_iff_oddTheta hr₀ hτ (x i - x j - β')).mp h0)
    have hid_ell := ellipticHypergeometricIdentity hden
    have hL_spec := ellSumU_principalSpec (n := n) (r := r) hq0 ht0 hq1 htq1 hu0 hu_q hu_tq
    have hv_inv_spec : (fun a ↦ t * q * (v a)⁻¹) = fun a ↦ (u a)⁻¹ := by
      ext a; dsimp only [v]; field_simp [ht0, hq0, hu0 a]
    have hR_spec : ellSumV p q t n r u v =
        t ^ r * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (TauCeti.qTheta p (t⁻¹ * ((v i)⁻¹ / (v j)⁻¹)) *
              TauCeti.qTheta p (q⁻¹ * ((v i)⁻¹ / (v j)⁻¹))) /
            (TauCeti.qTheta p ((v i)⁻¹ / (v j)⁻¹) *
              TauCeti.qTheta p (t⁻¹ * q⁻¹ * ((v i)⁻¹ / (v j)⁻¹))) := by
      rw [← ellSumU_inv_swap, ← hv_inv_spec]
      have hv_div : ∀ i j, (v i)⁻¹ / (v j)⁻¹ = u j / u i := fun i j ↦ by
        dsimp only [v]; field_simp [ht0, hq0, hu0 i, hu0 j]
      exact ellSumU_principalSpec hq0 ht0 hq1 htq1
        (fun i ↦ inv_ne_zero (mul_ne_zero (mul_ne_zero ht0 hq0) (hu0 i)))
        (fun i j hij ↦ by rw [hv_div]; exact hu_q j i hij.symm)
        (fun i j hij ↦ by rw [hv_div]; exact hu_tq j i hij.symm)
    have hL_match : (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (TauCeti.qTheta p (t⁻¹ * (u i / u j)) * TauCeti.qTheta p (q⁻¹ * (u i / u j))) /
              (TauCeti.qTheta p (u i / u j) * TauCeti.qTheta p (t⁻¹ * q⁻¹ * (u i / u j)))) =
        ruijsenaarsSingleLHS sEll n r x α' β' := by
      rw [ruijsenaarsSingleLHS_def]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
        Finset.prod_congr rfl fun j _ ↦ ?_
      have e1 : t⁻¹ * (u i / u j) = cexp (κ * (x i - x j - α')) := by
        dsimp only [t, u]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e2 : q⁻¹ * (u i / u j) = cexp (κ * (x i - x j + α' - β')) := by
        dsimp only [q, u]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e3 : u i / u j = cexp (κ * (x i - x j)) := by
        dsimp only [u]; rw [← Complex.exp_sub]; congr 1; ring
      have e4 : t⁻¹ * q⁻¹ * (u i / u j) = cexp (κ * (x i - x j - β')) := by
        dsimp only [t, q, u]
        rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_sub,
          ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [e4, e1, e2, e3]
      exact qTheta_exp_ratio_eq_oddTheta_ratio hr₀ hτ (by ring)
    have hR_match : (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (TauCeti.qTheta p (t⁻¹ * ((v i)⁻¹ / (v j)⁻¹)) *
              TauCeti.qTheta p (q⁻¹ * ((v i)⁻¹ / (v j)⁻¹))) /
            (TauCeti.qTheta p ((v i)⁻¹ / (v j)⁻¹) *
              TauCeti.qTheta p (t⁻¹ * q⁻¹ * ((v i)⁻¹ / (v j)⁻¹)))) =
        ruijsenaarsSingleRHS sEll n r x α' β' := by
      rw [ruijsenaarsSingleRHS_def]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦
        Finset.prod_congr rfl fun j _ ↦ ?_
      have hv_div : (v i)⁻¹ / (v j)⁻¹ = u j / u i := by
        dsimp only [v]; field_simp [ht0, hq0, hu0 i, hu0 j]
      rw [hv_div]
      have e1 : t⁻¹ * (u j / u i) = cexp (κ * (-x i + x j - α')) := by
        dsimp only [t, u]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e2 : q⁻¹ * (u j / u i) = cexp (κ * (-x i + x j + α' - β')) := by
        dsimp only [q, u]; rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]
        congr 1; ring
      have e3 : u j / u i = cexp (κ * (-x i + x j)) := by
        dsimp only [u]; rw [← Complex.exp_sub]; congr 1; ring
      have e4 : t⁻¹ * q⁻¹ * (u j / u i) = cexp (κ * (-x i + x j - β')) := by
        dsimp only [t, q, u]
        rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_sub,
          ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [e4, e1, e2, e3]
      exact qTheta_exp_ratio_eq_oddTheta_ratio hr₀ hτ (by ring)
    rw [hL_spec, hR_spec, hL_match, hR_match] at hid_ell
    exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero r ht0) hid_ell)
  let Bβ : Set ℂ := ⋃ (m : ℤ) (l : ℤ), {lat m l}
  have hBβ : Bβ.Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have hc_β : ContinuousAt (fun z : ℂ ↦
      ruijsenaarsSingleLHS sEll n r x α z - ruijsenaarsSingleRHS sEll n r x α z) β :=
    continuousAt_ruijsenaarsDiff_snd hs_cont hs_odd r hx0 α hxβ
  exact sub_eq_zero.mp (eq_zero_of_countable_compl
    (g := fun z ↦ ruijsenaarsSingleLHS sEll n r x α z - ruijsenaarsSingleRHS sEll n r x α z)
    (z₀ := β) (isOpen_den_beta hs_cont x) hxβ hc_β hBβ
    fun β' hβ'_open hβ'B ↦ hstep_α
      (fun m l hml ↦ hβ'B
        (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨l, Set.mem_singleton_iff.mpr hml⟩⟩))
      hβ'_open)

end MainRuijsenaarsIdentity

end Papers.arxiv_2303_07350

end
