module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.DegreeThreeOne

/-!
# Explicit Degree-Three Siegel Series: Theorem 6.3 at $d = 1$ ($e_1 + e_2$ Even)

This module proves Theorem 6.3 at $n = 3$, $d = 1$ when $e_1 + e_2$ is even
(`explicitSiegelSeriesChi_three_even_one_mul` and `explicitSiegelSeriesChi_three_even_one`) for
Masahiro Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under
standard Lean axioms, building on `Papers.arxiv_2302_04429.DegreeThreeOne`.

## Main declarations

- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_even_one_mul`: cleared-denominator
  evaluation of $(1 - q^{-2s-1})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 1}(B, s)^\chi$ for
  $e_1 + e_2$ even.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_even_one`: explicit Theorem 6.3
  ($n = 3$, $d = 1$, $e_1 + e_2$ even) evaluation.

## Source correspondence

- `main.tex` lines 1510–1518 (Theorem 6.3, $d = 1$, $e_1 + e_2$
  even).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section DegreeThreeOneEvenHelpers

private noncomputable abbrev qC (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (Nat.card 𝓀[F] : ℂ)

private noncomputable abbrev Hq (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (qC F) ^ (1 / 2 : ℂ)

private noncomputable abbrev Xq (F : Type*) [Field F] [ValuativeRel F] (s : ℂ) : ℂ :=
  (qC F) ^ (-s)

private lemma natCard_ne_zero {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (Nat.card 𝓀[F] : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'

private lemma cpow_XH {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2) :
    q ^ c = X ^ (-a) * H ^ b := by rw [hc, hX, hH, cpow_linear_eq_neg_mul_half hq0]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma xiChi_three_2_bd_even (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he01 : e 0 ≤ e 1) (_he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1))
    (_hlt02 : e 0 < e 2) :
    xiChi h2u ϖ α e 2 (-e 2 - 1) =
      chiNegOne h2u ϖ ^ (e 2 - e 0) *
        (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2 + 1) * chiUnit h2u ϖ (α 2) := by
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have ha012 : (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ 2 = 1 := by
    rw [mul_pow, chiUnit_sq, chiUnit_sq, mul_one]
  rw [xiFactorChi_three_2_eval]; dsimp only
  simp only [eq_false (by omega : ¬ 0 ≤ e 2 + (-e 2 - 1)),
    eq_true (by omega : e 2 + (-e 2 - 1) = -1), ↓reduceIte]
  rcases hev with ⟨m, hm⟩
  by_cases h12 : Even (e 1 + e 2)
  · rcases h12 with ⟨k, hk⟩
    simp only [eq_true (⟨by omega, by omega⟩ :
          e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1))),
      eq_true (⟨by omega, by omega⟩ : e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1))),
      ↓reduceIte, show (1 : ℕ) + 1 = 2 by rfl, show Even (2 : ℕ) by decide, Nat.reduceDiv,
      chiNegOne_sq, mul_one, zpow_even_eq_one hc2 (⟨k - m, by omega⟩ : Even (e 2 - e 0)),
      zpow_odd_eq_self ha012 (⟨k, by omega⟩ : Odd (e 1 + e 2 + 1)), one_mul]
  · rcases Int.not_even_iff_odd.mp h12 with ⟨k, hk⟩
    simp only [eq_false (by omega : ¬ (e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1)))),
      eq_false (by omega : ¬ (e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1)))),
      ↓reduceIte, add_zero, one_mul, show Even (0 : ℕ) by decide, Nat.zero_div, zero_add,
      pow_one, zpow_odd_eq_self hc2 (⟨k - m, by omega⟩ : Odd (e 2 - e 0)),
      zpow_even_eq_one ha012 (⟨k + 1, by omega⟩ : Even (e 1 + e 2 + 1)), mul_one]; ring

private lemma d1_len3_2_b_split_even (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (_he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1))
    (_hlt02 : e 0 < e 2) (s : ℂ) (b : Fin 3) :
    d1Len3Sum h2u ϖ α e s 2 b =
      (∑ l₁ ∈ Finset.Icc (max (-e b - 1) (-e 2 - 1 + 1)) (-e 0 - 1),
          chiNegOne h2u ϖ ^ (l₁ - (-e 2 - 1)) * Xq F s ^ (-(-e 2 - 1) - l₁) *
            Hq F ^ (-2 * (-e 2 - 1) + rhoTildeTwo 1 {2} e (-e 2 - 1) +
              rhoTildeTwo 1 {b} e l₁) *
            xiChi h2u ϖ α e 2 (-e 2 - 1) * xiChi h2u ϖ α e b l₁) +
        ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2),
          ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 1),
            chiNegOne h2u ϖ ^ (l₁ - l₀) * Xq F s ^ (-l₀ - l₁) *
              Hq F ^ (-2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {b} e l₁) *
              xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e b l₁ := by
  have hIcc : Finset.Icc (-e 2 - 1) (-e 0 - 2) =
      insert (-e 2 - 1) (Finset.Icc (-e 2) (-e 0 - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsub : Finset.Icc (-e 1) (-e 0 - 2) ⊆ Finset.Icc (-e 2) (-e 0 - 2) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢; omega
  rw [d1Len3Sum_def, hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]; congr 1
  refine (Finset.sum_subset hsub fun l₀ hl₀ hnm ↦ Finset.sum_eq_zero fun l₁ _ ↦ by
    rw [Finset.mem_Icc] at hl₀; simp only [Finset.mem_Icc, not_and, not_le] at hnm
    rw [(xiFactorChi_three_2_of_ge h2u ϖ α he01 hl₀.1 (by omega)).1 hev, mul_zero,
      zero_mul]).symm

private lemma d1_len3_1_0_even (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 1 0 =
      (if e 0 = e 1 then 0 else -(Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (e 0 + e 1 - 2))) +
        (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 - 1) *
          s01' ((Xq F s)⁻¹ * (Hq F)⁻¹) (e 0) (e 1) := by
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  by_cases h01 : e 0 = e 1
  · simp only [h01, ↓reduceIte, zero_add, d1Len3Sum_def, s01'_def,
      Finset.Icc_eq_empty (by omega : ¬ -e 1 - 1 ≤ -e 1 - 2),
      Finset.Icc_eq_empty (by omega : ¬ -e 1 ≤ -e 1 - 2), Finset.filter_empty,
      Finset.sum_empty, mul_zero]
  · have hlt : e 0 < e 1 := lt_of_le_of_ne he01 h01
    have hIcc : Finset.Icc (-e 1 - 1) (-e 0 - 2) =
        insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [d1Len3Sum_def, hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]),
      ite_eq_right_iff.mpr fun h ↦ absurd h h01,
      d1_len3_a_0_hi h2u ϖ α he01 he12 s 1 (Or.inl rfl)]
    congr 1
    rw [show max (-e 0 - 1) (-e 1 - 1 + 1) = -e 0 - 1 by omega, Finset.Icc_self,
      Finset.sum_singleton, (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
      (rhoTildeTwo_three_vals he01 he12).1, min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0),
      show e 1 + (-e 1 - 1) = -1 by ring, (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 hev,
      xiFactorChi_three_0 h2u ϖ α he01 he12,
      zpow_even_eq_one hc2 (by rcases hev with ⟨m, hm⟩; exact ⟨m - e 0, by omega⟩), one_mul]
    have hH : Hq F ^ (-2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1) + -1) * Hq F ^ (-1 : ℤ) =
        Hq F ^ (e 0 + e 1 - 2) := by rw [← zpow_add₀ hH0]; congr 1; ring
    have hHq1 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) = Hq F ^ (-1 : ℤ) := rfl
    rw [show -(-e 1 - 1) - (-e 0 - 1) = e 0 + e 1 + 2 by ring, hHq1]
    linear_combination -Xq F s ^ (e 0 + e 1 + 2) * hH -
      Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (-2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1) + -1) *
        Hq F ^ (-1 : ℤ) * (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)

private lemma d1_len3_2_0_even (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 2 0 =
      (if e 0 = e 2 then 0
       else chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
         (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) *
         Xq F s ^ (e 0 + e 2 + 2) * Hq F ^ (e 0 + e 1 - 2)) +
      (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 - 1) *
        s01' ((Xq F s)⁻¹ * (Hq F)⁻¹) (e 0) (e 1) := by
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have ha01_0 : chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) ≠ 0 :=
    mul_ne_zero (ne_zero_of_sq_eq_one ha02) (ne_zero_of_sq_eq_one (chiUnit_sq h2u ϖ (α 1)))
  by_cases h02 : e 0 = e 2
  · have h12 : e 1 = e 2 := by omega
    simp only [h02, h12, ↓reduceIte, zero_add, d1Len3Sum_def, s01'_def,
      Finset.Icc_eq_empty (by omega : ¬ -e 2 - 1 ≤ -e 2 - 2),
      Finset.Icc_eq_empty (by omega : ¬ -e 2 ≤ -e 2 - 2), Finset.filter_empty,
      Finset.sum_empty, mul_zero]
  · have hlt02 : e 0 < e 2 := lt_of_le_of_ne (he01.trans he12) h02
    rw [d1_len3_2_b_split_even h2u ϖ α he01 he12 hev hlt02 s 0,
      ite_eq_right_iff.mpr fun h ↦ absurd h h02,
      d1_len3_a_0_hi h2u ϖ α he01 he12 s 2 (Or.inr rfl)]
    congr 1
    rw [show max (-e 0 - 1) (-e 2 - 1 + 1) = -e 0 - 1 by omega, Finset.Icc_self,
      Finset.sum_singleton, (rhoTildeTwo_three_vals he01 he12).2.2.1 (-e 2 - 1) le_rfl (by omega),
      (rhoTildeTwo_three_vals he01 he12).1, min_eq_left (by omega : e 1 + (-e 2 - 1) ≤ 0),
      min_eq_left (by omega : e 2 + (-e 2 - 1) ≤ 0), xiFactorChi_three_0 h2u ϖ α he01 he12,
      xiChi_three_2_bd_even h2u ϖ α he01 he12 hev hlt02,
      show -e 0 - 1 - (-e 2 - 1) = e 2 - e 0 by ring,
      show -(-e 2 - 1) - (-e 0 - 1) = e 0 + e 2 + 2 by ring,
      show -2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) + (e 2 + (-e 2 - 1))) + -1 =
        e 0 + e 1 - 2 by ring, zpow_add_one₀ ha01_0]
    have hc2e : chiNegOne h2u ϖ ^ (e 2 - e 0) * chiNegOne h2u ϖ ^ (e 2 - e 0) = 1 := by
      rw [← zpow_add₀ (ne_zero_of_sq_eq_one hc2)]; exact zpow_even_eq_one hc2 ⟨e 2 - e 0, by ring⟩
    linear_combination Xq F s ^ (e 0 + e 2 + 2) * Hq F ^ (e 0 + e 1 - 2) *
      chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
      (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) *
      (chiUnit h2u ϖ (α 0) ^ 2 * hc2e + ha02)

private lemma d1_len3_1_2_even (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 1 2 =
      (if e 0 = e 1 then 0
       else -(1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) * Hq F ^ (2 * e 0 + e 1 - 1) *
         s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1)) +
      (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0) * sTri1 (Xq F s) (Hq F) (e 0) (e 1) := by
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  by_cases h01 : e 0 = e 1
  · rw [d1Len3Sum_def]
    simp only [h01, ↓reduceIte, zero_add, sTri1_self, mul_zero,
      Finset.Icc_eq_empty (by omega : ¬ -e 1 - 1 ≤ -e 1 - 2), Finset.sum_empty]
  · have hlt : e 0 < e 1 := lt_of_le_of_ne he01 h01
    have hIcc : Finset.Icc (-e 1 - 1) (-e 0 - 2) =
        insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [d1Len3Sum_def, hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]),
      ite_eq_right_iff.mpr fun h ↦ absurd h h01,
      d1_len3_a_b_bulk h2u ϖ α he01 he12 s 1 2 (Or.inl ⟨rfl, rfl⟩)]; congr 1
    rw [show max (-e 2 - 1) (-e 1 - 1 + 1) = -e 1 by omega,
      (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
      min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), show e 1 + (-e 1 - 1) = -1 by ring,
      d1_len3_top_sum_mul h2u ϖ α he01 he12 s 2 (Or.inr rfl) (-e 1 - 1)
        (-2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1)),
      (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 hev]
    have hHq1 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) = Hq F ^ (-1 : ℤ) := rfl
    have hHsp : Hq F ^ (-1 : ℤ) * Hq F ^ (-2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1) + e 0) =
        Hq F ^ (2 * e 0 + e 1 - 1) := by rw [← zpow_add₀ hH0]; congr 1; ring
    have hce : chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ (e 0 - (-e 1 - 1)) = 1 := by
      rw [← zpow_one_add₀ (ne_zero_of_sq_eq_one hc2)]
      exact zpow_even_eq_one hc2 (by rcases hev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩)
    rw [hHq1, show -(-e 1 - 1) = e 1 + 1 by ring]
    linear_combination -(1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) *
        s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) *
        (Hq F ^ (-1 : ℤ) * Hq F ^ (-2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1) + e 0)) *
        (chiUnit h2u ϖ (α 0) ^ 2 * hce + ha02) -
      (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) * s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) * hHsp

private lemma d1_len3_2_1_even (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 2 1 =
      (if e 1 = e 2 then 0
       else -(chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
         (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) *
         Xq F s ^ (e 1 + e 2 + 2) * Hq F ^ (2 * e 0 - 4))) +
      (if e 0 = e 2 then 0
       else chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
         (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) *
         (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 2 + 1) * Hq F ^ (2 * e 0 + e 1 - 1) *
         s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1)) +
      (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0) * sTri1 (Xq F s) (Hq F) (e 0) (e 1) := by
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hc0 : chiNegOne h2u ϖ ≠ 0 := ne_zero_of_sq_eq_one hc2
  have ha01_0 : chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) ≠ 0 :=
    mul_ne_zero (ne_zero_of_sq_eq_one ha02) (ne_zero_of_sq_eq_one (chiUnit_sq h2u ϖ (α 1)))
  by_cases h02 : e 0 = e 2
  · have h12 : e 1 = e 2 := by omega
    rw [d1Len3Sum_def]
    simp only [h02, h12, ↓reduceIte, add_zero, sTri1_self, mul_zero,
      Finset.Icc_eq_empty (by omega : ¬ -e 2 - 1 ≤ -e 2 - 2), Finset.sum_empty]
  · have hlt02 : e 0 < e 2 := lt_of_le_of_ne (he01.trans he12) h02
    rw [d1_len3_2_b_split_even h2u ϖ α he01 he12 hev hlt02 s 1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h02,
      d1_len3_a_b_bulk h2u ϖ α he01 he12 s 2 1 (Or.inr ⟨rfl, rfl⟩)]; congr 1
    rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 (-e 2 - 1) le_rfl (by omega),
      min_eq_left (by omega : e 1 + (-e 2 - 1) ≤ 0),
      min_eq_left (by omega : e 2 + (-e 2 - 1) ≤ 0),
      xiChi_three_2_bd_even h2u ϖ α he01 he12 hev hlt02]
    have htop : (∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 1),
        chiNegOne h2u ϖ ^ (l₁ - (-e 2 - 1)) * Xq F s ^ (-(-e 2 - 1) - l₁) *
          Hq F ^ (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) +
            (e 2 + (-e 2 - 1))) + rhoTildeTwo 1 {1} e l₁) *
          (chiNegOne h2u ϖ ^ (e 2 - e 0) *
            (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2 + 1) * chiUnit h2u ϖ (α 2)) *
          xiChi h2u ϖ α e 1 l₁) =
        chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
          (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) * (1 - Hq F ^ (-2 : ℤ)) *
          Xq F s ^ (e 2 + 1) * Hq F ^ (2 * e 0 + e 1 - 1) *
          s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) := by
      rw [d1_len3_top_sum_mul h2u ϖ α he01 he12 s 1 (Or.inl rfl) (-e 2 - 1)
          (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) + (e 2 + (-e 2 - 1)))),
        zpow_add_one₀ ha01_0, show -(-e 2 - 1) = e 2 + 1 by ring,
        show -2 * (-e 2 - 1) +
            (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) + (e 2 + (-e 2 - 1))) + e 0 =
          2 * e 0 + e 1 - 1 by ring]
      have hce : chiNegOne h2u ϖ ^ (e 2 - e 0) * chiNegOne h2u ϖ ^ (e 0 - (-e 2 - 1)) =
          chiNegOne h2u ϖ := by rw [← zpow_add₀ hc0]; exact zpow_odd_eq_self hc2 ⟨e 2, by ring⟩
      linear_combination chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
        (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) * (1 - Hq F ^ (-2 : ℤ)) *
        Xq F s ^ (e 2 + 1) * Hq F ^ (2 * e 0 + e 1 - 1) * s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) *
        (chiUnit h2u ϖ (α 0) ^ 2 * hce + chiNegOne h2u ϖ * ha02)
    by_cases h12 : e 1 = e 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h, zero_add,
        show max (-e 1 - 1) (-e 2 - 1 + 1) = -e 1 by omega, htop]
    · have hlt12 : e 1 < e 2 := lt_of_le_of_ne he12 h12
      have hIcc1 : Finset.Icc (max (-e 1 - 1) (-e 2 - 1 + 1)) (-e 0 - 1) =
          insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12, hIcc1,
        Finset.sum_insert (by simp [Finset.mem_Icc]), htop]; congr 1
      rw [(rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
        min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), show e 1 + (-e 1 - 1) = -1 by ring,
        (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 hev,
        show -(-e 2 - 1) - (-e 1 - 1) = e 1 + e 2 + 2 by ring, zpow_add_one₀ ha01_0]
      have hHq1 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) = Hq F ^ (-1 : ℤ) := rfl
      have hHsp : Hq F ^ (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) +
          (e 2 + (-e 2 - 1))) + (e 0 + (-e 1 - 1) + -1)) * Hq F ^ (-1 : ℤ) =
          Hq F ^ (2 * e 0 - 4) := by rw [← zpow_add₀ hH0]; congr 1; ring
      have hce :
          chiNegOne h2u ϖ ^ (-e 1 - 1 - (-e 2 - 1)) * chiNegOne h2u ϖ ^ (e 2 - e 0) = 1 := by
        rw [← zpow_add₀ hc0]
        exact zpow_even_eq_one hc2 (by rcases hev with ⟨m, hm⟩; exact ⟨e 2 - m, by omega⟩)
      rw [hHq1]
      linear_combination -(chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
          (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) * Xq F s ^ (e 1 + e 2 + 2)) *
        (chiNegOne h2u ϖ * hHsp + Hq F ^ (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) +
            (e 1 + (-e 2 - 1)) + (e 2 + (-e 2 - 1))) + (e 0 + (-e 1 - 1) + -1)) *
          Hq F ^ (-1 : ℤ) * (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) ^ 2 * hce +
            chiNegOne h2u ϖ * ha02))

private lemma d1_even_eq_alg {X H c Xe1 He1 S0 : ℂ} (hH : H ≠ 0)
    (hS0 : (1 - X ^ 2 * H ^ 2) * S0 = X ^ 2 * H ^ 2 - Xe1 ^ 2 * X ^ 2 * He1 ^ 2 * H ^ 2) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) *
      (c * (-(H ^ (-4 : ℤ) * Xe1 ^ 2 * X ^ 2 * He1 ^ 2 * H ^ (-2 : ℤ)) +
        (1 - H ^ (-2 : ℤ)) * (H ^ (-6 : ℤ) + H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * S0)) =
      X ^ 2 * H ^ (-2 : ℤ) *
        (c * H ^ 2 * (1 - H ^ (-6 : ℤ)) * (1 - X ^ 2 * H ^ (-2 : ℤ)) -
          c * (Xe1 ^ 2 * He1 ^ 2 * H ^ 2) * (1 - X ^ 2 * H ^ (-2 : ℤ)) *
            (1 - X ^ 2 * H ^ (-4 : ℤ))) := by
  have h1 : (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) *
      (c * (-(H ^ (-4 : ℤ) * Xe1 ^ 2 * X ^ 2 * He1 ^ 2 * H ^ (-2 : ℤ)) +
        (1 - H ^ (-2 : ℤ)) * (H ^ (-6 : ℤ) + H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * S0)) =
      (1 - X ^ 2 * H ^ (-2 : ℤ)) * c *
        ((1 - H ^ (-2 : ℤ)) * (H ^ (-6 : ℤ) + H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) *
          ((1 - X ^ 2 * H ^ 2) * S0) -
          (1 - X ^ 2 * H ^ 2) * H ^ (-4 : ℤ) * Xe1 ^ 2 * X ^ 2 * He1 ^ 2 * H ^ (-2 : ℤ)) := by
    ring
  rw [h1, hS0]; simp only [zpow_neg, zpow_ofNat]; field_simp [hH]; ring

private lemma d1_even_lt_alg {X H c R S0 S2 Sm Sp ST Xe0 Xe1 Xe2 He0 He1 B1 B2 : ℂ}
    (hX : X ≠ 0) (hH : H ≠ 0) (hXe0 : Xe0 ≠ 0) (hHe0 : He0 ≠ 0) (hHe1 : He1 ≠ 0)
    (hS0 : (1 - X ^ 2 * H ^ 2) * S0 = X ^ 2 * H ^ 2 - Xe0 ^ 2 * X ^ 2 * He0 ^ 2 * H ^ 2)
    (hS2 : (1 - X ^ 4) * S2 = Xe0 ^ 2 * X ^ 2 - Xe1 ^ 2 * X ^ 2)
    (hSm : (1 - X ^ 2 * H ^ 2) * Sm = Xe0 * X * He0 * H - Xe1 * X * He1 * H)
    (hSp : (1 - X ^ 2 * H ^ (-2 : ℤ)) * Sp = Xe0 * X * He0⁻¹ * H⁻¹ - Xe1 * X * He1⁻¹ * H⁻¹)
    (hST : (1 - X ^ 2 * H ^ (-2 : ℤ)) * ST = Xe0 * X * He0⁻¹ * H⁻¹ * Sm - S2)
    (hB : B1 + B2 = -(R * Xe1 * Xe2 * X ^ 2 * He0 ^ 2 * H ^ (-4 : ℤ))) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) *
      (c *
        (H ^ (-4 : ℤ) * ((1 - H ^ (-2 : ℤ)) * (Xe0 ^ 2 * X ^ 2) * He0 ^ 2) +
          H ^ (-2 : ℤ) * ((1 - H ^ (-2 : ℤ)) * (Xe0 ^ 2 * X ^ 2) * He0 ^ 2) +
          (B1 + (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * S2) +
          (1 - H ^ (-2 : ℤ)) * H ^ (-6 : ℤ) * S0 +
          (1 - H ^ (-2 : ℤ)) * H ^ (-4 : ℤ) * S0 +
          (1 - H ^ (-2 : ℤ)) * H ^ (-2 : ℤ) * (He0 ^ 2 * ((1 + X ^ 2) * S2) + S0) +
          H ^ (-4 : ℤ) * (-(Xe0 * Xe1 * X ^ 2 * He0 * He1 * H ^ (-2 : ℤ)) +
            (1 - H ^ (-2 : ℤ)) * (Xe0 * X) * (He0 * H⁻¹) * (Sm - Xe0 * X * He0 * H)) +
          H ^ (-2 : ℤ) * (R * Xe0 * Xe2 * X ^ 2 * He0 * He1 * H ^ (-2 : ℤ) +
            (1 - H ^ (-2 : ℤ)) * (Xe0 * X) * (He0 * H⁻¹) * (Sm - Xe0 * X * He0 * H)) +
          H ^ (-2 : ℤ) * (-(1 - H ^ (-2 : ℤ)) * (Xe1 * X) * (He0 ^ 2 * He1 * H⁻¹) * Sp +
            (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * ST) +
          (B2 + R * (1 - H ^ (-2 : ℤ)) * (Xe2 * X) * (He0 ^ 2 * He1 * H⁻¹) * Sp +
            (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * ST))) =
      X ^ 2 * H ^ (-2 : ℤ) *
        (c * H ^ 2 * (1 - H ^ (-6 : ℤ)) * (1 - X ^ 2 * H ^ (-2 : ℤ)) -
          c * (Xe0 * Xe1 * He0 * He1 * H ^ 2) * (1 - X ^ 2 * H ^ (-2 : ℤ)) *
            (1 - X ^ 2 * H ^ (-4 : ℤ)) +
          c * R * (Xe0 * Xe2 * He0 * He1) * (1 - X ^ 2 * H ^ 2) *
            (1 - X ^ 2 * H ^ (-4 : ℤ)) * (1 - Xe1 * Xe0⁻¹ * (He0 * He1⁻¹))) := by
  have hST' := congrArg ((1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) ^ 2 * (H ^ (-2 : ℤ) + 1) *
    He0 ^ 2 * ·) hST
  have hS2' : (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) *
        ((1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 +
          (1 - H ^ (-2 : ℤ)) * H ^ (-2 : ℤ) * He0 ^ 2 * (1 + X ^ 2)) -
      (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) ^ 2 * (H ^ (-2 : ℤ) + 1) * He0 ^ 2 =
      (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) * He0 ^ 2 * H ^ (-4 : ℤ) * (1 - X ^ 4) := by
    simp only [zpow_neg, zpow_ofNat]; field_simp [hH]; ring
  suffices h1 : c *
        ((1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - H ^ (-2 : ℤ)) *
            (H ^ (-6 : ℤ) + H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * ((1 - X ^ 2 * H ^ 2) * S0) +
          (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) * He0 ^ 2 * H ^ (-4 : ℤ) * ((1 - X ^ 4) * S2) +
          (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - H ^ (-2 : ℤ)) * (H ^ (-2 : ℤ) + H ^ (-4 : ℤ)) *
            (Xe0 * X) * (He0 * H⁻¹) * ((1 - X ^ 2 * H ^ 2) * Sm) +
          (1 - H ^ (-2 : ℤ)) ^ 2 * (H ^ (-2 : ℤ) + 1) * He0 ^ 2 * (Xe0 * X * He0⁻¹ * H⁻¹) *
            ((1 - X ^ 2 * H ^ 2) * Sm) -
          (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) * H ^ (-2 : ℤ) * (Xe1 * X) *
            (He0 ^ 2 * He1 * H⁻¹) * ((1 - X ^ 2 * H ^ (-2 : ℤ)) * Sp) +
          (1 - X ^ 2 * H ^ 2) * R * (1 - H ^ (-2 : ℤ)) * (Xe2 * X) * (He0 ^ 2 * He1 * H⁻¹) *
            ((1 - X ^ 2 * H ^ (-2 : ℤ)) * Sp) +
          (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) *
            ((H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * (1 - H ^ (-2 : ℤ)) *
              (Xe0 ^ 2 * X ^ 2 * He0 ^ 2 - Xe0 ^ 2 * X ^ 2 * He0 ^ 2 * (H⁻¹ * H)) -
              R * Xe1 * Xe2 * X ^ 2 * He0 ^ 2 * H ^ (-4 : ℤ) -
              H ^ (-4 : ℤ) * Xe0 * Xe1 * X ^ 2 * He0 * He1 * H ^ (-2 : ℤ) +
              H ^ (-2 : ℤ) * R * Xe0 * Xe2 * X ^ 2 * He0 * He1 * H ^ (-2 : ℤ))) =
      X ^ 2 * H ^ (-2 : ℤ) *
        (c * H ^ 2 * (1 - H ^ (-6 : ℤ)) * (1 - X ^ 2 * H ^ (-2 : ℤ)) -
          c * (Xe0 * Xe1 * He0 * He1 * H ^ 2) * (1 - X ^ 2 * H ^ (-2 : ℤ)) *
            (1 - X ^ 2 * H ^ (-4 : ℤ)) +
          c * R * (Xe0 * Xe2 * He0 * He1) * (1 - X ^ 2 * H ^ 2) *
            (1 - X ^ 2 * H ^ (-4 : ℤ)) * (1 - Xe1 * Xe0⁻¹ * (He0 * He1⁻¹))) by
    linear_combination c * hST' + c * S2 * hS2' +
      (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * c * hB + h1
  rw [hS0, hS2, hSm, hSp]; simp only [zpow_neg, zpow_ofNat]
  field_simp [hX, hH, hXe0, hHe0, hHe1]; ring

end DegreeThreeOneEvenHelpers

section DegreeThreeOneEvenMain

/-- Cleared-denominator form of Theorem 6.3 ($d = 1$, $e_0 + e_1$ even):
$(1 - q^{-2s-1})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 1}(B, s)^\chi$. -/
theorem explicitSiegelSeriesChi_three_even_one_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hev : Even (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
        explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2) =
      q ^ (-2 * s - 1) *
        (chiNegOne h2u ϖ * q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s - 1)) -
          chiNegOne h2u ϖ *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) *
            (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s - 2)) +
          chiUnit h2u ϖ (α 1 * α 2) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2) *
            q ^ (-((e 0 : ℂ) + (e 2 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
            (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) *
            (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) - ((e 1 : ℂ) - (e 0 : ℂ)) / 2))) := by
  dsimp only
  set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq0 : q ≠ 0 := natCard_ne_zero
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ (-s) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ, H = q ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  rcases d1_q_to_XH hq0 s hX hH with
    ⟨⟨hX0, hH0, _, hq_eq, hqinv, hqm1, hqm2, hqm3⟩, ⟨hq_2sm, _, hq_2sp, hq_2s2⟩, _⟩
  have hXq : Xq F s = X := hX.symm
  have hHq : Hq F = H := hH.symm
  have hX_def : (Nat.card 𝓀[F] : ℂ) ^ (-s) = X := hX.symm
  have hH_def : (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ) = H := hH.symm
  have he01_q : q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) =
      X ^ e 0 * X ^ e 1 * (H ^ e 0 * H ^ e 1 * H ^ 2) := by
    rw [cpow_XH hq0 s hX hH (-(e 0 + e 1)) (e 0 + e 1 + 2) (by push_cast; ring),
      neg_neg, zpow_add₀ hX0, zpow_add₀ hH0, zpow_add₀ hH0, zpow_ofNat]
  have he02_q : q ^ (-((e 0 : ℂ) + (e 2 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) =
      X ^ e 0 * X ^ e 2 * (H ^ e 0 * H ^ e 1) := by
    rw [cpow_XH hq0 s hX hH (-(e 0 + e 2)) (e 0 + e 1) (by push_cast; ring),
      neg_neg, zpow_add₀ hX0, zpow_add₀ hH0]
  have he10_q : q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) - ((e 1 : ℂ) - (e 0 : ℂ)) / 2) =
      X ^ e 1 * (X ^ e 0)⁻¹ * (H ^ e 0 * (H ^ e 1)⁻¹) := by
    rw [cpow_XH hq0 s hX hH (-(e 1 - e 0)) (e 0 - e 1) (by push_cast; ring),
      neg_neg, sub_eq_add_neg, zpow_add₀ hX0, zpow_neg, sub_eq_add_neg, zpow_add₀ hH0, zpow_neg]
  rw [explicitSiegelSeriesChi_three_one_split h2u hψ hc ϖ hϖ α e he0 he01 he12 s,
    d1_len2_id01 h2u ϖ α he0 he01 he12 s, d1_len2_id02 h2u ϖ α he0 he01 he12 s,
    d1_len2_id12 h2u ϖ α he0 he01 he12 s, d1_len2_swap01 h2u ϖ α he01 he12 s,
    d1_len2_swap02 h2u ϖ α he01 he12 s, d1_len2_swap12 h2u ϖ α he0 he01 he12 s,
    d1_len3_1_0_even h2u ϖ α he01 he12 hev s, d1_len3_2_0_even h2u ϖ α he01 he12 hev s,
    d1_len3_1_2_even h2u ϖ α he01 he12 hev s, d1_len3_2_1_even h2u ϖ α he01 he12 hev s,
    hXq, hHq, hX_def, hH_def, s01_all_even hX0 he01 hev, ← s0_def, ← s01_def]
  simp only [hev, ↓reduceIte]
  have hs0' := mul_s0_XH hX0 hH0 he0
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have ha012 : (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ 2 = 1 := by
    rw [mul_pow, chiUnit_sq, chiUnit_sq, mul_one]
  set R := chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
    (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2)
  have hR_eq : chiUnit h2u ϖ (α 1 * α 2) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2) =
      chiNegOne h2u ϖ * R := by
    dsimp [R]; rw [chiUnit_mul, chiUnit_mul]
    linear_combination -chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
      (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) * hc2
  rw [hqm1, hqm2, hqm3, hqinv, hq_2sm, hq_2sp, hq_2s2, he01_q, he02_q, he10_q, hq_eq, hR_eq]
  simp only [zpow_ofNat] at hs0' ⊢
  have hz2 {z : ℂ} (hz : z ≠ 0) (k : ℤ) : z ^ (2 * k) = (z ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul]; simp only [zpow_ofNat]
  by_cases h01 : e 0 = e 1
  · simp only [h01, ↓reduceIte, s01_self, s01'_self, sTri1_self, mul_zero, add_zero,
      ite_self] at hs0' ⊢
    rw [show X ^ (2 * e 1 + 2) = (X ^ e 1) ^ 2 * X ^ 2 by
        rw [zpow_add₀ hX0, hz2 hX0, zpow_ofNat],
      show H ^ (2 * e 1 - 2) = (H ^ e 1) ^ 2 * H ^ (-2 : ℤ) by
        rw [sub_eq_add_neg, zpow_add₀ hH0, hz2 hH0],
      show X ^ e 1 * (X ^ e 1)⁻¹ * (H ^ e 1 * (H ^ e 1)⁻¹) = 1 by
        rw [mul_inv_cancel₀ (zpow_ne_zero _ hX0), mul_inv_cancel₀ (zpow_ne_zero _ hH0), mul_one],
      sub_self, mul_zero, add_zero]
    have hbd01 : H ^ (-2 : ℤ) * (if e 1 = e 2 then
          chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
            ((X ^ e 1) ^ 2 * X ^ 2) * ((H ^ e 1) ^ 2 * H ^ (-2 : ℤ)) else 0) +
        (if e 1 = e 2 then -(chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2)) *
          ((X ^ e 1) ^ 2 * X ^ 2) * H ^ (2 * e 1 - 4) else 0) +
        H ^ (-2 : ℤ) * (if e 1 = e 2 then 0 else R * X ^ (e 1 + e 2 + 2) * H ^ (e 1 + e 1 - 2)) +
        (if e 1 = e 2 then 0 else -(R * X ^ (e 1 + e 2 + 2) * H ^ (2 * e 1 - 4))) = 0 := by
      by_cases h12 : e 1 = e 2 <;> simp only [h12, ↓reduceIte, mul_zero, add_zero, zero_add]
      · have hH : H ^ (-2 : ℤ) * ((H ^ e 2) ^ 2 * H ^ (-2 : ℤ)) = H ^ (2 * e 2 - 4) := by
          rw [← hz2 hH0, ← zpow_add₀ hH0, ← zpow_add₀ hH0]; congr 1; ring
        linear_combination chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
          ((X ^ e 2) ^ 2 * X ^ 2) * hH
      · have hH : H ^ (-2 : ℤ) * H ^ (e 1 + e 1 - 2) = H ^ (2 * e 1 - 4) := by
          rw [← zpow_add₀ hH0]; congr 1; ring
        linear_combination R * X ^ (e 1 + e 2 + 2) * hH
    have halg := d1_even_eq_alg (c := chiNegOne h2u ϖ) (Xe1 := X ^ e 1) (He1 := H ^ e 1) hH0 hs0'
    linear_combination (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * chiNegOne h2u ϖ *
      hbd01 + halg
  · have hlt : e 0 < e 1 := lt_of_le_of_ne he01 h01
    have h02 : e 0 ≠ e 2 := by omega
    rcases mul_s01_even_XH hX0 hH0 hlt hev with ⟨hS2, hSm, hSp⟩
    have hST := mul_sTri1_XH hX0 hH0 he01
    have hs01' : s01' (X⁻¹ * H⁻¹) (e 0) (e 1) =
        s01 (X⁻¹ * H⁻¹) (e 0) (e 1) - X ^ e 0 * X * (H ^ e 0 * H) := by
      rw [s01'_eq_of_lt hlt, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
        show -(-e 0 - 1) = e 0 + 1 by ring, zpow_add_one₀ hX0, zpow_add_one₀ hH0]
    have hbd_sum : (if e 1 = e 2 then -(chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) *
          chiUnit h2u ϖ (α 2)) * X ^ (2 * e 1 + 2) * H ^ (2 * e 0 - 4) else 0) +
        (if e 1 = e 2 then 0 else -(R * X ^ (e 1 + e 2 + 2) * H ^ (2 * e 0 - 4))) =
        -(R * X ^ e 1 * X ^ e 2 * X ^ 2 * (H ^ e 0) ^ 2 * H ^ (-4 : ℤ)) := by
      have hH4 : H ^ (2 * e 0 - 4) = (H ^ e 0) ^ 2 * H ^ (-4 : ℤ) := by
        rw [sub_eq_add_neg, zpow_add₀ hH0, hz2 hH0]
      have hX12 : X ^ (e 1 + e 2 + 2) = X ^ e 1 * X ^ e 2 * X ^ 2 := by
        rw [zpow_add₀ hX0, zpow_add₀ hX0, zpow_ofNat]
      rw [hH4, hX12]
      by_cases h12 : e 1 = e 2
      · simp only [eq_true h12, ↓reduceIte, add_zero]; dsimp [R]
        rw [h12, zpow_even_eq_one ha012 ⟨e 2, by ring⟩, mul_one,
          show X ^ (2 * e 2 + 2) = X ^ e 2 * X ^ e 2 * X ^ 2 by
            rw [show 2 * e 2 + 2 = e 2 + e 2 + 2 by ring, zpow_add₀ hX0, zpow_add₀ hX0,
              zpow_ofNat]]
        ring
      · simp only [eq_false h12, ↓reduceIte, zero_add]; ring
    simp only [eq_false h01, eq_false h02, ↓reduceIte]
    rw [hs01',
      show X ^ (2 * e 0 + 2) = (X ^ e 0) ^ 2 * X ^ 2 by
        rw [zpow_add₀ hX0, hz2 hX0, zpow_ofNat],
      show H ^ (2 * e 0) = (H ^ e 0) ^ 2 from hz2 hH0 _,
      show X ^ (e 0 + e 1 + 2) = X ^ e 0 * X ^ e 1 * X ^ 2 by
        rw [zpow_add₀ hX0, zpow_add₀ hX0, zpow_ofNat],
      show H ^ (e 0 + e 1 - 2) = H ^ e 0 * H ^ e 1 * H ^ (-2 : ℤ) by
        rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0],
      show X ^ (e 0 + 1) = X ^ e 0 * X from zpow_add_one₀ hX0 _,
      show H ^ (e 0 - 1) = H ^ e 0 * H⁻¹ by rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_neg_one],
      show X ^ (e 0 + e 2 + 2) = X ^ e 0 * X ^ e 2 * X ^ 2 by
        rw [zpow_add₀ hX0, zpow_add₀ hX0, zpow_ofNat],
      show X ^ (e 1 + 1) = X ^ e 1 * X from zpow_add_one₀ hX0 _,
      show H ^ (2 * e 0 + e 1 - 1) = (H ^ e 0) ^ 2 * H ^ e 1 * H⁻¹ by
        rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0, hz2 hH0, zpow_neg_one],
      show X ^ (e 2 + 1) = X ^ e 2 * X from zpow_add_one₀ hX0 _]
    have halg := d1_even_lt_alg (c := chiNegOne h2u ϖ) (R := R) hX0 hH0 (zpow_ne_zero _ hX0)
      (zpow_ne_zero _ hH0) (zpow_ne_zero _ hH0) hs0' hS2 hSm hSp hST hbd_sum
    linear_combination halg

/-- **Theorem 6.3 ($d = 1$, $e_0 + e_1$ even):** explicit evaluation of
$\mathrm{Wh}_{3, 1}(B, s)^\chi = S_{3, 1}(B, s + 2)^\chi$. -/
theorem explicitSiegelSeriesChi_three_even_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hev : Even (e 0 + e 1)) (s : ℂ)
    (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2) =
      q ^ (-2 * s - 1) * (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (chiNegOne h2u ϖ * q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s - 1)) -
          chiNegOne h2u ϖ *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) *
            (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s - 2)) +
          chiUnit h2u ϖ (α 1 * α 2) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2) *
            q ^ (-((e 0 : ℂ) + (e 2 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
            (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) *
            (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) - ((e 1 : ℂ) - (e 0 : ℂ)) / 2))) := by
  dsimp only
  set d1 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1)
  set d2 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1)
  have hmul := explicitSiegelSeriesChi_three_even_one_mul h2u hψ hc ϖ hϖ α e he0 he01 he12 hev s
  dsimp only at hmul
  calc explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2)
      = (d1 * d2)⁻¹ * (d1 * d2 * explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hqm hqp), one_mul]
    _ = (d1 * d2)⁻¹ * ((Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) * _) := by rw [hmul]
    _ = _ := by rw [mul_inv]; ring

end DegreeThreeOneEvenMain

end Papers.arxiv_2302_04429
