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
# Explicit Degree-Three Siegel Series: Theorem 6.3 at $d = 1$ ($e_1 + e_2$ Odd)

This module proves Theorem 6.3 at $n = 3$, $d = 1$ when $e_1 + e_2$ is odd
(`explicitSiegelSeriesChi_three_odd_one_mul` and `explicitSiegelSeriesChi_three_odd_one`) for
Masahiro Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under
standard Lean axioms, building on `Papers.arxiv_2302_04429.DegreeThreeOne`.

## Main declarations

- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_odd_one_mul`: cleared-denominator
  evaluation of $(1 - q^{-2s-1})(1 - q^{-2s})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 1}(B, s)^\chi$
  for $e_1 + e_2$ odd.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_odd_one`: explicit Theorem 6.3
  ($n = 3$, $d = 1$, $e_1 + e_2$ odd) evaluation.

## Source correspondence

- `main.tex` lines 1519–1530 (Theorem 6.3, $d = 1$, $e_1 + e_2$
  odd).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section DegreeThreeOneOddSums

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

private lemma mul_neg2_sum_Icc_filter_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) (hab : a ≤ b) :
    (1 - r ^ (-2 : ℤ)) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
      r ^ (if (2 : ℤ) ∣ (b - p) then b else b - 1) -
        r ^ ((if (2 : ℤ) ∣ (a - p) then a else a + 1) - 2) := by
  have hm : r ^ (-2 : ℤ) * r ^ 2 = 1 := by rw [← zpow_natCast r 2, ← zpow_add₀ hr0]; norm_num
  rw [show (1 : ℂ) - r ^ (-2 : ℤ) = -(r ^ (-2 : ℤ)) * (1 - r ^ 2) by linear_combination -hm,
    mul_assoc, mul_zpow_sum_Icc_filter_dvd hr0 a b p, ite_eq_left_iff.mpr fun hn ↦ absurd hab hn]
  dsimp only
  rw [mul_sub, neg_mul, neg_mul, ← zpow_add₀ hr0, ← zpow_add₀ hr0,
    show -2 + ((if (2 : ℤ) ∣ (b - p) then b else b - 1) + 2) =
      if (2 : ℤ) ∣ (b - p) then b else b - 1 by ring,
    show -2 + (if (2 : ℤ) ∣ (a - p) then a else a + 1) =
      (if (2 : ℤ) ∣ (a - p) then a else a + 1) - 2 by ring]
  ring

private lemma mul_neg2_sum_Icc_filter_not_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) (hab : a ≤ b) :
    (1 - r ^ (-2 : ℤ)) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k =
      r ^ (if ¬ (2 : ℤ) ∣ (b - p) then b else b - 1) -
        r ^ ((if ¬ (2 : ℤ) ∣ (a - p) then a else a + 1) - 2) := by
  have heq : ∀ k : ℤ, (¬ (2 : ℤ) ∣ (k - p)) ↔ (2 : ℤ) ∣ (k - (p + 1)) := fun k ↦ by omega
  simp_rw [heq]; exact mul_neg2_sum_Icc_filter_dvd hr0 a b (p + 1) hab

private lemma mul_s01_odd {r : ℂ} (hr0 : r ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hodd : Odd (e0 + e1)) :
    (1 - r ^ (-2 : ℤ)) * s01 r e0 e1 = r ^ (-e0 - 1) - r ^ (-e1 - 2) := by
  have hfilt (k : ℤ) : (¬ (2 : ℤ) ∣ (e0 - k)) ↔ ¬ (2 : ℤ) ∣ (k - e0) := not_congr dvd_sub_comm
  rw [s01_def]; simp_rw [hfilt]
  rw [mul_neg2_sum_Icc_filter_not_dvd hr0 (-e1) (-e0 - 1) e0 (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ (2 : ℤ) ∣ (-e0 - 1 - e0)) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (by rcases hodd with ⟨m, hm⟩; omega) h]

private lemma mul_s01_odd_XH {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hodd : Odd (e0 + e1)) :
    (1 - X ^ 4) * s01 (X ^ (-2 : ℤ)) e0 e1 = (X ^ e0) ^ 2 * X ^ 2 - (X ^ e1) ^ 2 * X ^ 4 ∧
    (1 - X ^ 2 * H ^ 2) * s01 (X⁻¹ * H⁻¹) e0 e1 =
      X ^ e0 * X * H ^ e0 * H - X ^ e1 * X ^ 2 * H ^ e1 * H ^ 2 ∧
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * s01 (X⁻¹ * H) e0 e1 =
      X ^ e0 * X * (H ^ e0)⁻¹ * H⁻¹ - X ^ e1 * X ^ 2 * (H ^ e1)⁻¹ * H ^ (-2 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hm := mul_s01_odd (zpow_ne_zero (-2) hX) hlt hodd
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, show (-2 : ℤ) * (-2 : ℤ) = (4 : ℕ) by rfl,
      show (-2 : ℤ) * (-e0 - 1) = e0 * 2 + 2 by ring,
      show (-2 : ℤ) * (-e1 - 2) = e1 * 2 + 4 by ring,
      zpow_add₀ hX, zpow_add₀ hX, zpow_mul, zpow_mul] at hm
    simp only [zpow_natCast, zpow_ofNat] at hm; exact hm
  · have hm := mul_s01_odd (mul_ne_zero (inv_ne_zero hX) (inv_ne_zero hH)) hlt hodd
    rw [mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, mul_zpow, inv_zpow, inv_zpow,
      ← zpow_neg, ← zpow_neg, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
      show -(-2 : ℤ) = 2 by rfl, show -(-e0 - 1) = e0 + 1 by ring, show -(-e1 - 2) = e1 + 2 by
      ring, zpow_add_one₀ hX, zpow_add_one₀ hH, zpow_add₀ hX, zpow_add₀ hH] at hm
    simp only [zpow_ofNat] at hm; linear_combination hm
  · have hm := mul_s01_odd (mul_ne_zero (inv_ne_zero hX) hH) hlt hodd
    have hHk (k m : ℤ) : H ^ (-k - m) = (H ^ k)⁻¹ * H ^ (-m) := by
      rw [show -k - m = -k + -m by ring, zpow_add₀ hH, zpow_neg]
    rw [mul_zpow, inv_zpow, ← zpow_neg, mul_zpow, inv_zpow, ← zpow_neg, mul_zpow, inv_zpow,
      ← zpow_neg, show -(-2 : ℤ) = 2 by rfl, show -(-e0 - 1) = e0 + 1 by ring,
      show -(-e1 - 2) = e1 + 2 by ring, zpow_add_one₀ hX, zpow_add₀ hX, hHk e0 1, hHk e1 2,
      zpow_neg_one] at hm; simp only [zpow_ofNat] at hm; linear_combination hm

private lemma s01_all_odd {X : ℂ} (hX : X ≠ 0) {e0 e1 : ℤ} (he01 : e0 ≤ e1)
    (hodd : Odd (e0 + e1)) :
    ∑ lam ∈ Finset.Icc (-e1) (-e0 - 1), (X ^ (-2 : ℤ)) ^ lam =
      (1 + X ^ 2) * s01 (X ^ (-2 : ℤ)) e0 e1 - (X ^ e1) ^ 2 * X ^ 2 := by
  have hlt : e0 < e1 := by rcases hodd with ⟨m, hm⟩; omega
  have hr0 : X ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2) hX
  have hri : (X ^ (-2 : ℤ))⁻¹ = X ^ 2 := by rw [zpow_neg, inv_inv]; norm_cast
  have hmem : -e1 ∈ (Finset.Icc (-e1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      by rcases hodd with ⟨m, hm⟩; omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-e1) (-e0 - 1))
    (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), s01_def]
  simp only [not_not]
  have heven : ∑ k ∈ (Finset.Icc (-e1) (-e0 - 1)).filter (fun k ↦ (2 : ℤ) ∣ (e0 - k)),
        (X ^ (-2 : ℤ)) ^ k = (X ^ (-2 : ℤ))⁻¹ *
      ∑ m ∈ ((Finset.Icc (-e1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k))).erase (-e1),
        (X ^ (-2 : ℤ)) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        have hne : k ≠ -e0 - 1 := fun he ↦ by rw [he] at hk; omega
        exact Finset.mem_erase.mpr ⟨by omega,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ by
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
          by omega⟩)
      fun k _ ↦ by rw [zpow_add_one₀ hr0]; field_simp [hr0]
  rw [heven, Finset.sum_erase_eq_sub hmem, hri, show (X ^ (-2 : ℤ)) ^ (-e1) = (X ^ e1) ^ 2 by
    rw [← zpow_mul, show (-2 : ℤ) * (-e1) = e1 * 2 by ring, zpow_mul, zpow_ofNat]]; ring

private noncomputable def tBotOdd (X : ℂ) (e0 e1 e2 : ℤ) : ℂ :=
  ∑ k ∈ (Finset.Icc (-e2) (-e1 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), (X⁻¹) ^ k

private noncomputable def tBotEven (X : ℂ) (e0 e1 e2 : ℤ) : ℂ :=
  ∑ k ∈ (Finset.Icc (-e2) (-e1 - 1)).filter (fun k ↦ (2 : ℤ) ∣ (e0 - k)), (X⁻¹) ^ k

private noncomputable def tBotEven' (X : ℂ) (e0 e1 e2 : ℤ) : ℂ :=
  ∑ k ∈ (Finset.Icc (-e2) (-e1 - 2)).filter (fun k ↦ (2 : ℤ) ∣ (e0 - k)), (X⁻¹) ^ k

private lemma tBotEven'_eq (X : ℂ) {e0 e1 e2 : ℤ} (hlt12 : e1 < e2) (hodd : Odd (e0 + e1)) :
    tBotEven' X e0 e1 e2 = tBotEven X e0 e1 e2 - (X⁻¹) ^ (-e1 - 1) := by
  have hIcc : Finset.Icc (-e2) (-e1 - 1) =
      insert (-e1 - 1) (Finset.Icc (-e2) (-e1 - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hd : (2 : ℤ) ∣ (e0 - (-e1 - 1)) := by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have hfilt : (Finset.Icc (-e2) (-e1 - 1)).filter (fun k ↦ (2 : ℤ) ∣ (e0 - k)) =
      insert (-e1 - 1) ((Finset.Icc (-e2) (-e1 - 2)).filter (fun k ↦ (2 : ℤ) ∣ (e0 - k))) := by
    rw [hIcc, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  rw [tBotEven, hfilt, Finset.sum_insert (fun h ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega), tBotEven']; ring

private lemma mul_tBotMix {X eta : ℂ} (hX : X ≠ 0) (heta2 : eta ^ 2 = 1) {e0 e1 e2 : ℤ}
    (he12 : e1 ≤ e2) (hodd : Odd (e0 + e1)) :
    (1 - X ^ 2) * (tBotOdd X e0 e1 e2 + eta * tBotEven X e0 e1 e2) =
      (X ^ e1 * X ^ 2 + eta * X ^ e1 * X) -
        eta ^ (e1 + e2) * (X ^ e2 * X ^ 2 + eta * X ^ e2 * X) := by
  by_cases h12 : e1 = e2
  · have hemp : Finset.Icc (-e2) (-e1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [tBotOdd, tBotEven, hemp]
    have h2e : eta ^ (e2 + e2) = 1 := zpow_even_eq_one heta2 ⟨e2, by ring⟩
    simp [Finset.filter_empty, h12, h2e]
  · have hlt12 : e1 < e2 := lt_of_le_of_ne he12 h12
    have hXi : X⁻¹ ≠ 0 := inv_ne_zero hX
    have hX2 : (X⁻¹) ^ (-2 : ℤ) = X ^ 2 := by rw [zpow_neg, inv_zpow, inv_inv, zpow_ofNat]
    have hXk (k : ℤ) (m : ℕ) : (X⁻¹) ^ (-k - m) = X ^ k * X ^ m := by
      rw [inv_zpow, ← zpow_neg, show -(-k - (m : ℤ)) = k + m by ring, zpow_add₀ hX, zpow_natCast]
    have hodd_step : (1 - X ^ 2) * tBotOdd X e0 e1 e2 =
        X ^ e1 * X ^ 2 - (if Even (e1 + e2) then X ^ e2 * X ^ 2 else X ^ e2 * X) := by
      have hfc (k : ℤ) : (¬ (2 : ℤ) ∣ (e0 - k)) ↔ ¬ (2 : ℤ) ∣ (k - e0) := not_congr dvd_sub_comm
      have hmul := mul_neg2_sum_Icc_filter_not_dvd hXi (-e2) (-e1 - 1) e0 (by omega)
      rw [hX2] at hmul; rw [tBotOdd]; simp_rw [hfc]
      rw [hmul, ite_eq_right_iff.mpr fun h ↦ absurd (by rcases hodd with ⟨m, hm⟩; omega) h,
        show (-e1 - 1) - 1 = -e1 - (2 : ℕ) by ring, hXk e1 2]
      by_cases h12e : Even (e1 + e2)
      · simp only [eq_true h12e, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd
            (by rcases hodd with ⟨m, hm⟩; rcases h12e with ⟨k, hk⟩; omega) h,
          show (-e2 - 2) = -e2 - (2 : ℕ) by rfl, hXk e2 2]
      · simp only [eq_false h12e, ↓reduceIte]
        have h12o := Int.not_even_iff_odd.mp h12e
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h
            (by rcases hodd with ⟨m, hm⟩; rcases h12o with ⟨k, hk⟩; omega),
          show (-e2 + 1) - 2 = -e2 - (1 : ℕ) by ring, hXk e2 1, pow_one]
    have heven_step : (1 - X ^ 2) * tBotEven X e0 e1 e2 =
        X ^ e1 * X - (if Even (e1 + e2) then X ^ e2 * X else X ^ e2 * X ^ 2) := by
      have hfc (k : ℤ) : (2 : ℤ) ∣ (e0 - k) ↔ (2 : ℤ) ∣ (k - e0) := dvd_sub_comm
      have hmul := mul_neg2_sum_Icc_filter_dvd hXi (-e2) (-e1 - 1) e0 (by omega)
      rw [hX2] at hmul; rw [tBotEven]; simp_rw [hfc]
      rw [hmul, ite_eq_left_iff.mpr fun h ↦ absurd (by rcases hodd with ⟨m, hm⟩; omega) h,
        show (-e1 - 1) = -e1 - (1 : ℕ) by rfl, hXk e1 1, pow_one]
      by_cases h12e : Even (e1 + e2)
      · simp only [eq_true h12e, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h
            (by rcases hodd with ⟨m, hm⟩; rcases h12e with ⟨k, hk⟩; omega),
          show (-e2 + 1) - 2 = -e2 - (1 : ℕ) by ring, hXk e2 1, pow_one]
      · simp only [eq_false h12e, ↓reduceIte]
        have h12o := Int.not_even_iff_odd.mp h12e
        rw [ite_eq_left_iff.mpr fun h ↦ absurd
            (by rcases hodd with ⟨m, hm⟩; rcases h12o with ⟨k, hk⟩; omega) h,
          show (-e2 - 2) = -e2 - (2 : ℕ) by rfl, hXk e2 2]
    rw [mul_add, mul_left_comm (1 - X ^ 2) eta, hodd_step, heven_step]
    by_cases h12e : Even (e1 + e2)
    · simp only [eq_true h12e, ↓reduceIte, zpow_even_eq_one heta2 h12e]; ring
    · have h12o := Int.not_even_iff_odd.mp h12e
      simp only [eq_false h12e, ↓reduceIte, zpow_odd_eq_self heta2 h12o]
      linear_combination (X ^ e2 * X) * heta2

end DegreeThreeOneOddSums

section DegreeThreeOneOddLen3

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma xiChi_three_2_bd_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) :
    xiChi h2u ϖ α e 2 (-e 2 - 1) =
      -(chiNegOne h2u ϖ ^ (e 2 - e 0) * chiUnit h2u ϖ (α 1) *
        chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) * Hq F ^ (-1 : ℤ)) := by
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have ha12 : chiUnit h2u ϖ (α 1) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 1)
  have heta : chiUnit h2u ϖ (-(α 0 * α 1)) =
      chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) := by
    rw [chiUnit_neg, chiUnit_mul]; ring
  have heta2 : chiUnit h2u ϖ (-(α 0 * α 1)) ^ 2 = 1 := chiUnit_sq h2u ϖ _
  rw [xiFactorChi_three_2_eval]; dsimp only
  simp only [eq_false (by omega : ¬ 0 ≤ e 2 + (-e 2 - 1)),
    eq_true (by omega : e 2 + (-e 2 - 1) = -1), ↓reduceIte]
  rcases hodd with ⟨m, hm⟩
  by_cases h12 : Even (e 1 + e 2)
  · rcases h12 with ⟨k, hk⟩
    simp only [eq_false (by omega : ¬ (e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1)))),
      eq_true (⟨by omega, by omega⟩ : e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1))),
      ↓reduceIte, zero_add, one_mul, show ¬ Even (1 : ℕ) by decide, Nat.reduceDiv, pow_one,
      zpow_odd_eq_self hc2 (⟨k - m - 1, by omega⟩ : Odd (e 2 - e 0)),
      zpow_even_eq_one heta2 ⟨k, hk⟩]
    ring
  · rcases Int.not_even_iff_odd.mp h12 with ⟨k, hk⟩
    simp only [eq_true (⟨by omega, by omega⟩ :
          e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1))),
      eq_false (by omega : ¬ (e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1)))),
      ↓reduceIte, mul_one, show ¬ Even (1 : ℕ) by decide, Nat.reduceDiv,
      show (0 : ℕ) + 1 = 1 by rfl, pow_one,
      zpow_even_eq_one hc2 (⟨k - m, by omega⟩ : Even (e 2 - e 0))]
    rw [zpow_odd_eq_self heta2 ⟨k, hk⟩, heta,
      show ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) = Hq F ^ (-1 : ℤ) from rfl]
    linear_combination Hq F ^ (-1 : ℤ) * chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * ha12

private lemma d1_len3_2_b_split_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1))
    (s : ℂ) (b : Fin 3) :
    d1Len3Sum h2u ϖ α e s 2 b =
      (∑ l₁ ∈ Finset.Icc (max (-e b - 1) (-e 2 - 1 + 1)) (-e 0 - 1),
          chiNegOne h2u ϖ ^ (l₁ - (-e 2 - 1)) * Xq F s ^ (-(-e 2 - 1) - l₁) *
            Hq F ^ (-2 * (-e 2 - 1) + rhoTildeTwo 1 {2} e (-e 2 - 1) +
              rhoTildeTwo 1 {b} e l₁) *
            xiChi h2u ϖ α e 2 (-e 2 - 1) * xiChi h2u ϖ α e b l₁) +
        (∑ l₀ ∈ Finset.Icc (-e 2) (-e 1 - 1),
          ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 1),
            chiNegOne h2u ϖ ^ (l₁ - l₀) * Xq F s ^ (-l₀ - l₁) *
              Hq F ^ (-2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {b} e l₁) *
              xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e b l₁) +
        ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2),
          ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 1),
            chiNegOne h2u ϖ ^ (l₁ - l₀) * Xq F s ^ (-l₀ - l₁) *
              Hq F ^ (-2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {b} e l₁) *
              xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e b l₁ := by
  have hlt01 : e 0 < e 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hIcc1 : Finset.Icc (-e 2 - 1) (-e 0 - 2) =
      insert (-e 2 - 1) (Finset.Icc (-e 2) (-e 0 - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc (-e 2) (-e 0 - 2) =
      Finset.Icc (-e 2) (-e 1 - 1) ∪ Finset.Icc (-e 1) (-e 0 - 2) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-e 2) (-e 1 - 1)) (Finset.Icc (-e 1) (-e 0 - 2)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [d1Len3Sum_def, hIcc1, Finset.sum_insert (by simp [Finset.mem_Icc]), hIcc2,
    Finset.sum_union hdisj, add_assoc]

private lemma d1_len3_1_0_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 1 0 =
      chiUnit h2u ϖ (-(α 0 * α 1)) * Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (e 0 + e 1 - 1) +
        (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 - 1) *
          s01' ((Xq F s)⁻¹ * (Hq F)⁻¹) (e 0) (e 1) := by
  have hlt01 : e 0 < e 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hIcc : Finset.Icc (-e 1 - 1) (-e 0 - 2) =
      insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [d1Len3Sum_def, hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]),
    d1_len3_a_0_hi h2u ϖ α he01 he12 s 1 (Or.inl rfl)]
  congr 1
  rw [show max (-e 0 - 1) (-e 1 - 1 + 1) = -e 0 - 1 by omega, Finset.Icc_self,
    Finset.sum_singleton, (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
    (rhoTildeTwo_three_vals he01 he12).1, min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0),
    show e 1 + (-e 1 - 1) = -1 by ring, (xiFactorChi_three_1_bd h2u ϖ α he01 he12).2 hodd,
    xiFactorChi_three_0 h2u ϖ α he01 he12,
    zpow_odd_eq_self hc2 (by rcases hodd with ⟨m, hm⟩; exact ⟨m - e 0, by omega⟩),
    chiUnit_neg, chiUnit_mul, show -(-e 1 - 1) - (-e 0 - 1) = e 0 + e 1 + 2 by ring,
    show -2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1) + -1 = e 0 + e 1 - 1 by ring]
  linear_combination chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) *
    Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (e 0 + e 1 - 1) * chiNegOne h2u ϖ * hc2

private lemma d1_len3_2_0_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 2 0 =
      -(chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2 + 1) *
          Xq F s ^ (e 0 + e 2 + 2) * Hq F ^ (e 0 + e 1 - 3)) +
        (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 + e 1 - 1) *
          (tBotOdd (Xq F s) (e 0) (e 1) (e 2) +
            chiUnit h2u ϖ (-(α 0 * α 1)) * tBotEven (Xq F s) (e 0) (e 1) (e 2)) +
        (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 - 1) *
          s01' ((Xq F s)⁻¹ * (Hq F)⁻¹) (e 0) (e 1) := by
  have hlt01 : e 0 < e 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hc0 : chiNegOne h2u ϖ ≠ 0 := ne_zero_of_sq_eq_one hc2
  have heta : chiUnit h2u ϖ (-(α 0 * α 1)) =
      chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) := by
    rw [chiUnit_neg, chiUnit_mul]; ring
  have heta0 : chiUnit h2u ϖ (-(α 0 * α 1)) ≠ 0 := ne_zero_of_sq_eq_one (chiUnit_sq h2u ϖ _)
  have hHq2 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) = Hq F ^ (-2 : ℤ) := rfl
  rw [d1_len3_2_b_split_odd h2u ϖ α he01 he12 hodd s 0,
    d1_len3_a_0_hi h2u ϖ α he01 he12 s 2 (Or.inr rfl)]
  congr 1; congr 1
  · rw [show max (-e 0 - 1) (-e 2 - 1 + 1) = -e 0 - 1 by omega, Finset.Icc_self,
      Finset.sum_singleton, (rhoTildeTwo_three_vals he01 he12).2.2.1 (-e 2 - 1) le_rfl (by omega),
      (rhoTildeTwo_three_vals he01 he12).1, min_eq_left (by omega : e 1 + (-e 2 - 1) ≤ 0),
      min_eq_left (by omega : e 2 + (-e 2 - 1) ≤ 0), xiFactorChi_three_0 h2u ϖ α he01 he12,
      xiChi_three_2_bd_odd h2u ϖ α he01 he12 hodd,
      show -e 0 - 1 - (-e 2 - 1) = e 2 - e 0 by ring,
      show -(-e 2 - 1) - (-e 0 - 1) = e 0 + e 2 + 2 by ring,
      show -2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) + (e 2 + (-e 2 - 1))) + -1 =
        e 0 + e 1 - 2 by ring, zpow_add_one₀ heta0]
    have hc2e : chiNegOne h2u ϖ ^ (e 2 - e 0) * chiNegOne h2u ϖ ^ (e 2 - e 0) = 1 := by
      rw [← zpow_add₀ hc0]; exact zpow_even_eq_one hc2 ⟨e 2 - e 0, by ring⟩
    have hH3 : Hq F ^ (e 0 + e 1 - 2) * Hq F ^ (-1 : ℤ) = Hq F ^ (e 0 + e 1 - 3) := by
      rw [← zpow_add₀ hH0]; congr 1; ring
    rw [show chiNegOne h2u ϖ ^ (e 2 - e 0) * Xq F s ^ (e 0 + e 2 + 2) * Hq F ^ (e 0 + e 1 - 2) *
        -(chiNegOne h2u ϖ ^ (e 2 - e 0) * chiUnit h2u ϖ (α 1) *
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) * Hq F ^ (-1 : ℤ)) *
        (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) =
        -((chiNegOne h2u ϖ ^ (e 2 - e 0) * chiNegOne h2u ϖ ^ (e 2 - e 0)) *
          (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) *
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) * Xq F s ^ (e 0 + e 2 + 2) *
          (Hq F ^ (e 0 + e 1 - 2) * Hq F ^ (-1 : ℤ))) by ring, hc2e, one_mul, ← heta, hH3]; ring
  · rw [tBotOdd, tBotEven, mul_add, ← mul_assoc _ _ (Finset.sum _ _), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-e 2) (-e 1 - 1))
        (fun l₀ ↦ ¬ (2 : ℤ) ∣ (e 0 - l₀))]
    simp only [not_not]; congr 1 <;> refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_ <;>
      rcases Finset.mem_filter.mp hl₀ with ⟨hm0, hp0⟩ <;>
      have hl0 := Finset.mem_Icc.mp hm0 <;>
      rw [show max (-e 0 - 1) (l₀ + 1) = -e 0 - 1 by omega, Finset.Icc_self,
        Finset.sum_singleton, (rhoTildeTwo_three_vals he01 he12).2.2.1 l₀ (by omega) (by omega),
        min_eq_left (by omega : e 1 + l₀ ≤ 0), min_eq_right (by omega : 0 ≤ e 2 + l₀),
        (rhoTildeTwo_three_vals he01 he12).1, xiFactorChi_three_0 h2u ϖ α he01 he12,
        (xiFactorChi_three_2_of_ge h2u ϖ α he01 hl0.1 hl0.2).2 hodd,
        show -l₀ - (-e 0 - 1) = e 0 + 1 + (-l₀) by ring, zpow_add₀ hX0, zpow_neg, inv_zpow,
        show -2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + 0) + -1 = e 0 + e 1 - 1 by ring, hHq2]
    · have hce : chiNegOne h2u ϖ ^ (-e 0 - 1 - l₀) = 1 :=
        zpow_even_eq_one hc2 (even_iff_two_dvd.mpr (by omega))
      simp only [eq_true hp0, ↓reduceIte, hce, one_mul]
      linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * (Xq F s ^ l₀)⁻¹ *
        Hq F ^ (e 0 + e 1 - 1) * (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)
    · have hco : chiNegOne h2u ϖ ^ (-e 0 - 1 - l₀) = chiNegOne h2u ϖ :=
        zpow_odd_eq_self hc2 (Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr (by omega)))
      simp only [eq_false (not_not.mpr hp0), ↓reduceIte, hco, heta]
      linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * (Xq F s ^ l₀)⁻¹ *
        Hq F ^ (e 0 + e 1 - 1) * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) *
        chiNegOne h2u ϖ * hc2

private lemma d1_len3_1_2_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 1 2 =
      chiUnit h2u ϖ (-(α 0 * α 1)) * (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) *
          Hq F ^ (2 * e 0 + e 1) * s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) +
        (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0) * sTri1 (Xq F s) (Hq F) (e 0) (e 1) := by
  have hlt01 : e 0 < e 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hIcc : Finset.Icc (-e 1 - 1) (-e 0 - 2) =
      insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [d1Len3Sum_def, hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]),
    d1_len3_a_b_bulk h2u ϖ α he01 he12 s 1 2 (Or.inl ⟨rfl, rfl⟩)]
  congr 1
  rw [show max (-e 2 - 1) (-e 1 - 1 + 1) = -e 1 by omega,
    (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
    min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), show e 1 + (-e 1 - 1) = -1 by ring,
    d1_len3_top_sum_mul h2u ϖ α he01 he12 s 2 (Or.inr rfl) (-e 1 - 1)
      (-2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1)),
    (xiFactorChi_three_1_bd h2u ϖ α he01 he12).2 hodd,
    zpow_even_eq_one hc2 (by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩),
    chiUnit_neg, chiUnit_mul, show -(-e 1 - 1) = e 1 + 1 by ring,
    show -2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + -1) + e 0 = 2 * e 0 + e 1 by ring]; ring

private lemma d1_len3_2_1_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    d1Len3Sum h2u ϖ α e s 2 1 =
      -(chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2 + 1) * (1 - Hq F ^ (-2 : ℤ)) *
          Xq F s ^ (e 2 + 1) * Hq F ^ (2 * e 0 + e 1 - 2) *
          s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1)) +
        (if e 1 = e 2 then 0 else -(chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
          Xq F s ^ (e 1 + e 2 + 2) * Hq F ^ (2 * e 0 - 4))) +
        (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) * Hq F ^ (2 * e 0 - 2) *
          (chiUnit h2u ϖ (-(α 0 * α 1)) * tBotOdd (Xq F s) (e 0) (e 1) (e 2) +
            tBotEven' (Xq F s) (e 0) (e 1) (e 2)) +
        (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0 + e 1) *
          s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) *
          (tBotOdd (Xq F s) (e 0) (e 1) (e 2) +
            chiUnit h2u ϖ (-(α 0 * α 1)) * tBotEven (Xq F s) (e 0) (e 1) (e 2)) +
        (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0) * sTri1 (Xq F s) (Hq F) (e 0) (e 1) := by
  have hlt01 : e 0 < e 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have ha12 : chiUnit h2u ϖ (α 1) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 1)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hc0 : chiNegOne h2u ϖ ≠ 0 := ne_zero_of_sq_eq_one hc2
  have heta : chiUnit h2u ϖ (-(α 0 * α 1)) =
      chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) := by
    rw [chiUnit_neg, chiUnit_mul]; ring
  have heq_eta := chiUnit_sq h2u ϖ (-(α 0 * α 1))
  have heta0 : chiUnit h2u ϖ (-(α 0 * α 1)) ≠ 0 := ne_zero_of_sq_eq_one heq_eta
  have hHq2 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) = Hq F ^ (-2 : ℤ) := rfl
  rw [d1_len3_2_b_split_odd h2u ϖ α he01 he12 hodd s 1,
    d1_len3_a_b_bulk h2u ϖ α he01 he12 s 2 1 (Or.inr ⟨rfl, rfl⟩)]
  congr 1
  have htop_bd : (∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 1),
      chiNegOne h2u ϖ ^ (l₁ - (-e 2 - 1)) * Xq F s ^ (-(-e 2 - 1) - l₁) *
        Hq F ^ (-2 * (-e 2 - 1) + rhoTildeTwo 1 {2} e (-e 2 - 1) + rhoTildeTwo 1 {1} e l₁) *
        xiChi h2u ϖ α e 2 (-e 2 - 1) * xiChi h2u ϖ α e 1 l₁) =
      -(chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2 + 1) * (1 - Hq F ^ (-2 : ℤ)) *
        Xq F s ^ (e 2 + 1) * Hq F ^ (2 * e 0 + e 1 - 2) *
        s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1)) := by
    rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 (-e 2 - 1) le_rfl (by omega),
      min_eq_left (by omega : e 1 + (-e 2 - 1) ≤ 0),
      min_eq_left (by omega : e 2 + (-e 2 - 1) ≤ 0), xiChi_three_2_bd_odd h2u ϖ α he01 he12 hodd,
      d1_len3_top_sum_mul h2u ϖ α he01 he12 s 1 (Or.inl rfl) (-e 2 - 1)
        (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) + (e 2 + (-e 2 - 1)))),
      zpow_add_one₀ heta0, show -(-e 2 - 1) = e 2 + 1 by ring, show -2 * (-e 2 - 1) +
        (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) + (e 2 + (-e 2 - 1))) + e 0 =
        2 * e 0 + e 1 - 1 by ring]
    have hce : chiNegOne h2u ϖ ^ (e 2 - e 0) * chiNegOne h2u ϖ ^ (e 0 - (-e 2 - 1)) =
        chiNegOne h2u ϖ := by rw [← zpow_add₀ hc0]; exact zpow_odd_eq_self hc2 ⟨e 2, by ring⟩
    have hH2 : Hq F ^ (-1 : ℤ) * Hq F ^ (2 * e 0 + e 1 - 1) = Hq F ^ (2 * e 0 + e 1 - 2) := by
      rw [← zpow_add₀ hH0]; congr 1; ring
    rw [hHq2, show -(chiNegOne h2u ϖ ^ (e 2 - e 0) * chiUnit h2u ϖ (α 1) *
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) * Hq F ^ (-1 : ℤ)) *
        (chiNegOne h2u ϖ ^ (e 0 - (-e 2 - 1)) * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) *
          Xq F s ^ (e 2 + 1) * Hq F ^ (2 * e 0 + e 1 - 1) * s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1)) =
        -((chiNegOne h2u ϖ ^ (e 2 - e 0) * chiNegOne h2u ϖ ^ (e 0 - (-e 2 - 1))) *
          chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
          (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 2 + 1) *
          (Hq F ^ (-1 : ℤ) * Hq F ^ (2 * e 0 + e 1 - 1)) *
          s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1)) by ring, hce, ← heta, hH2]; ring
  have h1 : (∑ l₁ ∈ Finset.Icc (max (-e 1 - 1) (-e 2 - 1 + 1)) (-e 0 - 1),
      chiNegOne h2u ϖ ^ (l₁ - (-e 2 - 1)) * Xq F s ^ (-(-e 2 - 1) - l₁) *
        Hq F ^ (-2 * (-e 2 - 1) + rhoTildeTwo 1 {2} e (-e 2 - 1) + rhoTildeTwo 1 {1} e l₁) *
        xiChi h2u ϖ α e 2 (-e 2 - 1) * xiChi h2u ϖ α e 1 l₁) =
      -(chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2 + 1) * (1 - Hq F ^ (-2 : ℤ)) *
        Xq F s ^ (e 2 + 1) * Hq F ^ (2 * e 0 + e 1 - 2) * s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1)) +
      (if e 1 = e 2 then 0 else -(chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
        Xq F s ^ (e 1 + e 2 + 2) * Hq F ^ (2 * e 0 - 4))) := by
    by_cases h12 : e 1 = e 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h, add_zero,
        show max (-e 1 - 1) (-e 2 - 1 + 1) = -e 1 by omega, htop_bd]
    · have hlt12 : e 1 < e 2 := lt_of_le_of_ne he12 h12
      have hIcc1 : Finset.Icc (max (-e 1 - 1) (-e 2 - 1 + 1)) (-e 0 - 1) =
          insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12, hIcc1,
        Finset.sum_insert (by simp [Finset.mem_Icc]), htop_bd, add_comm]; congr 1
      rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 (-e 2 - 1) le_rfl (by omega),
        min_eq_left (by omega : e 1 + (-e 2 - 1) ≤ 0),
        min_eq_left (by omega : e 2 + (-e 2 - 1) ≤ 0),
        (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
        min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), show e 1 + (-e 1 - 1) = -1 by ring,
        xiChi_three_2_bd_odd h2u ϖ α he01 he12 hodd,
        (xiFactorChi_three_1_bd h2u ϖ α he01 he12).2 hodd,
        show -(-e 2 - 1) - (-e 1 - 1) = e 1 + e 2 + 2 by ring]
      have hce : chiNegOne h2u ϖ ^ (-e 1 - 1 - (-e 2 - 1)) * chiNegOne h2u ϖ ^ (e 2 - e 0) *
          chiNegOne h2u ϖ = 1 := by
        rw [← zpow_add₀ hc0, ← zpow_add_one₀ hc0]
        exact zpow_even_eq_one hc2 (by rcases hodd with ⟨m, hm⟩; exact ⟨e 2 - m, by omega⟩)
      have hH4 : Hq F ^ (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) +
          (e 2 + (-e 2 - 1))) + (e 0 + (-e 1 - 1) + -1)) * Hq F ^ (-1 : ℤ) =
          Hq F ^ (2 * e 0 - 4) := by rw [← zpow_add₀ hH0]; congr 1; ring
      rw [show chiNegOne h2u ϖ ^ (-e 1 - 1 - (-e 2 - 1)) * Xq F s ^ (e 1 + e 2 + 2) *
          Hq F ^ (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) +
            (e 2 + (-e 2 - 1))) + (e 0 + (-e 1 - 1) + -1)) *
          -(chiNegOne h2u ϖ ^ (e 2 - e 0) * chiUnit h2u ϖ (α 1) *
            chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) * Hq F ^ (-1 : ℤ)) *
          (chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ) =
          -((chiNegOne h2u ϖ ^ (-e 1 - 1 - (-e 2 - 1)) * chiNegOne h2u ϖ ^ (e 2 - e 0) *
            chiNegOne h2u ϖ) * chiUnit h2u ϖ (α 1) ^ 2 *
            chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) * Xq F s ^ (e 1 + e 2 + 2) *
            (Hq F ^ (-2 * (-e 2 - 1) + (e 0 + (-e 2 - 1) + (e 1 + (-e 2 - 1)) +
              (e 2 + (-e 2 - 1))) + (e 0 + (-e 1 - 1) + -1)) * Hq F ^ (-1 : ℤ))) by ring,
        hce, ha12, hH4]; ring
  have h2 : (∑ l₀ ∈ Finset.Icc (-e 2) (-e 1 - 1),
      ∑ l₁ ∈ Finset.Icc (max (-e 1 - 1) (l₀ + 1)) (-e 0 - 1),
        chiNegOne h2u ϖ ^ (l₁ - l₀) * Xq F s ^ (-l₀ - l₁) *
          Hq F ^ (-2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {1} e l₁) *
          xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e 1 l₁) =
      (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) * Hq F ^ (2 * e 0 - 2) *
        (chiUnit h2u ϖ (-(α 0 * α 1)) * tBotOdd (Xq F s) (e 0) (e 1) (e 2) +
          tBotEven' (Xq F s) (e 0) (e 1) (e 2)) +
      (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0 + e 1) * s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) *
        (tBotOdd (Xq F s) (e 0) (e 1) (e 2) +
          chiUnit h2u ϖ (-(α 0 * α 1)) * tBotEven (Xq F s) (e 0) (e 1) (e 2)) := by
    have hsplit (l₀ : ℤ) (hl₀ : l₀ ∈ Finset.Icc (-e 2) (-e 1 - 1)) :
        (∑ l₁ ∈ Finset.Icc (max (-e 1 - 1) (l₀ + 1)) (-e 0 - 1),
          chiNegOne h2u ϖ ^ (l₁ - l₀) * Xq F s ^ (-l₀ - l₁) *
            Hq F ^ (-2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {1} e l₁) *
            xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e 1 l₁) =
        (if l₀ ≤ -e 1 - 2 then
          chiNegOne h2u ϖ ^ (-e 1 - 1 - l₀) * Xq F s ^ (-l₀ - (-e 1 - 1)) *
            Hq F ^ (-2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {1} e (-e 1 - 1)) *
            xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e 1 (-e 1 - 1) else 0) +
        ∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 1),
          chiNegOne h2u ϖ ^ (l₁ - l₀) * Xq F s ^ (-l₀ - l₁) *
            Hq F ^ (-2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {1} e l₁) *
            xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e 1 l₁ := by
      have hm := (Finset.mem_Icc.mp hl₀).2
      by_cases hle : l₀ ≤ -e 1 - 2
      · have hIcc : Finset.Icc (max (-e 1 - 1) (l₀ + 1)) (-e 0 - 1) =
            insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hIcc,
          Finset.sum_insert (by simp [Finset.mem_Icc])]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, zero_add,
          show max (-e 1 - 1) (l₀ + 1) = -e 1 by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter, show (Finset.Icc (-e 2) (-e 1 - 1)).filter (· ≤ -e 1 - 2) =
          Finset.Icc (-e 2) (-e 1 - 2) by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
      have hodd_eq : (Finset.Icc (-e 2) (-e 1 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)) =
          (Finset.Icc (-e 2) (-e 1 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨h1, h2⟩, hk⟩ ↦ ⟨⟨h1, by omega⟩, hk⟩, fun ⟨⟨h1, h2⟩, hk⟩ ↦ ?_⟩
        refine ⟨⟨h1, by rcases hodd with ⟨m, hm⟩; by_contra hgt; exact hk ⟨m + 1, by omega⟩⟩, hk⟩
      rw [tBotOdd, tBotEven', ← hodd_eq, mul_add, ← mul_assoc _ _ (Finset.sum _ _),
        Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-e 2) (-e 1 - 2))
          (fun l₀ ↦ ¬ (2 : ℤ) ∣ (e 0 - l₀))]
      simp only [not_not]; congr 1 <;> refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_ <;>
        rcases Finset.mem_filter.mp hl₀ with ⟨hm0, hp0⟩ <;>
        have hl0 := Finset.mem_Icc.mp hm0 <;>
        rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l₀ (by omega) (by omega),
          min_eq_left (by omega : e 1 + l₀ ≤ 0), min_eq_right (by omega : 0 ≤ e 2 + l₀),
          (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
          min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), show e 1 + (-e 1 - 1) = -1 by ring,
          (xiFactorChi_three_2_of_ge h2u ϖ α he01 hl0.1 (by omega)).2 hodd,
          (xiFactorChi_three_1_bd h2u ϖ α he01 he12).2 hodd,
          show -l₀ - (-e 1 - 1) = e 1 + 1 + (-l₀) by ring, zpow_add₀ hX0, zpow_neg, inv_zpow,
          show -2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + 0) + (e 0 + (-e 1 - 1) + -1) =
            2 * e 0 - 2 by ring, hHq2]
      · have hco : chiNegOne h2u ϖ ^ (-e 1 - 1 - l₀) = chiNegOne h2u ϖ :=
          zpow_odd_eq_self hc2 (by
            have ho0 := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hp0)
            rcases hodd with ⟨m, hm⟩; rcases ho0 with ⟨d, hd⟩; exact ⟨d - m - 1, by omega⟩)
        simp only [eq_true hp0, ↓reduceIte, hco, heta]
        linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) * (Xq F s ^ l₀)⁻¹ *
          Hq F ^ (2 * e 0 - 2) * chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) * hc2
      · have hce : chiNegOne h2u ϖ ^ (-e 1 - 1 - l₀) = 1 :=
          zpow_even_eq_one hc2 (by
            rcases hodd with ⟨m, hm⟩; rcases hp0 with ⟨d, hd⟩; exact ⟨d - m - 1, by omega⟩)
        simp only [eq_false (not_not.mpr hp0), ↓reduceIte, hce, one_mul]
        linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) * (Xq F s ^ l₀)⁻¹ *
          Hq F ^ (2 * e 0 - 2) * (chiNegOne h2u ϖ ^ 2 * ha12 + hc2)
    · rw [tBotOdd, tBotEven, mul_add, ← mul_assoc _ _ (Finset.sum _ _), Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-e 2) (-e 1 - 1))
          (fun l₀ ↦ ¬ (2 : ℤ) ∣ (e 0 - l₀))]
      simp only [not_not]; congr 1 <;> refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_ <;>
        rcases Finset.mem_filter.mp hl₀ with ⟨hm0, hp0⟩ <;>
        have hl0 := Finset.mem_Icc.mp hm0 <;>
        rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l₀ (by omega) (by omega),
          min_eq_left (by omega : e 1 + l₀ ≤ 0), min_eq_right (by omega : 0 ≤ e 2 + l₀),
          d1_len3_top_sum_mul h2u ϖ α he01 he12 s 1 (Or.inl rfl) l₀
            (-2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + 0)),
          (xiFactorChi_three_2_of_ge h2u ϖ α he01 hl0.1 hl0.2).2 hodd,
          show -2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + 0) + e 0 = 2 * e 0 + e 1 by ring,
          show Xq F s ^ (-l₀) = (Xq F s ^ l₀)⁻¹ from zpow_neg _ _, inv_zpow, hHq2]
      · have hco : chiNegOne h2u ϖ ^ (e 0 - l₀) = chiNegOne h2u ϖ :=
          zpow_odd_eq_self hc2 (Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hp0))
        simp only [eq_true hp0, ↓reduceIte, hco]
        linear_combination (1 - Hq F ^ (-2 : ℤ)) ^ 2 * (Xq F s ^ l₀)⁻¹ *
          Hq F ^ (2 * e 0 + e 1) * s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) *
          (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)
      · have hce : chiNegOne h2u ϖ ^ (e 0 - l₀) = 1 :=
          zpow_even_eq_one hc2 (even_iff_two_dvd.mpr hp0)
        simp only [eq_false (not_not.mpr hp0), ↓reduceIte, hce, one_mul, heta]
        change _ = (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0 + e 1) *
            s01 ((Xq F s)⁻¹ * Hq F) (e 0) (e 1) *
            (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) * (Xq F s ^ l₀)⁻¹
        ring
  rw [h1, h2]; ring

end DegreeThreeOneOddLen3

section DegreeThreeOneOddMain

private lemma d1_odd_alg {X H c eta eta12 S0 S2 Sm Sp ST Tmix1 Tmix2 Xe0 Xe1 Xe2 He0 He1 : ℂ}
    (hX : X ≠ 0) (hH : H ≠ 0) (hXe1 : Xe1 ≠ 0) (hHe0 : He0 ≠ 0) (hHe1 : He1 ≠ 0)
    (hS0 : (1 - X ^ 2 * H ^ 2) * S0 = X ^ 2 * H ^ 2 - Xe0 ^ 2 * X ^ 2 * He0 ^ 2 * H ^ 2)
    (hS2 : (1 - X ^ 4) * S2 = Xe0 ^ 2 * X ^ 2 - Xe1 ^ 2 * X ^ 4)
    (hSm : (1 - X ^ 2 * H ^ 2) * Sm = Xe0 * X * He0 * H - Xe1 * X ^ 2 * He1 * H ^ 2)
    (hSp : (1 - X ^ 2 * H ^ (-2 : ℤ)) * Sp =
      Xe0 * X * He0⁻¹ * H⁻¹ - Xe1 * X ^ 2 * He1⁻¹ * H ^ (-2 : ℤ))
    (hST : (1 - X ^ 2 * H ^ (-2 : ℤ)) * ST = Xe0 * X * He0⁻¹ * H⁻¹ * Sm - S2)
    (hTmix1 : (1 - X ^ 2) * Tmix1 =
      (Xe1 * X ^ 2 + eta * Xe1 * X) - eta12 * (Xe2 * X ^ 2 + eta * Xe2 * X))
    (hTmix2 : (1 - X ^ 2) * Tmix2 =
      (eta * Xe1 * X ^ 2 + Xe1 * X) - eta12 * (eta * Xe2 * X ^ 2 + Xe2 * X)) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) *
      (c * (H ^ (-4 : ℤ) * ((1 - H ^ (-2 : ℤ)) * (Xe0 ^ 2 * X ^ 2) * He0 ^ 2) +
        H ^ (-2 : ℤ) * ((1 - H ^ (-2 : ℤ)) * (Xe0 ^ 2 * X ^ 2) * He0 ^ 2) +
        (-(eta12 * Xe1 * Xe2 * X ^ 2 * He0 ^ 2 * H ^ (-4 : ℤ)) +
          (1 - H ^ (-2 : ℤ)) * (Xe1 * X) * He0 ^ 2 * H ^ (-2 : ℤ) * Tmix2 +
          (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * S2) +
        (1 - H ^ (-2 : ℤ)) * H ^ (-6 : ℤ) * S0 + (1 - H ^ (-2 : ℤ)) * H ^ (-4 : ℤ) * S0 +
        (1 - H ^ (-2 : ℤ)) * H ^ (-2 : ℤ) *
          (He0 ^ 2 * ((1 + X ^ 2) * S2 - Xe1 ^ 2 * X ^ 2) + S0) +
        H ^ (-4 : ℤ) * (eta * Xe0 * Xe1 * X ^ 2 * He0 * He1 * H⁻¹ +
          (1 - H ^ (-2 : ℤ)) * (Xe0 * X) * (He0 * H⁻¹) * (Sm - Xe0 * X * He0 * H)) +
        H ^ (-2 : ℤ) * (-(eta12 * eta * Xe0 * Xe2 * X ^ 2 * He0 * He1 * H ^ (-3 : ℤ)) +
          (1 - H ^ (-2 : ℤ)) * (Xe0 * X) * (He0 * He1 * H⁻¹) * Tmix1 +
          (1 - H ^ (-2 : ℤ)) * (Xe0 * X) * (He0 * H⁻¹) * (Sm - Xe0 * X * He0 * H)) +
        H ^ (-2 : ℤ) * (eta * (1 - H ^ (-2 : ℤ)) * (Xe1 * X) * (He0 ^ 2 * He1) * Sp +
          (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * ST) +
        (-(eta12 * eta * (1 - H ^ (-2 : ℤ)) * (Xe2 * X) * (He0 ^ 2 * He1 * H ^ (-2 : ℤ)) * Sp) +
          (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * He1 * (Sp * Tmix1) +
          (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * ST))) =
      c * X ^ 2 * H ^ (-2 : ℤ) *
        (H ^ 2 * (1 - H ^ (-6 : ℤ)) * (1 - X ^ 2) * (1 - X ^ 2 * H ^ (-2 : ℤ)) -
          Xe0 * Xe1 * X * He0 * He1 * H ^ 3 * (1 - H ^ (-4 : ℤ)) *
            (1 - X ^ 2) * (1 - X ^ 2 * H ^ (-4 : ℤ)) -
          eta12 * Xe1 * Xe2 * He0 ^ 2 *
            (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) * (1 - X ^ 2 * H ^ (-4 : ℤ)) +
          (1 - eta12 * Xe2 * Xe1⁻¹) * Xe0 * Xe1 * X * He0 * He1 * H *
            (1 - H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * (1 - X ^ 2 * H ^ (-4 : ℤ)) +
          (1 - eta12 * Xe2 * Xe1⁻¹) * eta * Xe0 * Xe1 * He0 * He1 * H *
            (1 - X ^ 2 * H ^ (-4 : ℤ)) * (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2)) := by
  have hST' := congrArg (c * (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) ^ 2 *
    (H ^ (-2 : ℤ) + 1) * He0 ^ 2 * ·) hST
  have hS2' : (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) *
        ((1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 +
          (1 - H ^ (-2 : ℤ)) * H ^ (-2 : ℤ) * He0 ^ 2 * (1 + X ^ 2)) -
      (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) ^ 2 *
        (H ^ (-2 : ℤ) + 1) * He0 ^ 2 =
      (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) *
        He0 ^ 2 * H ^ (-4 : ℤ) * (1 - X ^ 4) := by
    simp only [zpow_neg, zpow_ofNat]; field_simp [hH]; ring
  suffices h1 : c * ((1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2) * (1 - H ^ (-2 : ℤ)) *
        (H ^ (-6 : ℤ) + H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * ((1 - X ^ 2 * H ^ 2) * S0) +
      (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) * He0 ^ 2 * H ^ (-4 : ℤ) *
        ((1 - X ^ 4) * S2) +
      (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2) * (1 - H ^ (-2 : ℤ)) *
        (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * (Xe0 * X) * (He0 * H⁻¹) * ((1 - X ^ 2 * H ^ 2) * Sm) +
      (1 - X ^ 2) * (1 - H ^ (-2 : ℤ)) ^ 2 * (H ^ (-2 : ℤ) + 1) * He0 ^ 2 *
        (Xe0 * X * He0⁻¹ * H⁻¹) * ((1 - X ^ 2 * H ^ 2) * Sm) +
      (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) * He0 ^ 2 * He1 *
        (H ^ (-2 : ℤ) * eta * Xe1 * X - eta12 * eta * Xe2 * X * H ^ (-2 : ℤ)) *
        ((1 - X ^ 2 * H ^ (-2 : ℤ)) * Sp) +
      (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) *
        (H ^ (-2 : ℤ) * Xe0 * X * He0 * He1 * H⁻¹) * ((1 - X ^ 2) * Tmix1) +
      (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) *
        (Xe1 * X * He0 ^ 2 * H ^ (-2 : ℤ)) * ((1 - X ^ 2) * Tmix2) +
      (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) ^ 2 * He0 ^ 2 * He1 *
        (((1 - X ^ 2 * H ^ (-2 : ℤ)) * Sp) * ((1 - X ^ 2) * Tmix1)) +
      (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) *
        ((H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * (1 - H ^ (-2 : ℤ)) *
          (Xe0 ^ 2 * X ^ 2 * He0 ^ 2 - Xe0 ^ 2 * X ^ 2 * He0 ^ 2 * (H⁻¹ * H)) -
          eta12 * Xe1 * Xe2 * X ^ 2 * He0 ^ 2 * H ^ (-4 : ℤ) -
          (1 - H ^ (-2 : ℤ)) * H ^ (-2 : ℤ) * He0 ^ 2 * Xe1 ^ 2 * X ^ 2 +
          H ^ (-4 : ℤ) * eta * Xe0 * Xe1 * X ^ 2 * He0 * He1 * H⁻¹ -
          H ^ (-2 : ℤ) * eta12 * eta * Xe0 * Xe2 * X ^ 2 * He0 * He1 * H ^ (-3 : ℤ))) =
      c * X ^ 2 * H ^ (-2 : ℤ) *
        (H ^ 2 * (1 - H ^ (-6 : ℤ)) * (1 - X ^ 2) * (1 - X ^ 2 * H ^ (-2 : ℤ)) -
          Xe0 * Xe1 * X * He0 * He1 * H ^ 3 * (1 - H ^ (-4 : ℤ)) *
            (1 - X ^ 2) * (1 - X ^ 2 * H ^ (-4 : ℤ)) -
          eta12 * Xe1 * Xe2 * He0 ^ 2 *
            (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) * (1 - X ^ 2 * H ^ (-4 : ℤ)) +
          (1 - eta12 * Xe2 * Xe1⁻¹) * Xe0 * Xe1 * X * He0 * He1 * H *
            (1 - H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * (1 - X ^ 2 * H ^ (-4 : ℤ)) +
          (1 - eta12 * Xe2 * Xe1⁻¹) * eta * Xe0 * Xe1 * He0 * He1 * H *
            (1 - X ^ 2 * H ^ (-4 : ℤ)) * (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2)) by
    linear_combination hST' + c * S2 * hS2' + h1
  rw [hS0, hS2, hSm, hSp, hTmix1, hTmix2]
  simp only [zpow_neg, zpow_ofNat]; field_simp [hX, hH, hXe1, hHe0, hHe1]; ring

/-- Cleared-denominator form of Theorem 6.3 ($d = 1$, $e_0 + e_1$ odd):
$(1 - q^{-2s-1})(1 - q^{-2s})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 1}(B, s)^\chi$. -/
theorem explicitSiegelSeriesChi_three_odd_one_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) *
        explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2) =
      chiNegOne h2u ϖ * q ^ (-2 * s - 1) *
        (q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
          q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 3) / 2) *
            (1 - q ^ (-2 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) -
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s + (e 0 : ℂ)) *
            (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1))) := by
  dsimp only
  set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq0 : q ≠ 0 := natCard_ne_zero
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ (-s) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ, H = q ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  rcases d1_q_to_XH hq0 s hX hH with
    ⟨⟨hX0, hH0, _, hq_eq, hqinv, hqm1, hqm2, hqm3⟩, ⟨hq_2sm, hq_2s, hq_2sp, hq_2s2⟩, _⟩
  have hXq : Xq F s = X := hX.symm; have hHq : Hq F = H := hH.symm
  have hlt : e 0 < e 1 := by rcases hodd with ⟨m, hm⟩; omega
  have h01 : e 0 ≠ e 1 := hlt.ne
  have hev_false : ¬ Even (e 0 + e 1) := Int.not_even_iff_odd.mpr hodd
  have he01p_q : q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 3) / 2) =
      X ^ e 0 * X ^ e 1 * X * H ^ e 0 * H ^ e 1 * H ^ 3 := by
    rw [cpow_XH hq0 s hX hH (-(e 0 + e 1 + 1)) (e 0 + e 1 + 3) (by push_cast; ring),
      neg_neg, zpow_add_one₀ hX0, zpow_add₀ hX0, zpow_add₀ hH0, zpow_add₀ hH0, zpow_ofNat]; ring
  have he12_q : q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s + (e 0 : ℂ)) =
      X ^ e 1 * X ^ e 2 * (H ^ e 0) ^ 2 := by
    rw [cpow_XH hq0 s hX hH (-(e 1 + e 2)) (2 * e 0) (by push_cast; ring),
      neg_neg, zpow_add₀ hX0, mul_comm 2 (e 0), zpow_mul, zpow_ofNat]
  have he21_q : q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ))) = X ^ e 2 * (X ^ e 1)⁻¹ := by
    rw [cpow_XH hq0 s hX hH (-(e 2 - e 1)) 0 (by push_cast; ring),
      neg_neg, zpow_zero, mul_one, sub_eq_add_neg, zpow_add₀ hX0, zpow_neg]
  have he01h_q : q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) =
      X ^ e 0 * X ^ e 1 * X * H ^ e 0 * H ^ e 1 * H := by
    rw [cpow_XH hq0 s hX hH (-(e 0 + e 1 + 1)) (e 0 + e 1 + 1) (by push_cast; ring),
      neg_neg, zpow_add_one₀ hX0, zpow_add₀ hX0, zpow_add_one₀ hH0, zpow_add₀ hH0]; ring
  have he01_q : q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) =
      X ^ e 0 * X ^ e 1 * H ^ e 0 * H ^ e 1 * H := by
    rw [cpow_XH hq0 s hX hH (-(e 0 + e 1)) (e 0 + e 1 + 1) (by push_cast; ring),
      neg_neg, zpow_add₀ hX0, zpow_add_one₀ hH0, zpow_add₀ hH0]; ring
  set eta : ℂ := chiUnit h2u ϖ (-(α 0 * α 1))
  have heta2 : eta ^ 2 = 1 := chiUnit_sq h2u ϖ _
  have heta0 : eta ≠ 0 := ne_zero_of_sq_eq_one heta2
  set Tmix : ℂ := tBotOdd X (e 0) (e 1) (e 2) + eta * tBotEven X (e 0) (e 1) (e 2)
  have hs0' := mul_s0_XH hX0 hH0 he0; rcases mul_s01_odd_XH hX0 hH0 hlt hodd with ⟨hS2, hSm, hSp⟩
  have hST := mul_sTri1_XH hX0 hH0 he01
  have hTmix1 : (1 - X ^ 2) * Tmix = (X ^ e 1 * X ^ 2 + eta * X ^ e 1 * X) -
      eta ^ (e 1 + e 2) * (X ^ e 2 * X ^ 2 + eta * X ^ e 2 * X) :=
    mul_tBotMix hX0 heta2 he12 hodd
  have hTmix2 : (1 - X ^ 2) * (eta * Tmix) = (eta * X ^ e 1 * X ^ 2 + X ^ e 1 * X) -
      eta ^ (e 1 + e 2) * (eta * X ^ e 2 * X ^ 2 + X ^ e 2 * X) := by
    rw [← mul_assoc (1 - X ^ 2) eta Tmix, mul_comm (1 - X ^ 2) eta, mul_assoc, hTmix1]
    linear_combination (X ^ e 1 * X - eta ^ (e 1 + e 2) * (X ^ e 2 * X)) * heta2
  have hs01' : s01' (X⁻¹ * H⁻¹) (e 0) (e 1) =
      s01 (X⁻¹ * H⁻¹) (e 0) (e 1) - X ^ e 0 * X * (H ^ e 0 * H) := by
    rw [s01'_eq_of_lt hlt, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
      show -(-e 0 - 1) = e 0 + 1 by ring, zpow_add_one₀ hX0, zpow_add_one₀ hH0]
  rw [explicitSiegelSeriesChi_three_one_split h2u hψ hc ϖ hϖ α e he0 he01 he12 s,
    d1_len2_id01 h2u ϖ α he0 he01 he12 s, d1_len2_id02 h2u ϖ α he0 he01 he12 s,
    d1_len2_id12 h2u ϖ α he0 he01 he12 s, d1_len2_swap01 h2u ϖ α he01 he12 s,
    d1_len2_swap02 h2u ϖ α he01 he12 s, d1_len2_swap12 h2u ϖ α he0 he01 he12 s,
    d1_len3_1_0_odd h2u ϖ α he01 he12 hodd s, d1_len3_2_0_odd h2u ϖ α he01 he12 hodd s,
    d1_len3_1_2_odd h2u ϖ α he01 he12 hodd s, d1_len3_2_1_odd h2u ϖ α he01 he12 hodd s,
    hXq, hHq, hX.symm, hH.symm, s01_all_odd hX0 he01 hodd, ← s0_def, ← s01_def]
  simp only [eq_false h01, eq_false hev_false, ↓reduceIte]; rw [hs01']
  have hz2 {z : ℂ} (hz : z ≠ 0) (k : ℤ) : z ^ (2 * k) = (z ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul]; simp only [zpow_ofNat]
  have hX_split : ∀ a b : ℤ, X ^ (a + b + 2) = X ^ a * X ^ b * X ^ 2 := fun a b ↦ by
    rw [zpow_add₀ hX0, zpow_add₀ hX0, zpow_ofNat]
  have hbd : (if e 1 = e 2 then -1 * X ^ (2 * e 1 + 2) * H ^ (2 * e 0 - 4)
        else (1 - H ^ (-2 : ℤ)) * X ^ (2 * e 1 + 2) * H ^ (2 * e 0 - 2)) +
      (if e 1 = e 2 then 0 else -(eta ^ (e 1 + e 2) * X ^ (e 1 + e 2 + 2) * H ^ (2 * e 0 - 4))) +
      (1 - H ^ (-2 : ℤ)) * X ^ (e 1 + 1) * H ^ (2 * e 0 - 2) *
        (eta * tBotOdd X (e 0) (e 1) (e 2) + tBotEven' X (e 0) (e 1) (e 2)) =
      -(eta ^ (e 1 + e 2) * X ^ e 1 * X ^ e 2 * X ^ 2 * (H ^ e 0) ^ 2 * H ^ (-4 : ℤ)) +
        (1 - H ^ (-2 : ℤ)) * (X ^ e 1 * X) * (H ^ e 0) ^ 2 * H ^ (-2 : ℤ) * (eta * Tmix) := by
    rw [show H ^ (2 * e 0 - 4) = (H ^ e 0) ^ 2 * H ^ (-4 : ℤ) by
        rw [sub_eq_add_neg, zpow_add₀ hH0, hz2 hH0],
      show H ^ (2 * e 0 - 2) = (H ^ e 0) ^ 2 * H ^ (-2 : ℤ) by
        rw [sub_eq_add_neg, zpow_add₀ hH0, hz2 hH0],
      show X ^ (2 * e 1 + 2) = (X ^ e 1) ^ 2 * X ^ 2 by
        rw [zpow_add₀ hX0, hz2 hX0, zpow_ofNat], hX_split (e 1) (e 2), zpow_add_one₀ hX0]
    by_cases h12 : e 1 = e 2
    · have hemp : Finset.Icc (-e 2) (-e 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have hemp' : Finset.Icc (-e 2) (-e 1 - 2) = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [eq_true h12, ↓reduceIte, tBotOdd, tBotEven, tBotEven', Tmix, hemp, hemp',
        Finset.filter_empty, Finset.sum_empty, mul_zero, add_zero]
      rw [h12, zpow_even_eq_one heta2 ⟨e 2, by ring⟩]; ring
    · have hlt12 : e 1 < e 2 := lt_of_le_of_ne he12 h12
      simp only [eq_false h12, ↓reduceIte]
      rw [tBotEven'_eq X hlt12 hodd, inv_zpow, ← zpow_neg,
        show -(-e 1 - 1) = e 1 + 1 by ring, zpow_add_one₀ hX0]
      dsimp only [Tmix]
      linear_combination -(1 - H ^ (-2 : ℤ)) * (X ^ e 1 * X) * (H ^ e 0) ^ 2 * H ^ (-2 : ℤ) *
        tBotEven X (e 0) (e 1) (e 2) * heta2
  have hX2z : X ^ (2 : ℤ) = X ^ 2 := zpow_ofNat X 2
  have hH2z : H ^ (2 : ℤ) = H ^ 2 := zpow_ofNat H 2
  rw [hqm1, hqm2, hqm3, hqinv, hq_2sm, hq_2s, hq_2sp, hq_2s2, he01p_q, he12_q, he21_q, he01h_q,
    he01_q, hq_eq, hX2z, hH2z,
    show X ^ (2 * e 0 + 2) = (X ^ e 0) ^ 2 * X ^ 2 by rw [zpow_add₀ hX0, hz2 hX0, zpow_ofNat],
    show H ^ (2 * e 0) = (H ^ e 0) ^ 2 from hz2 hH0 _, hX_split (e 0) (e 1), hX_split (e 0) (e 2),
    show H ^ (e 0 + e 1 - 1) = H ^ e 0 * H ^ e 1 * H⁻¹ by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0, zpow_neg_one],
    show H ^ (e 0 + e 1 - 3) = H ^ e 0 * H ^ e 1 * H ^ (-3 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0],
    show X ^ (e 0 + 1) = X ^ e 0 * X from zpow_add_one₀ hX0 _,
    show H ^ (e 0 - 1) = H ^ e 0 * H⁻¹ by rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_neg_one],
    show X ^ (e 1 + 1) = X ^ e 1 * X from zpow_add_one₀ hX0 _,
    show H ^ (2 * e 0 + e 1) = (H ^ e 0) ^ 2 * H ^ e 1 by rw [zpow_add₀ hH0, hz2 hH0],
    show X ^ (e 2 + 1) = X ^ e 2 * X from zpow_add_one₀ hX0 _,
    show H ^ (2 * e 0 + e 1 - 2) = (H ^ e 0) ^ 2 * H ^ e 1 * H ^ (-2 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0, hz2 hH0], zpow_add_one₀ heta0]
  have halg := d1_odd_alg (c := chiNegOne h2u ϖ) (eta := eta) (eta12 := eta ^ (e 1 + e 2))
    (Tmix1 := Tmix) (Tmix2 := eta * Tmix) hX0 hH0 (zpow_ne_zero _ hX0)
    (zpow_ne_zero _ hH0) (zpow_ne_zero _ hH0) hs0' hS2 hSm hSp hST hTmix1 hTmix2
  rw [zpow_add_one₀ hX0 (e 1)] at hbd
  linear_combination (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2) * (1 - X ^ 2 * H ^ 2) *
    chiNegOne h2u ϖ * hbd + halg

/-- **Theorem 6.3 ($d = 1$, $e_0 + e_1$ odd):** explicit evaluation of
$\mathrm{Wh}_{3, 1}(B, s)^\chi = S_{3, 1}(B, s + 2)^\chi$. -/
theorem explicitSiegelSeriesChi_three_odd_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hodd : Odd (e 0 + e 1)) (s : ℂ) (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hq0 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2) =
      chiNegOne h2u ϖ * q ^ (-2 * s - 1) *
        (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
          q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 3) / 2) *
            (1 - q ^ (-2 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) -
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s + (e 0 : ℂ)) *
            (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1))) := by
  dsimp only
  set d1 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1)
  set d2 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s)
  set d3 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1)
  have hmul := explicitSiegelSeriesChi_three_odd_one_mul h2u hψ hc ϖ hϖ α e he0 he01 he12 hodd s
  dsimp only at hmul
  calc explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2)
      = (d1 * d2 * d3)⁻¹ * (d1 * d2 * d3 * explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hqm hq0) hqp), one_mul]
    _ = (d1 * d2 * d3)⁻¹ * (chiNegOne h2u ϖ * (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) * _) := by
          rw [hmul]
    _ = _ := by rw [mul_inv, mul_inv]; ring

end DegreeThreeOneOddMain

end Papers.arxiv_2302_04429
