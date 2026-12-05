module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer1Subspace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer 1 Repaired Lemma 6 (`lem:layer_1_success`, Odd `t₁`)

This module proves the repaired odd-`t₁` version of **Lemma 6 (`lem:layer_1_success`,
`main.tex:837-869`)** of Guanzhong Li and Lvzhou Li, *Derandomization of quantum algorithm for
triangle finding* (`arXiv:2309.13268`), using the 10-dimensional invariant subspace and exact
degree-3 Hahn spectral decomposition established in `Layer1Subspace`:

* `layer1_success_amplitude_odd_t1`: Setting `t₁ = l1T1Odd r = 2 ⌊(π / 4) √(2 r)⌋ + 1` and
  `t₂ = l1T2 n r = ⌊(π / 4) √(n / (3 r))⌉`, the Layer-1 walk achieves
  `1 - 20000 * (1 / r + r / n) ≤ |⟨t | (W^{t₁} C₁)^{t₂} | ψ₀⟩|` for all `4 ≤ r` and `r + 4 ≤ n`.
-/

public section

namespace Papers.arxiv_2309_13268

open scoped InnerProductSpace BigOperators

/-! ### 4. Quantitative Bounds & Repaired Lemma 6 (`layer1_success_amplitude_odd_t1`) -/

private theorem l1_arcsin_upper {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.arcsin s ≤ s + s ^ 3 := by
  have hle_pi2 : s + s ^ 3 ≤ Real.pi / 2 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs0, hs1]
    have hcube : s ^ 3 ≤ 1 / 8 := by nlinarith only [hs0, hs1, hsq]
    linarith only [hs1, hcube, hpi]
  by_cases h0 : s = 0
  · subst h0; simp
  · have hcube_nn : 0 ≤ s ^ 3 := by positivity
    have hle_sin : s ≤ Real.sin (s + s ^ 3) := by
      have hgt := (Real.sin_gt_sub_cube (by positivity : 0 < s + s ^ 3)).le
      have hcube : (s + s ^ 3) ^ 3 / 6 ≤ s ^ 3 := by
        have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs0, hs1]
        have h4 : s ^ 4 ≤ s ^ 2 / 4 := by nlinarith only [hsq, sq_nonneg s]
        have h6 : s ^ 6 ≤ s ^ 2 / 16 := by nlinarith only [hsq, h4, sq_nonneg (s ^ 2)]
        have h1 : (1 + s ^ 2) ^ 3 ≤ 6 := by nlinarith only [hsq, h4, h6]
        rw [show (s + s ^ 3) ^ 3 = s ^ 3 * (1 + s ^ 2) ^ 3 by ring]
        nlinarith only [h1, hcube_nn]
      linarith only [hgt, hcube]
    calc Real.arcsin s ≤ Real.arcsin (Real.sin (s + s ^ 3)) := Real.arcsin_le_arcsin hle_sin
      _ = s + s ^ 3 := Real.arcsin_sin (by linarith only [hs0, hcube_nn, Real.pi_pos]) hle_pi2

private theorem l1_alpha_bounds {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n)
    (hbig : 1 / (r : ℝ) + (r : ℝ) / (n : ℝ) < 1 / 20000) :
    let base : ℝ := 1 / (r : ℝ) + (r : ℝ) / (n : ℝ)
    let lam : Fin 3 → ℝ := fun k ↦ l1Lam (n : ℝ) (r : ℝ) k.succ
    let α : Fin 3 → ℝ := fun k ↦ (l1T1Odd r : ℝ) * Real.arccos (lam k)
    (∀ k : Fin 3, |lam k| < 1) ∧
    (∀ k : Fin 3, (3 : ℝ) / 2 ≤ 1 + lam k) ∧
    (∀ k : Fin 3, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k)) ∧
    1 + Real.cos (α 0) ≤ 3 * base ∧
    Real.cos (α 1) ≤ 0 ∧
    Real.cos (α 2) ≤ 4 / 5 := by
  intro base lam α
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
  have hr_ge : (20000 : ℝ) < (r : ℝ) := by
    have h1 : 1 / (r : ℝ) < 1 / 20000 := by
      have : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) := by positivity
      linarith only [hbig, this]
    rwa [div_lt_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 20000), one_mul, one_mul] at h1
  have hn_ge : 20000 * (r : ℝ) < (n : ℝ) := by
    have h1 : (r : ℝ) / (n : ℝ) < 1 / 20000 := by
      have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
      linarith only [hbig, this]
    rwa [div_lt_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 20000), one_mul, mul_comm] at h1
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hn_ge, hr0]
  have hbase_lt : base < 1 / 20000 := hbig
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have h1r_le : 1 / (r : ℝ) ≤ base := by
    have : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) := by positivity
    dsimp only [base]; linarith only [this]
  have hrn_le : (r : ℝ) / (n : ℝ) ≤ base := by
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    dsimp only [base]; linarith only [this]
  -- Bound u_k = (1 - lam k) / 2 and arccos (lam k) = 2 arcsin (sqrt u_k)
  set u : Fin 3 → ℝ := fun k ↦ (1 - lam k) / 2
  have hu_eq : ∀ k : Fin 3, u k =
      ((k.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ)) / (2 * (r : ℝ) * ((n : ℝ) - r)) :=
    fun k ↦ by
      simp only [u, lam, l1Lam_succ]; push_cast
      field_simp [hr0.ne', hnr.ne']; ring
  have hu_pos : ∀ k : Fin 3, 0 < u k := fun k ↦ by
    rw [hu_eq k]
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ 3 := by fin_cases k <;> norm_num
    have hk0 : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by positivity
    have hnum : (0 : ℝ) < (n : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ) := by linarith only [hk, hn_ge, hr_ge]
    positivity
  have hu_hi : ∀ k : Fin 3, u k ≤ 2 / (r : ℝ) := fun k ↦ by
    rw [hu_eq k, div_le_div_iff₀ (by positivity) hr0]
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ 3 := by fin_cases k <;> norm_num
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ) := by linarith only [hk, hn_ge, hr_ge]
    have hstep : ((k.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ)) ≤
        4 * ((n : ℝ) - r) := by nlinarith only [hk, hnn, hn_ge, hr_ge]
    have hmul := mul_le_mul_of_nonneg_right hstep hr0.le
    linarith only [hmul, show 4 * ((n : ℝ) - r) * (r : ℝ) = 2 * (2 * (r : ℝ) * ((n : ℝ) - r)) by
      ring]
  have hlam_lt : ∀ k : Fin 3, |lam k| < 1 := fun k ↦ by
    have h1 : lam k = 1 - 2 * u k := by simp only [u]; ring
    have hu_lt : u k < 1 / 2 := by
      have : 2 / (r : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hr0 two_pos]; linarith only [hr_ge]
      linarith only [hu_hi k, this]
    rw [h1, abs_lt]; constructor <;> linarith only [hu_pos k, hu_lt]
  have hφ_eq : ∀ k : Fin 3, Real.arccos (lam k) = 2 * Real.arcsin (Real.sqrt (u k)) := fun k ↦ by
    have hu_le1 : u k ≤ 1 := by
      have : 2 / (r : ℝ) ≤ 1 := by rw [div_le_one hr0]; linarith only [hr_ge]
      linarith only [hu_hi k, this]
    have hcos : Real.cos (2 * Real.arcsin (Real.sqrt (u k))) = lam k := by
      have hcs : Real.cos (Real.arcsin (Real.sqrt (u k))) ^ 2 =
          1 - Real.sin (Real.arcsin (Real.sqrt (u k))) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (Real.arcsin (Real.sqrt (u k)))]
      rw [Real.cos_two_mul', hcs, Real.sin_arcsin (by linarith only [Real.sqrt_nonneg (u k)])
        (Real.sqrt_le_one.mpr hu_le1), Real.sq_sqrt (hu_pos k).le]
      simp only [u]; ring
    have h0 : 0 ≤ 2 * Real.arcsin (Real.sqrt (u k)) :=
      mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
    have hpi : 2 * Real.arcsin (Real.sqrt (u k)) ≤ Real.pi := by
      linarith only [Real.arcsin_le_pi_div_two (Real.sqrt (u k))]
    rw [← hcos, Real.arccos_cos h0 hpi]
  have hφ_bounds : ∀ k : Fin 3,
      Real.sqrt (2 * ((k.1 + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ Real.arccos (lam k) ∧
      Real.arccos (lam k) ≤ Real.sqrt (2 * ((k.1 + 1 : ℕ) : ℝ) / (r : ℝ)) * (1 + 3 * base) := by
    intro k
    set c : ℝ := ((k.1 + 1 : ℕ) : ℝ)
    have hc1 : 1 ≤ c ∧ c ≤ 3 := by dsimp only [c]; fin_cases k <;> norm_num
    have hsu_lo : Real.sqrt (c / (2 * (r : ℝ))) ≤ Real.sqrt (u k) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hu_eq k, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (n : ℝ) - r ≤ (n : ℝ) + 1 - c := by linarith only [hc1.2, hr_ge]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c * (2 * (r : ℝ)))
      linarith only [h2,
        show c * (2 * (r : ℝ)) * ((n : ℝ) - r) = c * (2 * (r : ℝ) * ((n : ℝ) - r)) by ring,
        show c * (2 * (r : ℝ)) * ((n : ℝ) + 1 - c) = c * ((n : ℝ) + 1 - c) * (2 * (r : ℝ)) by
          ring]
    have hsu_hi : Real.sqrt (u k) ≤ Real.sqrt (c / (2 * (r : ℝ))) * (1 + (r : ℝ) / (n : ℝ)) := by
      have hsq : u k ≤ (c / (2 * (r : ℝ))) * (1 + (r : ℝ) / (n : ℝ)) ^ 2 := by
        rw [hu_eq k]
        have hratio : ((n : ℝ) + 1 - c) / ((n : ℝ) - r) ≤ 1 + 2 * ((r : ℝ) / (n : ℝ)) := by
          rw [div_le_iff₀ hnr]
          have h1 : (1 + 2 * ((r : ℝ) / (n : ℝ))) * ((n : ℝ) - r) =
              (n : ℝ) + (r : ℝ) - 2 * (r : ℝ) ^ 2 / (n : ℝ) := by field_simp [hn0.ne']; ring
          have h2 : 2 * (r : ℝ) ^ 2 / (n : ℝ) ≤ (r : ℝ) := by
            rw [div_le_iff₀ hn0]; nlinarith only [hn_ge, hr0]
          linarith only [h1, h2, hc1.1]
        have h1sq : 1 + 2 * ((r : ℝ) / (n : ℝ)) ≤ (1 + (r : ℝ) / (n : ℝ)) ^ 2 := by
          nlinarith only [sq_nonneg ((r : ℝ) / (n : ℝ))]
        have hsplit : ((k.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ)) /
            (2 * (r : ℝ) * ((n : ℝ) - r)) =
            (c / (2 * (r : ℝ))) * (((n : ℝ) + 1 - c) / ((n : ℝ) - r)) := by
          dsimp only [c]; field_simp [hr0.ne', hnr.ne']
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (le_trans hratio h1sq) (by positivity)
      calc Real.sqrt (u k) ≤ Real.sqrt ((c / (2 * (r : ℝ))) * (1 + (r : ℝ) / (n : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (c / (2 * (r : ℝ))) * Real.sqrt ((1 + (r : ℝ) / (n : ℝ)) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (c / (2 * (r : ℝ))) * (1 + (r : ℝ) / (n : ℝ)) := by
            rw [Real.sqrt_sq (by positivity)]
    have h2rt : 2 * Real.sqrt (c / (2 * (r : ℝ))) = Real.sqrt (2 * c / (r : ℝ)) := by
      calc 2 * Real.sqrt (c / (2 * (r : ℝ)))
          = Real.sqrt (2 ^ 2) * Real.sqrt (c / (2 * (r : ℝ))) := by rw [Real.sqrt_sq two_pos.le]
        _ = Real.sqrt (2 ^ 2 * (c / (2 * (r : ℝ)))) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (2 * c / (r : ℝ)) := by congr 1; ring
    have hsu_le_half : Real.sqrt (u k) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : 2 / (r : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hr0 (by norm_num)]; linarith only [hr_ge]
      linarith only [hu_hi k, this]
    constructor
    · rw [hφ_eq k]
      have hlo : Real.sqrt (u k) ≤ Real.arcsin (Real.sqrt (u k)) := by
        have h := Real.sin_le (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg (u k)))
        rwa [Real.sin_arcsin (by linarith only [Real.sqrt_nonneg (u k)])
          (by linarith only [hsu_le_half])] at h
      linarith only [hlo, hsu_lo, h2rt]
    · rw [hφ_eq k]
      have hhi := l1_arcsin_upper (Real.sqrt_nonneg (u k)) hsu_le_half
      have hcube : Real.sqrt (u k) + Real.sqrt (u k) ^ 3 = Real.sqrt (u k) * (1 + u k) := by
        have hsq := Real.sq_sqrt (hu_pos k).le
        linear_combination Real.sqrt (u k) * hsq
      have h1u : 1 + u k ≤ 1 + 2 / (r : ℝ) := by linarith only [hu_hi k]
      have hprod : (1 + (r : ℝ) / (n : ℝ)) * (1 + u k) ≤ 1 + 3 * base := by
        have h1 : (1 + (r : ℝ) / (n : ℝ)) * (1 + u k) ≤
            (1 + (r : ℝ) / (n : ℝ)) * (1 + 2 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left h1u (by positivity)
        have h2 : (r : ℝ) / (n : ℝ) * (2 / (r : ℝ)) ≤ 1 / (r : ℝ) := by
          have : (r : ℝ) / (n : ℝ) * (2 / (r : ℝ)) = 2 / (n : ℝ) := by
            field_simp [hr0.ne', hn0.ne']
          have h3 : 2 / (n : ℝ) ≤ 1 / (r : ℝ) := by
            rw [div_le_div_iff₀ hn0 hr0]; linarith only [hn_ge, hr_ge]
          linarith only [this, h3]
        have hrn_nn : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) := by positivity
        dsimp only [base]
        linarith only [h1, h2, hrn_nn,
          show (1 + (r : ℝ) / (n : ℝ)) * (1 + 2 / (r : ℝ)) =
            1 + (r : ℝ) / (n : ℝ) + 2 * (1 / (r : ℝ)) + (r : ℝ) / (n : ℝ) * (2 / (r : ℝ)) by ring]
      have h1u_nn : 0 ≤ 1 + u k := by linarith only [hu_pos k]
      have hmul := mul_le_mul hsu_hi (le_refl (1 + u k)) h1u_nn (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg (c / (2 * (r : ℝ))))
      have hassoc : Real.sqrt (c / (2 * (r : ℝ))) * (1 + (r : ℝ) / (n : ℝ)) * (1 + u k) =
          Real.sqrt (c / (2 * (r : ℝ))) * ((1 + (r : ℝ) / (n : ℝ)) * (1 + u k)) := by ring
      have h2eq : 2 * (Real.sqrt (c / (2 * (r : ℝ))) * (1 + 3 * base)) =
          Real.sqrt (2 * c / (r : ℝ)) * (1 + 3 * base) := by
        rw [← h2rt]; ring
      linarith only [hhi, hcube, hmul, hmul2, hassoc, h2eq]
  -- Bounds on t₁ = l1T1Odd r
  set t₁ := l1T1Odd r
  have ht1_bounds : (Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) - 1 < (t₁ : ℝ) ∧
      (t₁ : ℝ) ≤ (Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) + 1 := l1T1Odd_bounds r
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsr2_cancel : Real.sqrt (2 * (r : ℝ)) * Real.sqrt (2 / (r : ℝ)) = 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * (r : ℝ) * (2 / (r : ℝ)) = 2 ^ 2 by field_simp [hr0.ne'],
      Real.sqrt_sq two_pos.le]
  have hs2r_le : Real.sqrt (2 / (r : ℝ)) ≤ 1 / 100 := by
    rw [Real.sqrt_le_left (by norm_num), show (1 / 100 : ℝ) ^ 2 = 1 / 10000 by norm_num,
      div_le_div_iff₀ hr0 (by norm_num)]
    linarith only [hr_ge]
  -- k = 0: |α 0 - π| ≤ √(2/r) + 10 * base and 1 + cos(α 0) ≤ 3 * base
  have hα0_err : |α 0 - Real.pi| ≤ Real.sqrt (2 / (r : ℝ)) + 10 * base := by
    have hb := hφ_bounds 0
    simp only [Fin.val_zero, Nat.zero_add, Nat.cast_one, mul_one] at hb
    have ht1_nn : (0 : ℝ) ≤ (t₁ : ℝ) := Nat.cast_nonneg t₁
    have hlo : Real.pi - Real.sqrt (2 / (r : ℝ)) ≤ α 0 := by
      have h1 := mul_le_mul ht1_bounds.1.le hb.1 (Real.sqrt_nonneg _) ht1_nn
      have h2 : ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) - 1) * Real.sqrt (2 / (r : ℝ)) =
          Real.pi - Real.sqrt (2 / (r : ℝ)) := by linear_combination (Real.pi / 2) * hsr2_cancel
      change _ ≤ (t₁ : ℝ) * Real.arccos (lam 0)
      linarith only [h1, h2]
    have hhi : α 0 ≤ Real.pi + Real.sqrt (2 / (r : ℝ)) + 10 * base := by
      have h1 := mul_le_mul ht1_bounds.2 hb.2 (Real.arccos_nonneg _) (by positivity)
      have h2 : ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) + 1) *
          (Real.sqrt (2 / (r : ℝ)) * (1 + 3 * base)) =
          (Real.pi + Real.sqrt (2 / (r : ℝ))) * (1 + 3 * base) := by
        linear_combination (Real.pi / 2) * (1 + 3 * base) * hsr2_cancel
      change (t₁ : ℝ) * Real.arccos (lam 0) ≤ _
      nlinarith only [h1, h2, hpi_hi, hs2r_le, hbase_pos]
    rw [abs_le]; constructor <;> linarith only [hlo, hhi, hbase_pos]
  have h1p_cos0 : 1 + Real.cos (α 0) ≤ 3 * base := by
    rw [show 1 + Real.cos (α 0) = 1 - Real.cos (α 0 - Real.pi) by rw [Real.cos_sub_pi]; ring,
      one_sub_cos_eq_two_sin_sq]
    have hsin : Real.sin ((α 0 - Real.pi) / 2) ^ 2 ≤ ((α 0 - Real.pi) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((α 0 - Real.pi) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hsq1 : (α 0 - Real.pi) ^ 2 ≤ (Real.sqrt (2 / (r : ℝ)) + 10 * base) ^ 2 := by
      rw [← sq_abs (α 0 - Real.pi)]
      exact pow_le_pow_left₀ (abs_nonneg _) hα0_err 2
    have hsq2 : (Real.sqrt (2 / (r : ℝ)) + 10 * base) ^ 2 ≤
        2 * (Real.sqrt (2 / (r : ℝ)) ^ 2 + (10 * base) ^ 2) := by
      nlinarith only [sq_nonneg (Real.sqrt (2 / (r : ℝ)) - 10 * base)]
    rw [Real.sq_sqrt (by positivity)] at hsq2
    have h100 : 100 * base ^ 2 ≤ base := by nlinarith only [hbase_lt, hbase_pos]
    nlinarith only [hsin, hsq1, hsq2, h1r_le, h100,
      show 2 / (r : ℝ) = 2 * (1 / (r : ℝ)) by ring,
      show 2 * ((α 0 - Real.pi) / 2) ^ 2 = (α 0 - Real.pi) ^ 2 / 2 by ring]
  -- k = 1: α 1 ∈ [π, 3π/2] ⇒ cos (α 1) ≤ 0
  have hcos1_nonpos : Real.cos (α 1) ≤ 0 := by
    have hb := hφ_bounds 1
    simp only [Fin.val_one] at hb
    have hrt2 : Real.sqrt (2 * ((1 + 1 : ℕ) : ℝ) / (r : ℝ)) =
        Real.sqrt 2 * Real.sqrt (2 / (r : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
    rw [hrt2] at hb
    have hs2_lo : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2_hi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlo : Real.pi ≤ α 1 := by
      have h1 := mul_le_mul ht1_bounds.1.le hb.1 (by positivity) (Nat.cast_nonneg t₁)
      have h2 : ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) - 1) *
          (Real.sqrt 2 * Real.sqrt (2 / (r : ℝ))) =
          Real.sqrt 2 * (Real.pi - Real.sqrt (2 / (r : ℝ))) := by
        linear_combination (Real.pi / 2) * Real.sqrt 2 * hsr2_cancel
      change _ ≤ (t₁ : ℝ) * Real.arccos (lam 1)
      nlinarith only [h1, h2, hs2_lo, hpi_lo, hpi_hi, hs2r_le]
    have hhi : α 1 ≤ 3 * Real.pi / 2 := by
      have h1 := mul_le_mul ht1_bounds.2 hb.2 (Real.arccos_nonneg _) (by positivity)
      have h2 : ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) + 1) *
          (Real.sqrt 2 * Real.sqrt (2 / (r : ℝ)) * (1 + 3 * base)) =
          (Real.sqrt 2 * (Real.pi + Real.sqrt (2 / (r : ℝ)))) * (1 + 3 * base) := by
        linear_combination (Real.pi / 2) * Real.sqrt 2 * (1 + 3 * base) * hsr2_cancel
      have hmid : Real.sqrt 2 * (Real.pi + Real.sqrt (2 / (r : ℝ))) ≤ 4.5 := by
        nlinarith only [hs2_hi, hpi_hi, hs2r_le, Real.sqrt_nonneg (2 : ℝ)]
      change (t₁ : ℝ) * Real.arccos (lam 1) ≤ _
      nlinarith only [h1, h2, hmid, hpi_lo, hbase_lt, hbase_pos]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith only [hlo, Real.pi_pos])
      (by linarith only [hhi])
  -- k = 2: α 2 ∈ [π, 7π/4] ⇒ cos (α 2) ≤ cos(π/4) = √2/2 ≤ 4/5
  have hcos2_le : Real.cos (α 2) ≤ 4 / 5 := by
    have hb := hφ_bounds 2
    simp only [Fin.val_two] at hb
    have hrt3 : Real.sqrt (2 * ((2 + 1 : ℕ) : ℝ) / (r : ℝ)) =
        Real.sqrt 3 * Real.sqrt (2 / (r : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
    rw [hrt3] at hb
    have hs3_lo : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs3_hi : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlo : Real.pi ≤ α 2 := by
      have h1 := mul_le_mul ht1_bounds.1.le hb.1 (by positivity) (Nat.cast_nonneg t₁)
      have h2 : ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) - 1) *
          (Real.sqrt 3 * Real.sqrt (2 / (r : ℝ))) =
          Real.sqrt 3 * (Real.pi - Real.sqrt (2 / (r : ℝ))) := by
        linear_combination (Real.pi / 2) * Real.sqrt 3 * hsr2_cancel
      change _ ≤ (t₁ : ℝ) * Real.arccos (lam 2)
      nlinarith only [h1, h2, hs3_lo, hpi_lo, hpi_hi, hs2r_le]
    have hhi : α 2 ≤ 7 * Real.pi / 4 := by
      have h1 := mul_le_mul ht1_bounds.2 hb.2 (Real.arccos_nonneg _) (by positivity)
      have h2 : ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) + 1) *
          (Real.sqrt 3 * Real.sqrt (2 / (r : ℝ)) * (1 + 3 * base)) =
          (Real.sqrt 3 * (Real.pi + Real.sqrt (2 / (r : ℝ)))) * (1 + 3 * base) := by
        linear_combination (Real.pi / 2) * Real.sqrt 3 * (1 + 3 * base) * hsr2_cancel
      have hmid : Real.sqrt 3 * (Real.pi + Real.sqrt (2 / (r : ℝ))) ≤ 5.46 := by
        nlinarith only [hs3_hi, hpi_hi, hs2r_le, Real.sqrt_nonneg (3 : ℝ)]
      change (t₁ : ℝ) * Real.arccos (lam 2) ≤ _
      nlinarith only [h1, h2, hmid, hpi_lo, hbase_lt, hbase_pos]
    have heq : Real.cos (α 2) = Real.cos (2 * Real.pi - α 2) := by
      rw [Real.cos_two_pi_sub]
    rw [heq]
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 4) (y := 2 * Real.pi - α 2)
      (by linarith only [Real.pi_pos]) (by linarith only [hlo]) (by linarith only [hhi])
    have hcos_pi4 : Real.cos (Real.pi / 4) ≤ 4 / 5 := by
      rw [Real.cos_pi_div_four]
      have hs2_hi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith only [hs2_hi]
    linarith only [hmono, hcos_pi4]
  have hgap : ∀ k : Fin 3, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k) := fun k ↦ by
    fin_cases k
    · change 1 / 5 ≤ 1 - Real.cos (α 0); linarith only [h1p_cos0, hbase_lt]
    · change 1 / 5 ≤ 1 - Real.cos (α 1); linarith only [hcos1_nonpos]
    · change 1 / 5 ≤ 1 - Real.cos (α 2); linarith only [hcos2_le]
  have h1p_lam : ∀ k : Fin 3, (3 : ℝ) / 2 ≤ 1 + lam k := fun k ↦ by
    have h1 : lam k = 1 - 2 * u k := by simp only [u]; ring
    have h2 : 2 * u k ≤ 1 / 2 := by
      have : 2 / (r : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hr0 (by norm_num)]; linarith only [hr_ge]
      linarith only [hu_hi k, this]
    linarith only [h1, h2]
  exact ⟨hlam_lt, h1p_lam, hgap, h1p_cos0, hcos1_nonpos, hcos2_le⟩

private theorem l1_quantitative_bounds {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n)
    (hbig : 1 / (r : ℝ) + (r : ℝ) / (n : ℝ) < 1 / 20000) :
    let base : ℝ := 1 / (r : ℝ) + (r : ℝ) / (n : ℝ)
    let δ : ℝ := 30 * base
    let lam : Fin 3 → ℝ := fun k ↦ l1Lam (n : ℝ) (r : ℝ) k.succ
    let α : Fin 3 → ℝ := fun k ↦ (l1T1Odd r : ℝ) * Real.arccos (lam k)
    let A31_sq : ℝ := (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) / ((r : ℝ) * ((n : ℝ) - r))
    let w : Fin 3 → ℝ := fun k ↦
      2 * A31_sq * (l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) k.succ 1 ^ 2 /
        l1HahnN (n : ℝ) (r : ℝ) k.succ) / (1 + lam k)
    0 < l1Eps n r ∧ 0 < δ ∧ δ ≤ 1 / 200 ∧ l1Eps n r ≤ δ ∧
    (∀ k : Fin 3, |lam k| < 1) ∧
    (∀ k : Fin 3, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k)) ∧
    ∑ k : Fin 3, w k * (1 + Real.cos (α k)) ≤ δ ∧
    |((l1T2 n r : ℝ) + 1 / 2) * (2 * Real.sqrt (l1Eps n r)) - Real.pi / 2| ≤
      4 * Real.sqrt (l1Eps n r) + 10 * δ := by
  intro base δ lam α A31_sq w
  obtain ⟨hlam_lt, h1p_lam, hgap, h1p_cos0, hcos1_nonpos, hcos2_le⟩ := l1_alpha_bounds hr hn hbig
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
  have hr_ge : (20000 : ℝ) < (r : ℝ) := by
    have h1 : 1 / (r : ℝ) < 1 / 20000 := by
      have : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) := by positivity
      linarith only [hbig, this]
    rwa [div_lt_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 20000), one_mul, one_mul] at h1
  have hn_ge : 20000 * (r : ℝ) < (n : ℝ) := by
    have h1 : (r : ℝ) / (n : ℝ) < 1 / 20000 := by
      have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
      linarith only [hbig, this]
    rwa [div_lt_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 20000), one_mul, mul_comm] at h1
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hn_ge, hr0]
  have hbase_lt : base < 1 / 20000 := hbig
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 200 := by dsimp only [δ]; linarith only [hbase_lt]
  have h1r_le : 1 / (r : ℝ) ≤ base := by
    have : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) := by positivity
    dsimp only [base]; linarith only [this]
  have hrn_le : (r : ℝ) / (n : ℝ) ≤ base := by
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    dsimp only [base]; linarith only [this]
  have hε_pos : 0 < l1Eps n r := l1Eps_pos hr hn
  have hε_le : l1Eps n r ≤ δ := by
    have h1 := l1Eps_le_four_mul hr (by
      have : 2 * (r : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge, hr0]
      exact_mod_cast this)
    dsimp only [δ]
    linarith only [h1, hrn_le, hbase_pos,
      show 4 * (r : ℝ) / (n : ℝ) = 4 * ((r : ℝ) / (n : ℝ)) by ring]
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  -- Weight sum bound: ∑ w_k (1 + cos α_k) ≤ δ = 30 * base
  have hA31_bounds : 0 ≤ A31_sq ∧ A31_sq ≤ 1 := by
    have hnn : 0 ≤ ((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2 := by nlinarith only [hr_ge, hn_ge]
    refine ⟨by dsimp only [A31_sq]; positivity, ?_⟩
    dsimp only [A31_sq]; rw [div_le_one (by positivity)]; nlinarith only [hr_ge, hn_ge]
  have hw_nn : ∀ k : Fin 3, 0 ≤ w k := fun k ↦ by
    have hpi1 : 0 < l1Pi (n : ℝ) (r : ℝ) 1 := by
      have : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hn_ge, hr_ge]
      rw [l1Pi_one]; positivity
    have hNk : 0 < l1HahnN (n : ℝ) (r : ℝ) k.succ := by
      have : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hr_ge]
      have : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hr_ge]
      have : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hn_ge, hr_ge]
      have : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hn_ge, hr_ge]
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn_ge, hr_ge]
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn_ge, hr_ge]
      have : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hn_ge, hr_ge]
      have : (0 : ℝ) < (n : ℝ) - 4 := by linarith only [hn_ge, hr_ge]
      fin_cases k
      · change 0 < l1HahnN (n : ℝ) (r : ℝ) 1; rw [l1HahnN_one]; positivity
      · change 0 < l1HahnN (n : ℝ) (r : ℝ) 2; rw [l1HahnN_two]; positivity
      · change 0 < l1HahnN (n : ℝ) (r : ℝ) 3; rw [l1HahnN_three]; positivity
    have h1l : 0 < 1 + lam k := by linarith only [h1p_lam k]
    have hA0 := hA31_bounds.1
    dsimp only [w]; positivity
  have hσ_sum : ∑ k : Fin 3, w k * (1 + Real.cos (α k)) ≤ δ := by
    rw [Fin.sum_univ_three]
    have hw0_le : w 0 ≤ 2 := by
      have hv1_le : l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 1 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 1 ≤ 1 := by
        have hNk : 0 < l1HahnN (n : ℝ) (r : ℝ) 1 := by
          have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn_ge, hr_ge]
          have : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hn_ge, hr_ge]
          rw [l1HahnN_one]; positivity
        rw [div_le_one hNk]
        have horth := l1Hahn_orth_norm (n : ℝ) (r : ℝ) 1 1
        simp only [↓reduceIte, Fin.sum_univ_four] at horth
        have hpi0 : 0 ≤ l1Pi (n : ℝ) (r : ℝ) 0 := by
          have : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hn_ge, hr_ge]
          have : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hn_ge, hr_ge]
          rw [l1Pi_zero]; positivity
        have hpi2 : 0 ≤ l1Pi (n : ℝ) (r : ℝ) 2 := by
          have : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hr_ge]
          rw [l1Pi_two]; positivity
        have hpi3 : 0 ≤ l1Pi (n : ℝ) (r : ℝ) 3 := by
          have : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hr_ge]
          have : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hr_ge]
          rw [l1Pi_three]; positivity
        nlinarith only [horth, hpi0, hpi2, hpi3,
          sq_nonneg (l1HahnP (n : ℝ) (r : ℝ) 1 0), sq_nonneg (l1HahnP (n : ℝ) (r : ℝ) 1 2),
          sq_nonneg (l1HahnP (n : ℝ) (r : ℝ) 1 3)]
      have hsucc0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      dsimp only [w]; rw [hsucc0]
      have h1 : 2 * A31_sq * (l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 1 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 1) ≤ 2 := by
        nlinarith only [hA31_bounds.1, hA31_bounds.2, hv1_le]
      rw [div_le_iff₀ (by linarith only [h1p_lam 0])]
      linarith only [h1, h1p_lam 0]
    have hw1_le : w 1 ≤ 12 * ((r : ℝ) / (n : ℝ)) := by
      have hden_pos : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4) := by
        have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn_ge, hr_ge]
        have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn_ge, hr_ge]
        have : (0 : ℝ) < (n : ℝ) - 4 := by linarith only [hn_ge, hr_ge]
        positivity
      have hcancel : l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 2 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 2 =
          ((r : ℝ) - 1) * (3 * (r : ℝ) - 2 * (n : ℝ) + 2) ^ 2 /
            (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) := by
        have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith only [hr_ge]
        have hnr1 : (n : ℝ) - r - 1 ≠ 0 := by linarith only [hn_ge, hr_ge]
        rw [l1Pi_one, l1HahnP_two_one, l1HahnN_two]
        field_simp [hr0.ne', hr1, hnr.ne', hnr1, hden_pos.ne']; ring
      have hv2_le : l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 2 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 2 ≤ 8 * ((r : ℝ) / (n : ℝ)) := by
        rw [hcancel, show 8 * ((r : ℝ) / (n : ℝ)) = 8 * (r : ℝ) / (n : ℝ) by ring,
          div_le_div_iff₀ hden_pos hn0]
        have hsq : (3 * (r : ℝ) - 2 * (n : ℝ) + 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
          nlinarith only [hn_ge, hr_ge]
        have hr1_le : (r : ℝ) - 1 ≤ (r : ℝ) := by linarith
        have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith only [hr_ge]
        have hmul1 : ((r : ℝ) - 1) * (3 * (r : ℝ) - 2 * (n : ℝ) + 2) ^ 2 ≤
            (r : ℝ) * (4 * (n : ℝ) ^ 2) :=
          mul_le_mul hr1_le hsq (sq_nonneg _) hr0.le
        have hnum : ((r : ℝ) - 1) * (3 * (r : ℝ) - 2 * (n : ℝ) + 2) ^ 2 * (n : ℝ) ≤
            4 * (r : ℝ) * (n : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right hmul1 hn0.le
          linarith only [this, show (r : ℝ) * (4 * (n : ℝ) ^ 2) * (n : ℝ) =
            4 * (r : ℝ) * (n : ℝ) ^ 3 by ring]
        have hden : (n : ℝ) ^ 3 / 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4) := by
          have hn100 : (100 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge, hr_ge]
          nlinarith only [hn100, sq_nonneg (n : ℝ)]
        have hstep := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 8 * (r : ℝ))
        linarith only [hnum, hstep,
          show 8 * (r : ℝ) * ((n : ℝ) ^ 3 / 2) = 4 * (r : ℝ) * (n : ℝ) ^ 3 by ring]
      have hsucc1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      dsimp only [w]; rw [hsucc1]
      have h1 : 2 * A31_sq * (l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 2 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 2) ≤ 16 * ((r : ℝ) / (n : ℝ)) := by
        have hnn : 0 ≤ l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 2 1 ^ 2 /
            l1HahnN (n : ℝ) (r : ℝ) 2 := by
          rw [hcancel]; have : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith only [hr_ge]
          positivity
        nlinarith only [hA31_bounds.1, hA31_bounds.2, hv2_le, hnn]
      rw [div_le_iff₀ (by linarith only [h1p_lam 1])]
      nlinarith only [h1, h1p_lam 1, (by positivity : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ))]
    have hw2_le : w 2 ≤ 4 * ((r : ℝ) / (n : ℝ)) := by
      have hden_pos : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
        have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn_ge, hr_ge]
        have : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hn_ge, hr_ge]
        have : (0 : ℝ) < (n : ℝ) - 4 := by linarith only [hn_ge, hr_ge]
        positivity
      have hcancel : l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 3 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 3 =
          3 * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((n : ℝ) - r - 2) /
            (((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4)) := by
        have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith only [hr_ge]
        have hr2 : (r : ℝ) - 2 ≠ 0 := by linarith only [hr_ge]
        have hnr1 : (n : ℝ) - r - 1 ≠ 0 := by linarith only [hn_ge, hr_ge]
        have hnr2 : (n : ℝ) - r - 2 ≠ 0 := by linarith only [hn_ge, hr_ge]
        rw [l1Pi_one, l1HahnP_three_one, l1HahnN_three]
        field_simp [hr0.ne', hr1, hr2, hnr.ne', hnr1, hnr2, hden_pos.ne']
      have hv3_le : l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 3 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 3 ≤ 3 * ((r : ℝ) / (n : ℝ)) := by
        rw [hcancel, show 3 * ((r : ℝ) / (n : ℝ)) = 3 * (r : ℝ) / (n : ℝ) by ring,
          div_le_div_iff₀ hden_pos hn0]
        have hr12 : ((r : ℝ) - 1) * ((r : ℝ) - 2) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_ge]
        have hnr_le : (n : ℝ) - r - 2 ≤ (n : ℝ) := by linarith only [hr_ge]
        have hnn1 : 0 ≤ (n : ℝ) - r - 2 := by linarith only [hn_ge, hr_ge]
        have hmul1 : 3 * (((r : ℝ) - 1) * ((r : ℝ) - 2)) * ((n : ℝ) - r - 2) ≤
            3 * (r : ℝ) ^ 2 * (n : ℝ) := by
          have := mul_le_mul hr12 hnr_le hnn1 (sq_nonneg (r : ℝ))
          linarith only [this]
        have hnum : 3 * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((n : ℝ) - r - 2) * (n : ℝ) ≤
            3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hmul1 hn0.le
          linarith only [this,
            show 3 * (((r : ℝ) - 1) * ((r : ℝ) - 2)) * ((n : ℝ) - r - 2) * (n : ℝ) =
              3 * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((n : ℝ) - r - 2) * (n : ℝ) by ring,
            show 3 * (r : ℝ) ^ 2 * (n : ℝ) * (n : ℝ) = 3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
        have hr2_le : 3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (r : ℝ) * (n : ℝ) ^ 3 := by
          have h1 : 3 * (r : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge, hr_ge]
          have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (r : ℝ) * (n : ℝ) ^ 2)
          linarith only [this,
            show 3 * (r : ℝ) * ((r : ℝ) * (n : ℝ) ^ 2) = 3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring,
            show (n : ℝ) * ((r : ℝ) * (n : ℝ) ^ 2) = (r : ℝ) * (n : ℝ) ^ 3 by ring]
        have hden : (n : ℝ) ^ 3 / 2 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
          have hn100 : (100 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge, hr_ge]
          nlinarith only [hn100, sq_nonneg (n : ℝ)]
        have hstep := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 3 * (r : ℝ))
        have hmid : (r : ℝ) * (n : ℝ) ^ 3 ≤ 3 * (r : ℝ) * ((n : ℝ) ^ 3 / 2) := by
          have : (0 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ 3 := by positivity
          linarith only [this,
            show 3 * (r : ℝ) * ((n : ℝ) ^ 3 / 2) = 3 / 2 * ((r : ℝ) * (n : ℝ) ^ 3) by ring]
        linarith only [hnum, hr2_le, hmid, hstep]
      have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      dsimp only [w]; rw [hsucc2]
      have h1 : 2 * A31_sq * (l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 3 1 ^ 2 /
          l1HahnN (n : ℝ) (r : ℝ) 3) ≤ 6 * ((r : ℝ) / (n : ℝ)) := by
        have hnn : 0 ≤ l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) 3 1 ^ 2 /
            l1HahnN (n : ℝ) (r : ℝ) 3 := by
          rw [hcancel]
          have : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith only [hr_ge]
          have : (0 : ℝ) ≤ (r : ℝ) - 2 := by linarith only [hr_ge]
          have : (0 : ℝ) ≤ (n : ℝ) - r - 2 := by linarith only [hn_ge, hr_ge]
          positivity
        nlinarith only [hA31_bounds.1, hA31_bounds.2, hv3_le, hnn]
      rw [div_le_iff₀ (by linarith only [h1p_lam 2])]
      nlinarith only [h1, h1p_lam 2, (by positivity : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ))]
    have ht0 : w 0 * (1 + Real.cos (α 0)) ≤ 6 * base := by
      nlinarith only [hw_nn 0, hw0_le, h1p_cos0, Real.neg_one_le_cos (α 0)]
    have ht1 : w 1 * (1 + Real.cos (α 1)) ≤ 12 * ((r : ℝ) / (n : ℝ)) := by
      nlinarith only [hw_nn 1, hw1_le, hcos1_nonpos, Real.neg_one_le_cos (α 1)]
    have ht2 : w 2 * (1 + Real.cos (α 2)) ≤ 8 * ((r : ℝ) / (n : ℝ)) := by
      nlinarith only [hw_nn 2, hw2_le, Real.cos_le_one (α 2), Real.neg_one_le_cos (α 2)]
    dsimp only [δ]; linarith only [ht0, ht1, ht2, hrn_le, hbase_pos]
  -- Outer step rounding bound ht₂
  have ht2_hyp : |((l1T2 n r : ℝ) + 1 / 2) * (2 * Real.sqrt (l1Eps n r)) - Real.pi / 2| ≤
      4 * Real.sqrt (l1Eps n r) + 10 * δ := by
    set target : ℝ := (Real.pi / 4) * Real.sqrt ((n : ℝ) / (3 * (r : ℝ)))
    have hrnd : |(l1T2 n r : ℝ) - target| ≤ 1 / 2 := by
      have hnn : 0 ≤ target := by dsimp only [target]; positivity
      have hr_nn : (0 : ℤ) ≤ round target := by
        rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith only [hnn])
      have hcast : (l1T2 n r : ℝ) = (round target : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hr_nn
      rw [hcast, abs_sub_comm]; exact abs_sub_round target
    set ρ : ℝ := Real.sqrt (l1Eps n r / (3 * (r : ℝ) / (n : ℝ)))
    have hε_ratio_err : |l1Eps n r / (3 * (r : ℝ) / (n : ℝ)) - 1| ≤ 4 * base := by
      have hden_pos : 0 < (r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn_ge, hr_ge]
        have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn_ge, hr_ge]
        positivity
      have hrat : l1Eps n r / (3 * (r : ℝ) / (n : ℝ)) =
          ((n : ℝ) - r - 1) * (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) /
            ((r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) :=
        l1Eps_div_three_r_div_n (by omega) (by omega)
      rw [hrat, abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
        have h1 : (n : ℝ) * ((r : ℝ) * (n : ℝ)) * (1 - 4 * base) ≤
            ((n : ℝ) - r - 1) * (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) := by
          have hbase_eq : 4 * base * ((r : ℝ) * (n : ℝ) ^ 2) =
              4 * (n : ℝ) ^ 2 + 4 * (r : ℝ) ^ 2 * (n : ℝ) := by
            dsimp only [base]; field_simp [hr0.ne', hn0.ne']
          have hsub : ((n : ℝ) - r - 1) * (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) -
              (r : ℝ) * (n : ℝ) ^ 2 =
              -(2 * (r : ℝ) ^ 2 * (n : ℝ) + (n : ℝ) ^ 2) +
                ((r : ℝ) ^ 3 + 2 * (r : ℝ) ^ 2 - (r : ℝ) * (n : ℝ) +
                  5 * (n : ℝ) - 3 * (r : ℝ) - 4) := by ring
          have hrem : -(2 * (r : ℝ) ^ 2 * (n : ℝ) + 3 * (n : ℝ) ^ 2) ≤
              (r : ℝ) ^ 3 + 2 * (r : ℝ) ^ 2 - (r : ℝ) * (n : ℝ) +
                5 * (n : ℝ) - 3 * (r : ℝ) - 4 := by
            have hr3 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
            have hrn_le_n2 : (r : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge, hr_ge]
            have h3r : 3 * (r : ℝ) + 4 ≤ 5 * (n : ℝ) := by linarith only [hn_ge, hr_ge]
            have hr2n : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2 * (n : ℝ) := by positivity
            nlinarith only [hr3, hrn_le_n2, h3r, hr2n, sq_nonneg (r : ℝ), sq_nonneg (n : ℝ)]
          linarith only [hbase_eq, hsub, hrem,
            show (n : ℝ) * ((r : ℝ) * (n : ℝ)) * (1 - 4 * base) =
              (r : ℝ) * (n : ℝ) ^ 2 - 4 * base * ((r : ℝ) * (n : ℝ) ^ 2) by ring]
        have h2 : (r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (r : ℝ) * (n : ℝ) ^ 2 := by
          have : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge, hr_ge]
          have := mul_le_mul_of_nonneg_left this hr0.le
          linarith only [this,
            show (r : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) =
              (r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) by ring]
        nlinarith only [h1, h2, hbase_lt, hbase_pos]
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]
        have hnum : ((n : ℝ) - r - 1) * (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) ≤
            (r : ℝ) * (n : ℝ) ^ 2 := by
          have h1 : (n : ℝ) - r - 1 ≤ (n : ℝ) := by linarith only [hr0]
          have h2 : ((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2 ≤ (r : ℝ) * (n : ℝ) := by
            nlinarith only [hr_ge, hn_ge]
          have hnn1 : 0 ≤ (n : ℝ) - r - 1 := by linarith only [hn_ge, hr_ge]
          have hnn2 : 0 ≤ ((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2 := by nlinarith only [hn_ge, hr_ge]
          have := mul_le_mul h1 h2 hnn2 hn0.le
          linarith only [this, show (n : ℝ) * ((r : ℝ) * (n : ℝ)) = (r : ℝ) * (n : ℝ) ^ 2 by ring]
        have hbase_ge : 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤
            4 * base * ((r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
          have : 1 ≤ base * (r : ℝ) := by
            have := mul_le_mul_of_nonneg_right h1r_le hr0.le
            rwa [one_div_mul_cancel hr0.ne'] at this
          have hnn : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith only [hn_ge, hr_ge]
          have := mul_le_mul_of_nonneg_right this
            (by positivity : 0 ≤ 4 * (((n : ℝ) - 1) * ((n : ℝ) - 2)))
          linarith only [this,
            show base * (r : ℝ) * (4 * (((n : ℝ) - 1) * ((n : ℝ) - 2))) =
              4 * base * ((r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) by ring]
        have hsub : (r : ℝ) * (n : ℝ) ^ 2 - (r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤
            4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          have hdiff : (r : ℝ) * (n : ℝ) ^ 2 - (r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) =
              (r : ℝ) * (3 * (n : ℝ) - 2) := by ring
          have hle : (r : ℝ) * (3 * (n : ℝ) - 2) ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
            nlinarith only [hn_ge, hr_ge]
          linarith only [hdiff, hle]
        linarith only [hnum, hbase_ge, hsub]
    have hρ_err : |ρ - 1| ≤ 4 * base := by
      have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
      have hρ1_pos : 0 < ρ + 1 := by linarith only [hρ_nn]
      have hfac : |ρ ^ 2 - 1| = |ρ - 1| * (ρ + 1) := by
        rw [show ρ ^ 2 - 1 = (ρ - 1) * (ρ + 1) by ring, abs_mul, abs_of_pos hρ1_pos]
      rw [show ρ ^ 2 = l1Eps n r / (3 * (r : ℝ) / (n : ℝ)) from
        Real.sq_sqrt (by positivity)] at hfac
      nlinarith only [hε_ratio_err, hfac, hρ_nn, abs_nonneg (ρ - 1)]
    have hprod : target * (2 * Real.sqrt (l1Eps n r)) = (Real.pi / 2) * ρ := by
      dsimp only [target, ρ]
      have h1 : Real.sqrt ((n : ℝ) / (3 * (r : ℝ))) * Real.sqrt (l1Eps n r) =
          Real.sqrt (l1Eps n r / (3 * (r : ℝ) / (n : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hr0.ne', hn0.ne']
      linear_combination (Real.pi / 2) * h1
    have hsplit : ((l1T2 n r : ℝ) + 1 / 2) * (2 * Real.sqrt (l1Eps n r)) - Real.pi / 2 =
        ((l1T2 n r : ℝ) - target) * (2 * Real.sqrt (l1Eps n r)) +
        Real.sqrt (l1Eps n r) + (Real.pi / 2) * (ρ - 1) := by
      linear_combination hprod
    rw [hsplit]
    have htri1 := abs_add_le (((l1T2 n r : ℝ) - target) * (2 * Real.sqrt (l1Eps n r)) +
      Real.sqrt (l1Eps n r)) ((Real.pi / 2) * (ρ - 1))
    have htri2 := abs_add_le (((l1T2 n r : ℝ) - target) * (2 * Real.sqrt (l1Eps n r)))
      (Real.sqrt (l1Eps n r))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (l1Eps n r)),
      abs_of_nonneg (Real.sqrt_nonneg _)] at htri2
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)] at htri1
    have hmul1 := mul_le_mul_of_nonneg_right hrnd (by positivity : 0 ≤ 2 * Real.sqrt (l1Eps n r))
    have hmul2 := mul_le_mul_of_nonneg_left hρ_err (by positivity : 0 ≤ Real.pi / 2)
    dsimp only [δ]
    nlinarith only [htri1, htri2, hmul1, hmul2, hpi_hi, hbase_pos, Real.sqrt_nonneg (l1Eps n r)]
  exact ⟨hε_pos, hδ0, hδ_le, hε_le, hlam_lt, hgap, hσ_sum, ht2_hyp⟩

/-- **Repaired Lemma 6 (`lem:layer_1_success`, `main.tex:837-869`, odd `t₁`)**:
Setting the odd inner step count `t₁ = l1T1Odd r = 2 ⌊(π / 4) √(2 r)⌋ + 1` and
`t₂ = l1T2 n r = ⌊(π / 4) √(n / (3 r))⌉`, the Layer-1 Johnson edge-walk `W = l1Walk n r` with
check `C₁ = l1Check` achieves success amplitude `p = |⟨t | (W^{t₁} C₁)^{t₂} | ψ₀⟩|` satisfying
`1 - 20000 * (1 / r + r / n) ≤ p` for all `4 ≤ r` and `r + 4 ≤ n`. -/
theorem layer1_success_amplitude_odd_t1 {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    1 - 20000 * (1 / (r : ℝ) + (r : ℝ) / (n : ℝ)) ≤
      ‖⟪l1Target,
        (l1Check.trans (iterLinearIsometryEquiv (l1Walk n r) (l1T1Odd r)))^[l1T2 n r]
          (l1Init n r)⟫_ℂ‖ := by
  set base : ℝ := 1 / (r : ℝ) + (r : ℝ) / (n : ℝ)
  by_cases hbig : 1 / 20000 ≤ base
  · exact le_trans (by dsimp only [base] at hbig ⊢; linarith only [hbig]) (norm_nonneg _)
  push Not at hbig
  obtain ⟨hε_pos, hδ0, hδ_le, hε_le, hlam_lt, hgap, hσ_sum, ht2_hyp⟩ :=
    l1_quantitative_bounds hr hn hbig
  have hE := l1EigA_properties hr hn
  have hA := l1ColA_orthonormal hr hn
  set W := l1Walk n r
  set t₁ := l1T1Odd r
  set t₂ := l1T2 n r
  set R := iterLinearIsometryEquiv W t₁
  rw [show l1Check = (negEquiv _).trans (phaseShift (ℂ ∙ l1Target) Real.pi) from rfl,
    norm_inner_iterate_neg_left]
  set lam : Fin 3 → ℝ := fun k ↦ l1Lam (n : ℝ) (r : ℝ) k.succ
  set a : Fin 3 → EuclideanSpace ℂ (Fin 10) := fun k ↦ l1EigA n r k.succ
  set s : Fin 3 → ℝ := fun k ↦ Real.sqrt (1 - lam k ^ 2)
  set bp : Fin 3 → EuclideanSpace ℂ (Fin 10) := fun k ↦
    ((s k : ℂ)⁻¹) • (l1Swap (a k) - (lam k : ℂ) • a k)
  set φ : Fin 3 → ℝ := fun k ↦ Real.arccos (lam k)
  have hrot : ∀ k : Fin 3,
      ‖bp k‖ = 1 ∧ ⟪a k, bp k⟫_ℂ = 0 ∧ bp k ∈ (l1SubA n r)ᗮ ∧
      W (a k) = (Real.cos (φ k) : ℂ) • a k + (Real.sin (φ k) : ℂ) • bp k ∧
      W (bp k) = ((-Real.sin (φ k) : ℝ) : ℂ) • a k + (Real.cos (φ k) : ℂ) • bp k := fun k ↦
    swapProj_rotation_block (l1SubA n r) l1Swap l1Swap_invol (hE.1 k.succ) (hE.2.1 k.succ)
      (hE.2.2.2 k.succ) (hlam_lt k)
  set uP : Fin 3 → EuclideanSpace ℂ (Fin 10) := fun k ↦ rotEigPlus (a k) (bp k)
  set uM : Fin 3 → EuclideanSpace ℂ (Fin 10) := fun k ↦ rotEigMinus (a k) (bp k)
  have heig : ∀ k : Fin 3,
      ‖uP k‖ = 1 ∧ ‖uM k‖ = 1 ∧ ⟪uP k, uM k⟫_ℂ = 0 ∧
      W (uP k) = Complex.exp (Complex.I * (φ k : ℂ)) • uP k ∧
      W (uM k) = Complex.exp (Complex.I * ((-φ k : ℝ) : ℂ)) • uM k := fun k ↦
    rotation_block_eigenvectors W (hE.2.1 k.succ) (hrot k).1 (hrot k).2.1 (φ k)
      (hrot k).2.2.2.1 (hrot k).2.2.2.2
  have hiter_eig : ∀ (v : EuclideanSpace ℂ (Fin 10)) (θ : ℝ),
      W v = Complex.exp (Complex.I * (θ : ℂ)) • v →
      R v = Complex.exp (Complex.I * (((t₁ : ℝ) * θ : ℝ) : ℂ)) • v := fun v θ hv ↦ by
    rw [iterLinearIsometryEquiv_apply]
    induction t₁ with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hv, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hRψ : R (l1Init n r) = l1Init n r := by
    rw [iterLinearIsometryEquiv_apply]
    induction t₁ with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, l1Walk_init hr hn]
  set α : Fin 3 → ℝ := fun k ↦ (t₁ : ℝ) * φ k
  have hRuP : ∀ k, R (uP k) = Complex.exp (Complex.I * (α k : ℂ)) • uP k :=
    fun k ↦ hiter_eig (uP k) (φ k) (heig k).2.2.2.1
  have hRuM : ∀ k, R (uM k) = Complex.exp (Complex.I * ((-α k : ℝ) : ℂ)) • uM k := fun k ↦ by
    simpa only [mul_neg, α] using hiter_eig (uM k) (-φ k) (heig k).2.2.2.2
  -- Cross-block orthogonality
  have hψ_a : ∀ k : Fin 3, ⟪l1Init n r, a k⟫_ℂ = 0 := fun k ↦ by
    rw [← l1EigA_zero hr hn]; exact hE.2.2.1 0 k.succ (Fin.succ_ne_zero k).symm
  have hψ_bp : ∀ k : Fin 3, ⟪l1Init n r, bp k⟫_ℂ = 0 := fun k ↦
    (Submodule.mem_orthogonal _ _).mp (hrot k).2.2.1 _ (l1Init_mem_subA hr hn)
  have ha_bp : ∀ j k : Fin 3, ⟪a j, bp k⟫_ℂ = 0 := fun j k ↦
    (Submodule.mem_orthogonal _ _).mp (hrot k).2.2.1 _ (hE.1 j.succ)
  have hbp_a : ∀ j k : Fin 3, ⟪bp j, a k⟫_ℂ = 0 := fun j k ↦ by
    rw [← inner_conj_symm, ha_bp k j, map_zero]
  have ha_orth : ∀ j k : Fin 3, j ≠ k → ⟪a j, a k⟫_ℂ = 0 := fun j k hjk ↦
    hE.2.2.1 j.succ k.succ (fun h ↦ hjk (Fin.succ_inj.mp h))
  have hbp_orth : ∀ j k : Fin 3, j ≠ k → ⟪bp j, bp k⟫_ℂ = 0 := fun j k hjk ↦ by
    have hSa_a : ∀ i m : Fin 3, i ≠ m → ⟪l1Swap (a i), a m⟫_ℂ = 0 := fun i m him ↦ by
      have h1 : ⟪a m, l1Swap (a i) - (l1SubA n r).starProjection (l1Swap (a i))⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal (l1Swap (a i))) _ (hE.1 m.succ)
      rw [inner_sub_right, hE.2.2.2 i.succ, inner_smul_right, ha_orth m i him.symm, mul_zero,
        sub_zero] at h1
      rw [← inner_conj_symm, h1, map_zero]
    have ha_Sa : ∀ i m : Fin 3, i ≠ m → ⟪a i, l1Swap (a m)⟫_ℂ = 0 := fun i m him ↦ by
      rw [← inner_conj_symm, hSa_a m i him.symm, map_zero]
    have hSa_Sa : ⟪l1Swap (a j), l1Swap (a k)⟫_ℂ = 0 := by
      rw [LinearIsometryEquiv.inner_map_map]; exact ha_orth j k hjk
    simp only [bp, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hSa_Sa, hSa_a j k hjk, ha_Sa j k hjk, ha_orth j k hjk, mul_zero, sub_self]
  have hψ_uP : ∀ k, ⟪l1Init n r, uP k⟫_ℂ = 0 := fun k ↦ by
    simp only [uP, inner_rotEigPlus_right, hψ_a k, hψ_bp k, mul_zero, sub_self]
  have hψ_uM : ∀ k, ⟪l1Init n r, uM k⟫_ℂ = 0 := fun k ↦ by
    simp only [uM, inner_rotEigMinus_right, hψ_a k, hψ_bp k, mul_zero, add_zero]
  have huP_uP : ∀ j k, j ≠ k → ⟪uP j, uP k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [uP, inner_rotEigPlus_left, inner_rotEigPlus_right, ha_orth j k hjk, ha_bp j k,
      hbp_a j k, hbp_orth j k hjk, mul_zero, sub_self, add_zero]
  have huM_uM : ∀ j k, j ≠ k → ⟪uM j, uM k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [uM, inner_rotEigMinus_left, inner_rotEigMinus_right, ha_orth j k hjk, ha_bp j k,
      hbp_a j k, hbp_orth j k hjk, mul_zero, add_zero, sub_self]
  have huP_uM : ∀ j k, ⟪uP j, uM k⟫_ℂ = 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; exact (heig j).2.2.1
    · simp only [uP, uM, inner_rotEigPlus_left, inner_rotEigMinus_right, ha_orth j k hjk,
        ha_bp j k, hbp_a j k, hbp_orth j k hjk, mul_zero, add_zero]
  -- Overlaps of l1Target with a_k and bp_k, and residual (-1)-eigenvector vPi
  set A31_sq : ℝ := (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) / ((r : ℝ) * ((n : ℝ) - r))
  set q : Fin 3 → ℝ := fun k ↦
    Real.sqrt A31_sq * Real.sqrt (l1Pi (n : ℝ) (r : ℝ) 1 / l1HahnN (n : ℝ) (r : ℝ) k.succ) *
      l1HahnP (n : ℝ) (r : ℝ) k.succ 1
  set r_c : Fin 3 → ℝ := fun k ↦ ((1 - lam k) / s k) * q k
  set cP : Fin 3 → ℂ := fun k ↦ ((q k : ℂ) + Complex.I * (r_c k : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹
  set cM : Fin 3 → ℂ := fun k ↦ ((q k : ℂ) - Complex.I * (r_c k : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹
  set w : Fin 3 → ℝ := fun k ↦
    2 * A31_sq * (l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) k.succ 1 ^ 2 /
      l1HahnN (n : ℝ) (r : ℝ) k.succ) / (1 + lam k)
  have hinner_a_t : ∀ k : Fin 3, ⟪a k, l1Target⟫_ℂ = (q k : ℂ) := fun k ↦
    inner_l1EigA_l1Target n r k.succ
  have hinner_bp_t : ∀ k : Fin 3, ⟪bp k, l1Target⟫_ℂ = (r_c k : ℂ) := fun k ↦ by
    have hSa_t : ⟪l1Swap (a k), l1Target⟫_ℂ = (q k : ℂ) := by
      conv_lhs => rw [← l1Swap_target]
      rw [LinearIsometryEquiv.inner_map_map, hinner_a_t k]
    simp only [bp, inner_smul_left, inner_sub_left, hSa_t, hinner_a_t k, map_inv₀,
      Complex.conj_ofReal, r_c, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, div_eq_mul_inv, Complex.ofReal_inv]
    ring
  have hinner_ψ_t : ⟪l1Init n r, l1Target⟫_ℂ = (Real.sqrt (l1Eps n r) : ℂ) :=
    inner_l1Init_l1Target n r
  have hpair_eq : ∀ k : Fin 3,
      cP k • uP k + cM k • uM k = (q k : ℂ) • a k + (r_c k : ℂ) • bp k := fun k ↦ by
    have ha_s : a k = ((Real.sqrt 2 : ℂ)⁻¹) • uP k + ((Real.sqrt 2 : ℂ)⁻¹) • uM k :=
      self_eq_rotEig_sum (a k) (bp k)
    have hb_s : bp k = (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • uP k +
        (-(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) • uM k :=
      perp_eq_rotEig_sum (a k) (bp k)
    rw [show (q k : ℂ) • a k + (r_c k : ℂ) • bp k =
        (q k : ℂ) • (((Real.sqrt 2 : ℂ)⁻¹) • uP k + ((Real.sqrt 2 : ℂ)⁻¹) • uM k) +
        (r_c k : ℂ) • ((Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • uP k +
          (-(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) • uM k) by rw [← ha_s, ← hb_s]]
    simp only [smul_add, smul_smul, cP, cM]
    have hc1 : (q k : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ +
        (r_c k : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) =
        ((q k : ℂ) + Complex.I * (r_c k : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    have hc2 : (q k : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ +
        (r_c k : ℂ) * -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹) =
        ((q k : ℂ) - Complex.I * (r_c k : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    rw [← hc1, ← hc2, add_smul, add_smul]; abel
  set vPi : EuclideanSpace ℂ (Fin 10) :=
    l1Target - ((Real.sqrt (l1Eps n r) : ℂ) • l1Init n r + ∑ k : Fin 3, (cP k • uP k + cM k • uM k))
  have ht_decomp : l1Target = (Real.sqrt (l1Eps n r) : ℂ) • l1Init n r +
      ∑ k : Fin 3, (cP k • uP k + cM k • uM k) + vPi := by simp only [vPi]; abel
  have hψ_vPi : ⟪l1Init n r, vPi⟫_ℂ = 0 := by
    simp only [vPi, inner_sub_right, inner_add_right, inner_smul_right, inner_sum,
      hinner_ψ_t, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, l1Init_norm hr hn,
      Complex.ofReal_one, hψ_uP, hψ_uM, mul_zero, add_zero, Finset.sum_const_zero, one_pow,
      mul_one, sub_self]
  have ha_vPi : ∀ k : Fin 3, ⟪a k, vPi⟫_ℂ = 0 := fun k ↦ by
    simp only [vPi, hpair_eq, inner_sub_right, inner_add_right, inner_smul_right, inner_sum,
      hinner_a_t k, show ⟪a k, l1Init n r⟫_ℂ = 0 by rw [← inner_conj_symm, hψ_a k, map_zero],
      ha_bp, mul_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, hE.2.1 k.succ]; simp
    · intro j _ hjk; rw [ha_orth k j hjk.symm, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hbp_vPi : ∀ k : Fin 3, ⟪bp k, vPi⟫_ℂ = 0 := fun k ↦ by
    simp only [vPi, hpair_eq, inner_sub_right, inner_add_right, inner_smul_right, inner_sum,
      hinner_bp_t k, show ⟪bp k, l1Init n r⟫_ℂ = 0 by rw [← inner_conj_symm, hψ_bp k, map_zero],
      hbp_a, mul_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, (hrot k).1]; simp
    · intro j _ hjk; rw [hbp_orth k j hjk.symm, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have huP_vPi : ∀ k : Fin 3, ⟪uP k, vPi⟫_ℂ = 0 := fun k ↦ by
    simp only [uP, inner_rotEigPlus_left, ha_vPi k, hbp_vPi k, mul_zero, add_zero]
  have huM_vPi : ∀ k : Fin 3, ⟪uM k, vPi⟫_ℂ = 0 := fun k ↦ by
    simp only [uM, inner_rotEigMinus_left, ha_vPi k, hbp_vPi k, mul_zero, sub_self]
  have hvPi_orth : vPi ∈ (l1SubA n r)ᗮ := by
    have hspan : Submodule.span ℂ (Set.range (l1EigA n r)) = l1SubA n r := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hE.1 k)) ?_
      have horth_b : Orthonormal ℂ (l1EigA n r) := ⟨hE.2.1, fun {i j} hij ↦ hE.2.2.1 i j hij⟩
      have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range (l1EigA n r))) = 4 := by
        rw [finrank_span_eq_card horth_b.linearIndependent, Fintype.card_fin]
      have h2 : Module.finrank ℂ (l1SubA n r) ≤ 4 := by
        have hrange : LinearMap.range (Fintype.linearCombination ℂ (l1ColA n r)) = l1SubA n r := by
          rw [Fintype.range_linearCombination]; rfl
        rw [← hrange]
        calc Module.finrank ℂ (LinearMap.range (Fintype.linearCombination ℂ (l1ColA n r)))
            ≤ Module.finrank ℂ (Fin 4 → ℂ) := LinearMap.finrank_range_le _
          _ = 4 := by simp
      have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range (l1EigA n r))) ≤
          Module.finrank ℂ (l1SubA n r) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hE.1 k))
      omega
    rw [← hspan, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨k, rfl⟩
    refine Fin.cases ?_ (fun j ↦ ha_vPi j) k
    rw [l1EigA_zero hr hn]; exact hψ_vPi
  have hS_vPi : l1Swap vPi = vPi := by
    have hS_pair : ∀ k : Fin 3,
        l1Swap ((q k : ℂ) • a k + (r_c k : ℂ) • bp k) =
          (q k : ℂ) • a k + (r_c k : ℂ) • bp k := fun k ↦ by
      have hs_pos : 0 < s k := Real.sqrt_pos.mpr (by have := abs_lt.mp (hlam_lt k); nlinarith)
      have hs_sq : (s k : ℂ) ^ 2 = 1 - (lam k : ℂ) ^ 2 := by
        exact_mod_cast Real.sq_sqrt (by have := abs_lt.mp (hlam_lt k); nlinarith)
      have hs_ne : (s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hSa : l1Swap (a k) = (lam k : ℂ) • a k + (s k : ℂ) • bp k := by
        simp only [bp, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; abel
      have hSbp : l1Swap (bp k) = (s k : ℂ) • a k - (lam k : ℂ) • bp k := by
        conv_lhs => simp only [bp]
        simp only [map_smul, map_sub, l1Swap_invol]
        rw [hSa]; simp only [smul_add, smul_sub, smul_smul]
        have hc1 : (s k : ℂ)⁻¹ - (s k : ℂ)⁻¹ * ((lam k : ℂ) * (lam k : ℂ)) = (s k : ℂ) := by
          field_simp [hs_ne]; linear_combination -hs_sq
        have hc2 : (s k : ℂ)⁻¹ * ((lam k : ℂ) * (s k : ℂ)) = (lam k : ℂ) := by field_simp [hs_ne]
        have hrearr : (s k : ℂ)⁻¹ • a k - (((s k : ℂ)⁻¹ * ((lam k : ℂ) * (lam k : ℂ))) • a k +
            ((s k : ℂ)⁻¹ * ((lam k : ℂ) * (s k : ℂ))) • bp k) =
            ((s k : ℂ)⁻¹ - (s k : ℂ)⁻¹ * ((lam k : ℂ) * (lam k : ℂ))) • a k -
            ((s k : ℂ)⁻¹ * ((lam k : ℂ) * (s k : ℂ))) • bp k := by rw [sub_smul]; abel
        rw [hrearr, hc1, hc2]
      rw [map_add, map_smul, map_smul, hSa, hSbp]
      simp only [smul_add, smul_sub, smul_smul]
      have hrearr : ((q k : ℂ) * (lam k : ℂ)) • a k + ((q k : ℂ) * (s k : ℂ)) • bp k +
          (((r_c k : ℂ) * (s k : ℂ)) • a k - ((r_c k : ℂ) * (lam k : ℂ)) • bp k) =
          ((q k : ℂ) * (lam k : ℂ) + (r_c k : ℂ) * (s k : ℂ)) • a k +
          ((q k : ℂ) * (s k : ℂ) - (r_c k : ℂ) * (lam k : ℂ)) • bp k := by
        rw [add_smul, sub_smul]; abel
      rw [hrearr]
      congr 1
      · congr 1; simp only [r_c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_one]; field_simp [hs_ne]; ring
      · congr 1; simp only [r_c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_one]; field_simp [hs_ne]; linear_combination (q k : ℂ) * hs_sq
    simp only [vPi, hpair_eq, map_sub, map_add, map_smul, map_sum, l1Swap_target, l1Swap_init,
      hS_pair]
  have hWvPi : W vPi = -vPi := by
    rw [show W vPi = l1Walk n r vPi from rfl, l1Walk_apply,
      phaseShift_of_mem_orthogonal _ _ hvPi_orth, map_neg, hS_vPi]
  have hRvPi : R vPi = -vPi := by
    set m := Nat.floor ((Real.pi / 4) * Real.sqrt (2 * (r : ℝ)))
    have h2m : ∀ j : ℕ, W^[2 * j] vPi = vPi := by
      intro j; induction j with
      | zero => rfl
      | succ j ih =>
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, hWvPi, map_neg, hWvPi, neg_neg]
    rw [iterLinearIsometryEquiv_apply]
    change W^[2 * m + 1] vPi = -vPi
    rw [Function.iterate_succ_apply', h2m m, hWvPi]
  have hc_norm : ∀ k : Fin 3, ‖cP k‖ ^ 2 = w k / 2 ∧ ‖cM k‖ ^ 2 = w k / 2 := fun k ↦ by
    have hqr_sq : q k ^ 2 + r_c k ^ 2 = w k := by
      have hs_sq : s k ^ 2 = 1 - lam k ^ 2 :=
        Real.sq_sqrt (by have := abs_lt.mp (hlam_lt k); nlinarith)
      have hs_ne : s k ≠ 0 := (Real.sqrt_pos.mpr (by have := abs_lt.mp (hlam_lt k); nlinarith)).ne'
      have h1p : 1 + lam k ≠ 0 := by have := abs_lt.mp (hlam_lt k); linarith
      have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
      have hA_nn : 0 ≤ A31_sq := by
        have : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
        have : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
        have : (0 : ℝ) < ((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2 := by nlinarith only [hrR, hnR]
        dsimp only [A31_sq]; positivity
      have hpiN_nn : 0 ≤ l1Pi (n : ℝ) (r : ℝ) 1 / l1HahnN (n : ℝ) (r : ℝ) k.succ := by
        have : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
        have : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
        have : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
        have : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
        have : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
        have : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
        have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
        have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
        have : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hrR, hnR]
        have : (0 : ℝ) < (n : ℝ) - 4 := by linarith only [hrR, hnR]
        fin_cases k
        · change 0 ≤ l1Pi (n : ℝ) (r : ℝ) 1 / l1HahnN (n : ℝ) (r : ℝ) 1
          rw [l1Pi_one, l1HahnN_one]; positivity
        · change 0 ≤ l1Pi (n : ℝ) (r : ℝ) 1 / l1HahnN (n : ℝ) (r : ℝ) 2
          rw [l1Pi_one, l1HahnN_two]; positivity
        · change 0 ≤ l1Pi (n : ℝ) (r : ℝ) 1 / l1HahnN (n : ℝ) (r : ℝ) 3
          rw [l1Pi_one, l1HahnN_three]; positivity
      have hq2 : q k ^ 2 = A31_sq *
          (l1Pi (n : ℝ) (r : ℝ) 1 * l1HahnP (n : ℝ) (r : ℝ) k.succ 1 ^ 2 /
            l1HahnN (n : ℝ) (r : ℝ) k.succ) := by
        simp only [q, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hpiN_nn]; ring
      have h1m : 1 - lam k ^ 2 ≠ 0 := by rw [← hs_sq]; exact pow_ne_zero 2 hs_ne
      have hqr : q k ^ 2 + r_c k ^ 2 = 2 * q k ^ 2 / (1 + lam k) := by
        simp only [r_c, mul_pow, div_pow, hs_sq]; field_simp [h1p, h1m]; ring
      rw [hqr, hq2]; simp only [w]; ring
    have hnorm_pm : ∀ (a b : ℝ),
        ‖((a : ℂ) + Complex.I * (b : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
      intro x y
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, show (x : ℂ) + Complex.I * (y : ℂ) =
          (x : ℂ) + (y : ℂ) * Complex.I by ring, Complex.normSq_add_mul_I]
      rw [hsq]; ring
    constructor
    · simp only [cP]; rw [hnorm_pm, hqr_sq]
    · simp only [cM, show ((q k : ℂ) - Complex.I * (r_c k : ℂ)) =
        (q k : ℂ) + Complex.I * ((-r_c k : ℝ) : ℂ) by simp; ring]
      rw [hnorm_pm, neg_sq, hqr_sq]
  have hsec := secular_walk_rounded_bound R (l1Init n r) l1Target uP uM vPi (l1Eps n r)
    (30 * base) w α cP cM (l1Init_norm hr hn) norm_l1Target
    hRψ hRuP hRuM hRvPi (fun k ↦ (heig k).1) (fun k ↦ (heig k).2.1)
    hψ_uP hψ_uM hψ_vPi huP_uP huM_uM huP_uM huP_vPi huM_vPi ht_decomp
    (fun k ↦ (hc_norm k).1) (fun k ↦ (hc_norm k).2)
    hε_pos hδ0 hδ_le hε_le hgap hσ_sum ht2_hyp
  have hbase_pos : 0 < base := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [base]; positivity
  dsimp only [base] at hsec hbase_pos ⊢
  linarith only [hsec, hbase_pos]

end Papers.arxiv_2309_13268
