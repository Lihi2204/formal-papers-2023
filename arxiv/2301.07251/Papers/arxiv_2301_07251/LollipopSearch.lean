module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichen Xie, Christino Tamon, "No Infinite
   Tail Beats Optimal Spatial Search", arXiv:2301.07251, https://arxiv.org/abs/2301.07251, DOI:
   https://doi.org/10.1103/PhysRevA.107.032416. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07251.LollipopJacobi

import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Spatial Search on the Infinite Lollipop Graph (Theorem 1)

Root localization, bound-state asymptotics, and proof of Theorem 1 (,
`main.tex:300-307, 425-476`) of Weichen Xie and Christino Tamon, *No Infinite Tail Beats Optimal
Spatial Search* (`arXiv:2301.07251`).

## Main results

* `Papers.arxiv_2301_07251.lollipop_jost_root_exists`: sharp `O(1 / n²)` localization of the
  two unit-disk roots `x_± = 1/n ± 1/n^{3/2} + O(1/n²)` (`main.tex:425-433`).
* `Papers.arxiv_2301_07251.thm_lollipop_tendsto_one`: `|⟨e_0, e^{-itH} z_1⟩| → 1` at
  `t = π / (2 √n)` when `γ = n + O(1)` (`main.tex:473-474`).
* `Papers.arxiv_2301_07251.thm_lollipop`: Theorem 1 (, `main.tex:300-307`),
  `|⟨e_0, e^{-itH} z_1⟩| = Ω(1)` at `t = π / (2 √n)` when `γ = n + O(1)`.
-/

public section
noncomputable section

open Complex Filter Polynomial Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2301_07251

/-! ### 1. Sharp Root Localization (`main.tex:425-433`) -/

private theorem lollipop_scaled_poly_shift_bound {s c β K C : ℝ} (hC : 0 ≤ C) (hc : |c| ≤ C)
    (hβ : β = 1 ∨ β = -1) (hK : |K| ≤ C + 5) (hs : 1 ≤ s) :
    |s ^ 16 * ((2 - s ^ 2) * ((s ^ 2 + β * s + K) / s ^ 4) ^ 4 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 4 - 2 * s ^ 2) * ((s ^ 2 + β * s + K) / s ^ 4) ^ 3 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 5 - 2 * s ^ 2) * ((s ^ 2 + β * s + K) / s ^ 4) ^ 2 +
      (3 - s ^ 2 - (s ^ 2 + c)) * ((s ^ 2 + β * s + K) / s ^ 4) + 1) -
      β * (2 * K + c - 4) * s ^ 13| ≤ 600 * (C + 6) ^ 4 * s ^ 12 := by
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  let u : ℝ := s ^ 2 + β * s + K
  have hclear :
      s ^ 16 * ((2 - s ^ 2) * (u / s ^ 4) ^ 4 +
        ((s ^ 2 - 3) * (s ^ 2 + c) + 4 - 2 * s ^ 2) * (u / s ^ 4) ^ 3 +
        ((s ^ 2 - 3) * (s ^ 2 + c) + 5 - 2 * s ^ 2) * (u / s ^ 4) ^ 2 +
        (3 - s ^ 2 - (s ^ 2 + c)) * (u / s ^ 4) + 1) =
      (2 - s ^ 2) * u ^ 4 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 4 - 2 * s ^ 2) * s ^ 4 * u ^ 3 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 5 - 2 * s ^ 2) * s ^ 8 * u ^ 2 +
      (3 - s ^ 2 - (s ^ 2 + c)) * s ^ 12 * u + s ^ 16 := by
    field_simp [hs0]
  let r12 := (-2 - 4 * K + K ^ 2 - c + c * K) * s ^ 12
  let r11 := (-4 * β - 4 * β * K - 3 * β * c + 2 * β * c * K) * s ^ 11
  let r10 := (-7 - 2 * K - 2 * K ^ 2 - 3 * c - 3 * c * K + c * K ^ 2) * s ^ 10
  let r9 := (3 * β - 20 * β * K + 3 * β * K ^ 2 - 8 * β * c) * s ^ 9
  let r8 := (8 - 7 * K - 10 * K ^ 2 + K ^ 3 - 9 * c - 6 * c * K) * s ^ 8
  let r7 := (8 * β + 12 * β * K - 15 * β * K ^ 2 - 3 * β * c - 18 * β * c * K +
    3 * β * c * K ^ 2) * s ^ 7
  let r6 := (11 + 8 * K + 6 * K ^ 2 - 5 * K ^ 3 - 9 * c * K - 9 * c * K ^ 2 + c * K ^ 3) * s ^ 6
  let r5 := (8 * β + 20 * β * K - 9 * β * c * K ^ 2) * s ^ 5
  let r4 := (2 + 24 * K + 6 * K ^ 2 - 3 * c * K ^ 3) * s ^ 4
  let r3 := (8 * β * K + 24 * β * K ^ 2 - 4 * β * K ^ 3) * s ^ 3
  let r2 := (12 * K ^ 2 + 8 * K ^ 3 - K ^ 4) * s ^ 2
  let r1 := (8 * β * K ^ 3) * s
  let r0 := 2 * K ^ 4
  have hpoly :
      (2 - s ^ 2) * u ^ 4 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 4 - 2 * s ^ 2) * s ^ 4 * u ^ 3 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 5 - 2 * s ^ 2) * s ^ 8 * u ^ 2 +
      (3 - s ^ 2 - (s ^ 2 + c)) * s ^ 12 * u + s ^ 16 -
      β * (2 * K + c - 4) * s ^ 13 =
      r12 + r11 + r10 + r9 + r8 + r7 + r6 + r5 + r4 + r3 + r2 + r1 + r0 := by
    dsimp only [u, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0]
    rcases hβ with rfl | rfl <;> ring
  change |s ^ 16 * ((2 - s ^ 2) * (u / s ^ 4) ^ 4 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 4 - 2 * s ^ 2) * (u / s ^ 4) ^ 3 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 5 - 2 * s ^ 2) * (u / s ^ 4) ^ 2 +
      (3 - s ^ 2 - (s ^ 2 + c)) * (u / s ^ 4) + 1) -
      β * (2 * K + c - 4) * s ^ 13| ≤ 600 * (C + 6) ^ 4 * s ^ 12
  rw [hclear, hpoly]
  clear hclear hpoly u
  let B : ℝ := C + 6
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith only [hC]
  have hB0 : 0 ≤ B := by linarith only [hB1]
  have hcB : |c| ≤ B := by dsimp only [B]; linarith only [hc]
  have hKB : |K| ≤ B := by dsimp only [B]; linarith only [hK]
  have hB2 : B ≤ B ^ 2 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 hB0
    linarith only [this, sq B]
  have hB3 : B ^ 2 ≤ B ^ 3 := by
    have : B ^ 2 * 1 ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (sq_nonneg B)
    have hpow : B ^ 3 = B ^ 2 * B := by ring
    linarith only [this, hpow]
  have hB4 : B ^ 3 ≤ B ^ 4 := by
    have : B ^ 3 * 1 ≤ B ^ 3 * B := mul_le_mul_of_nonneg_left hB1 (pow_nonneg hB0 3)
    have hpow : B ^ 4 = B ^ 3 * B := by ring
    linarith only [this, hpow]
  have h1B4 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
  have hB_B4 : B ≤ B ^ 4 := le_trans hB2 (le_trans hB3 hB4)
  have hcB4 : |c| ≤ B ^ 4 := le_trans hcB hB_B4
  have hKB4 : |K| ≤ B ^ 4 := le_trans hKB hB_B4
  have hK2 : |K ^ 2| ≤ B ^ 4 := by
    rw [abs_pow]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg K) hKB 2) (le_trans hB3 hB4)
  have hK3 : |K ^ 3| ≤ B ^ 4 := by
    rw [abs_pow]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg K) hKB 3) hB4
  have hK4 : |K ^ 4| ≤ B ^ 4 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg K) hKB 4
  have hcK : |c * K| ≤ B ^ 4 := by
    rw [abs_mul]
    have h1 : |c| * |K| ≤ B * B := mul_le_mul hcB hKB (abs_nonneg K) hB0
    rw [← sq] at h1
    exact le_trans h1 (le_trans hB3 hB4)
  have hcK2 : |c * K ^ 2| ≤ B ^ 4 := by
    rw [abs_mul, abs_pow]
    have h1 : |c| * |K| ^ 2 ≤ B * B ^ 2 :=
      mul_le_mul hcB (pow_le_pow_left₀ (abs_nonneg K) hKB 2) (sq_nonneg _) hB0
    have hpow : B * B ^ 2 = B ^ 3 := by ring
    exact le_trans h1 (by linarith only [hpow, hB4])
  have hcK3 : |c * K ^ 3| ≤ B ^ 4 := by
    rw [abs_mul, abs_pow]
    have h1 : |c| * |K| ^ 3 ≤ B * B ^ 3 :=
      mul_le_mul hcB (pow_le_pow_left₀ (abs_nonneg K) hKB 3) (pow_nonneg (abs_nonneg K) 3) hB0
    have hpow : B * B ^ 3 = B ^ 4 := by ring
    linarith only [h1, hpow]
  have hsp : ∀ k : ℕ, k ≤ 12 → 0 ≤ s ^ k ∧ s ^ k ≤ s ^ 12 := fun k hk ↦
    ⟨pow_nonneg (by linarith only [hs]) k, pow_le_pow_right₀ hs hk⟩
  have hle : ∀ {a b r : ℝ}, |a| ≤ r → 0 ≤ b → b ≤ s ^ 12 → |a * b| ≤ r * s ^ 12 :=
    fun ha hb1 hb2 ↦ by
      rw [abs_mul, abs_of_nonneg hb1]
      exact mul_le_mul ha hb2 hb1 (le_trans (abs_nonneg _) ha)
  have hca := abs_le.mp hcB4
  have hKa := abs_le.mp hKB4
  have hK2a := abs_le.mp hK2
  have hK3a := abs_le.mp hK3
  have hK4a := abs_le.mp hK4
  have hcKa := abs_le.mp hcK
  have hcK2a := abs_le.mp hcK2
  have hcK3a := abs_le.mp hcK3
  have h12 : |r12| ≤ 10 * B ^ 4 * s ^ 12 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2,
      hcKa.1, hcKa.2]) (hsp 12 le_rfl).1 (hsp 12 le_rfl).2
  have h11 : |r11| ≤ 15 * B ^ 4 * s ^ 12 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hcKa.1, hcKa.2]))
    (hsp 11 (by omega)).1 (hsp 11 (by omega)).2
  have h10 : |r10| ≤ 20 * B ^ 4 * s ^ 12 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2,
      hcKa.1, hcKa.2, hcK2a.1, hcK2a.2]) (hsp 10 (by omega)).1 (hsp 10 (by omega)).2
  have h9 : |r9| ≤ 40 * B ^ 4 * s ^ 12 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2]))
    (hsp 9 (by omega)).1 (hsp 9 (by omega)).2
  have h8 : |r8| ≤ 45 * B ^ 4 * s ^ 12 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2,
      hK3a.1, hK3a.2, hcKa.1, hcKa.2]) (hsp 8 (by omega)).1 (hsp 8 (by omega)).2
  have h7 : |r7| ≤ 60 * B ^ 4 * s ^ 12 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2, hcKa.1, hcKa.2,
        hcK2a.1, hcK2a.2]))
    (hsp 7 (by omega)).1 (hsp 7 (by omega)).2
  have h6 : |r6| ≤ 55 * B ^ 4 * s ^ 12 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hKa.1, hKa.2, hK2a.1, hK2a.2, hK3a.1, hK3a.2,
      hcKa.1, hcKa.2, hcK2a.1, hcK2a.2, hcK3a.1, hcK3a.2])
    (hsp 6 (by omega)).1 (hsp 6 (by omega)).2
  have h5 : |r5| ≤ 40 * B ^ 4 * s ^ 12 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [h1B4, hKa.1, hKa.2, hcK2a.1, hcK2a.2]))
    (hsp 5 (by omega)).1 (hsp 5 (by omega)).2
  have h4 : |r4| ≤ 40 * B ^ 4 * s ^ 12 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hKa.1, hKa.2, hK2a.1, hK2a.2, hcK3a.1,
      hcK3a.2]) (hsp 4 (by omega)).1 (hsp 4 (by omega)).2
  have h3 : |r3| ≤ 40 * B ^ 4 * s ^ 12 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [h1B4, hKa.1, hKa.2, hK2a.1, hK2a.2, hK3a.1, hK3a.2]))
    (hsp 3 (by omega)).1 (hsp 3 (by omega)).2
  have h2 : |r2| ≤ 25 * B ^ 4 * s ^ 12 := hle (by
    rw [abs_le]; constructor <;> linarith only [hK2a.1, hK2a.2, hK3a.1, hK3a.2, hK4a.1, hK4a.2])
    (hsp 2 (by omega)).1 (hsp 2 (by omega)).2
  have h1 : |r1| ≤ 10 * B ^ 4 * s ^ 12 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith only [hK3a.1, hK3a.2]))
    (by linarith only [hs]) (le_self_pow₀ hs (by omega : 12 ≠ 0))
  have h0 : |r0| ≤ 5 * B ^ 4 * s ^ 12 := by
    have hs12 : 1 ≤ s ^ 12 := one_le_pow₀ hs
    have hr0 : |r0| ≤ 5 * B ^ 4 := by
      dsimp only [r0]; rw [abs_le]; constructor <;> linarith only [hK4a.1, hK4a.2]
    have hmul : 5 * B ^ 4 * 1 ≤ 5 * B ^ 4 * s ^ 12 :=
      mul_le_mul_of_nonneg_left hs12 (by positivity)
    linarith only [hr0, hmul]
  have hB4_pos : 0 ≤ B ^ 4 * s ^ 12 := by positivity
  have hsum_tri : |r12 + r11 + r10 + r9 + r8 + r7 + r6 + r5 + r4 + r3 + r2 + r1 + r0| ≤
      |r12| + |r11| + |r10| + |r9| + |r8| + |r7| + |r6| + |r5| + |r4| + |r3| + |r2| + |r1| +
        |r0| := by
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    exact abs_add_le r12 r11
  change _ ≤ 600 * B ^ 4 * s ^ 12
  linarith only [hsum_tri, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, hB4_pos]

/-- Sharp localization of the two unit-disk roots `x_± = 1/n ± 1/n^{3/2} + O(1/n²)` of the
lollipop Jost polynomial (`main.tex:425-433`). -/
theorem lollipop_jost_root_exists {γ : ℕ → ℝ} {C : ℝ} (hγ : ∀ n, |γ n - n| ≤ C)
    (β : ℝ) (hβ : β = 1 ∨ β = -1) :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ,
      0 < x ∧ x < 1 ∧
      |x - (1 / (n : ℝ) + β / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
      (lollipopJostScaledPoly n (γ n)).eval x = 0 := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hγ 0)
  let K : ℝ := C + 5
  let S₀ : ℝ := 600 * (C + 6) ^ 4 + 2 * K + 10
  filter_upwards [eventually_ge_atTop (Nat.ceil (S₀ ^ 2) + 10)] with n hn
  have hn_real : S₀ ^ 2 + 10 ≤ (n : ℝ) := by
    have := Nat.le_ceil (S₀ ^ 2)
    have : (Nat.ceil (S₀ ^ 2) + 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let s : ℝ := Real.sqrt n
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs_ge : S₀ ≤ s := by
    have hS0 : 0 ≤ S₀ := by positivity
    rw [← Real.sqrt_sq hS0]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    have hpos : 0 ≤ 600 * (C + 6) ^ 4 + 2 * K := by dsimp only [K]; positivity
    have : 10 ≤ S₀ := by dsimp only [S₀]; linarith
    linarith
  have hs_pos : 0 < s := by linarith
  let c : ℝ := γ n - n
  have hc : |c| ≤ C := hγ n
  have hγ_eq : γ n = s ^ 2 + c := by dsimp only [c]; linarith [hs_sq]
  let a : ℝ := (s ^ 2 + β * s + (-K)) / s ^ 4
  let b : ℝ := (s ^ 2 + β * s + K) / s ^ 4
  have hab : a ≤ b := by
    dsimp only [a, b]
    have hK0 : 0 ≤ K := by dsimp only [K]; linarith
    exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hs_pos) 4)
  have hbound_lo := lollipop_scaled_poly_shift_bound (s := s) (c := c) (β := β) (K := -K)
    hC hc hβ (by rw [abs_neg, abs_of_nonneg (by dsimp only [K]; linarith)]) hs1
  have hbound_hi := lollipop_scaled_poly_shift_bound (s := s) (c := c) (β := β) (K := K)
    hC hc hβ (by rw [abs_of_nonneg (by dsimp only [K]; linarith)]) hs1
  have heval_a : (lollipopJostScaledPoly n (γ n)).eval a =
      (2 - s ^ 2) * a ^ 4 + ((s ^ 2 - 3) * (s ^ 2 + c) + 4 - 2 * s ^ 2) * a ^ 3 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 5 - 2 * s ^ 2) * a ^ 2 + (3 - s ^ 2 - (s ^ 2 + c)) * a + 1 := by
    rw [lollipopJostScaledPoly_eval, ← hs_sq, hγ_eq]
  have heval_b : (lollipopJostScaledPoly n (γ n)).eval b =
      (2 - s ^ 2) * b ^ 4 + ((s ^ 2 - 3) * (s ^ 2 + c) + 4 - 2 * s ^ 2) * b ^ 3 +
      ((s ^ 2 - 3) * (s ^ 2 + c) + 5 - 2 * s ^ 2) * b ^ 2 + (3 - s ^ 2 - (s ^ 2 + c)) * b + 1 := by
    rw [lollipopJostScaledPoly_eval, ← hs_sq, hγ_eq]
  have hK_lo_val : 2 * (-K) + c - 4 ≤ -1 := by
    have := (abs_le.mp hc).2; dsimp only [K]; linarith
  have hK_hi_val : 1 ≤ 2 * K + c - 4 := by
    have := (abs_le.mp hc).1; dsimp only [K]; linarith
  have hdom : 600 * (C + 6) ^ 4 * s ^ 12 < s ^ 13 := by
    have h1 : 600 * (C + 6) ^ 4 < s := by
      have : 600 * (C + 6) ^ 4 < S₀ := by dsimp only [S₀, K]; linarith
      linarith
    have hs12 : 0 < s ^ 12 := pow_pos hs_pos 12
    have : s ^ 13 = s * s ^ 12 := by ring
    rw [this]; exact mul_lt_mul_of_pos_right h1 hs12
  have hcont : ContinuousOn (fun x ↦ (lollipopJostScaledPoly n (γ n)).eval x) (Set.Icc a b) := by
    simp_rw [lollipopJostScaledPoly_eval]
    fun_prop
  have hex : ∃ x ∈ Set.Icc a b, (lollipopJostScaledPoly n (γ n)).eval x = 0 := by
    have hs13_pos : 0 < s ^ 13 := pow_pos hs_pos 13
    have hs16_pos : 0 < s ^ 16 := pow_pos hs_pos 16
    have hlo_mul : (2 * (-K) + c - 4) * s ^ 13 ≤ -s ^ 13 := by
      have := mul_le_mul_of_nonneg_right hK_lo_val (le_of_lt hs13_pos); linarith
    have hhi_mul : s ^ 13 ≤ (2 * K + c - 4) * s ^ 13 := by
      have := mul_le_mul_of_nonneg_right hK_hi_val (le_of_lt hs13_pos); linarith
    rcases hβ with rfl | rfl
    · have ha_neg : (lollipopJostScaledPoly n (γ n)).eval a < 0 := by
        have h1 : s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval a -
            1 * (2 * (-K) + c - 4) * s ^ 13 ≤ 600 * (C + 6) ^ 4 * s ^ 12 := by
          rw [heval_a]; exact (abs_le.mp hbound_lo).2
        have hprod : s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval a < 0 := by linarith
        exact neg_of_mul_neg_right hprod (le_of_lt hs16_pos)
      have hb_pos : 0 < (lollipopJostScaledPoly n (γ n)).eval b := by
        have h1 : -(600 * (C + 6) ^ 4 * s ^ 12) ≤
            s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval b -
            1 * (2 * K + c - 4) * s ^ 13 := by
          rw [heval_b]; exact (abs_le.mp hbound_hi).1
        have hprod : 0 < s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval b := by linarith
        exact pos_of_mul_pos_right hprod (le_of_lt hs16_pos)
      have h0mem : (0 : ℝ) ∈ Set.Icc ((lollipopJostScaledPoly n (γ n)).eval a)
          ((lollipopJostScaledPoly n (γ n)).eval b) := ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
      exact intermediate_value_Icc hab hcont h0mem
    · have ha_pos : 0 < (lollipopJostScaledPoly n (γ n)).eval a := by
        have h1 : -(600 * (C + 6) ^ 4 * s ^ 12) ≤
            s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval a -
            (-1) * (2 * (-K) + c - 4) * s ^ 13 := by
          rw [heval_a]; exact (abs_le.mp hbound_lo).1
        have hprod : 0 < s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval a := by linarith
        exact pos_of_mul_pos_right hprod (le_of_lt hs16_pos)
      have hb_neg : (lollipopJostScaledPoly n (γ n)).eval b < 0 := by
        have h1 : s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval b -
            (-1) * (2 * K + c - 4) * s ^ 13 ≤ 600 * (C + 6) ^ 4 * s ^ 12 := by
          rw [heval_b]; exact (abs_le.mp hbound_hi).2
        have hprod : s ^ 16 * (lollipopJostScaledPoly n (γ n)).eval b < 0 := by linarith
        exact neg_of_mul_neg_right hprod (le_of_lt hs16_pos)
      have h0mem : (0 : ℝ) ∈ Set.Icc ((lollipopJostScaledPoly n (γ n)).eval b)
          ((lollipopJostScaledPoly n (γ n)).eval a) := ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
      exact intermediate_value_Icc' hab hcont h0mem
  obtain ⟨x, ⟨hax, hxb⟩, hroot⟩ := hex
  have ha_eq : a = 1 / (n : ℝ) + β / s ^ 3 - K / (n : ℝ) ^ 2 := by
    dsimp only [a]; rw [← hs_sq]; field_simp [ne_of_gt hs_pos]; ring
  have hb_eq : b = 1 / (n : ℝ) + β / s ^ 3 + K / (n : ℝ) ^ 2 := by
    dsimp only [b]; rw [← hs_sq]; field_simp [ne_of_gt hs_pos]
  have hdist : |x - (1 / (n : ℝ) + β / s ^ 3)| ≤ K / (n : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hs_big : K + 3 ≤ s := by
    have hpos : 0 ≤ 600 * (C + 6) ^ 4 := by positivity
    have hK0 : 0 ≤ K := by dsimp only [K]; linarith
    dsimp only [S₀] at hs_ge
    linarith
  have hs_ge4 : 4 ≤ s := by
    have hK0 : 0 ≤ K := by dsimp only [K]; linarith
    linarith
  have ha_pos : 0 < a := by
    dsimp only [a]
    apply div_pos _ (pow_pos hs_pos 4)
    have hβ_ge : -s ≤ β * s := by rcases hβ with rfl | rfl <;> linarith
    have hs2 : 4 * s ≤ s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hs_ge4 (le_of_lt hs_pos)
      linarith [sq s]
    linarith
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    rw [div_lt_one (pow_pos hs_pos 4)]
    have hβ_le : β * s ≤ s := by rcases hβ with rfl | rfl <;> linarith
    have hs2 : 4 * s ≤ s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hs_ge4 (le_of_lt hs_pos)
      linarith [sq s]
    have hs4 : 4 * s ^ 2 ≤ s ^ 4 := by
      have h1 : 4 ≤ s ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
      have hpow : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      linarith
    linarith
  exact ⟨x, lt_of_lt_of_le ha_pos hax, lt_of_le_of_lt hxb hb_lt1, hdist, hroot⟩

/-! ### 2. Bound-State Overlap Limits and Theorem 1 (`main.tex:300-307, 438-476`) -/

private theorem lollipop_bound_state_limits {γ : ℕ → ℝ} {C : ℝ} (hγ : ∀ n, |γ n - n| ≤ C)
    (β : ℝ) (hβ : β = 1 ∨ β = -1)
    {x : ℕ → ℝ}
    (hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n) (hx_lt1 : ∀ᶠ n : ℕ in atTop, x n < 1)
    (hx_approx : ∀ᶠ n : ℕ in atTop,
      |x n - (1 / (n : ℝ) + β / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2) :
    (∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 0 < γ n) ∧
    (Tendsto (fun n : ℕ ↦
      if h : 3 ≤ n ∧ 0 < γ n ∧ |x n| < 1 then
        let J := lollipopJacobi n (γ n) h.1 h.2.1
        let hx_c : ‖(x n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2.2
        let v := J.jostVec hx_c
        let vhat := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        ⟪basisVec 0, lollipopSubspaceIso n h.1 vhat⟫_ℂ
      else 0) atTop (𝓝 (((-β / Real.sqrt 2 : ℝ) : ℂ)))) ∧
    (Tendsto (fun n : ℕ ↦
      if h : 3 ≤ n ∧ 0 < γ n ∧ |x n| < 1 then
        let J := lollipopJacobi n (γ n) h.1 h.2.1
        let hx_c : ‖(x n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2.2
        let v := J.jostVec hx_c
        let vhat := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        ⟪lollipopSubspaceIso n h.1 vhat, lollipopInitVec n⟫_ℂ
      else 0) atTop (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ)))) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hγ 0)
  have hgood : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 0 < γ n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil C + 4)] with n hn
    have hn_r : C + 4 ≤ (n : ℝ) := by
      have := Nat.le_ceil C
      have : (Nat.ceil C + 4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 := (abs_le.mp (hγ n)).1
    exact ⟨by omega, by linarith⟩
  have hs_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) := tendsto_sqrt_inv
  have h_s2x : Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) * x n) - 1|) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦ (1 + (C + 5)) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
        simpa using hs_inv.const_mul (1 + (C + 5))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
      filter_upwards [hx_approx, eventually_ge_atTop 1] with n hxa hn
      have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hβ1 : |β| = 1 := by rcases hβ with rfl | rfl <;> norm_num
      have hdiff : (n : ℝ) * x n - 1 =
          (n : ℝ) * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)) + β * (Real.sqrt n)⁻¹ := by
        set s := Real.sqrt n
        rw [← hs_sq]; field_simp [ne_of_gt hs_pos]; ring
      rw [hdiff]
      calc |(n : ℝ) * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)) + β * (Real.sqrt n)⁻¹|
          ≤ |(n : ℝ) * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3))| + |β * (Real.sqrt n)⁻¹| :=
            abs_add_le _ _
        _ = (n : ℝ) * |x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)| + (Real.sqrt n)⁻¹ := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n), abs_mul, hβ1, one_mul,
              abs_of_pos (inv_pos.mpr hs_pos)]
        _ ≤ (n : ℝ) * ((C + 5) / (n : ℝ) ^ 2) + (Real.sqrt n)⁻¹ := by gcongr
        _ = (C + 5) / (n : ℝ) + (Real.sqrt n)⁻¹ := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn0]
        _ ≤ (C + 5) * (Real.sqrt n)⁻¹ + (Real.sqrt n)⁻¹ := by
            gcongr
            rw [div_eq_mul_inv]
            gcongr
            have hs1 : 1 ≤ Real.sqrt n := by
              rw [Real.one_le_sqrt]; exact_mod_cast hn
            nlinarith [hs_sq]
        _ = (1 + (C + 5)) * (Real.sqrt n)⁻¹ := by ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
  have h_s3d : Tendsto (fun n : ℕ ↦ Real.sqrt n ^ 3 * (x n - 1 / (n : ℝ))) atTop (𝓝 β) := by
    have hlim : Tendsto (fun n : ℕ ↦ |Real.sqrt n ^ 3 * (x n - 1 / (n : ℝ)) - β|) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦ (C + 5) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
        simpa using hs_inv.const_mul (C + 5)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
      filter_upwards [hx_approx, eventually_ge_atTop 1] with n hxa hn
      have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have heq : Real.sqrt n ^ 3 * (x n - 1 / (n : ℝ)) - β =
          Real.sqrt n ^ 3 * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)) := by
        field_simp [ne_of_gt hs_pos]; ring
      rw [heq, abs_mul, abs_of_pos (pow_pos hs_pos 3)]
      calc Real.sqrt n ^ 3 * |x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)|
          ≤ Real.sqrt n ^ 3 * ((C + 5) / (n : ℝ) ^ 2) := by gcongr
        _ = (C + 5) * (Real.sqrt n)⁻¹ := by
            set s := Real.sqrt n
            rw [← hs_sq]; field_simp [ne_of_gt hs_pos]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
  have h_n_div_γ : Tendsto (fun n : ℕ ↦ (n : ℝ) / γ n) atTop (𝓝 1) := by
    have hγ_div_n : Tendsto (fun n : ℕ ↦ γ n / (n : ℝ)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun n : ℕ ↦ |γ n / (n : ℝ) - 1|) atTop (𝓝 0) := by
        have hup : Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have heq : γ n / (n : ℝ) - 1 = (γ n - n) / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        rw [heq, abs_div, abs_of_pos hn_pos, div_eq_mul_inv]
        gcongr
        exact hγ n
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
    have hinv := hγ_div_n.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun n ↦ (inv_div (γ n) (n : ℝ))
  let f₁ : ℕ → ℝ := fun n ↦
    Real.sqrt n ^ 5 * ((γ n)⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2)) *
      ((2 - (n : ℝ)) * x n ^ 3 - (((n : ℝ) - 2) + γ n / ((n : ℝ) - 1)) * x n ^ 2 + x n))
  let f₂ : ℕ → ℝ := fun n ↦ Real.sqrt n ^ 5 * ((Real.sqrt ((n : ℝ) - 1))⁻¹ * x n ^ 2)
  let f₃ : ℕ → ℝ := fun n ↦ Real.sqrt n ^ 5 * x n ^ 3
  have hf₂ : Tendsto f₂ atTop (𝓝 1) := by
    have hratio :
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hinv := tendsto_sqrt_div_self.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [Real.sqrt_div hn1, inv_div]
    have hprod : Tendsto (fun n : ℕ ↦
        (Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 1)) * ((n : ℝ) * x n) ^ 2)
        atTop (𝓝 (1 * 1 ^ 2)) :=
      hratio.mul (h_s2x.pow 2)
    rw [one_pow, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [f₂]
    have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have h5 : Real.sqrt n ^ 5 = Real.sqrt n * (n : ℝ) ^ 2 := by
      calc Real.sqrt n ^ 5 = Real.sqrt n * (Real.sqrt n ^ 2) ^ 2 := by ring
        _ = Real.sqrt n * (n : ℝ) ^ 2 := by rw [hs_sq]
    rw [h5]; ring
  have hf₃ : Tendsto f₃ atTop (𝓝 0) := by
    have hprod :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) * x n) ^ 3 * (Real.sqrt n)⁻¹) atTop (𝓝 (1 ^ 3 * 0)) :=
      (h_s2x.pow 3).mul hs_inv
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [f₃]
    have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    set s := Real.sqrt n
    rw [← hs_sq]; field_simp [ne_of_gt hs_pos]
  have hf₁ : Tendsto f₁ atTop (𝓝 (-β)) := by
    have hpref : Tendsto (fun n : ℕ ↦ (n : ℝ) / γ n *
        Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2)) * ((n : ℝ) * x n)) atTop (𝓝 1) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2))) atTop (𝓝 1) := by
        have hinv := tendsto_sqrt_sub2_div_sub1.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        rw [Real.sqrt_div hn2, Real.sqrt_div hn1, inv_div]
      simpa using (h_n_div_γ.mul hsq).mul h_s2x
    let g : ℕ → ℝ := fun n ↦ Real.sqrt n *
      (1 - (((n : ℝ) - 2) + γ n / ((n : ℝ) - 1)) * x n + (2 - (n : ℝ)) * x n ^ 2)
    have hg : Tendsto g atTop (𝓝 (-β)) := by
      have hrem :
          Tendsto (fun n : ℕ ↦ g n + Real.sqrt n ^ 3 * (x n - 1 / (n : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * x n) * (1 - (n : ℝ) * x n) * (Real.sqrt n)⁻¹)
            atTop (𝓝 0) := by
          simpa using (h_s2x.mul (tendsto_const_nhds.sub h_s2x)).mul hs_inv
        have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * x n) ^ 2 * ((Real.sqrt n)⁻¹) ^ 3)
            atTop (𝓝 0) := by
          simpa using ((h_s2x.pow 2).const_mul 2).mul (hs_inv.pow 3)
        have h3 : Tendsto (fun n : ℕ ↦
            |Real.sqrt n * ((γ n - (n : ℝ) + 1) / ((n : ℝ) - 1)) * x n|) atTop (𝓝 0) := by
          have hup : Tendsto (fun n : ℕ ↦ 2 * (C + 1) * ((n : ℝ) * x n) * ((Real.sqrt n)⁻¹) ^ 3)
              atTop (𝓝 0) := by
            simpa using (h_s2x.const_mul (2 * (C + 1))).mul (hs_inv.pow 3)
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
          filter_upwards [hx_pos, eventually_ge_atTop 3] with n hxp hn
          have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
          have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
          have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          have hnum : |γ n - (n : ℝ) + 1| ≤ C + 1 := by
            calc |γ n - (n : ℝ) + 1| ≤ |γ n - (n : ℝ)| + |1| := abs_add_le _ _
              _ ≤ C + 1 := by rw [abs_one]; linarith [hγ n]
          have hden : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
          have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hs_pos, abs_of_pos hn1_pos, abs_of_pos hxp]
          calc Real.sqrt n * (|γ n - (n : ℝ) + 1| / ((n : ℝ) - 1)) * x n
              ≤ Real.sqrt n * ((C + 1) / ((n : ℝ) / 2)) * x n := by gcongr
            _ = 2 * (C + 1) * ((n : ℝ) * x n) * ((Real.sqrt n)⁻¹) ^ 3 := by
                set s := Real.sqrt n
                rw [← hs_sq]; field_simp [ne_of_gt hs_pos]
        have h3' : Tendsto (fun n : ℕ ↦
            Real.sqrt n * ((γ n - (n : ℝ) + 1) / ((n : ℝ) - 1)) * x n) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (h3.congr fun _ ↦ (Real.norm_eq_abs _).symm)
        have htot : Tendsto (fun n : ℕ ↦
            ((n : ℝ) * x n) * (1 - (n : ℝ) * x n) * (Real.sqrt n)⁻¹ +
            2 * ((n : ℝ) * x n) ^ 2 * ((Real.sqrt n)⁻¹) ^ 3 -
            Real.sqrt n * ((γ n - (n : ℝ) + 1) / ((n : ℝ) - 1)) * x n) atTop (𝓝 0) := by
          simpa using (h1.add h2).sub h3'
        refine htot.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        dsimp only [g]
        have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
        have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        set s := Real.sqrt n
        rw [← hs_sq] at hn1 ⊢
        field_simp [ne_of_gt hs_pos, hn1]; ring
      have hsub := hrem.sub h_s3d
      rw [zero_sub] at hsub
      exact hsub.congr fun n ↦ by ring
    have hprod := hpref.mul hg
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hgood] with n ⟨hn, hγp⟩
    dsimp only [f₁, g]
    have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have h5 : Real.sqrt n ^ 5 = (n : ℝ) ^ 2 * Real.sqrt n := by
      calc Real.sqrt n ^ 5 = (Real.sqrt n ^ 2) ^ 2 * Real.sqrt n := by ring
        _ = (n : ℝ) ^ 2 * Real.sqrt n := by rw [hs_sq]
    rw [h5, div_eq_mul_inv]
    ring
  have hnorm_scaled : Tendsto (fun n : ℕ ↦
      Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2))) atTop (𝓝 (Real.sqrt 2)) := by
    have hx_t : Tendsto x atTop (𝓝 0) := by
      have h := h_s2x.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have hden : Tendsto (fun n : ℕ ↦ 1 - x n ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hx_t.pow 2)
    have htail : Tendsto (fun n : ℕ ↦ f₃ n ^ 2 / (1 - x n ^ 2)) atTop (𝓝 0) := by
      have h := (hf₃.pow 2).div hden one_ne_zero
      rw [zero_pow two_ne_zero, zero_div] at h
      exact h.congr fun _ ↦ rfl
    have hsum : Tendsto (fun n : ℕ ↦ f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2))
        atTop (𝓝 ((-β) ^ 2 + 1 ^ 2 + 0)) :=
      ((hf₁.pow 2).add (hf₂.pow 2)).add htail
    have hβ_sq : (-β) ^ 2 + 1 ^ 2 + 0 = 2 := by rcases hβ with rfl | rfl <;> norm_num
    rw [hβ_sq] at hsum
    exact ((Real.continuous_sqrt.tendsto 2).comp hsum).congr fun _ ↦ rfl
  have hnorm_eq : ∀ n : ℕ, ∀ (h : 3 ≤ n ∧ 0 < γ n ∧ |x n| < 1),
      Real.sqrt n ^ 5 *
        ‖(lollipopJacobi n (γ n) h.1 h.2.1).jostVec
          (x := (x n : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2.2)‖ =
        Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2)) := by
    intro n h
    let J := lollipopJacobi n (γ n) h.1 h.2.1
    have hcut : ∀ m, 2 ≤ m → J.a m = 1 ∧ J.b m = 0 := fun m hm ↦ lollipopJacobi_free h.1 h.2.1 hm
    have hsq := norm_sq_jostVec_real J hcut h.2.2
    have hpolys := lollipopJacobi_jostPolys h.1 h.2.1
    have hy1_eval : (J.jostPoly 1).eval (x n) =
        (γ n)⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2)) *
          ((2 - (n : ℝ)) * x n ^ 3 - (((n : ℝ) - 2) + γ n / ((n : ℝ) - 1)) * x n ^ 2 + x n) := by
      rw [hpolys.2.2.1]; simp
    have hy2_eval : (J.jostPoly 2).eval (x n) = (Real.sqrt ((n : ℝ) - 1))⁻¹ * x n ^ 2 := by
      rw [hpolys.2.1]; simp
    have hlhs_nonneg : 0 ≤ Real.sqrt n ^ 5 *
        ‖J.jostVec (x := (x n : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2.2)‖ :=
      mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 5) (norm_nonneg _)
    rw [← Real.sqrt_sq hlhs_nonneg, mul_pow, hsq]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, hy1_eval, hy2_eval]
    dsimp only [f₁, f₂, f₃]
    ring
  refine ⟨hgood, ?_, ?_⟩
  · have hlim_r : Tendsto (fun n : ℕ ↦
        Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) *
          (f₁ n / Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2))) +
        (Real.sqrt ((n : ℝ) - 1))⁻¹ *
          (f₂ n / Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2))))
        atTop (𝓝 (-β / Real.sqrt 2)) := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
      have h1 := tendsto_sqrt_sub2_div_sub1.mul (hf₁.div hnorm_scaled hs2_ne)
      have h2 := tendsto_sqrt_sub1_inv.mul (hf₂.div hnorm_scaled hs2_ne)
      simpa using h1.add h2
    have hlim_c := (Complex.continuous_ofReal.tendsto (-β / Real.sqrt 2)).comp hlim_r
    refine hlim_c.congr' ?_
    filter_upwards [hgood, hx_pos, hx_lt1] with n ⟨hn, hγp⟩ hxp hxl
    have hxa : |x n| < 1 := abs_lt.mpr ⟨by linarith, hxl⟩
    have hall : 3 ≤ n ∧ 0 < γ n ∧ |x n| < 1 := ⟨hn, hγp, hxa⟩
    dsimp only [Function.comp_apply]
    simp only [hall, and_self, ↓reduceDIte]
    rw [inner_basisVec_zero_lollipopSubspaceIso hn]
    have hpolys := lollipopJacobi_jostPolys hn hγp
    have hs5 : Real.sqrt n ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hv0 : (((lollipopJacobi n (γ n) hn hγp).jostVec
        (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs]) : ℕ → ℂ) 0) =
        (((f₁ n / Real.sqrt n ^ 5 : ℝ) : ℂ)) := by
      rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal]
      congr 1
      rw [hpolys.2.2.1]; dsimp only [f₁]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hs5]
    have hv1 : (((lollipopJacobi n (γ n) hn hγp).jostVec
        (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs]) : ℕ → ℂ) 1) =
        (((f₂ n / Real.sqrt n ^ 5 : ℝ) : ℂ)) := by
      rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal]
      congr 1
      rw [hpolys.2.1]; dsimp only [f₂]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hs5]
    have hn_eq : Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2)) =
        Real.sqrt n ^ 5 * ‖(lollipopJacobi n (γ n) hn hγp).jostVec
          (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])‖ := (hnorm_eq n hall).symm
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hv0, hv1, hn_eq]
    push_cast
    field_simp [hs5]
  · have hlim_r : Tendsto (fun n : ℕ ↦
        Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) *
          (f₂ n / Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2))) +
        (Real.sqrt (n : ℝ))⁻¹ *
          (f₃ n / Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2))))
        atTop (𝓝 (1 / Real.sqrt 2)) := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
      have h1 := tendsto_sqrt_div_self.mul (hf₂.div hnorm_scaled hs2_ne)
      have h2 := tendsto_sqrt_inv.mul (hf₃.div hnorm_scaled hs2_ne)
      simpa using h1.add h2
    have hlim_c := (Complex.continuous_ofReal.tendsto (1 / Real.sqrt 2)).comp hlim_r
    refine hlim_c.congr' ?_
    filter_upwards [hgood, hx_pos, hx_lt1] with n ⟨hn, hγp⟩ hxp hxl
    have hxa : |x n| < 1 := abs_lt.mpr ⟨by linarith, hxl⟩
    have hall : 3 ≤ n ∧ 0 < γ n ∧ |x n| < 1 := ⟨hn, hγp, hxa⟩
    dsimp only [Function.comp_apply]
    simp only [hall, and_self, ↓reduceDIte]
    rw [inner_lollipopSubspaceIso_initVec hn]
    have hpolys := lollipopJacobi_jostPolys hn hγp
    have hs5 : Real.sqrt n ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hv1 : (((lollipopJacobi n (γ n) hn hγp).jostVec
        (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs]) : ℕ → ℂ) 1) =
        (((f₂ n / Real.sqrt n ^ 5 : ℝ) : ℂ)) := by
      rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal]
      congr 1
      rw [hpolys.2.1]; dsimp only [f₂]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hs5]
    have hv2 : (((lollipopJacobi n (γ n) hn hγp).jostVec
        (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs]) : ℕ → ℂ) 2) =
        (((f₃ n / Real.sqrt n ^ 5 : ℝ) : ℂ)) := by
      rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal]
      congr 1
      rw [hpolys.1 3 le_rfl]; dsimp only [f₃]
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hs5]
    have hn_eq : Real.sqrt (f₁ n ^ 2 + f₂ n ^ 2 + f₃ n ^ 2 / (1 - x n ^ 2)) =
        Real.sqrt n ^ 5 * ‖(lollipopJacobi n (γ n) hn hγp).jostVec
          (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])‖ := (hnorm_eq n hall).symm
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      hv1, hv2, hn_eq]
    push_cast
    field_simp [hs5]

/-- **Theorem 1 (strong form, `main.tex:473-474`)**: For `γ = n + O(1)`, at time `t = π / (2 √n)`,
the transition fidelity on the infinite lollipop `ℒ_n(γ)` with oracle at vertex `0` satisfies
`|⟨e_0, e^{-itH} z_1⟩| → 1` as `n → ∞`. -/
theorem thm_lollipop_tendsto_one {γ : ℕ → ℝ} (hγ : ∃ C : ℝ, ∀ n, |γ n - n| ≤ C) :
    Tendsto (fun n : ℕ ↦ ‖⟪basisVec 0,
      quantumWalk (lollipopHamiltonian n (γ n) 0) (Real.pi / (2 * Real.sqrt n))
        (lollipopInitVec n)⟫_ℂ‖) atTop (𝓝 1) := by
  classical
  obtain ⟨C, hC⟩ := hγ
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hex_m := lollipop_jost_root_exists hC (-1) (Or.inr rfl)
  have hex_p := lollipop_jost_root_exists hC 1 (Or.inl rfl)
  let x_m : ℕ → ℝ := fun n ↦
    if h : ∃ x : ℝ, 0 < x ∧ x < 1 ∧
        |x - (1 / (n : ℝ) + (-1) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
        (lollipopJostScaledPoly n (γ n)).eval x = 0
    then Classical.choose h else 0
  let x_p : ℕ → ℝ := fun n ↦
    if h : ∃ x : ℝ, 0 < x ∧ x < 1 ∧
        |x - (1 / (n : ℝ) + (1 : ℝ) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
        (lollipopJostScaledPoly n (γ n)).eval x = 0
    then Classical.choose h else 0
  have hxm_spec : ∀ᶠ n : ℕ in atTop, 0 < x_m n ∧ x_m n < 1 ∧
      |x_m n - (1 / (n : ℝ) + (-1) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
      (lollipopJostScaledPoly n (γ n)).eval (x_m n) = 0 := by
    filter_upwards [hex_m] with n hn
    dsimp only [x_m]
    simp only [hn, ↓reduceDIte]
    exact Classical.choose_spec hn
  have hxp_spec : ∀ᶠ n : ℕ in atTop, 0 < x_p n ∧ x_p n < 1 ∧
      |x_p n - (1 / (n : ℝ) + (1 : ℝ) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
      (lollipopJostScaledPoly n (γ n)).eval (x_p n) = 0 := by
    filter_upwards [hex_p] with n hn
    dsimp only [x_p]
    simp only [hn, ↓reduceDIte]
    exact Classical.choose_spec hn
  let v₁ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦
    if h : 3 ≤ n ∧ 0 < γ n ∧ |x_m n| < 1 then
      let J := lollipopJacobi n (γ n) h.1 h.2.1
      let hx_c : ‖(x_m n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2.2
      let v := J.jostVec hx_c
      lollipopSubspaceIso n h.1 (((‖v‖⁻¹ : ℝ) : ℂ) • v)
    else 0
  let v₂ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦
    if h : 3 ≤ n ∧ 0 < γ n ∧ |x_p n| < 1 then
      let J := lollipopJacobi n (γ n) h.1 h.2.1
      let hx_c : ‖(x_p n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2.2
      let v := J.jostVec hx_c
      lollipopSubspaceIso n h.1 (((‖v‖⁻¹ : ℝ) : ℂ) • v)
    else 0
  let lam₁ : ℕ → ℝ := fun n ↦ x_m n + (x_m n)⁻¹
  let lam₂ : ℕ → ℝ := fun n ↦ x_p n + (x_p n)⁻¹
  have hlim_m := lollipop_bound_state_limits hC (-1) (Or.inr rfl)
    (hxm_spec.mono fun _ h ↦ h.1) (hxm_spec.mono fun _ h ↦ h.2.1)
    (hxm_spec.mono fun _ h ↦ h.2.2.1)
  have hlim_p := lollipop_bound_state_limits hC 1 (Or.inl rfl)
    (hxp_spec.mono fun _ h ↦ h.1) (hxp_spec.mono fun _ h ↦ h.2.1)
    (hxp_spec.mono fun _ h ↦ h.2.2.1)
  have hgood := hlim_m.1
  have hv₁_eig : ∀ᶠ n : ℕ in atTop,
      lollipopHamiltonian n (γ n) 0 (v₁ n) = (lam₁ n : ℂ) • v₁ n ∧ ‖v₁ n‖ = 1 := by
    filter_upwards [hgood, hxm_spec] with n ⟨hn, hγp⟩ ⟨hpos, hlt1, _, hroot⟩
    have hxa : |x_m n| < 1 := abs_lt.mpr ⟨by linarith, hlt1⟩
    have hall : 3 ≤ n ∧ 0 < γ n ∧ |x_m n| < 1 := ⟨hn, hγp, hxa⟩
    dsimp only [v₁]
    simp only [hall, and_self, ↓reduceDIte]
    let J := lollipopJacobi n (γ n) hn hγp
    let hx_c : ‖(x_m n : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    let v := J.jostVec hx_c
    have hv_ne : v ≠ 0 := J.jostVec_ne_zero hx_c (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))
    have hrootJ : Polynomial.aeval (x_m n : ℂ) J.jostFunction = 0 := by
      rw [aeval_ofReal, lollipopJacobi_jostFunction hn hγp, Polynomial.eval_mul, hroot, mul_zero,
        Complex.ofReal_zero]
    have hJv : J.toOp v = (lam₁ n : ℂ) • v := by
      simpa [lam₁] using J.toOp_jostVec_of_root hx_c hrootJ
    constructor
    · rw [lollipopHamiltonian_subspaceIso hn hγp, map_smul, hJv, smul_comm, map_smul]
    · rw [LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hv₂_eig : ∀ᶠ n : ℕ in atTop,
      lollipopHamiltonian n (γ n) 0 (v₂ n) = (lam₂ n : ℂ) • v₂ n ∧ ‖v₂ n‖ = 1 := by
    filter_upwards [hgood, hxp_spec] with n ⟨hn, hγp⟩ ⟨hpos, hlt1, _, hroot⟩
    have hxa : |x_p n| < 1 := abs_lt.mpr ⟨by linarith, hlt1⟩
    have hall : 3 ≤ n ∧ 0 < γ n ∧ |x_p n| < 1 := ⟨hn, hγp, hxa⟩
    dsimp only [v₂]
    simp only [hall, and_self, ↓reduceDIte]
    let J := lollipopJacobi n (γ n) hn hγp
    let hx_c : ‖(x_p n : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    let v := J.jostVec hx_c
    have hv_ne : v ≠ 0 := J.jostVec_ne_zero hx_c (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))
    have hrootJ : Polynomial.aeval (x_p n : ℂ) J.jostFunction = 0 := by
      rw [aeval_ofReal, lollipopJacobi_jostFunction hn hγp, Polynomial.eval_mul, hroot, mul_zero,
        Complex.ofReal_zero]
    have hJv : J.toOp v = (lam₂ n : ℂ) • v := by
      simpa [lam₂] using J.toOp_jostVec_of_root hx_c hrootJ
    constructor
    · rw [lollipopHamiltonian_subspaceIso hn hγp, map_smul, hJv, smul_comm, map_smul]
    · rw [LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hsep : ∀ᶠ n : ℕ in atTop, |(lam₁ n - lam₂ n) - 2 * Real.sqrt n| ≤ 8 * (C + 7) := by
    let S₁ : ℝ := 2 * (C + 7)
    filter_upwards [hxm_spec, hxp_spec, eventually_ge_atTop (Nat.ceil (S₁ ^ 2) + 1)] with
      n ⟨_, _, hmx, _⟩ ⟨_, _, hpx, _⟩ hn
    have hn_r : S₁ ^ 2 ≤ (n : ℝ) := by
      have := Nat.le_ceil (S₁ ^ 2)
      have : (Nat.ceil (S₁ ^ 2) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hs_ge : 2 * ((C + 5) + 2) ≤ Real.sqrt n := by
      have hS1 : 0 ≤ S₁ := by dsimp only [S₁]; linarith
      rw [show 2 * ((C + 5) + 2) = S₁ by dsimp only [S₁]; ring, ← Real.sqrt_sq hS1]
      exact Real.sqrt_le_sqrt hn_r
    have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hs4 : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      calc Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [hs_sq]
    have h1 := eigenvalue_approx_of_root_approx hs_ge (by linarith) (Or.inr rfl)
      (by rw [hs_sq, hs4]; exact hmx)
    have h2 := eigenvalue_approx_of_root_approx hs_ge (by linarith) (Or.inl rfl)
      (by rw [hs_sq, hs4]; exact hpx)
    have heq : (lam₁ n - lam₂ n) - 2 * Real.sqrt n =
        ((x_m n + (x_m n)⁻¹) - (Real.sqrt n ^ 2 - (-1) * Real.sqrt n)) -
        ((x_p n + (x_p n)⁻¹) - (Real.sqrt n ^ 2 - 1 * Real.sqrt n)) := by
      dsimp only [lam₁, lam₂]; ring
    rw [heq]
    calc _ ≤ _ + _ := abs_sub _ _
      _ ≤ 4 * (C + 5 + 2) + 4 * (C + 5 + 2) := add_le_add h1 h2
      _ = 8 * (C + 7) := by ring
  have horth : ∀ᶠ n : ℕ in atTop, ⟪v₁ n, v₂ n⟫_ℂ = 0 := by
    filter_upwards [hv₁_eig, hv₂_eig, hsep,
      eventually_ge_atTop (Nat.ceil ((8 * (C + 7) + 1) ^ 2) + 1)] with n ⟨he1, _⟩ ⟨he2, _⟩ hs hn
    have hlam_ne : lam₁ n ≠ lam₂ n := by
      have hsr : 8 * (C + 7) + 1 ≤ Real.sqrt n := by
        have hpos : 0 ≤ 8 * (C + 7) + 1 := by linarith
        rw [← Real.sqrt_sq hpos]
        apply Real.sqrt_le_sqrt
        have := Nat.le_ceil ((8 * (C + 7) + 1) ^ 2)
        have : (Nat.ceil ((8 * (C + 7) + 1) ^ 2) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h1 := (abs_le.mp hs).1
      linarith
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_lollipopHamiltonian n (γ n) 0)) (v₁ n) (v₂ n)
    change ⟪lollipopHamiltonian n (γ n) 0 (v₁ n), v₂ n⟫_ℂ =
      ⟪v₁ n, lollipopHamiltonian n (γ n) 0 (v₂ n)⟫_ℂ at hsym
    rw [he1, he2, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
    have hdiff : ((lam₁ n - lam₂ n : ℝ) : ℂ) * ⟪v₁ n, v₂ n⟫_ℂ = 0 := by
      push_cast; linear_combination hsym
    exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam_ne))
  have hphase : Tendsto (fun n : ℕ ↦ (Real.pi / (2 * Real.sqrt n)) * (lam₁ n - lam₂ n))
      atTop (𝓝 Real.pi) := by
    have hlim : Tendsto (fun n : ℕ ↦
        |(Real.pi / (2 * Real.sqrt n)) * (lam₁ n - lam₂ n) - Real.pi|) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦ (Real.pi * (4 * (C + 7))) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_sqrt_inv.const_mul (Real.pi * (4 * (C + 7)))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
      filter_upwards [hsep, eventually_ge_atTop 1] with n hs hn
      have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      have heq : Real.pi / (2 * Real.sqrt n) * (lam₁ n - lam₂ n) - Real.pi =
          Real.pi / (2 * Real.sqrt n) * ((lam₁ n - lam₂ n) - 2 * Real.sqrt n) := by
        field_simp [ne_of_gt hs_pos]
      rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos (by positivity))]
      calc Real.pi / (2 * Real.sqrt n) * |(lam₁ n - lam₂ n) - 2 * Real.sqrt n|
          ≤ Real.pi / (2 * Real.sqrt n) * (8 * (C + 7)) := by gcongr
        _ = Real.pi * (4 * (C + 7)) * (Real.sqrt n)⁻¹ := by
            field_simp [ne_of_gt hs_pos]; ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
  have ha₁ : Tendsto (fun n ↦ ⟪basisVec 0, v₁ n⟫_ℂ) atTop (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
    have h := hlim_m.2.1
    rw [show ((-(-1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by norm_num] at h
    exact h.congr fun n ↦ by dsimp only [v₁]; split_ifs <;> simp
  have ha₂ : Tendsto (fun n ↦ ⟪basisVec 0, v₂ n⟫_ℂ) atTop (𝓝 (((-1 / Real.sqrt 2 : ℝ) : ℂ))) := by
    exact hlim_p.2.1.congr fun n ↦ by dsimp only [v₂]; split_ifs <;> simp
  have hb₁ : Tendsto (fun n ↦ ⟪v₁ n, lollipopInitVec n⟫_ℂ) atTop
      (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
    exact hlim_m.2.2.congr fun n ↦ by dsimp only [v₁]; split_ifs <;> simp
  have hb₂ : Tendsto (fun n ↦ ⟪v₂ n, lollipopInitVec n⟫_ℂ) atTop
      (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
    exact hlim_p.2.2.congr fun n ↦ by dsimp only [v₂]; split_ifs <;> simp
  have hcap : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 + ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
      div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hamp : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) -
      ((-1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 1 := by
    have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) -
        ((-1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) - (-1 / Real.sqrt 2) * (1 / Real.sqrt 2) =
          1 := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
        field_simp [hs2ne]; linarith
      exact_mod_cast hr
    rw [hval, norm_one]
  exact tendsto_fidelity_one_of_two_eigenstates
    (fun n ↦ lollipopHamiltonian n (γ n) 0)
    (Eventually.of_forall fun n ↦ isSelfAdjoint_lollipopHamiltonian n (γ n) 0)
    (fun _ ↦ basisVec 0) lollipopInitVec v₁ v₂ lam₁ lam₂ (fun n ↦ Real.pi / (2 * Real.sqrt n))
    (Eventually.of_forall fun _ ↦ norm_basisVec 0)
    ((eventually_ge_atTop 1).mono fun _ hn ↦ norm_lollipopInitVec hn)
    hv₁_eig hv₂_eig horth ha₁ ha₂ hb₁ hb₂ hphase hcap hamp

/-- **Theorem 1 (, `main.tex:300-307`)**: For `γ = n + O(1)`, at time
`t = π / (2 √n)`, we have `|⟨e_1, e^{-itH} z_1⟩| = Ω(1)`, where `z_1 = n^{-1/2} ∑_{j=1}^n e_j`. -/
theorem thm_lollipop {γ : ℕ → ℝ} (hγ : ∃ C : ℝ, ∀ n, |γ n - n| ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ ‖⟪basisVec 0,
        quantumWalk (lollipopHamiltonian n (γ n) 0) (Real.pi / (2 * Real.sqrt n))
          (lollipopInitVec n)⟫_ℂ‖ := by
  have htend := thm_lollipop_tendsto_one hγ
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hmem : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
  exact (htend.eventually hmem).mono fun _ h ↦ le_of_lt h

end Papers.arxiv_2301_07251
