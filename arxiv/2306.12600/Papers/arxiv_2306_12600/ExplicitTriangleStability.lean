module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600, https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12600.ExplicitStability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Schur–Cohn Convergence, Strict Sub-Triangle, and Overshoot (§3.2)

Formalization of the Schur–Cohn asymptotic convergence theorem on `explicitSchurCohnTriangle`,
the uniform strict stability theorem on `explicitStableTriangle`, and the transient overshoot
counterexample `(-1 / 50, -199 / 5000)` from Section 3.2 of J. S. C. Prentice, *"Stability
analysis of an implicit and explicit numerical method for Volterra integro-differential
equations with kernel $K(x, y(t), t)$"* (`arXiv:2306.12600v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_12600.tendsto_explicitStabilityFn_zero_of_schurCohn`: asymptotic decay
  `explicitStabilityFn z w i → 0` throughout the Schur–Cohn triangle
  `{-2 < z < 0, 2 * z < w < 0}`.
* `Papers.arxiv_2306_12600.abs_explicitStabilityFn_lt_two_of_triangle`: uniform strict
  boundedness `|explicitStabilityFn z w i| < 2` for all `i ≥ 1` on `explicitStableTriangle`.
* `Papers.arxiv_2306_12600.explicitStableTriangle_subset_explicitStabilityRegion`: inclusion
  `explicitStableTriangle ⊆ explicitStabilityRegion`.
* `Papers.arxiv_2306_12600.schurCohnTriangle_overshoot_counterexample`: proof that
  `(-1 / 50, -199 / 5000)` lies in `explicitSchurCohnTriangle` and converges to `0`, yet
  violates `|P_16(z, w)| ≤ 2` and therefore lies outside `explicitStabilityRegion`.

## Source correspondence

* Section 3.2 (`Volterra_IDE_general.tex`): Schur–Cohn triangle convergence
  (`tendsto_explicitStabilityFn_zero_of_schurCohn`), strict stability sub-triangle
  (`abs_explicitStabilityFn_lt_two_of_triangle`,
  `explicitStableTriangle_subset_explicitStabilityRegion`), and transient overshoot example
  (`schurCohnTriangle_overshoot_counterexample`).

## Formalization Notes

* Section 3.2 (`Volterra_IDE_general.tex`): although every point in the open-top Schur–Cohn
  triangle `{-2 < z < 0, 2 * z < w < 0}` satisfies `P_i(z, w) → 0` as `i → ∞`, points near
  the lower boundary `w = 2 * z` can experience transient growth exceeding `2` (for instance
  `(-1 / 50, -199 / 5000)` at step `i = 16`), so only the strict sub-triangle
  `explicitStableTriangle` (`{-2 < z < 0, z ≤ w ≤ 0}`) is contained in
  `explicitStabilityRegion`.
-/

public section

namespace Papers.arxiv_2306_12600

open Filter
open scoped Topology

/-! ### Schur–Cohn Convergence and Strict Stability on `explicitStableTriangle` -/

section TriangleStability

private lemma tendsto_succ_mul_pow_nhds_zero {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * M ^ k) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hk)]
  · let δ : ℝ := 1 / M - 1
    have hδ_pos : 0 < δ := by
      have : 1 < 1 / M := (one_lt_div hMpos).mpr hM1
      dsimp [δ]; linarith
    have h1δ : 1 + δ = 1 / M := by dsimp [δ]; ring
    have hM_bound : ∀ k : ℕ, 2 ≤ k →
        ((k : ℝ) + 1) * M ^ k ≤ (4 / δ ^ 2) / ((k / 2 : ℕ) : ℝ) := by
      intro k hk
      set m : ℕ := k / 2
      have hm_pos : 1 ≤ m := by omega
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hk_le : (k : ℝ) + 1 ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 4 * m)
      have hbern : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
      have hMm_le : M ^ m ≤ 1 / ((m : ℝ) * δ) := by
        have hinv : (1 + δ) ^ m = (M ^ m)⁻¹ := by rw [h1δ, one_div, inv_pow]
        simpa [one_div] using inv_anti₀ (mul_pos hmR hδ_pos)
          (show (m : ℝ) * δ ≤ (M ^ m)⁻¹ by linarith)
      have hM_pow_le : M ^ k ≤ (M ^ m) ^ 2 :=
        (pow_le_pow_of_le_one hM0 hM1.le (by omega : 2 * m ≤ k)).trans_eq
          (by rw [mul_comm 2 m, pow_mul])
      have hM_sq_le : (M ^ m) ^ 2 ≤ 1 / ((m : ℝ) ^ 2 * δ ^ 2) :=
        (pow_le_pow_left₀ (pow_nonneg hM0 _) hMm_le 2).trans_eq (by rw [div_pow, one_pow, mul_pow])
      calc ((k : ℝ) + 1) * M ^ k
          ≤ (4 * (m : ℝ)) * (1 / ((m : ℝ) ^ 2 * δ ^ 2)) :=
            mul_le_mul hk_le (hM_pow_le.trans hM_sq_le) (pow_nonneg hM0 _) (by positivity)
        _ = (4 / δ ^ 2) / (m : ℝ) := by field_simp [hmR.ne', hδ_pos.ne']
    have hm_tend : Tendsto (fun k : ℕ ↦ ((k / 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun _ _ ↦ by omega⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := 4 / δ ^ 2)).div_atTop hm_tend)
      (Eventually.of_forall fun k ↦ mul_nonneg (by positivity) (pow_nonneg hM0 _)) ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact hM_bound k hk

/-- **Schur–Cohn asymptotic convergence theorem**: throughout `{-2 < z < 0, 2 * z < w < 0}`,
`explicitStabilityFn z w i → 0` as `i → ∞`. -/
theorem tendsto_explicitStabilityFn_zero_of_schurCohn {z w : ℝ}
    (hz1 : -2 < z) (hz2 : z < 0) (hw1 : 2 * z < w) (hw2 : w < 0) :
    Tendsto (explicitStabilityFn z w) atTop (𝓝 0) := by
  by_cases hdisc : 0 < 4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2
  · have hc0 : 0 ≤ 1 + z - w / 2 := by nlinarith [sq_nonneg (2 + z + w / 2)]
    have hc1 : 1 + z - w / 2 < 1 := by linarith
    have hc_pow : Tendsto (fun k : ℕ ↦ (1 + z - w / 2) ^ (k + 1) * (-z ^ 2 - z * w - 4 * w))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
        (tendsto_add_atTop_nat 1)).mul_const (-z ^ 2 - z * w - 4 * w)
    have hdisc4 : 0 < (4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) / 4 := by positivity
    have hsq_lim : Tendsto (fun k : ℕ ↦ (explicitStabilityFn z w (k + 1)) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hc_pow.div_const ((4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) / 4))
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      have hdecomp := explicitEnergy_sq_decomp (2 + z + w / 2) (1 + z - w / 2)
        (explicitStabilityFn z w k) (explicitStabilityFn z w (k + 1))
      rw [explicitEnergy_eval z w k] at hdecomp
      have hsq_nn : 0 ≤ ((1 + z - w / 2) * explicitStabilityFn z w k - (2 + z + w / 2) / 2 *
          explicitStabilityFn z w (k + 1)) ^ 2 := sq_nonneg _
      have hmul_c : (1 + z - w / 2) * ((1 + z - w / 2) ^ k * (-z ^ 2 - z * w - 4 * w)) =
          (1 + z - w / 2) ^ (k + 1) * (-z ^ 2 - z * w - 4 * w) := by rw [pow_succ']; ring
      exact (le_div_iff₀' hdisc4).mpr (by linarith)
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_abs_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsq_lim.sqrt
  · have hD : 0 ≤ (2 + z + w / 2) ^ 2 - 4 * (1 + z - w / 2) := by linarith
    obtain ⟨rMinus, rPlus, hle_r, hsum, hprod, _, _⟩ := explicitRoots_vieta hD
    have h1_minus : 0 < (1 - rMinus) * (1 - rPlus) := by
      have hid : (1 - rMinus) * (1 - rPlus) = 1 - (rMinus + rPlus) + rMinus * rPlus := by ring
      rw [hid, hsum, hprod]; linarith
    have h1_plus : 0 < (1 + rMinus) * (1 + rPlus) := by
      have hid : (1 + rMinus) * (1 + rPlus) = 1 + (rMinus + rPlus) + rMinus * rPlus := by ring
      rw [hid, hsum, hprod]; linarith
    have hrPlus_lt : rPlus < 1 := by
      by_contra hge; have hge' : 1 ≤ rPlus := not_lt.mp hge
      have hM : 1 < rMinus := by nlinarith
      have hmul : 1 < rMinus * rPlus := by nlinarith
      linarith
    have hrMinus_gt : -1 < rMinus := by
      by_contra hle; have hle' : rMinus ≤ -1 := not_lt.mp hle
      have hP : rPlus < -1 := by nlinarith
      have hmul : 1 < rMinus * rPlus := by nlinarith
      linarith
    let M : ℝ := max |rMinus| |rPlus|
    have hM0 : 0 ≤ M := le_max_iff.mpr (Or.inl (abs_nonneg _))
    have hM1 : M < 1 := max_lt (abs_lt.mpr ⟨hrMinus_gt, by linarith⟩)
      (abs_lt.mpr ⟨by linarith, hrPlus_lt⟩)
    let A : ℝ := |z + 2 - 2 * rMinus|
    have hbound : ∀ k : ℕ,
        |explicitStabilityFn z w (k + 1)| ≤ (2 * M + ((k : ℝ) + 1) * A) * M ^ k := by
      intro k; induction k with
      | zero =>
          have hstep : |explicitStabilityFn z w 1| ≤ |rMinus| * 2 + A := by
            rw [show explicitStabilityFn z w 1 = rMinus * 2 + (z + 2 - 2 * rMinus) from by
              rw [explicitStabilityFn_one]; ring]
            exact (abs_add_le _ _).trans
              (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
          have hM_ge : |rMinus| ≤ M := le_max_left _ _
          simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one]; nlinarith
      | succ k ih =>
          have hfac := explicitRecurrence_factor hsum hprod (k + 1)
          have hstep : |explicitStabilityFn z w (k + 2)| ≤
              |rMinus| * |explicitStabilityFn z w (k + 1)| + |rPlus| ^ (k + 1) * A := by
            rw [show explicitStabilityFn z w (k + 2) = rMinus * explicitStabilityFn z w (k + 1) +
              rPlus ^ (k + 1) * (z + 2 - 2 * rMinus) by linarith]
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_pow]
          have h1 := mul_le_mul (le_max_left |rMinus| |rPlus|) ih (abs_nonneg _) hM0
          have h2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_right |rMinus| |rPlus|) (k + 1))
            (abs_nonneg (z + 2 - 2 * rMinus))
          have hsum_le : M * ((2 * M + ((k : ℝ) + 1) * A) * M ^ k) + M ^ (k + 1) * A =
              (2 * M + (((k + 1 : ℕ) : ℝ) + 1) * A) * M ^ (k + 1) := by
            rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
          exact (hstep.trans (add_le_add h1 h2)).trans_eq hsum_le
    have hlim_rhs : Tendsto (fun k : ℕ ↦ (2 * M + ((k : ℝ) + 1) * A) * M ^ k) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ (2 * M + ((k : ℝ) + 1) * A) * M ^ k) =
        fun k : ℕ ↦ 2 * M * M ^ k + A * (((k : ℝ) + 1) * M ^ k) by ext k; ring]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hM0 hM1).const_mul (2 * M)).add
        ((tendsto_succ_mul_pow_nhds_zero hM0 hM1).const_mul A)
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ abs_nonneg _) hbound

private lemma abs_lt_two_of_l1_le_one {z w : ℝ} (hz1 : -2 < z) (hz2 : z < 0)
    (hw1 : z ≤ w) (hw2 : w < 0)
    (hl1 : |2 + z + w / 2| + |1 + z - w / 2| ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    |explicitStabilityFn z w i| < 2 := by
  have hc_abs : |1 + z - w / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hstep : ∀ k : ℕ, |explicitStabilityFn z w k| ≤ 2 →
      |explicitStabilityFn z w (k + 1)| < 2 → |explicitStabilityFn z w (k + 2)| < 2 := by
    intro k hk0 hk1; rw [explicitStabilityFn_recurrence]
    have htri : |(2 + z + w / 2) * explicitStabilityFn z w (k + 1) -
          (1 + z - w / 2) * explicitStabilityFn z w k| ≤
        |2 + z + w / 2| * |explicitStabilityFn z w (k + 1)| +
          |1 + z - w / 2| * |explicitStabilityFn z w k| := by
      simpa [abs_mul] using abs_sub ((2 + z + w / 2) * explicitStabilityFn z w (k + 1))
        ((1 + z - w / 2) * explicitStabilityFn z w k)
    by_cases hb0 : 2 + z + w / 2 = 0
    · have hle : |2 + z + w / 2| * |explicitStabilityFn z w (k + 1)| +
          |1 + z - w / 2| * |explicitStabilityFn z w k| ≤ |1 + z - w / 2| * 2 := by
        rw [hb0, abs_zero, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left hk0 (abs_nonneg _)
      exact htri.trans_lt (hle.trans_lt (by linarith))
    · have h1 := mul_lt_mul_of_pos_left hk1 (abs_pos.mpr hb0)
      have h2 := mul_le_mul_of_nonneg_left hk0 (abs_nonneg (1 + z - w / 2))
      exact htri.trans_lt (by linarith)
  have hall : ∀ k : ℕ, |explicitStabilityFn z w k| ≤ 2 ∧ |explicitStabilityFn z w (k + 1)| < 2 := by
    intro k; induction k with
    | zero =>
        rw [explicitStabilityFn_zero, explicitStabilityFn_one]
        exact ⟨by norm_num, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    | succ k ih => exact ⟨ih.2.le, hstep k ih.1 ih.2⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  exact (hall m).2

private lemma abs_lt_two_of_real_pos_roots {z w : ℝ} (hz2 : z < 0) (hw2 : w < 0)
    (hb : 0 < 2 + z + w / 2) (hc : 0 < 1 + z - w / 2)
    (hD : 0 ≤ (2 + z + w / 2) ^ 2 - 4 * (1 + z - w / 2)) {i : ℕ} (hi : 1 ≤ i) :
    |explicitStabilityFn z w i| < 2 := by
  obtain ⟨r₁, r₂, hle, hsum, hprod, _, _⟩ := explicitRoots_vieta hD
  have hr₁_pos : 0 < r₁ := by by_contra hle0; nlinarith
  have hr₂_lt : r₂ < 1 := by
    have h1bc : 0 < (1 - r₁) * (1 - r₂) := by
      have hid : (1 - r₁) * (1 - r₂) = 1 - (r₁ + r₂) + r₁ * r₂ := by ring
      rw [hid, hsum, hprod]; linarith
    by_contra hge1; have hge1' : 1 ≤ r₂ := not_lt.mp hge1
    have h1r : 1 < r₁ := by nlinarith
    linarith
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hle
  have hcoef_pos : 0 < z + 2 - 2 * r₁ := by linarith
  have hbounds : ∀ k : ℕ, 0 ≤ explicitStabilityFn z w k ∧ explicitStabilityFn z w k ≤ 2 := by
    intro k; induction k with
    | zero => rw [explicitStabilityFn_zero]; norm_num
    | succ k ih =>
        have hfac := explicitRecurrence_factor hsum hprod k
        have heq : explicitStabilityFn z w (k + 1) =
            r₁ * explicitStabilityFn z w k + r₂ ^ k * (z + 2 - 2 * r₁) := by linarith
        have hr2_le : r₂ ^ k ≤ 1 := pow_le_one₀ hr₂_pos.le hr₂_lt.le
        rw [heq]; refine ⟨add_nonneg (mul_nonneg hr₁_pos.le ih.1)
          (mul_nonneg (pow_nonneg hr₂_pos.le _) hcoef_pos.le), ?_⟩
        have h1 := mul_le_mul_of_nonneg_left ih.2 hr₁_pos.le
        have h2 := mul_le_mul_of_nonneg_right hr2_le hcoef_pos.le; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  have hfac := explicitRecurrence_factor hsum hprod m
  have heq : explicitStabilityFn z w (m + 1) =
      r₁ * explicitStabilityFn z w m + r₂ ^ m * (z + 2 - 2 * r₁) := by linarith
  have hr2_le : r₂ ^ m ≤ 1 := pow_le_one₀ hr₂_pos.le hr₂_lt.le
  have hlt : explicitStabilityFn z w (m + 1) < 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hbounds m).2 hr₁_pos.le
    have h2 := mul_le_mul_of_nonneg_right hr2_le hcoef_pos.le; linarith
  exact abs_lt.mpr ⟨by linarith [(hbounds (m + 1)).1], hlt⟩

/-- **Strict stability throughout `explicitStableTriangle`**: for all `-2 < z < 0` and
`z ≤ w ≤ 0`, `|explicitStabilityFn z w i| < 2` for every step `i ≥ 1`. -/
theorem abs_explicitStabilityFn_lt_two_of_triangle {z w : ℝ}
    (hz1 : -2 < z) (hz2 : z < 0) (hw1 : z ≤ w) (hw2 : w ≤ 0) {i : ℕ} (hi : 1 ≤ i) :
    |explicitStabilityFn z w i| < 2 := by
  rcases eq_or_lt_of_le hw2 with rfl | hw_lt
  · exact abs_explicitStabilityFn_w_zero_lt_two hz1 hz2 hi
  · by_cases hl1 : |2 + z + w / 2| + |1 + z - w / 2| ≤ 1
    · exact abs_lt_two_of_l1_le_one hz1 hz2 hw1 hw_lt hl1 hi
    · have hb_pos : 0 < 2 + z + w / 2 := by
        by_contra hle; have hb0 : 2 + z + w / 2 ≤ 0 := le_of_not_gt hle
        exact hl1 (by rcases le_or_gt (1 + z - w / 2) 0 with hc0 | hc0 <;>
          [rw [abs_of_nonpos hb0, abs_of_nonpos hc0];
            rw [abs_of_nonpos hb0, abs_of_pos hc0]] <;> linarith)
      have hc_pos : 0 < 1 + z - w / 2 := by
        by_contra hle; have hc0 : 1 + z - w / 2 ≤ 0 := le_of_not_gt hle
        exact hl1 (by rw [abs_of_pos hb_pos, abs_of_nonpos hc0]; linarith)
      have hc_lt1 : 1 + z - w / 2 < 1 := by linarith
      by_cases hD : 0 ≤ (2 + z + w / 2) ^ 2 - 4 * (1 + z - w / 2)
      · exact abs_lt_two_of_real_pos_roots hz2 hw_lt hb_pos hc_pos hD hi
      · have hdisc_pos : 0 < 4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2 := by linarith
        by_cases heps : (4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) / 4 <
            (1 - (2 + z + w / 2) / 2) ^ 2
        · let r : ℝ := (2 + z + w / 2) / 2
          let eps : ℝ := (4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) / 4
          let D : ℕ → ℝ :=
            fun k ↦ explicitStabilityFn z w (k + 1) - r * explicitStabilityFn z w k
          have hr0 : 0 < r := by dsimp [r]; linarith
          have hr1 : r < 1 := by dsimp [r]; linarith
          have heps_pos : 0 < eps := by dsimp [eps]; positivity
          have hstep_rec : ∀ k : ℕ,
              explicitStabilityFn z w (k + 1) = r * explicitStabilityFn z w k + D k ∧
                D (k + 1) = r * D k - eps * explicitStabilityFn z w k := by
            intro k; refine ⟨by dsimp [D]; ring, ?_⟩
            dsimp [D]; rw [explicitStabilityFn_recurrence]; dsimp [r, eps]; ring
          have hinv : ∀ k : ℕ, |explicitStabilityFn z w k| ≤ 2 ∧ |D k| < 2 * (1 - r) := by
            intro k; induction k with
            | zero =>
                refine ⟨by simp [explicitStabilityFn_zero], ?_⟩
                have hD0 : D 0 = -w / 2 := by
                  dsimp [D, r]; rw [explicitStabilityFn_zero, explicitStabilityFn_one]; ring
                rw [hD0, abs_of_pos (by linarith)]; dsimp [r]; linarith
            | succ k ih =>
                obtain ⟨hQ_rec, hD_rec⟩ := hstep_rec k
                have hQ_lt : |explicitStabilityFn z w (k + 1)| < 2 := by
                  rw [hQ_rec]
                  calc |r * explicitStabilityFn z w k + D k|
                      ≤ r * |explicitStabilityFn z w k| + |D k| := by
                        simpa [abs_mul, abs_of_pos hr0] using
                          abs_add_le (r * explicitStabilityFn z w k) (D k)
                    _ < 2 := by linarith [mul_le_mul_of_nonneg_left ih.1 hr0.le, ih.2]
                have hD_lt : |D (k + 1)| < 2 * (1 - r) := by
                  rw [hD_rec]
                  calc |r * D k - eps * explicitStabilityFn z w k|
                      ≤ r * |D k| + eps * |explicitStabilityFn z w k| := by
                        simpa [abs_mul, abs_of_pos hr0, abs_of_pos heps_pos] using
                          abs_sub (r * D k) (eps * explicitStabilityFn z w k)
                    _ < r * (2 * (1 - r)) + (1 - r) ^ 2 * 2 := by
                        have h1 := mul_lt_mul_of_pos_left ih.2 hr0
                        have h2 := mul_le_mul_of_nonneg_left ih.1 heps_pos.le
                        have h3 : eps * 2 < (1 - r) ^ 2 * 2 := by dsimp [eps, r]; linarith
                        linarith
                    _ = 2 * (1 - r) := by ring
                exact ⟨hQ_lt.le, hD_lt⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
          obtain ⟨hQ_rec, _⟩ := hstep_rec m; rw [hQ_rec]
          calc |r * explicitStabilityFn z w m + D m|
              ≤ r * |explicitStabilityFn z w m| + |D m| := by
                simpa [abs_mul, abs_of_pos hr0] using
                  abs_add_le (r * explicitStabilityFn z w m) (D m)
            _ < 2 := by linarith [mul_le_mul_of_nonneg_left (hinv m).1 hr0.le, (hinv m).2]
        · have hdisc_ge : (1 - (2 + z + w / 2) / 2) ^ 2 ≤
              (4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) / 4 := le_of_not_gt heps
          let a : ℝ := -z; let t : ℝ := -w
          have ha_pos : 0 < a := by dsimp [a]; linarith
          have ht_pos : 0 < t := by dsimp [t]; linarith
          have hta : t ≤ a := by dsimp [a, t]; linarith
          have h4t : 2 * a ^ 2 + 2 * a * t + t ^ 2 / 2 ≤ 4 * t := by
            have hid : 4 * ((4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) / 4 -
                (1 - (2 + z + w / 2) / 2) ^ 2) =
                4 * t - (2 * a ^ 2 + 2 * a * t + t ^ 2 / 2) := by
              dsimp [a, t]; ring
            linarith
          have hgap : (1 + z - w / 2) * (-z ^ 2 - z * w - 4 * w) <
              4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2 := by
            have hid_gap : (4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) -
                (1 + z - w / 2) * (-z ^ 2 - z * w - 4 * w) =
                (a - t / 2) * (4 * t - a ^ 2 - a * t) - t ^ 2 / 4 := by dsimp [a, t]; ring
            have hlin1 : 2 * t + t ^ 2 / 4 ≤ 4 * t - a ^ 2 - a * t := by linarith
            have hat_pos : 0 < a - t / 2 := by linarith
            have hmul := mul_le_mul_of_nonneg_left hlin1 hat_pos.le
            have hexp : (a - t / 2) * (2 * t + t ^ 2 / 4) - t ^ 2 / 4 =
                (2 * a * t - (5 / 4) * t ^ 2) + (a - t / 2) * t ^ 2 / 4 := by ring
            have h1 : 0 < 2 * a * t - (5 / 4) * t ^ 2 := by nlinarith
            have h3 : 0 < (a - t / 2) * t ^ 2 / 4 := by positivity
            linarith
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
          have hdecomp := explicitEnergy_sq_decomp (2 + z + w / 2) (1 + z - w / 2)
            (explicitStabilityFn z w m) (explicitStabilityFn z w (m + 1))
          rw [explicitEnergy_eval z w m] at hdecomp
          have hc_pow_le : (1 + z - w / 2) ^ m ≤ 1 := pow_le_one₀ hc_pos.le hc_lt1.le
          have hE0_pos : 0 < -z ^ 2 - z * w - 4 * w := by
            have hid : -z ^ 2 - z * w - 4 * w =
                (4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) + w ^ 2 / 4 := by ring
            rw [hid]; positivity
          have hsq_nn : 0 ≤ ((1 + z - w / 2) * explicitStabilityFn z w m -
              (2 + z + w / 2) / 2 * explicitStabilityFn z w (m + 1)) ^ 2 := sq_nonneg _
          have hmul_lt : ((4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) / 4) *
              explicitStabilityFn z w (m + 1) ^ 2 < 4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2 := by
            have hpow := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hc_pow_le hE0_pos.le) hc_pos.le
            linarith
          have hq_sq : explicitStabilityFn z w (m + 1) ^ 2 < 4 := by nlinarith
          have habs_sq : |explicitStabilityFn z w (m + 1)| ^ 2 < (2 : ℝ) ^ 2 := by
            rw [sq_abs]; linarith
          exact lt_of_pow_lt_pow_left₀ 2 zero_le_two habs_sq

/-- `explicitStableTriangle` is a subset of `explicitStabilityRegion`. -/
theorem explicitStableTriangle_subset_explicitStabilityRegion :
    explicitStableTriangle ⊆ explicitStabilityRegion := by
  rintro ⟨z, w⟩ hmem
  rw [explicitStableTriangle_def] at hmem
  rcases hmem with ⟨hz1, hz2, hw1, hw2⟩
  rw [explicitStabilityRegion_def]
  exact Or.inl ⟨hz2, hw2, fun i hi ↦ abs_explicitStabilityFn_lt_two_of_triangle hz1 hz2 hw1 hw2 hi⟩

private def overshootPair : ℕ → ℤ × ℤ
  | 0 => (2, 19800)
  | k + 1 => let p := overshootPair k; (p.2, 19601 * p.2 - 10000 * 9999 * p.1)

private lemma overshootPair_eq (k : ℕ) :
    ((overshootPair k).1 : ℝ) =
      (10000 : ℝ) ^ k * explicitStabilityFn (-(1 / 50)) (-(199 / 5000)) k ∧
    ((overshootPair k).2 : ℝ) =
      (10000 : ℝ) ^ (k + 1) * explicitStabilityFn (-(1 / 50)) (-(199 / 5000)) (k + 1) := by
  induction k with
  | zero =>
      simp only [overshootPair, pow_zero, one_mul, explicitStabilityFn_zero]
      rw [explicitStabilityFn_one]; norm_num
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change ((19601 * (overshootPair k).2 - 10000 * 9999 * (overshootPair k).1 : ℤ) : ℝ) = _
      push_cast; rw [ih.1, ih.2, explicitStabilityFn_recurrence]; ring

private lemma overshootPair_16 : 2 * (10000 : ℤ) ^ 16 < |(overshootPair 16).1| := by decide

/-- **Schur–Cohn transient-overshoot counterexample**: `(-1 / 50, -199 / 5000)` lies inside
`explicitSchurCohnTriangle` and converges to `0`, yet `|P_16(-1/50, -199/5000)| > 2`, so it lies
outside `explicitStabilityRegion`. -/
theorem schurCohnTriangle_overshoot_counterexample :
    let p : ℝ × ℝ := (-(1 / 50), -(199 / 5000))
    p ∈ explicitSchurCohnTriangle ∧
      Tendsto (explicitStabilityFn p.1 p.2) atTop (𝓝 0) ∧
      2 < |explicitStabilityFn p.1 p.2 16| ∧
      p ∉ explicitStabilityRegion := by
  intro p
  have hmem : p ∈ explicitSchurCohnTriangle := by rw [explicitSchurCohnTriangle_def]; norm_num
  have hlim : Tendsto (explicitStabilityFn p.1 p.2) atTop (𝓝 0) :=
    tendsto_explicitStabilityFn_zero_of_schurCohn (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hgt : 2 < |explicitStabilityFn p.1 p.2 16| := by
    have hZ : (2 * (10000 : ℝ) ^ 16) < |((overshootPair 16).1 : ℝ)| := by
      exact_mod_cast overshootPair_16
    rw [(overshootPair_eq 16).1, abs_mul, abs_of_pos (by positivity)] at hZ
    have hpos : (0 : ℝ) < (10000 : ℝ) ^ 16 := by positivity
    nlinarith
  have hnot : p ∉ explicitStabilityRegion := by
    intro hp
    rw [explicitStabilityRegion_def] at hp
    rcases hp with ⟨_, _, hbd⟩ | heq
    · linarith [hbd 16 (by norm_num)]
    · have h1 := congrArg Prod.fst heq; norm_num at h1
  exact ⟨hmem, hlim, hgt, hnot⟩

end TriangleStability

end Papers.arxiv_2306_12600
