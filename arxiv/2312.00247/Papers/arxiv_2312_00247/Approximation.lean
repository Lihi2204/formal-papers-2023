module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ecem Acar, Sevilay Kirci Serenbay, Saleem
   Yaseen Majeed Al Khalidy, "Note on approximation of truncated Baskakov operators by Fuzzy
   numbers", arXiv:2312.00247 (v1), https://arxiv.org/abs/2312.00247v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00247.Weights

/-!
# Direct Uniform Approximation Estimates for Truncated Max-Product Baskakov Operators

Quantitative uniform approximation bounds for the truncated max-product Baskakov operator
`truncatedBaskakovMaxProd` on `[0, 1]` and arbitrary compact intervals `[a, b]` (`a < b`),
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Sharp unit-interval estimate `truncatedBaskakovMaxProd_unit_sub_le_sharp` with constant `5`
  and `truncatedBaskakovMaxProd_unit_sub_le` (**Theorem 2 (i)**) with constant `24`
  in terms of `Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / Real.sqrt (n + 1))`.
- Improved `O(ω₁(f; 1 / n))` estimate `truncatedBaskakovMaxProd_unit_sub_le_of_concave_monotone`
  (**Theorem 2 (ii)**, repaired with `MonotoneOn f (Set.Icc 0 1)` as stated in the
  Introduction) for nonnegative concave nondecreasing functions on `[0, 1]`.
- Arbitrary compact interval `[a, b]` estimates `truncatedBaskakovMaxProd_sub_le_sharp`,
  `truncatedBaskakovMaxProd_sub_le` (**Theorem 6 (i)**), and
  `truncatedBaskakovMaxProd_sub_le_of_concave_monotone` (**Theorem 6 (ii)**).

## Main declarations
- `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_unit_sub_le_sharp`,
- `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_unit_sub_le`,
- `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_unit_sub_le_of_concave_monotone`,
- `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_sub_le_sharp`,
- `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_sub_le`,
- `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_sub_le_of_concave_monotone`.

## Source correspondence
- `main.tex`: Section 1 (`main.tex:151-153`), Section 3
  `Theorem 2` (`\label{t2}`, `main.tex:410-429`) and `Theorem 6` (`\label{t6}`,
  `main.tex:536-600`).

## Formalization Notes
- `Theorem 2 (ii)` (`\label{t2}`, `main.tex:422-428`) and `Theorem 6 (ii)` (`\label{t6}`,
  `main.tex:548-555`) omit the hypothesis that `f` is nondecreasing on `[0, 1]` / `[a, b]`,
  although the Introduction (`main.tex:151-153`) explicitly states that the `O(ω₁(f; 1/n))` order
  holds for nondecreasing concave functions (citing Bede–Coroianu–Gal, Corollary 4.5). For a
  decreasing concave function such as `f(x) = 1 - x`, `U_n^{(M)}(f)(1) - f(1) ~ 1/sqrt(n)`,
  violating `2 * ω₁(f; 1/n) = 2 / n`. Both theorems are formalized with `MonotoneOn f`.
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00247

open Set Finset

section UnitIntervalHelpers

private lemma exists_knot_index_unit {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j ≤ n - 2 ∧
      (j : ℝ) / ((n : ℝ) - 1) ≤ x ∧ x ≤ ((j : ℝ) + 1) / ((n : ℝ) - 1) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  let j : ℕ := min ⌊x * ((n : ℝ) - 1)⌋₊ (n - 2)
  refine ⟨j, Nat.min_le_right _ _, ?_, ?_⟩
  · have hj_le_floor : (j : ℝ) ≤ (⌊x * ((n : ℝ) - 1)⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_left _ _)
    have hfloor : (⌊x * ((n : ℝ) - 1)⌋₊ : ℝ) ≤ x * ((n : ℝ) - 1) :=
      Nat.floor_le (mul_nonneg hx.1 hn1.le)
    exact (div_le_iff₀ hn1).mpr (hj_le_floor.trans hfloor)
  · rcases le_total ⌊x * ((n : ℝ) - 1)⌋₊ (n - 2) with hle | hge
    · have hj_eq : j = ⌊x * ((n : ℝ) - 1)⌋₊ := Nat.min_eq_left hle
      rw [hj_eq]
      exact (le_div_iff₀ hn1).mpr (Nat.lt_floor_add_one (x * ((n : ℝ) - 1))).le
    · have hj_eq : j = n - 2 := Nat.min_eq_right hge
      rw [hj_eq, Nat.cast_sub (by omega), Nat.cast_ofNat]
      have hdiv1 : ((n : ℝ) - 2 + 1) / ((n : ℝ) - 1) = 1 := by
        rw [div_eq_one_iff_eq hn1.ne']; ring
      rw [hdiv1]
      exact hx.2

private lemma ratio_mul_oscillation_le_five {f : ℝ → ℝ}
    (hf_bdd : Bornology.IsBounded (f '' Set.Icc (0 : ℝ) 1))
    {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) (hk : k ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy0 : (j : ℝ) / ((n : ℝ) - 1) ≤ x) (hy1 : x ≤ ((j : ℝ) + 1) / ((n : ℝ) - 1)) :
    baskakovRatio 0 1 n k j x * |f ((k : ℝ) / n) - f x| ≤
      5 * Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / Real.sqrt ((n : ℝ) + 1)) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hδ_pos : 0 < 1 / Real.sqrt ((n : ℝ) + 1) := one_div_pos.mpr hsqrt_pos
  have hk_mem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hx0 : 0 + (1 - 0) * ((j : ℝ) / ((n : ℝ) - 1)) ≤ x := by simpa using hy0
  have hx1 : x ≤ 0 + (1 - 0) * (((j : ℝ) + 1) / ((n : ℝ) - 1)) := by simpa using hy1
  have hrat_nn : 0 ≤ baskakovRatio 0 1 n k j x := baskakovRatio_nonneg zero_lt_one n k j hx
  have hrat_le1 : baskakovRatio 0 1 n k j x ≤ 1 :=
    baskakovRatio_le_one zero_lt_one hn hj k hx0 hx1
  have hmom : baskakovRatio 0 1 n k j x * |(k : ℝ) / n - x| ≤ 4 / Real.sqrt ((n : ℝ) + 1) :=
    baskakovRatio_unit_mul_abs_sub_le hn hj hk hy0 hy1
  have hmod := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
    (convex_Icc (0 : ℝ) 1) hf_bdd hk_mem hx hδ_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmod
  let ω := Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / Real.sqrt ((n : ℝ) + 1))
  have hω_nn : 0 ≤ ω := Metric.modulusOfContinuityOn_nonneg _ _ _
  have hdiv_eq : |(k : ℝ) / n - x| / (1 / Real.sqrt ((n : ℝ) + 1)) =
      |(k : ℝ) / n - x| * Real.sqrt ((n : ℝ) + 1) := by
    rw [one_div, div_inv_eq_mul]
  have hprod4 : baskakovRatio 0 1 n k j x * |(k : ℝ) / n - x| * Real.sqrt ((n : ℝ) + 1) ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hmom hsqrt_pos.le
    rwa [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
  calc
    baskakovRatio 0 1 n k j x * |f ((k : ℝ) / n) - f x| ≤
        baskakovRatio 0 1 n k j x *
          ((1 + |(k : ℝ) / n - x| / (1 / Real.sqrt ((n : ℝ) + 1))) * ω) :=
      mul_le_mul_of_nonneg_left hmod hrat_nn
    _ = (baskakovRatio 0 1 n k j x +
          baskakovRatio 0 1 n k j x * |(k : ℝ) / n - x| * Real.sqrt ((n : ℝ) + 1)) * ω := by
      rw [hdiv_eq]; ring
    _ ≤ (1 + 4) * ω := mul_le_mul_of_nonneg_right (add_le_add hrat_le1 hprod4) hω_nn
    _ = 5 * ω := by ring

private lemma ratio_unit_zero_le_pow {n s : ℕ} (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / ((n : ℝ) - 1)) :
    baskakovRatio 0 1 n s 0 x ≤ (3 / 4 : ℝ) ^ (s - 1) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have h1x : 0 < 1 + x := by linarith
  have hx_le1 : x ≤ 1 := hx1.trans ((div_le_one hn1).mpr (by linarith))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs1
  have hm_eq : 1 + m - 1 = m := Nat.add_sub_cancel_left 1 m
  rw [hm_eq]
  clear hs1 hm_eq
  induction m with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    exact baskakovRatio_le_one zero_lt_one hn (Nat.zero_le _) 1
      (by simpa using hx0) (by simpa using hx1)
  | succ m ih =>
    have hidx : 1 + (m + 1) = (m + 1) + 1 := by omega
    rw [hidx, pow_succ, baskakovRatio_def,
      baskakovWeight_unit_succ (by omega) (m + 1) (by linarith),
      mul_div_right_comm, ← baskakovRatio_def]
    have hstep : (((n + (m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * (x / (1 + x))) ≤ 3 / 4 := by
      have hx_frac : x / (1 + x) ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ h1x hn_pos]
        have hx_cross : x * ((n : ℝ) - 1) ≤ 1 := (le_div_iff₀ hn1).mp hx1
        linarith
      have hcoef : ((n + (m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * (1 / (n : ℝ)) ≤ 3 / 4 := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left hx_frac (by positivity)).trans hcoef
    have hih : baskakovRatio 0 1 n (m + 1) 0 x ≤ (3 / 4 : ℝ) ^ m := by
      simpa [Nat.add_comm 1 m] using ih (by omega)
    exact mul_le_mul hih hstep (by positivity) (by positivity)

private lemma three_fourths_pow_mul_succ_le_two (m : ℕ) :
    (3 / 4 : ℝ) ^ m * ((m : ℝ) + 1) ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    · rcases eq_or_ne m 1 with rfl | hm1
      · norm_num
      · rcases eq_or_ne m 2 with rfl | hm2
        · norm_num
        · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
          have hstep : (3 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ≤ (m : ℝ) + 1 := by
            push_cast; linarith
          calc
            (3 / 4 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1) =
                (3 / 4 : ℝ) ^ m * ((3 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) := by
              rw [pow_succ]; ring
            _ ≤ (3 / 4 : ℝ) ^ m * ((m : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
            _ ≤ 2 := ih

private lemma concave_unit_nat_div_le {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    f ((s : ℝ) / n) ≤ f 0 + (s : ℝ) * (f (1 / (n : ℝ)) - f 0) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_ge1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs1
  have hsn_le : (s : ℝ) ≤ n := Nat.cast_le.mpr hsn
  have hs_mem : (s : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs_pos.le hn_pos.le, (div_le_one hn_pos).mpr hsn_le⟩
  have hb_nn : 0 ≤ 1 / (s : ℝ) := by positivity
  have ha_nn : 0 ≤ 1 - 1 / (s : ℝ) := sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_ge1)
  have hcomb : (1 - 1 / (s : ℝ)) • (0 : ℝ) + (1 / (s : ℝ)) • ((s : ℝ) / n) = 1 / (n : ℝ) := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hs_pos.ne', hn_pos.ne']
  have hconc := hf_conc.2 ⟨le_rfl, zero_le_one⟩ hs_mem ha_nn hb_nn (sub_add_cancel 1 _)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hs_pos.le
  have hsimp : (s : ℝ) * ((1 - 1 / (s : ℝ)) * f 0 + (1 / (s : ℝ)) * f ((s : ℝ) / n)) =
      ((s : ℝ) - 1) * f 0 + f ((s : ℝ) / n) := by
    field_simp [hs_pos.ne']
  linarith

private lemma ratio_unit_pos_knot_mul_div_le_one {n j s : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hj : j ≤ n - 2) (hs1 : 1 ≤ s) {x : ℝ}
    (hy0 : (j : ℝ) / ((n : ℝ) - 1) ≤ x) (hy1 : x ≤ ((j : ℝ) + 1) / ((n : ℝ) - 1)) :
    baskakovRatio 0 1 n (j + s) j x * ((((j + s : ℕ) : ℝ) / n) / x) ≤ 1 := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hj_le : (j : ℝ) ≤ (n : ℝ) - 2 := by
    have := Nat.cast_le (α := ℝ).mpr hj
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hj_pos hn1) hy0
  have h1x : 0 < 1 + x := by linarith
  have hx_le1 : x ≤ 1 := hy1.trans ((div_le_one hn1).mpr (by linarith))
  have hinv_le : 1 / (1 + x) ≤ ((n : ℝ) - 1) / ((n : ℝ) + (j : ℝ) - 1) := by
    rw [div_le_div_iff₀ h1x (by linarith)]
    have hy0_cross : (j : ℝ) ≤ x * ((n : ℝ) - 1) := (div_le_iff₀ hn1).mp hy0
    nlinarith
  have hfrac_le : x / (1 + x) ≤ ((j : ℝ) + 1) / ((n : ℝ) + (j : ℝ)) := by
    rw [div_le_div_iff₀ h1x (by linarith)]
    have hy1_cross : x * ((n : ℝ) - 1) ≤ (j : ℝ) + 1 := (le_div_iff₀ hn1).mp hy1
    nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs1
  have hidx_m : j + (1 + m) = (j + 1) + m := by omega
  rw [hidx_m]
  clear hs1 hidx_m
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) j (by linarith),
      mul_div_cancel_left₀ _ (baskakovWeight_unit_knot_pos hn hj hy0).ne']
    have hsimp : (((n + (j : ℝ)) / ((j : ℝ) + 1)) * (x / (1 + x))) *
        ((((j + 1 : ℕ) : ℝ) / (n : ℝ)) / x) =
        ((n + (j : ℝ)) / (n : ℝ)) * (1 / (1 + x)) := by
      push_cast; field_simp [hx_pos.ne', hn_pos.ne', h1x.ne']
    rw [hsimp]
    calc
      ((n + (j : ℝ)) / (n : ℝ)) * (1 / (1 + x)) ≤
          ((n + (j : ℝ)) / (n : ℝ)) * (((n : ℝ) - 1) / ((n : ℝ) + (j : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (mul_pos hn_pos (by linarith))]
        nlinarith
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.zero_add]
      rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) (j + 1) (by linarith),
        baskakovWeight_unit_succ (by omega) j (by linarith),
        mul_assoc, mul_div_cancel_left₀ _ (baskakovWeight_unit_knot_pos hn hj hy0).ne']
      let y₀ : ℝ := ((j : ℝ) + 1) / ((n : ℝ) - 1)
      have hy₀_nn : 0 ≤ y₀ := div_nonneg (by positivity) hn1.le
      have hy₀_le1 : y₀ ≤ 1 := (div_le_one hn1).mpr (by linarith)
      have hquad_mono : x / (1 + x) ^ 2 ≤ y₀ / (1 + y₀) ^ 2 := by
        have h1y₀ : 0 < 1 + y₀ := by linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos h1x) (sq_pos_of_pos h1y₀)]
        have hxy₀_le1 : x * y₀ ≤ 1 :=
          (mul_le_of_le_one_left hy₀_nn hx_le1).trans hy₀_le1
        have hdiff : 0 ≤ (y₀ - x) * (1 - x * y₀) :=
          mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hxy₀_le1)
        nlinarith
      have hy₀_val : y₀ / (1 + y₀) ^ 2 =
          (((j : ℝ) + 1) * ((n : ℝ) - 1)) / ((n : ℝ) + (j : ℝ)) ^ 2 := by
        dsimp [y₀]
        have h1y₀ : 1 + ((j : ℝ) + 1) / ((n : ℝ) - 1) = ((n : ℝ) + (j : ℝ)) / ((n : ℝ) - 1) := by
          rw [one_add_div hn1.ne']; ring
        rw [h1y₀, div_pow, div_div_div_eq]
        have hsq_pos : ((n : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hn1.ne'
        have hnj_sq : ((n : ℝ) + (j : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
        field_simp
      have hsimp2 : ((((n + (j : ℝ)) / ((j : ℝ) + 1)) * (x / (1 + x))) *
          (((n + ((j + 1 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ) + 1)) * (x / (1 + x)))) *
          (((((j + 1) + 1 : ℕ) : ℝ) / (n : ℝ)) / x) =
          (((n : ℝ) + (j : ℝ)) * ((n : ℝ) + (j : ℝ) + 1) / ((n : ℝ) * ((j : ℝ) + 1))) *
            (x / (1 + x) ^ 2) := by
        push_cast; field_simp [hx_pos.ne', hn_pos.ne', h1x.ne']; ring
      rw [hsimp2]
      calc
        (((n : ℝ) + (j : ℝ)) * ((n : ℝ) + (j : ℝ) + 1) / ((n : ℝ) * ((j : ℝ) + 1))) *
            (x / (1 + x) ^ 2) ≤
            (((n : ℝ) + (j : ℝ)) * ((n : ℝ) + (j : ℝ) + 1) / ((n : ℝ) * ((j : ℝ) + 1))) *
              ((((j : ℝ) + 1) * ((n : ℝ) - 1)) / ((n : ℝ) + (j : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad_mono.trans_eq hy₀_val) (by positivity)
        _ = (((n : ℝ) - 1) * ((n : ℝ) + (j : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + (j : ℝ))) := by
          have hnj_ne : (n : ℝ) + (j : ℝ) ≠ 0 := by positivity
          have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn_pos.ne', hnj_ne, hj1_ne]
        _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have hidx_s : (j + 1) + (m + 1) = ((j + 1) + m) + 1 := by omega
      rw [hidx_s, baskakovRatio_def,
        baskakovWeight_unit_succ (by omega) ((j + 1) + m) (by linarith),
        mul_div_right_comm, ← baskakovRatio_def]
      have hsplit : (baskakovRatio 0 1 n ((j + 1) + m) j x *
          (((n + (((j + 1) + m : ℕ) : ℝ)) / ((((j + 1) + m : ℕ) : ℝ) + 1)) * (x / (1 + x)))) *
          (((((j + 1) + m + 1 : ℕ) : ℝ) / (n : ℝ)) / x) =
          (baskakovRatio 0 1 n ((j + 1) + m) j x * (((((j + 1) + m : ℕ) : ℝ) / (n : ℝ)) / x)) *
            (((n + (((j + 1) + m : ℕ) : ℝ)) / (((j + 1) + m : ℕ) : ℝ)) * (x / (1 + x))) := by
        push_cast; field_simp [hx_pos.ne', hn_pos.ne', h1x.ne']
      rw [hsplit]
      have hstep_ge2 : ((n + (((j + 1) + m : ℕ) : ℝ)) / (((j + 1) + m : ℕ) : ℝ)) *
          (x / (1 + x)) ≤ 1 := by
        calc
          ((n + (((j + 1) + m : ℕ) : ℝ)) / (((j + 1) + m : ℕ) : ℝ)) * (x / (1 + x)) ≤
              ((n + (((j + 1) + m : ℕ) : ℝ)) / (((j + 1) + m : ℕ) : ℝ)) *
                (((j : ℝ) + 1) / ((n : ℝ) + (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac_le (by positivity)
          _ ≤ 1 := by
            push_cast
            rw [div_mul_div_comm, div_le_one (by positivity)]
            nlinarith
      exact (mul_le_of_le_one_left (by positivity) ih).trans hstep_ge2

end UnitIntervalHelpers

section UnitIntervalEstimates

/-- Sharp direct uniform approximation estimate on `[0, 1]` with constant `5`. -/
theorem truncatedBaskakovMaxProd_unit_sub_le_sharp (f : ℝ → ℝ)
    (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |truncatedBaskakovMaxProd f 0 1 n x - f x| ≤
      5 * Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / Real.sqrt ((n : ℝ) + 1)) := by
  obtain ⟨j, hj, hy0, hy1⟩ := exists_knot_index_unit hn hx
  have hx0 : 0 + (1 - 0) * ((j : ℝ) / ((n : ℝ) - 1)) ≤ x := by simpa using hy0
  have hx1 : x ≤ 0 + (1 - 0) * (((j : ℝ) + 1) / ((n : ℝ) - 1)) := by simpa using hy1
  have hf_bdd : Bornology.IsBounded (f '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [truncatedBaskakovMaxProd_eq_sup'_ratio f zero_lt_one hn hj hx0 hx1]
  simp only [zero_add, sub_zero, one_mul]
  let M := 5 * Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / Real.sqrt ((n : ℝ) + 1))
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add']
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_mem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_le)⟩
    have hrat_nn : 0 ≤ baskakovRatio 0 1 n k j x := baskakovRatio_nonneg zero_lt_one n k j hx
    have hrat_le1 : baskakovRatio 0 1 n k j x ≤ 1 :=
      baskakovRatio_le_one zero_lt_one hn hj k hx0 hx1
    have hosc := ratio_mul_oscillation_le_five hf_bdd hn hj hk_le hx hy0 hy1
    have hdiff : baskakovRatio 0 1 n k j x * (f ((k : ℝ) / n) - f x) ≤ M :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hrat_nn).trans hosc
    have hbase : baskakovRatio 0 1 n k j x * f x ≤ f x :=
      mul_le_of_le_one_left (hf_nonneg x hx) hrat_le1
    linarith [show baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) =
      baskakovRatio 0 1 n k j x * (f ((k : ℝ) / n) - f x) +
        baskakovRatio 0 1 n k j x * f x by ring]
  · have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hwj : baskakovWeight 0 1 n j x ≠ 0 := (baskakovWeight_unit_knot_pos hn hj hy0).ne'
    have hle_sup : f ((j : ℝ) / n) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) := by
      calc
        f ((j : ℝ) / n) = baskakovRatio 0 1 n j j x * f ((j : ℝ) / n) := by
          rw [baskakovRatio_self n j hwj, one_mul]
        _ ≤ _ := Finset.le_sup' (fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n)) hj_mem
    have hosc := ratio_mul_oscillation_le_five hf_bdd hn hj (by omega : j ≤ n) hx hy0 hy1
    rw [baskakovRatio_self n j hwj, one_mul, abs_sub_comm] at hosc
    linarith [le_abs_self (f x - f ((j : ℝ) / n))]

/-- **Theorem 2 (i)** (`\label{t2}`, `main.tex:414-420`): direct uniform approximation estimate on
`[0, 1]` with constant `24`. -/
theorem truncatedBaskakovMaxProd_unit_sub_le (f : ℝ → ℝ)
    (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |truncatedBaskakovMaxProd f 0 1 n x - f x| ≤
      24 * Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / Real.sqrt ((n : ℝ) + 1)) :=
  (truncatedBaskakovMaxProd_unit_sub_le_sharp f hf_nonneg hf_cont hn hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Metric.modulusOfContinuityOn_nonneg _ _ _))

/-- **Theorem 2 (ii)** (`\label{t2}`, `main.tex:422-428`, repaired with `MonotoneOn f (Set.Icc 0 1)`
as in Introduction `main.tex:152`): improved `O(ω₁(f; 1 / n))` uniform approximation estimate on
`[0, 1]` for nonnegative concave nondecreasing functions. -/
theorem truncatedBaskakovMaxProd_unit_sub_le_of_concave_monotone (f : ℝ → ℝ)
    (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hf_mono : MonotoneOn f (Set.Icc 0 1))
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |truncatedBaskakovMaxProd f 0 1 n x - f x| ≤
      2 * Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / (n : ℝ)) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hf_bdd : Bornology.IsBounded (f '' Set.Icc (0 : ℝ) 1) := by
    refine (isCompact_Icc (a := f 0) (b := f 1)).isBounded.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hf_mono ⟨le_rfl, zero_le_one⟩ hy hy.1, hf_mono hy ⟨zero_le_one, le_rfl⟩ hy.2⟩
  obtain ⟨j, hj, hy0, hy1⟩ := exists_knot_index_unit hn hx
  have hx0 : 0 + (1 - 0) * ((j : ℝ) / ((n : ℝ) - 1)) ≤ x := by simpa using hy0
  have hx1 : x ≤ 0 + (1 - 0) * (((j : ℝ) + 1) / ((n : ℝ) - 1)) := by simpa using hy1
  rw [truncatedBaskakovMaxProd_eq_sup'_ratio f zero_lt_one hn hj hx0 hx1]
  simp only [zero_add, sub_zero, one_mul]
  let ω := Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / (n : ℝ))
  have hω_nn : 0 ≤ ω := Metric.modulusOfContinuityOn_nonneg _ _ _
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add']
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_mem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_le)⟩
    have hrat_nn : 0 ≤ baskakovRatio 0 1 n k j x := baskakovRatio_nonneg zero_lt_one n k j hx
    have hrat_le1 : baskakovRatio 0 1 n k j x ≤ 1 :=
      baskakovRatio_le_one zero_lt_one hn hj k hx0 hx1
    rcases le_or_gt k j with hkj | hjk
    · have hkx : (k : ℝ) / n ≤ x :=
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hkj) hn_pos.le).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hn1 (by linarith))).trans hy0
      have hfk_le : f ((k : ℝ) / n) ≤ f x := hf_mono hk_mem hx hkx
      calc
        baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) ≤ 1 * f x :=
          mul_le_mul hrat_le1 hfk_le (hf_nonneg _ hk_mem) zero_le_one
        _ ≤ f x + 2 * ω := by linarith
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
      have hs1 : 1 ≤ s := by omega
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simp only [Nat.zero_add] at hk_le hk_mem hrat_nn hrat_le1 hy1 ⊢
        have hconc := concave_unit_nat_div_le hf_conc hs1 hk_le
        have h1n_mem : 1 / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩
        have hf10 : f (1 / (n : ℝ)) - f 0 ≤ ω :=
          (le_abs_self _).trans <| by
            simpa [Real.norm_eq_abs] using Metric.norm_sub_le_modulusOfContinuityOn hf_bdd
              h1n_mem ⟨le_rfl, zero_le_one⟩ (by simp)
        have hf0_le : f 0 ≤ f x := hf_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
        have hfs_le : f ((s : ℝ) / n) ≤ f x + (s : ℝ) * ω := by
          have hmul := mul_le_mul_of_nonneg_left hf10 (Nat.cast_nonneg (α := ℝ) s)
          linarith
        have hpow := ratio_unit_zero_le_pow hn hs1 hk_le hx.1 (by simpa using hy1)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs1
        have hm_sub : 1 + m - 1 = m := Nat.add_sub_cancel_left 1 m
        rw [hm_sub] at hpow
        have hpow_mul : baskakovRatio 0 1 n (1 + m) 0 x * ((1 + m : ℕ) : ℝ) ≤ 2 := by
          calc
            baskakovRatio 0 1 n (1 + m) 0 x * ((1 + m : ℕ) : ℝ) ≤
                (3 / 4 : ℝ) ^ m * ((1 + m : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
            _ = (3 / 4 : ℝ) ^ m * ((m : ℝ) + 1) := by push_cast; ring
            _ ≤ 2 := three_fourths_pow_mul_succ_le_two m
        calc
          baskakovRatio 0 1 n (1 + m) 0 x * f (((1 + m : ℕ) : ℝ) / n) ≤
              baskakovRatio 0 1 n (1 + m) 0 x * (f x + ((1 + m : ℕ) : ℝ) * ω) :=
            mul_le_mul_of_nonneg_left hfs_le hrat_nn
          _ = baskakovRatio 0 1 n (1 + m) 0 x * f x +
                (baskakovRatio 0 1 n (1 + m) 0 x * ((1 + m : ℕ) : ℝ)) * ω := by ring
          _ ≤ f x + 2 * ω :=
            add_le_add (mul_le_of_le_one_left (hf_nonneg x hx) hrat_le1)
              (mul_le_mul_of_nonneg_right hpow_mul hω_nn)
      · rcases le_or_gt (((j + s : ℕ) : ℝ) / n) x with hzx | hxz
        · have hfz_le : f (((j + s : ℕ) : ℝ) / n) ≤ f x := hf_mono hk_mem hx hzx
          calc
            baskakovRatio 0 1 n (j + s) j x * f (((j + s : ℕ) : ℝ) / n) ≤ 1 * f x :=
              mul_le_mul hrat_le1 hfz_le (hf_nonneg _ hk_mem) zero_le_one
            _ ≤ f x + 2 * ω := by linarith
        · let z : ℝ := ((j + s : ℕ) : ℝ) / n
          have hx_pos : 0 < x :=
            lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hj1) hn1) hy0
          have hz_pos : 0 < z := hx_pos.trans hxz
          have ha_nn : 0 ≤ 1 - x / z := sub_nonneg.mpr ((div_le_one hz_pos).mpr hxz.le)
          have hb_nn : 0 ≤ x / z := div_nonneg hx_pos.le hz_pos.le
          have hcomb : (1 - x / z) • (0 : ℝ) + (x / z) • z = x := by
            simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hz_pos.ne']
          have hconc := hf_conc.2 ⟨le_rfl, zero_le_one⟩ hk_mem ha_nn hb_nn (sub_add_cancel 1 _)
          rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
          have h0_nn : 0 ≤ (1 - x / z) * f 0 :=
            mul_nonneg ha_nn (hf_nonneg 0 ⟨le_rfl, zero_le_one⟩)
          have hfz_le : f z ≤ (z / x) * f x := by
            have hxz_fz : (x / z) * f z ≤ f x := by linarith
            have hmul := mul_le_mul_of_nonneg_left hxz_fz (div_nonneg hz_pos.le hx_pos.le)
            have hcancel : (z / x) * ((x / z) * f z) = f z := by
              field_simp [hx_pos.ne', hz_pos.ne']
            linarith
          have hrat_z : baskakovRatio 0 1 n (j + s) j x * (z / x) ≤ 1 :=
            ratio_unit_pos_knot_mul_div_le_one hn hj1 hj hs1 hy0 hy1
          calc
            baskakovRatio 0 1 n (j + s) j x * f z ≤
                baskakovRatio 0 1 n (j + s) j x * ((z / x) * f x) :=
              mul_le_mul_of_nonneg_left hfz_le hrat_nn
            _ = (baskakovRatio 0 1 n (j + s) j x * (z / x)) * f x := by ring
            _ ≤ 1 * f x := mul_le_mul_of_nonneg_right hrat_z (hf_nonneg x hx)
            _ ≤ f x + 2 * ω := by linarith
  · have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hwj : baskakovWeight 0 1 n j x ≠ 0 := (baskakovWeight_unit_knot_pos hn hj hy0).ne'
    have hle_sup : f ((j : ℝ) / n) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) := by
      calc
        f ((j : ℝ) / n) = baskakovRatio 0 1 n j j x * f ((j : ℝ) / n) := by
          rw [baskakovRatio_self n j hwj, one_mul]
        _ ≤ _ := Finset.le_sup' (fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n)) hj_mem
    have hj_le : (j : ℝ) ≤ (n : ℝ) - 2 := by
      have := Nat.cast_le (α := ℝ).mpr hj
      rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
    have hj_low : (j : ℝ) / n ≤ x :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hn1 (by linarith)).trans hy0
    have hj_diff : x - (j : ℝ) / n ≤ ((2 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
      have hdiff1 : ((j : ℝ) + 1) / ((n : ℝ) - 1) - (j : ℝ) / n ≤ 2 / (n : ℝ) := by
        rw [div_sub_div _ _ hn1.ne' hn_pos.ne', div_le_div_iff₀ (mul_pos hn1 hn_pos) hn_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      push_cast; rw [mul_one_div]; linarith
    have hj_mem_Icc : (j : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg j) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega : j ≤ n))⟩
    have hdist : dist x ((j : ℝ) / n) ≤ ((2 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj_low)]
      exact hj_diff
    have hosc := (Metric.norm_sub_le_modulusOfContinuityOn hf_bdd hx hj_mem_Icc hdist).trans
      (Metric.modulusOfContinuityOn_nat_mul_le (convex_Icc (0 : ℝ) 1) hf_bdd 2 (by positivity))
    rw [Real.norm_eq_abs] at hosc
    push_cast at hosc
    linarith [le_abs_self (f x - f ((j : ℝ) / n))]

end UnitIntervalEstimates

section ArbitraryIntervalEstimates

private lemma affine_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a + (b - a) * t ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

private lemma modulusOfContinuityOn_affine_Icc_le (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_bdd : Bornology.IsBounded (f '' Set.Icc a b)) {δ : ℝ} (hδ : 0 < δ) :
    Metric.modulusOfContinuityOn (fun t ↦ f (a + (b - a) * t)) (Set.Icc 0 1) δ ≤
      (1 + (⌊b - a⌋₊ : ℝ)) * Metric.modulusOfContinuityOn f (Set.Icc a b) δ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let h : ℝ → ℝ := fun t ↦ f (a + (b - a) * t)
  have hh_bdd : Bornology.IsBounded (h '' Set.Icc (0 : ℝ) 1) := by
    refine hf_bdd.subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨a + (b - a) * t, affine_mem_Icc hab ht, rfl⟩
  have hstep1 : Metric.modulusOfContinuityOn h (Set.Icc 0 1) δ ≤
      Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) * δ) := by
    rw [Metric.modulusOfContinuityOn_le_iff hh_bdd
      (Metric.modulusOfContinuityOn_nonneg _ _ _), max_eq_right hδ.le]
    intro t₁ ht₁ t₂ ht₂ ht12
    have hdist : dist (a + (b - a) * t₁) (a + (b - a) * t₂) ≤ (b - a) * δ := by
      have heq : a + (b - a) * t₁ - (a + (b - a) * t₂) = (b - a) * (t₁ - t₂) := by ring
      rw [Real.dist_eq, heq, abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using ht12) hba.le
    exact Metric.norm_sub_le_modulusOfContinuityOn hf_bdd
      (affine_mem_Icc hab ht₁) (affine_mem_Icc hab ht₂) hdist
  exact hstep1.trans
    (Metric.modulusOfContinuityOn_mul_le_one_add_floor (convex_Icc a b) hf_bdd (b - a) hδ)

/-- Sharp direct uniform approximation estimate on `[a, b]` (`a < b`) with constant `5`. -/
theorem truncatedBaskakovMaxProd_sub_le_sharp (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |truncatedBaskakovMaxProd f a b n x - f x| ≤
      5 * (1 + (⌊b - a⌋₊ : ℝ)) *
        Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hδ_pos : 0 < 1 / Real.sqrt ((n : ℝ) + 1) := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  let h : ℝ → ℝ := fun t ↦ f (a + (b - a) * t)
  have hh_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t := fun t ht ↦
    hf_nonneg _ (affine_mem_Icc hab ht)
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    hf_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht ↦ affine_mem_Icc hab ht
  have hf_bdd : Bornology.IsBounded (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
  let y : ℝ := (x - a) / (b - a)
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have hx_eq : a + (b - a) * y = x := by simp [y, mul_div_cancel₀ _ hba.ne']
  rw [← hx_eq, truncatedBaskakovMaxProd_affine hab.ne]
  have hunit := truncatedBaskakovMaxProd_unit_sub_le_sharp h hh_nonneg hh_cont hn hy_mem
  have hmod := modulusOfContinuityOn_affine_Icc_le f hab hf_bdd hδ_pos
  calc
    |truncatedBaskakovMaxProd h 0 1 n y - h y| ≤
        5 * Metric.modulusOfContinuityOn h (Set.Icc 0 1) (1 / Real.sqrt ((n : ℝ) + 1)) := hunit
    _ ≤ 5 * ((1 + (⌊b - a⌋₊ : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hmod (by norm_num)
    _ = 5 * (1 + (⌊b - a⌋₊ : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1)) := by ring

/-- **Theorem 6 (i)** (`\label{t6}`, `main.tex:540-546`): direct uniform approximation estimate on
`[a, b]` (`a < b`) with constant `24`. -/
theorem truncatedBaskakovMaxProd_sub_le (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |truncatedBaskakovMaxProd f a b n x - f x| ≤
      24 * (1 + (⌊b - a⌋₊ : ℝ)) *
        Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1)) := by
  have hfac_nn : 0 ≤ (1 + (⌊b - a⌋₊ : ℝ)) *
      Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1)) :=
    mul_nonneg (by positivity) (Metric.modulusOfContinuityOn_nonneg _ _ _)
  calc
    |truncatedBaskakovMaxProd f a b n x - f x| ≤
        5 * ((1 + (⌊b - a⌋₊ : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1))) := by
      simpa [mul_assoc] using truncatedBaskakovMaxProd_sub_le_sharp f hab hf_nonneg hf_cont hn hx
    _ ≤ 24 * ((1 + (⌊b - a⌋₊ : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right (by norm_num) hfac_nn
    _ = 24 * (1 + (⌊b - a⌋₊ : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1)) := by ring

/-- **Theorem 6 (ii)** (`\label{t6}`, `main.tex:548-555`, repaired with `MonotoneOn f (Set.Icc a b)`
as in Introduction `main.tex:152`): improved `O(ω₁(f; 1 / n))` uniform approximation estimate on
`[a, b]` (`a < b`) for nonnegative concave nondecreasing functions. -/
theorem truncatedBaskakovMaxProd_sub_le_of_concave_monotone (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_conc : ConcaveOn ℝ (Set.Icc a b) f)
    (hf_mono : MonotoneOn f (Set.Icc a b))
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |truncatedBaskakovMaxProd f a b n x - f x| ≤
      2 * (1 + (⌊b - a⌋₊ : ℝ)) *
        Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / (n : ℝ)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  let h : ℝ → ℝ := fun t ↦ f (a + (b - a) * t)
  have hh_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t := fun t ht ↦
    hf_nonneg _ (affine_mem_Icc hab ht)
  have hh_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
    have haff : a + (b - a) * (c₁ • t₁ + c₂ • t₂) =
        c₁ • (a + (b - a) * t₁) + c₂ • (a + (b - a) * t₂) := by
      simp only [smul_eq_mul]
      linear_combination a * hc.symm
    dsimp only [h]
    rw [haff]
    exact hf_conc.2 (affine_mem_Icc hab ht₁) (affine_mem_Icc hab ht₂) hc₁ hc₂ hc
  have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ hle ↦
    hf_mono (affine_mem_Icc hab ht₁) (affine_mem_Icc hab ht₂)
      (add_le_add_right (mul_le_mul_of_nonneg_left hle hba.le) a)
  have hf_bdd : Bornology.IsBounded (f '' Set.Icc a b) := by
    refine (isCompact_Icc (a := f a) (b := f b)).isBounded.subset ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hf_mono ⟨le_rfl, hab.le⟩ hu hu.1, hf_mono hu ⟨hab.le, le_rfl⟩ hu.2⟩
  let y : ℝ := (x - a) / (b - a)
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have hx_eq : a + (b - a) * y = x := by simp [y, mul_div_cancel₀ _ hba.ne']
  rw [← hx_eq, truncatedBaskakovMaxProd_affine hab.ne]
  have hunit :=
    truncatedBaskakovMaxProd_unit_sub_le_of_concave_monotone h hh_nonneg hh_conc hh_mono hn hy_mem
  have hmod := modulusOfContinuityOn_affine_Icc_le f hab hf_bdd hδ_pos
  calc
    |truncatedBaskakovMaxProd h 0 1 n y - h y| ≤
        2 * Metric.modulusOfContinuityOn h (Set.Icc 0 1) (1 / (n : ℝ)) := hunit
    _ ≤ 2 * ((1 + (⌊b - a⌋₊ : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hmod (by norm_num)
    _ = 2 * (1 + (⌊b - a⌋₊ : ℝ)) *
          Metric.modulusOfContinuityOn f (Set.Icc a b) (1 / (n : ℝ)) := by ring

end ArbitraryIntervalEstimates

end Papers.arxiv_2312_00247
