module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00626.AlternatingRates

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Concluding Hypergeometric Recurrences and Series Evaluations

Formalization of Section 5 (`\section{Conclusion}`) of Campbell and Levrie (`arXiv:2305.00626`):
the `{}_4F_3(1)` recurrences yielding Mohammed's and Wedeniwski's series for `aperyConst`, and the
symmetric `{}_3F_2(1)` recurrences yielding fast series for `√2 / 2` and `π ^ 2 / 2`.

## Main declarations

* `genHypergeom_four_three_cubed_step2`, `genHypergeom_four_three_cubed_shift_x`.
* `hasSum_mohammed_apery`, `hasSum_wedeniwski_apery`.
* `genHypergeom_three_two_half_shift_y`.
* `hasSum_concluding_sqrt2_div_two`, `hasSum_concluding_pi_sq_div_two`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`), Section 5.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped Nat Topology

namespace Papers.arxiv_2305_00626

/-! ### Common polynomial, asymptotic, Pochhammer, Gamma, and binomial helpers -/

section Helpers

private def evalPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

private lemma Tendsto.exists_eventually_abs_le {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto g atTop (𝓝 L)) : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g j| ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg 1 zero_lt_one
  refine ⟨|L| + 1, eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩⟩
  have h1 := hN j hj; rw [Real.dist_eq] at h1; linarith [abs_sub_abs_le_abs_sub (g j) L]

private lemma tendsto_of_ne_zero {f g : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (h : ∀ j : ℕ, (j : ℝ) ≠ 0 → f j = g j) : Tendsto f atTop (𝓝 L) :=
  hg.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with j hj
    exact (h j (Nat.cast_ne_zero.mpr hj)).symm

private lemma exists_abs_le_of_ne_zero {f g : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (h : ∀ j : ℕ, (j : ℝ) ≠ 0 → f j = g j) : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f j| ≤ M :=
  Tendsto.exists_eventually_abs_le (tendsto_of_ne_zero hg h)

private lemma tendsto_inv_nat_pow_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [zero_pow (by omega : m ≠ 0)] using h1.pow m

private lemma tendsto_affine_div_nat (a b : ℝ) :
    Tendsto (fun j : ℕ ↦ (a * (j : ℝ) + b) / (j : ℝ)) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a)).add
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul b)
  rw [mul_zero, add_zero] at h
  exact tendsto_of_ne_zero h fun j hj0 ↦ by simp only [Function.comp_apply]; field_simp [hj0]

private lemma tendsto_evalPoly_div_pow (cs : List ℝ) (n0 : ℝ) (d : ℕ) (hd : cs.length ≤ d + 1) :
    Tendsto (fun j : ℕ ↦ evalPoly cs (n0 + j) / (j : ℝ) ^ d) atTop (𝓝 (cs.getD d 0)) := by
  induction cs generalizing d with
  | nil => simp [evalPoly]
  | cons c rest ih =>
    simp only [List.length_cons] at hd
    cases d with
    | zero => cases rest with | nil => simp [evalPoly] | cons _ _ => simp at hd
    | succ d' =>
      simp only [List.getD_cons_succ]
      have h1 : Tendsto (fun j : ℕ ↦ c * ((j : ℝ)⁻¹) ^ (d' + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_nat_pow_zero (by omega : 1 ≤ d' + 1)).const_mul c
      have hlin : Tendsto (fun j : ℕ ↦ (n0 + j) * (j : ℝ)⁻¹) atTop (𝓝 1) :=
        Filter.Tendsto.congr' (Eventually.of_forall fun j ↦ by ring) (tendsto_affine_div_nat 1 n0)
      have hsum := h1.add ((hlin.mul (ih d' (by omega))).trans_eq (congrArg 𝓝 (one_mul _)))
      rw [zero_add] at hsum
      exact tendsto_of_ne_zero hsum fun j hj0 ↦ by
        simp only [evalPoly, pow_succ']; rw [inv_pow]; field_simp [hj0]


private lemma choose_ne_zero {n k : ℕ} (hk : k ≤ n) : (Nat.choose n k : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'

private lemma choose_real_eq {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k : ℝ) * ((k ! : ℝ) * ((n - k)! : ℝ)) = (n ! : ℝ) := by
  rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma fact_succ_real (m : ℕ) : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma fact_two_succ_real (m : ℕ) :
    ((2 * (m + 1))! : ℝ) = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m)! : ℝ) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

private lemma choose_two_mul_succ (m : ℕ) :
    (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * (Nat.choose (2 * m) m : ℝ) := by
  have h1 := choose_real_eq (by omega : m + 1 ≤ 2 * (m + 1))
  have h2 := choose_real_eq (by omega : m ≤ 2 * m)
  rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h1; rw [show 2 * m - m = m by omega] at h2
  rw [fact_two_succ_real, ← h2, fact_succ_real] at h1
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero] at h1 ⊢; linarith

private lemma choose_three_mul_succ (m : ℕ) :
    (Nat.choose (3 * (m + 1)) (m + 1) : ℝ) =
      (3 * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) /
        (2 * (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)))) * (Nat.choose (3 * m) m : ℝ) := by
  have h1 := choose_real_eq (by omega : m + 1 ≤ 3 * (m + 1))
  have h2 := choose_real_eq (by omega : m ≤ 3 * m)
  rw [show 3 * (m + 1) - (m + 1) = 2 * (m + 1) by omega] at h1
  rw [show 3 * m - m = 2 * m by omega] at h2
  have hf3 : ((3 * (m + 1))! : ℝ) =
      (3 * (m : ℝ) + 3) * (3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1) * ((3 * m)! : ℝ) := by
    rw [show 3 * (m + 1) = ((3 * m + 1) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hf3, ← h2, fact_succ_real, fact_two_succ_real] at h1
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero] at h1 ⊢; linear_combination h1

private lemma choose_four_mul_succ (m : ℕ) :
    (Nat.choose (4 * (m + 1)) (2 * (m + 1)) : ℝ) =
      (2 * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1))) *
        (Nat.choose (4 * m) (2 * m) : ℝ) := by
  have h1 := choose_real_eq (by omega : 2 * (m + 1) ≤ 4 * (m + 1))
  have h2 := choose_real_eq (by omega : 2 * m ≤ 4 * m)
  rw [show 4 * (m + 1) - 2 * (m + 1) = 2 * (m + 1) by omega] at h1
  rw [show 4 * m - 2 * m = 2 * m by omega] at h2
  have hf4 : ((4 * (m + 1))! : ℝ) =
      (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 3) * (4 * (m : ℝ) + 2) * (4 * (m : ℝ) + 1) *
        ((4 * m)! : ℝ) := by
    rw [show 4 * (m + 1) = (((4 * m + 1) + 1) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hf4, ← h2, fact_two_succ_real] at h1
  have h1' : (Nat.choose (4 * (m + 1)) (2 * (m + 1)) : ℝ) * (((2 * (m : ℝ) + 1) * ((m : ℝ) + 1))) =
      2 * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * (Nat.choose (4 * m) (2 * m) : ℝ) := by
    refine mul_right_cancel₀
      (show 4 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * ((2 * m)! : ℝ) ^ 2 ≠ 0 by positivity) ?_
    linear_combination h1
  field_simp [Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero]; linear_combination h1'

end Helpers


/-! ### Section 5: Concluding hypergeometric recurrences and series evaluations -/

section Conclusion

private lemma genHypergeom_four_three_cubed_eq_tsum (x y : ℝ) :
    genHypergeom [x, x, x, 1] [x + y, x + y, x + y] 1 =
      ∑' k : ℕ, (poch x k) ^ 3 / (poch (x + y) k) ^ 3 := by
  rw [genHypergeom_def]; refine tsum_congr fun k ↦ ?_
  simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_pow,
    one_div, mul_one, poch_one_eq_factorial]
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero; field_simp [hfac]

/-- Concluding step-2 recurrence for `{}_4F_3(x, x, x, 1; x + y, x + y, x + y | 1)`
(Section 5, p. 22 of `arXiv:2305.00626`). -/
theorem genHypergeom_four_three_cubed_step2 {x y : ℝ} (hxy : 0 < x + y) (hy : 1 < 3 * y)
    (hy1 : 3 * y - 1 ≠ 0) (hy2 : 3 * y + 1 ≠ 0) :
    genHypergeom [x, x, x, 1] [x + y, x + y, x + y] 1 =
      polyCubeRec x y / (3 * (3 * y - 1) * (3 * y + 1) * (x + y) ^ 3) -
        (y ^ 3 * (y + 1) ^ 5 /
          (3 * (3 * y - 1) * (3 * y + 1) * (x + y) ^ 3 * (x + y + 1) ^ 3)) *
          genHypergeom [x, x, x, 1] [x + y + 2, x + y + 2, x + y + 2] 1 := by
  rw [genHypergeom_four_three_cubed_eq_tsum, show x + y + 2 = x + (y + 2) by ring,
    genHypergeom_four_three_cubed_eq_tsum, ← add_assoc]
  have h := tsum_poch_cubed_step2_recurrence (a := x) (n := x + y) hxy
    (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
  rw [g1_negTwentySeventh_def, g2_negTwentySeventh_def] at h
  rw [show x + y - x = y by ring, show (x + y) + 2 = x + y + 2 by ring] at h
  rw [h, neg_div]; ring

/-- Concluding shift-1 recurrence in `x` for `{}_4F_3(x, x, x, 1; x + y, x + y, x + y | 1)`
(Section 5, p. 22 of `arXiv:2305.00626`). -/
theorem genHypergeom_four_three_cubed_shift_x {x y : ℝ} (hxy : ∀ k : ℕ, x + y + k ≠ 0)
    (hy : 1 < 3 * y) :
    genHypergeom [x, x, x, 1] [x + y, x + y, x + y] 1 =
      1 + (x ^ 3 / (x + y) ^ 3) *
        genHypergeom [x + 1, x + 1, x + 1, 1] [x + 1 + y, x + 1 + y, x + 1 + y] 1 := by
  simp only [genHypergeom_four_three_cubed_eq_tsum]
  have hs : Summable (fun k : ℕ ↦ (poch x k) ^ 3 / (poch (x + y) k) ^ 3) :=
    summable_poch_three_div_three hxy (by rwa [add_sub_cancel_left])
  have hs_shift : Summable (fun k : ℕ ↦ (poch (x + 1) k) ^ 3 / (poch (x + 1 + y) k) ^ 3) :=
    summable_poch_three_div_three
      (fun k ↦ by
        rw [show x + 1 + y + (k : ℝ) = x + y + ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        exact hxy (k + 1)) (by rwa [show x + 1 + y - (x + 1) = y by ring])
  rw [hs.tsum_eq_zero_add]; simp only [poch_zero, one_pow, div_one]
  rw [← hs_shift.tsum_mul_left]; congr 1; refine tsum_congr fun k ↦ ?_
  have hxy0 : x + y ≠ 0 := by simpa using hxy 0
  rw [poch_succ_left x k, poch_succ_left (x + y) k, show x + 1 + y = x + y + 1 by ring]
  field_simp [hxy0]

private lemma prod_range_eq_pow_div_of_step {g w : ℕ → ℝ} (rate : ℝ)
    (hw : ∀ i, w i ≠ 0) (hw0 : w 0 = 1)
    (hstep : ∀ i : ℕ, g i * w (i + 1) = rate * w i) (j : ℕ) :
    ∏ i ∈ Finset.range j, g i = rate ^ j / w j := by
  have h := prod_range_eq_pow_mul_pochRatio_mul_div (u := []) (l := []) (rate := rate)
    (w := fun i ↦ (w i)⁻¹) (fun i ↦ inv_ne_zero (hw i))
    (fun i ↦ by
      have h1 := hstep i; have hwi := hw i; have hwi1 := hw (i + 1)
      simp only [List.map_nil, List.prod_nil, div_one, mul_one]
      calc g i = (g i * w (i + 1)) / w (i + 1) := by field_simp [hwi1]
        _ = rate * ((w (i + 1))⁻¹ / (w i)⁻¹) := by rw [h1]; field_simp [hwi, hwi1]) j
  simp only [pochRatio_def, List.map_nil, List.prod_nil, div_one, mul_one] at h
  rw [h, hw0]; have hwj := hw j; field_simp [hwj]

private lemma hasSum_inv_mul_succ_two :
    HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 1 / ((k : ℝ) * (k + 1))) 2 := by
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / ((k : ℝ) * (k + 1))
  let s : ℕ → ℝ := fun k ↦ if k = 0 then 2 else 1 / (k : ℝ)
  have hb_diff : ∀ k : ℕ, b k = s k - s (k + 1) := by
    intro k; cases k with
    | zero => simp [b, s]; norm_num
    | succ k =>
      dsimp only [b, s]; simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; field_simp; ring
  have hsum_succ : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), b k = 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    rw [Finset.sum_congr rfl fun k _ ↦ hb_diff k, Finset.sum_range_sub' s (n + 1)]; simp [s]
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, b k) atTop (𝓝 2) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simp_rw [hsum_succ]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h0
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by split_ifs <;> positivity) _).mpr hlim

private lemma hasSum_four_three_apery_diag {x y g1 g2 : ℕ → ℝ} {L : ℝ}
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx_ge : ∀ j : ℕ, 1 + (j : ℝ) ≤ x j) (hy_ge : ∀ j : ℕ, 1 + 2 * (j : ℝ) ≤ y j)
    (hxy_le : ∀ j : ℕ, 1 ≤ j → x j ≤ y j)
    (hrec : ∀ j : ℕ,
      genHypergeom [x j, x j, x j, 1] [x j + y j, x j + y j, x j + y j] 1 = g1 j + g2 j *
        genHypergeom [x (j + 1), x (j + 1), x (j + 1), 1]
          [x (j + 1) + y (j + 1), x (j + 1) + y (j + 1), x (j + 1) + y (j + 1)] 1)
    (hg2_lim : Tendsto g2 atTop (𝓝 L)) (hL : |L| < 1)
    (hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1 j| ≤ M) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, g2 i) * g1 j) aperyConst := by
  let f : ℕ → ℝ := fun j ↦ genHypergeom [x j, x j, x j, 1] [x j + y j, x j + y j, x j + y j] 1
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f j| ≤ M := by
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    have hxj := hx_ge j; have hyj := hy_ge j; have hxyj := hxy_le j hj
    have hxj_pos : 0 < x j := by linarith
    have hyj3 : 3 ≤ y j := by linarith
    have hsum : Summable (fun k : ℕ ↦ (poch (x j) k) ^ 3 / (poch (x j + y j) k) ^ 3) :=
      summable_poch_three_div_three (fun _ ↦ by positivity) (by linarith)
    dsimp only [f]; rw [genHypergeom_four_three_cubed_eq_tsum]
    rw [abs_of_nonneg (tsum_nonneg fun k ↦ div_nonneg (pow_nonneg (poch_pos hxj_pos k).le 3)
      (pow_nonneg (poch_pos (by positivity) k).le 3))]
    refine (hsum.tsum_le_tsum (fun k ↦ ?_) hasSum_inv_mul_succ_two.summable).trans
      hasSum_inv_mul_succ_two.tsum_eq.le
    have hsq_le : (poch (x j) k) ^ 3 / (poch (x j + y j) k) ^ 3 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [poch_succ, poch_succ, mul_pow, mul_pow, mul_div_mul_comm, ← div_pow]
        have h1 : (x j + k) / (x j + y j + k) ≤ (y j + k) / (2 * y j + k) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h2 : ((y j + k) / (2 * y j + k)) ^ 3 ≤ ((k + 1 : ℝ) / (k + 2)) ^ 2 := by
          rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          set u : ℝ := y j - 3; have hu : 0 ≤ u := by linarith
          rw [show y j = u + 3 by dsimp only [u]; ring]
          have hid : (2 * (u + 3) + (k : ℝ)) ^ 3 * ((k : ℝ) + 1) ^ 2 -
              ((u + 3) + (k : ℝ)) ^ 3 * ((k : ℝ) + 2) ^ 2 =
            u ^ 3 * (7 * (k : ℝ) ^ 2 + 12 * k + 4) +
            u ^ 2 * (9 * (k : ℝ) ^ 3 + 75 * k ^ 2 + 108 * k + 36) +
            u * (3 * (k : ℝ) ^ 4 + 54 * k ^ 3 + 255 * k ^ 2 + 324 * k + 108) +
            (7 * (k : ℝ) ^ 4 + 78 * k ^ 3 + 279 * k ^ 2 + 324 * k + 108) := by ring
          have hpos : 0 ≤ (2 * (u + 3) + (k : ℝ)) ^ 3 * ((k : ℝ) + 1) ^ 2 -
              ((u + 3) + (k : ℝ)) ^ 3 * ((k : ℝ) + 2) ^ 2 := by rw [hid]; positivity
          linarith
        have hstep : ((x j + k) / (x j + y j + k)) ^ 3 ≤ ((k + 1 : ℝ) / (k + 2)) ^ 2 :=
          (pow_le_pow_left₀ (by positivity) h1 3).trans h2
        calc (poch (x j) k / poch (x j + y j) k) ^ 3 * ((x j + k) ^ 3 / (x j + y j + k) ^ 3)
            = ((poch (x j) k) ^ 3 / (poch (x j + y j) k) ^ 3) *
                ((x j + k) / (x j + y j + k)) ^ 3 := by rw [div_pow, div_pow]
          _ ≤ (1 / ((k : ℝ) + 1) ^ 2) * (((k + 1 : ℝ) / (k + 2)) ^ 2) :=
                mul_le_mul ih hstep (by positivity) (by positivity)
          _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by push_cast; field_simp; ring
    refine hsq_le.trans ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hacc := hasSum_twoTermRecurrence_of_tendsto_g2 hrec hg2_lim hL hf_bdd hg1_bdd
  have hf0 : f 0 = aperyConst := by
    dsimp only [f]; rw [genHypergeom_four_three_cubed_eq_tsum, hx0, hy0]
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using tsum_poch_one_cubed_div_two_cubed
  rw [← hf0]; exact hacc

private lemma tendsto_polyCubeRec_div_pow (a1 a0 b1 b0 L : ℝ)
    (hL : 28 * b1 ^ 5 + 78 * a1 * b1 ^ 4 + 87 * a1 ^ 2 * b1 ^ 3 +
      45 * a1 ^ 3 * b1 ^ 2 + 9 * a1 ^ 4 * b1 = L) :
    Tendsto (fun j : ℕ ↦ polyCubeRec (a0 + a1 * (j : ℝ)) (b0 + b1 * (j : ℝ)) / (j : ℝ) ^ 5)
      atTop (𝓝 L) := by
  have hx := tendsto_affine_div_nat a1 a0; have hy := tendsto_affine_div_nat b1 b0
  have hinv := tendsto_inv_nat_pow_zero (m := 1) le_rfl
  have hlim : Tendsto (fun j : ℕ ↦
      28 * ((a1 * (j : ℝ) + a0) / j * 0 + (b1 * (j : ℝ) + b0) / j) ^ 5 +
      (78 * ((a1 * (j : ℝ) + a0) / j) + 2 * ((j : ℝ)⁻¹) ^ 1) * ((b1 * (j : ℝ) + b0) / j) ^ 4 +
      (87 * ((a1 * (j : ℝ) + a0) / j) ^ 2 - 3 * ((a1 * (j : ℝ) + a0) / j) * ((j : ℝ)⁻¹) ^ 1 -
        2 * (((j : ℝ)⁻¹) ^ 1) ^ 2) * ((b1 * (j : ℝ) + b0) / j) ^ 3 +
      9 * ((a1 * (j : ℝ) + a0) / j) *
        (5 * ((a1 * (j : ℝ) + a0) / j) ^ 2 - (((j : ℝ)⁻¹) ^ 1) ^ 2) *
        ((b1 * (j : ℝ) + b0) / j) ^ 2 +
      3 * ((a1 * (j : ℝ) + a0) / j) ^ 2 *
        (3 * ((a1 * (j : ℝ) + a0) / j) ^ 2 + 2 * ((a1 * (j : ℝ) + a0) / j) * ((j : ℝ)⁻¹) ^ 1 -
          3 * (((j : ℝ)⁻¹) ^ 1) ^ 2) * ((b1 * (j : ℝ) + b0) / j) +
      3 * ((a1 * (j : ℝ) + a0) / j) ^ 3 *
        (((a1 * (j : ℝ) + a0) / j) - ((j : ℝ)⁻¹) ^ 1) * ((j : ℝ)⁻¹) ^ 1) atTop (𝓝 L) := by
    rw [← hL]
    refine (((((tendsto_const_nhds.mul (((hx.mul tendsto_const_nhds).add hy).pow 5)).add
      (((tendsto_const_nhds.mul hx).add (tendsto_const_nhds.mul hinv)).mul (hy.pow 4))).add
      ((((tendsto_const_nhds.mul (hx.pow 2)).sub ((tendsto_const_nhds.mul hx).mul hinv)).sub
        (tendsto_const_nhds.mul (hinv.pow 2))).mul (hy.pow 3))).add
      (((tendsto_const_nhds.mul hx).mul
        ((tendsto_const_nhds.mul (hx.pow 2)).sub (hinv.pow 2))).mul (hy.pow 2))).add
      (((tendsto_const_nhds.mul (hx.pow 2)).mul (((tendsto_const_nhds.mul (hx.pow 2)).add
        ((tendsto_const_nhds.mul hx).mul hinv)).sub
        (tendsto_const_nhds.mul (hinv.pow 2)))).mul hy)).add
      (((tendsto_const_nhds.mul (hx.pow 3)).mul (hx.sub hinv)).mul hinv) |>.trans_eq ?_
    congr 1; ring
  exact tendsto_of_ne_zero hlim fun j hj0 ↦ by
    rw [polyCubeRec_def]; simp only [pow_one, mul_zero, zero_add]; field_simp [hj0]; ring

/-- Mohammed's (2005) series for Apéry's constant `ζ(3)` derived via the two concluding `{}_4F_3(1)`
recurrences (Section 5, p. 22 of `arXiv:2305.00626`). -/
theorem hasSum_mohammed_apery :
    HasSum
      (fun j : ℕ ↦ (1 / 16 : ℝ) * ((-1 : ℝ) ^ j *
        ((40885 * ((j : ℝ) + 1) ^ 5 - 80079 * ((j : ℝ) + 1) ^ 4 +
            61626 * ((j : ℝ) + 1) ^ 3 - 23366 * ((j : ℝ) + 1) ^ 2 +
            4374 * ((j : ℝ) + 1) - 324) /
          (((j : ℝ) + 1) ^ 5 * (2 * ((j : ℝ) + 1) - 1) ^ 3)) *
        (1 / ((Nat.choose (3 * (j + 1)) (2 * (j + 1)) : ℝ) ^ 4 *
          (Nat.choose (2 * (j + 1)) (j + 1) : ℝ)))))
      aperyConst := by
  let g2 : ℕ → ℝ := fun j ↦
    -(((2 * (j : ℝ) + 1) ^ 3 * (2 * (j : ℝ) + 2) ^ 5) /
      (3 * (6 * (j : ℝ) + 2) * (6 * (j : ℝ) + 4) * (2 + 3 * (j : ℝ)) ^ 3 *
        (3 + 3 * (j : ℝ)) ^ 3)) * (((1 + (j : ℝ)) ^ 3) / (4 + 3 * (j : ℝ)) ^ 3)
  let g1 : ℕ → ℝ := fun j ↦
    polyCubeRec (1 + (j : ℝ)) (1 + 2 * (j : ℝ)) /
      (3 * (6 * (j : ℝ) + 2) * (6 * (j : ℝ) + 4) * (2 + 3 * (j : ℝ)) ^ 3) -
      ((2 * (j : ℝ) + 1) ^ 3 * (2 * (j : ℝ) + 2) ^ 5) /
        (3 * (6 * (j : ℝ) + 2) * (6 * (j : ℝ) + 4) * (2 + 3 * (j : ℝ)) ^ 3 *
          (3 + 3 * (j : ℝ)) ^ 3)
  have hrec : ∀ j : ℕ,
      genHypergeom [1 + (j : ℝ), 1 + (j : ℝ), 1 + (j : ℝ), 1]
        [1 + (j : ℝ) + (1 + 2 * (j : ℝ)), 1 + (j : ℝ) + (1 + 2 * (j : ℝ)),
          1 + (j : ℝ) + (1 + 2 * (j : ℝ))] 1 = g1 j + g2 j *
        genHypergeom [1 + ((j + 1 : ℕ) : ℝ), 1 + ((j + 1 : ℕ) : ℝ), 1 + ((j + 1 : ℕ) : ℝ), 1]
          [1 + ((j + 1 : ℕ) : ℝ) + (1 + 2 * ((j + 1 : ℕ) : ℝ)),
            1 + ((j + 1 : ℕ) : ℝ) + (1 + 2 * ((j + 1 : ℕ) : ℝ)),
            1 + ((j + 1 : ℕ) : ℝ) + (1 + 2 * ((j + 1 : ℕ) : ℝ))] 1 := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := genHypergeom_four_three_cubed_step2 (x := 1 + (j : ℝ)) (y := 1 + 2 * (j : ℝ))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 := genHypergeom_four_three_cubed_shift_x
      (x := 1 + (j : ℝ)) (y := 1 + 2 * (j : ℝ) + 2) (fun k ↦ by positivity) (by linarith)
    dsimp only [g1, g2] at h1 h2 ⊢; push_cast at h2 ⊢
    rw [show 1 + (j : ℝ) + (1 + 2 * (j : ℝ)) + 2 = 1 + (j : ℝ) + (1 + 2 * (j : ℝ) + 2) by ring]
      at h1
    rw [show 1 + (j : ℝ) + 1 + (1 + 2 * (j : ℝ) + 2) =
      1 + ((j : ℝ) + 1) + (1 + 2 * ((j : ℝ) + 1)) by ring] at h2
    rw [h1, h2]; ring
  have hg2_lim : Tendsto g2 atTop (𝓝 (-(64 / 531441 : ℝ))) := by
    have hnum := (((tendsto_affine_div_nat 2 1).pow 3).neg.mul
      ((tendsto_affine_div_nat 2 2).pow 5)).mul ((tendsto_affine_div_nat 1 1).pow 3)
    have hden' := ((((tendsto_const_nhds (x := (3 : ℝ)).mul (tendsto_affine_div_nat 6 2)).mul
      (tendsto_affine_div_nat 6 4)).mul ((tendsto_affine_div_nat 3 2).pow 3)).mul
      ((tendsto_affine_div_nat 3 3).pow 3)).mul ((tendsto_affine_div_nat 3 4).pow 3)
    exact tendsto_of_ne_zero ((hnum.div hden' (by norm_num)).trans_eq (congrArg 𝓝
      (by norm_num :
        -(2 : ℝ) ^ 3 * 2 ^ 5 * 1 ^ 3 / (3 * 6 * 6 * 3 ^ 3 * 3 ^ 3 * 3 ^ 3) = -(64 / 531441))))
      fun j hj0 ↦ by
        dsimp only [g2, Pi.div_apply]
        rw [show 1 + (j : ℝ) = 1 * (j : ℝ) + 1 by ring, show 2 + 3 * (j : ℝ) = 3 * j + 2 by ring,
          show 3 + 3 * (j : ℝ) = 3 * j + 3 by ring, show 4 + 3 * (j : ℝ) = 3 * j + 4 by ring]
        field_simp [hj0]
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1 j| ≤ M := by
    have hpoly : Tendsto (fun j : ℕ ↦ polyCubeRec (1 + (j : ℝ)) (1 + 2 * (j : ℝ)) / (j : ℝ) ^ 5)
        atTop (𝓝 3038) := by
      simpa only [one_mul] using tendsto_polyCubeRec_div_pow 1 1 2 1 3038 (by norm_num)
    have ht1 := hpoly.div
      (((tendsto_const_nhds (x := (3 : ℝ)).mul (tendsto_affine_div_nat 6 2)).mul
        (tendsto_affine_div_nat 6 4)).mul ((tendsto_affine_div_nat 3 2).pow 3)) (by norm_num)
    have ht2 := (((tendsto_affine_div_nat 2 1).pow 3).mul ((tendsto_affine_div_nat 2 2).pow 5)).div
      ((((tendsto_const_nhds (x := (3 : ℝ)).mul (tendsto_affine_div_nat 6 2)).mul
        (tendsto_affine_div_nat 6 4)).mul ((tendsto_affine_div_nat 3 2).pow 3)).mul
        ((tendsto_affine_div_nat 3 3).pow 3)) (by norm_num)
    exact exists_abs_le_of_ne_zero (ht1.sub ht2) fun j hj0 ↦ by
      dsimp only [g1, Pi.sub_apply, Pi.div_apply]
      rw [show 2 + 3 * (j : ℝ) = 3 * j + 2 by ring, show 3 + 3 * (j : ℝ) = 3 * j + 3 by ring]
      field_simp [hj0]
  have hacc := hasSum_four_three_apery_diag (by norm_num) (by norm_num)
    (fun _ ↦ le_refl _) (fun _ ↦ le_refl _)
    (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) hrec hg2_lim (by norm_num) hg1_bdd
  refine hacc.congr_fun fun j ↦ ?_
  let w : ℕ → ℝ := fun i ↦ (3 * (i : ℝ) + 1) ^ 3 *
    (Nat.choose (3 * i) i : ℝ) ^ 4 * (Nat.choose (2 * i) i : ℝ)
  have hprod := prod_range_eq_pow_div_of_step (g := g2) (w := w) (-1) (fun i ↦ by
      dsimp only [w]; have := choose_ne_zero (by omega : i ≤ 3 * i)
      have := choose_ne_zero (by omega : i ≤ 2 * i); positivity) (by simp [w])
    (fun i ↦ by
      dsimp only [g2, w]; rw [choose_three_mul_succ i, choose_two_mul_succ i]
      push_cast; field_simp [choose_ne_zero (by omega : i ≤ 3 * i),
        choose_ne_zero (by omega : i ≤ 2 * i)]; ring) j
  have hcs : (Nat.choose (3 * (j + 1)) (2 * (j + 1)) : ℝ) =
      (Nat.choose (3 * (j + 1)) (j + 1) : ℝ) := by
    exact_mod_cast (by rw [← Nat.choose_symm (by omega : 2 * (j + 1) ≤ 3 * (j + 1)),
      show 3 * (j + 1) - 2 * (j + 1) = j + 1 by omega])
  rw [hprod, hcs]; dsimp only [g1, w]; rw [polyCubeRec_def]
  rw [choose_three_mul_succ j, choose_two_mul_succ j,
    show 2 * ((j : ℝ) + 1) - 1 = 2 * j + 1 by ring]
  field_simp [choose_ne_zero (by omega : j ≤ 3 * j),
    choose_ne_zero (by omega : j ≤ 2 * j), (by positivity : 2 * (j : ℝ) + 1 ≠ 0)]; ring

/-- Wedeniwski's series for `-8 * aperyConst` derived via the two concluding `{}_4F_3(1)`
recurrences (Section 5, p. 22 of `arXiv:2305.00626`). -/
theorem hasSum_wedeniwski_apery :
    HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 1) *
        ((126392 * ((j : ℝ) + 1) ^ 5 - 219252 * ((j : ℝ) + 1) ^ 4 +
            144666 * ((j : ℝ) + 1) ^ 3 - 46039 * ((j : ℝ) + 1) ^ 2 +
            7128 * ((j : ℝ) + 1) - 432) /
          (((j : ℝ) + 1) ^ 5 * (2 * ((j : ℝ) + 1) - 1) ^ 3)) *
        (1 / ((Nat.choose (4 * (j + 1)) (2 * (j + 1)) : ℝ) ^ 3 *
          (Nat.choose (3 * (j + 1)) (j + 1) : ℝ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℝ))))
      (-8 * aperyConst) := by
  let B1 : ℕ → ℝ := fun j ↦
    -(((2 * (j : ℝ) + 1) ^ 3 * (2 * (j : ℝ) + 2) ^ 5) /
      (3 * (6 * (j : ℝ) + 2) * (6 * (j : ℝ) + 4) * (2 + 4 * (j : ℝ)) ^ 3 *
        (3 + 4 * (j : ℝ)) ^ 3))
  let g2 : ℕ → ℝ := fun j ↦
    B1 j * (((1 + 2 * (j : ℝ)) ^ 3 * (2 + 2 * (j : ℝ)) ^ 3) /
      ((4 + 4 * (j : ℝ)) ^ 3 * (5 + 4 * (j : ℝ)) ^ 3))
  let g1 : ℕ → ℝ := fun j ↦
    polyCubeRec (1 + 2 * (j : ℝ)) (1 + 2 * (j : ℝ)) /
      (3 * (6 * (j : ℝ) + 2) * (6 * (j : ℝ) + 4) * (2 + 4 * (j : ℝ)) ^ 3) +
      B1 j * (1 + (1 + 2 * (j : ℝ)) ^ 3 / (4 + 4 * (j : ℝ)) ^ 3)
  have hrec : ∀ j : ℕ,
      genHypergeom [1 + 2 * (j : ℝ), 1 + 2 * (j : ℝ), 1 + 2 * (j : ℝ), 1]
        [1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ)), 1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ)),
          1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ))] 1 = g1 j + g2 j *
        genHypergeom [1 + 2 * ((j + 1 : ℕ) : ℝ), 1 + 2 * ((j + 1 : ℕ) : ℝ),
          1 + 2 * ((j + 1 : ℕ) : ℝ), 1]
          [1 + 2 * ((j + 1 : ℕ) : ℝ) + (1 + 2 * ((j + 1 : ℕ) : ℝ)),
            1 + 2 * ((j + 1 : ℕ) : ℝ) + (1 + 2 * ((j + 1 : ℕ) : ℝ)),
            1 + 2 * ((j + 1 : ℕ) : ℝ) + (1 + 2 * ((j + 1 : ℕ) : ℝ))] 1 := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := genHypergeom_four_three_cubed_step2 (x := 1 + 2 * (j : ℝ)) (y := 1 + 2 * (j : ℝ))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 := genHypergeom_four_three_cubed_shift_x
      (x := 1 + 2 * (j : ℝ)) (y := 1 + 2 * (j : ℝ) + 2) (fun k ↦ by positivity) (by linarith)
    have h3 := genHypergeom_four_three_cubed_shift_x
      (x := 1 + 2 * (j : ℝ) + 1) (y := 1 + 2 * (j : ℝ) + 2) (fun k ↦ by positivity) (by linarith)
    have h2' : genHypergeom [1 + 2 * (j : ℝ), 1 + 2 * (j : ℝ), 1 + 2 * (j : ℝ), 1]
        [1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ) + 2),
          1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ) + 2),
          1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ) + 2)] 1 =
      1 + ((1 + 2 * (j : ℝ)) ^ 3 / (4 + 4 * (j : ℝ)) ^ 3) *
        genHypergeom [1 + 2 * (j : ℝ) + 1, 1 + 2 * (j : ℝ) + 1,
          1 + 2 * (j : ℝ) + 1, 1]
          [1 + 2 * (j : ℝ) + 1 + (1 + 2 * (j : ℝ) + 2),
            1 + 2 * (j : ℝ) + 1 + (1 + 2 * (j : ℝ) + 2),
            1 + 2 * (j : ℝ) + 1 + (1 + 2 * (j : ℝ) + 2)] 1 := by
      convert h2 using 2; ring
    have h3' : genHypergeom [1 + 2 * (j : ℝ) + 1, 1 + 2 * (j : ℝ) + 1, 1 + 2 * (j : ℝ) + 1, 1]
        [1 + 2 * (j : ℝ) + 1 + (1 + 2 * (j : ℝ) + 2),
          1 + 2 * (j : ℝ) + 1 + (1 + 2 * (j : ℝ) + 2),
          1 + 2 * (j : ℝ) + 1 + (1 + 2 * (j : ℝ) + 2)] 1 =
      1 + ((1 + 2 * (j : ℝ) + 1) ^ 3 / (5 + 4 * (j : ℝ)) ^ 3) *
        genHypergeom [1 + 2 * ((j : ℝ) + 1), 1 + 2 * ((j : ℝ) + 1),
          1 + 2 * ((j : ℝ) + 1), 1]
          [1 + 2 * ((j : ℝ) + 1) + (1 + 2 * ((j : ℝ) + 1)),
            1 + 2 * ((j : ℝ) + 1) + (1 + 2 * ((j : ℝ) + 1)),
            1 + 2 * ((j : ℝ) + 1) + (1 + 2 * ((j : ℝ) + 1))] 1 := by
      convert h3 using 2; ring
    dsimp only [g1, g2, B1] at h1 h2' h3' ⊢; push_cast at h2' h3' ⊢
    rw [show 1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ)) + 2 =
      1 + 2 * (j : ℝ) + (1 + 2 * (j : ℝ) + 2) by ring,
      show 3 * (1 + 2 * (j : ℝ)) - 1 = 6 * j + 2 by ring,
      show 3 * (1 + 2 * (j : ℝ)) + 1 = 6 * j + 4 by ring] at h1
    rw [h1, h2', h3']
    field_simp [(by positivity : 6 * (j : ℝ) + 2 ≠ 0), (by positivity : 6 * (j : ℝ) + 4 ≠ 0),
      (by positivity : 2 + 4 * (j : ℝ) ≠ 0), (by positivity : 3 + 4 * (j : ℝ) ≠ 0),
      (by positivity : 4 + 4 * (j : ℝ) ≠ 0), (by positivity : 5 + 4 * (j : ℝ) ≠ 0)]; ring
  have hg2_lim : Tendsto g2 atTop (𝓝 (-(1 / 110592 : ℝ))) := by
    have hnum := ((((tendsto_affine_div_nat 2 1).pow 3).neg.mul
      ((tendsto_affine_div_nat 2 2).pow 5)).mul ((tendsto_affine_div_nat 2 1).pow 3)).mul
      ((tendsto_affine_div_nat 2 2).pow 3)
    have hden' := (((((tendsto_const_nhds (x := (3 : ℝ)).mul (tendsto_affine_div_nat 6 2)).mul
      (tendsto_affine_div_nat 6 4)).mul ((tendsto_affine_div_nat 4 2).pow 3)).mul
      ((tendsto_affine_div_nat 4 3).pow 3)).mul ((tendsto_affine_div_nat 4 4).pow 3)).mul
      ((tendsto_affine_div_nat 4 5).pow 3)
    have hlim : -(2 : ℝ) ^ 3 * 2 ^ 5 * 2 ^ 3 * 2 ^ 3 /
        (3 * 6 * 6 * 4 ^ 3 * 4 ^ 3 * 4 ^ 3 * 4 ^ 3) = -(1 / 110592) := by norm_num
    exact tendsto_of_ne_zero ((hnum.div hden' (by norm_num)).trans_eq (congrArg 𝓝 hlim))
      fun j hj0 ↦ by
        dsimp only [g2, B1, Pi.div_apply]
        rw [show 1 + 2 * (j : ℝ) = 2 * j + 1 by ring, show 2 + 2 * (j : ℝ) = 2 * j + 2 by ring,
          show 2 + 4 * (j : ℝ) = 4 * j + 2 by ring, show 3 + 4 * (j : ℝ) = 4 * j + 3 by ring,
          show 4 + 4 * (j : ℝ) = 4 * j + 4 by ring, show 5 + 4 * (j : ℝ) = 4 * j + 5 by ring]
        field_simp [hj0]
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1 j| ≤ M := by
    have hpoly : Tendsto (fun j : ℕ ↦
        polyCubeRec (1 + 2 * (j : ℝ)) (1 + 2 * (j : ℝ)) / (j : ℝ) ^ 5) atTop (𝓝 7904) :=
      tendsto_polyCubeRec_div_pow 2 1 2 1 7904 (by norm_num)
    have ht1 := hpoly.div
      (((tendsto_const_nhds (x := (3 : ℝ)).mul (tendsto_affine_div_nat 6 2)).mul
        (tendsto_affine_div_nat 6 4)).mul ((tendsto_affine_div_nat 4 2).pow 3)) (by norm_num)
    have ht2 := ((((tendsto_affine_div_nat 2 1).pow 3).neg.mul
      ((tendsto_affine_div_nat 2 2).pow 5)).div
      ((((tendsto_const_nhds (x := (3 : ℝ)).mul (tendsto_affine_div_nat 6 2)).mul
        (tendsto_affine_div_nat 6 4)).mul ((tendsto_affine_div_nat 4 2).pow 3)).mul
        ((tendsto_affine_div_nat 4 3).pow 3)) (by norm_num)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_affine_div_nat 2 1).pow 3).div ((tendsto_affine_div_nat 4 4).pow 3)
          (by norm_num)))
    exact exists_abs_le_of_ne_zero (ht1.add ht2) fun j hj0 ↦ by
      dsimp only [g1, B1, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
      rw [show 1 + 2 * (j : ℝ) = 2 * j + 1 by ring, show 2 + 4 * (j : ℝ) = 4 * j + 2 by ring,
        show 3 + 4 * (j : ℝ) = 4 * j + 3 by ring, show 4 + 4 * (j : ℝ) = 4 * j + 4 by ring]
      field_simp [hj0]
  have hacc := (hasSum_four_three_apery_diag (by norm_num) (by norm_num)
    (fun j ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith) (fun _ ↦ le_refl _)
    (fun _ _ ↦ le_refl _) hrec hg2_lim (by norm_num) hg1_bdd).mul_left (-8)
  refine hacc.congr_fun fun j ↦ ?_
  let w : ℕ → ℝ := fun i ↦ (4 * (i : ℝ) + 1) ^ 3 *
    (Nat.choose (4 * i) (2 * i) : ℝ) ^ 3 * (Nat.choose (3 * i) i : ℝ) * (Nat.choose (2 * i) i : ℝ)
  have hprod := prod_range_eq_pow_div_of_step (g := g2) (w := w) (-1) (fun i ↦ by
      dsimp only [w]; have := choose_ne_zero (by omega : 2 * i ≤ 4 * i)
      have := choose_ne_zero (by omega : i ≤ 3 * i)
      have := choose_ne_zero (by omega : i ≤ 2 * i); positivity) (by simp [w])
    (fun i ↦ by
      dsimp only [g2, B1, w]
      rw [choose_four_mul_succ i, choose_three_mul_succ i, choose_two_mul_succ i]
      push_cast; field_simp [choose_ne_zero (by omega : 2 * i ≤ 4 * i),
        choose_ne_zero (by omega : i ≤ 3 * i), choose_ne_zero (by omega : i ≤ 2 * i)]; ring) j
  rw [hprod, pow_succ']; dsimp only [g1, B1, w]; rw [polyCubeRec_def]
  rw [choose_four_mul_succ j, choose_three_mul_succ j, choose_two_mul_succ j,
    show 2 * ((j : ℝ) + 1) - 1 = 2 * j + 1 by ring]
  field_simp [choose_ne_zero (by omega : 2 * j ≤ 4 * j),
    choose_ne_zero (by omega : j ≤ 3 * j), choose_ne_zero (by omega : j ≤ 2 * j),
    (by positivity : 2 * (j : ℝ) + 1 ≠ 0)]; ring

private lemma genHypergeom_three_two_half_eq_tsum (x y : ℝ) :
    genHypergeom [x, y, 1] [x + y + 1 / 2, x + y + 1 / 2] 1 =
      ∑' k : ℕ, poch x k * poch y k / (poch (x + y + 1 / 2) k) ^ 2 := by
  rw [genHypergeom_def]; refine tsum_congr fun k ↦ ?_
  simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_pow,
    one_div, mul_one, poch_one_eq_factorial, sq]
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero; field_simp [hfac]

/-- Concluding recurrence in `y` for `{}_3F_2(x, y, 1; x + y + 1/2, x + y + 1/2 | 1)`
(Section 5, p. 23 of `arXiv:2305.00626`). -/
theorem genHypergeom_three_two_half_shift_y {x y : ℝ} (hxy : 0 < x + y) :
    genHypergeom [x, y, 1] [x + y + 1 / 2, x + y + 1 / 2] 1 =
      (x + 2 * y) / (x + y) - (y * (2 * y + 1) ^ 2 / ((2 * x + 2 * y + 1) ^ 2 * (x + y))) *
        genHypergeom [x, y + 1, 1] [x + y + 3 / 2, x + y + 3 / 2] 1 := by
  have h2xy1 : 0 < 2 * x + 2 * y + 1 := by linarith
  have hxy3 : 0 < x + (y + 1) + 1 / 2 := by linarith
  rw [genHypergeom_three_two_half_eq_tsum,
    show x + y + 3 / 2 = x + (y + 1) + 1 / 2 by ring, genHypergeom_three_two_half_eq_tsum]
  let p1 : ℝ := y * (2 * y + 1) ^ 2
  let p2 : ℝ := (2 * x + 2 * y + 1) ^ 2 * (x + y)
  have hp2 : p2 ≠ 0 := by dsimp only [p2]; exact mul_ne_zero (pow_ne_zero 2 h2xy1.ne') hxy.ne'
  let Fcurr : ℕ → ℝ := fun k ↦ poch x k * poch y k / (poch (x + y + 1 / 2) k) ^ 2
  let Fnext : ℕ → ℝ := fun k ↦ poch x k * poch (y + 1) k / (poch (x + (y + 1) + 1 / 2) k) ^ 2
  let G : ℕ → ℝ := fun k ↦ -Fcurr k * ((2 * x + 2 * y + 1) ^ 2 * (x + 2 * y + (k : ℝ)))
  have hsum0 : Summable Fcurr := (summable_poch_two_div_two (a := x) (b := y)
    (c := x + y + 1 / 2) (d := x + y + 1 / 2) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by linarith)).congr fun k ↦ by dsimp only [Fcurr]; rw [sq]
  have hsum1 : Summable Fnext := (summable_poch_two_div_two (a := x) (b := y + 1)
    (c := x + (y + 1) + 1 / 2) (d := x + (y + 1) + 1 / 2) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) (by linarith)).congr fun k ↦ by dsimp only [Fnext]; rw [sq]
  have hG0 : Tendsto G atTop (𝓝 0) := by
    refine (tendsto_poly_mul_poch_two_div_two_zero (a := x) (b := y)
      (c := x + y + 1 / 2) (d := x + y + 1 / 2)
      (q := fun k : ℕ ↦ -((2 * x + 2 * y + 1) ^ 2 * (x + 2 * y + (k : ℝ))))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith) ?_).congr
      fun k ↦ by dsimp only [G, Fcurr]; rw [sq]; ring
    refine ⟨(2 * x + 2 * y + 1) ^ 2 * (|x + 2 * y| + 1), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    rw [abs_neg, abs_mul, abs_of_pos (pow_pos h2xy1 2)]
    have htri := abs_add_le (x + 2 * y) (k : ℝ); rw [abs_of_pos (by linarith : (0 : ℝ) < k)] at htri
    have hstep : |x + 2 * y + (k : ℝ)| ≤ (|x + 2 * y| + 1) * ((k : ℝ) + 1) := by
      nlinarith [abs_nonneg (x + 2 * y)]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
  have hdiff : ∀ k : ℕ, p1 * Fnext k + p2 * Fcurr k = G (k + 1) - G k := by
    intro k
    have hshift_y : poch (y + 1) k * y = poch y k * (y + k) := by
      linarith [poch_succ y k, poch_succ_left y k]
    have hshift_c : poch (x + (y + 1) + 1 / 2) k * (2 * x + 2 * y + 1) =
        poch (x + y + 1 / 2) k * (2 * x + 2 * y + 2 * (k : ℝ) + 1) := by
      have h1 := poch_succ (x + y + 1 / 2) k; have h2 := poch_succ_left (x + y + 1 / 2) k
      rw [show x + y + 1 / 2 + 1 = x + (y + 1) + 1 / 2 by ring] at h2
      linear_combination 2 * h1 - 2 * h2
    dsimp only [Fcurr, Fnext, G, p1, p2]
    rw [poch_succ x k, poch_succ y k, poch_succ (x + y + 1 / 2) k]
    set Pc : ℝ := poch (x + y + 1 / 2) k; set Pc' : ℝ := poch (x + (y + 1) + 1 / 2) k
    have hPc : Pc ≠ 0 := (poch_pos (by linarith : 0 < x + y + 1 / 2) k).ne'
    rcases eq_or_ne y 0 with rfl | hy0
    · cases k with | zero => simp [Pc] | succ k => simp [poch_succ_left]
    · have hsy : poch (y + 1) k = poch y k * (y + k) / y := by field_simp [hy0]; linarith
      have hsc : Pc' = Pc * (2 * x + 2 * y + 2 * (k : ℝ) + 1) / (2 * x + 2 * y + 1) := by
        rw [eq_div_iff h2xy1.ne']; exact hshift_c
      rw [hsy, hsc]; push_cast; field_simp [hy0, hPc]; ring
  have hrec := tsum_zeilberger_recurrence hsum0 hsum1 hG0 hp2 hdiff
  have hGzero : G 0 = -((2 * x + 2 * y + 1) ^ 2 * (x + 2 * y)) := by dsimp only [G, Fcurr]; simp
  rw [hGzero] at hrec; dsimp only [Fcurr, Fnext, p1, p2] at hrec ⊢; rw [hrec]; field_simp [hxy.ne']

private lemma genHypergeom_three_two_half_diag_step {x y : ℝ} (hxy : 0 < x + y) :
    genHypergeom [x, y, 1] [x + y + 1 / 2, x + y + 1 / 2] 1 =
      ((x + 2 * y) / (x + y) -
        (y * (2 * y + 1) ^ 2 / ((2 * x + 2 * y + 1) ^ 2 * (x + y))) *
          ((y + 1 + 2 * x) / (x + y + 1))) +
        ((y * (2 * y + 1) ^ 2 / ((2 * x + 2 * y + 1) ^ 2 * (x + y))) *
          (x * (2 * x + 1) ^ 2 / ((2 * x + 2 * y + 3) ^ 2 * (x + y + 1)))) *
          genHypergeom [x + 1, y + 1, 1] [x + y + 5 / 2, x + y + 5 / 2] 1 := by
  have h1 := genHypergeom_three_two_half_shift_y hxy
  have h2 := genHypergeom_three_two_half_shift_y (x := y + 1) (y := x) (by linarith)
  have hsym1 : genHypergeom [x, y + 1, 1] [x + y + 3 / 2, x + y + 3 / 2] 1 =
      genHypergeom [y + 1, x, 1] [y + 1 + x + 1 / 2, y + 1 + x + 1 / 2] 1 := by
    rw [show x + y + 3 / 2 = x + (y + 1) + 1 / 2 by ring,
      genHypergeom_three_two_half_eq_tsum, genHypergeom_three_two_half_eq_tsum]
    refine tsum_congr fun k ↦ ?_; rw [show y + 1 + x + 1 / 2 = x + (y + 1) + 1 / 2 by ring]; ring
  have hsym2 : genHypergeom [y + 1, x + 1, 1] [y + 1 + x + 3 / 2, y + 1 + x + 3 / 2] 1 =
      genHypergeom [x + 1, y + 1, 1] [x + y + 5 / 2, x + y + 5 / 2] 1 := by
    rw [show y + 1 + x + 3 / 2 = (y + 1) + (x + 1) + 1 / 2 by ring,
      show x + y + 5 / 2 = (x + 1) + (y + 1) + 1 / 2 by ring,
      genHypergeom_three_two_half_eq_tsum, genHypergeom_three_two_half_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [show (y + 1) + (x + 1) + 1 / 2 = (x + 1) + (y + 1) + 1 / 2 by ring]; ring
  rw [hsym1, h2, hsym2] at h1
  rw [show y + 1 + x = x + y + 1 by ring,
    show 2 * (y + 1) + 2 * x + 1 = 2 * x + 2 * y + 3 by ring] at h1; rw [h1]; ring

private lemma hasSum_three_two_half_diag_accel {x0 y0 : ℝ} (hx0 : 0 < x0) (hy0 : 0 < y0) :
    let A : ℕ → ℝ := fun j ↦
      let x := x0 + (j : ℝ); let y := y0 + (j : ℝ)
      (x + 2 * y) / (x + y) -
        (y * (2 * y + 1) ^ 2 / ((2 * x + 2 * y + 1) ^ 2 * (x + y))) *
          ((y + 1 + 2 * x) / (x + y + 1))
    let B : ℕ → ℝ := fun j ↦
      let x := x0 + (j : ℝ); let y := y0 + (j : ℝ)
      (y * (2 * y + 1) ^ 2 / ((2 * x + 2 * y + 1) ^ 2 * (x + y))) *
        (x * (2 * x + 1) ^ 2 / ((2 * x + 2 * y + 3) ^ 2 * (x + y + 1)))
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B i) * A j)
      (genHypergeom [x0, y0, 1] [x0 + y0 + 1 / 2, x0 + y0 + 1 / 2] 1) := by
  intro A B
  let f : ℕ → ℝ := fun j ↦
    genHypergeom [x0 + j, y0 + j, 1]
      [x0 + y0 + 2 * (j : ℝ) + 1 / 2, x0 + y0 + 2 * (j : ℝ) + 1 / 2] 1
  have hrec : ∀ j : ℕ, f j = A j + B j * f (j + 1) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h := genHypergeom_three_two_half_diag_step (x := x0 + j) (y := y0 + j) (by linarith)
    dsimp only [f, A, B] at h ⊢; push_cast; convert h using 4 <;> ring
  have hg2_lim : Tendsto B atTop (𝓝 (1 / 64 : ℝ)) := by
    have hnum := (((tendsto_affine_div_nat 1 y0).mul
      ((tendsto_affine_div_nat 2 (2 * y0 + 1)).pow 2)).mul
      (tendsto_affine_div_nat 1 x0)).mul ((tendsto_affine_div_nat 2 (2 * x0 + 1)).pow 2)
    have hden' := ((((tendsto_affine_div_nat 4 (2 * x0 + 2 * y0 + 1)).pow 2).mul
      (tendsto_affine_div_nat 2 (x0 + y0))).mul
      ((tendsto_affine_div_nat 4 (2 * x0 + 2 * y0 + 3)).pow 2)).mul
      (tendsto_affine_div_nat 2 (x0 + y0 + 1))
    have hlim : (1 * (2 : ℝ) ^ 2 * 1 * 2 ^ 2) / (4 ^ 2 * 2 * 4 ^ 2 * 2) = 1 / 64 := by norm_num
    exact tendsto_of_ne_zero ((hnum.div hden' (by norm_num)).trans_eq (congrArg 𝓝 hlim))
      fun j hj0 ↦ by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        dsimp only [B, Pi.div_apply]
        rw [show x0 + (j : ℝ) = 1 * j + x0 by ring, show y0 + (j : ℝ) = 1 * j + y0 by ring,
          show 2 * (1 * (j : ℝ) + y0) + 1 = 2 * j + (2 * y0 + 1) by ring,
          show 2 * (1 * (j : ℝ) + x0) + 1 = 2 * j + (2 * x0 + 1) by ring,
          show 2 * (1 * (j : ℝ) + x0) + 2 * (1 * j + y0) + 1 =
            4 * j + (2 * x0 + 2 * y0 + 1) by ring,
          show 1 * (j : ℝ) + x0 + (1 * j + y0) = 2 * j + (x0 + y0) by ring,
          show 2 * (1 * (j : ℝ) + x0) + 2 * (1 * j + y0) + 3 =
            4 * j + (2 * x0 + 2 * y0 + 3) by ring,
          show 2 * (j : ℝ) + (x0 + y0) + 1 = 2 * j + (x0 + y0 + 1) by ring]
        field_simp [hj0, (by positivity : 4 * (j : ℝ) + (2 * x0 + 2 * y0 + 1) ≠ 0),
          (by positivity : 2 * (j : ℝ) + (x0 + y0) ≠ 0),
          (by positivity : 4 * (j : ℝ) + (2 * x0 + 2 * y0 + 3) ≠ 0),
          (by positivity : 2 * (j : ℝ) + (x0 + y0 + 1) ≠ 0)]
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f j| ≤ M := by
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    set x := x0 + (j : ℝ); set y := y0 + (j : ℝ)
    have hxy1 : 1 ≤ x + y := by dsimp only [x, y]; linarith
    have hsum : Summable (fun k : ℕ ↦ poch x k * poch y k / (poch (x + y + 1 / 2) k) ^ 2) :=
      (summable_poch_two_div_two (a := x) (b := y) (c := x + y + 1 / 2) (d := x + y + 1 / 2)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith)).congr fun k ↦ by rw [sq]
    dsimp only [f]
    rw [show x0 + y0 + 2 * (j : ℝ) + 1 / 2 = x + y + 1 / 2 by dsimp only [x, y]; ring,
      genHypergeom_three_two_half_eq_tsum]
    rw [abs_of_nonneg (tsum_nonneg fun k ↦ div_nonneg
      (mul_nonneg (poch_pos (by positivity) k).le (poch_pos (by positivity) k).le)
      (sq_nonneg _))]
    refine (hsum.tsum_le_tsum (fun k ↦ ?_) hasSum_inv_mul_succ_two.summable).trans
      hasSum_inv_mul_succ_two.tsum_eq.le
    have hsq_le : poch x k * poch y k / (poch (x + y + 1 / 2) k) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [poch_succ, poch_succ, poch_succ, mul_pow, mul_div_mul_comm]
        have hlin : ((k : ℝ) + 2) * ((x + y) / 2 + k) ≤ ((k : ℝ) + 1) * (x + y + 1 / 2 + k) := by
          nlinarith
        have hstep : (x + k) * (y + k) / (x + y + 1 / 2 + k) ^ 2 ≤ ((k + 1 : ℝ) / (k + 2)) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (x - y)]
        calc poch x k * (x + k) / poch (x + y + 1 / 2) k ^ 2 *
              (poch y k * (y + k) / (x + y + 1 / 2 + k) ^ 2)
            = (poch x k * poch y k / poch (x + y + 1 / 2) k ^ 2) *
                ((x + k) * (y + k) / (x + y + 1 / 2 + k) ^ 2) := by ring
          _ ≤ (1 / ((k : ℝ) + 1) ^ 2) * (((k + 1 : ℝ) / (k + 2)) ^ 2) :=
                mul_le_mul ih hstep (by positivity) (by positivity)
          _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by push_cast; field_simp; ring
    refine hsq_le.trans ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |A j| ≤ M := by
    have ht1 := (tendsto_affine_div_nat 3 (x0 + 2 * y0)).div
      (tendsto_affine_div_nat 2 (x0 + y0)) (by norm_num)
    have ht2 := (((tendsto_affine_div_nat 1 y0).mul
      ((tendsto_affine_div_nat 2 (2 * y0 + 1)).pow 2)).div
      (((tendsto_affine_div_nat 4 (2 * x0 + 2 * y0 + 1)).pow 2).mul
        (tendsto_affine_div_nat 2 (x0 + y0))) (by norm_num)).mul
      ((tendsto_affine_div_nat 3 (2 * x0 + y0 + 1)).div
        (tendsto_affine_div_nat 2 (x0 + y0 + 1)) (by norm_num))
    exact exists_abs_le_of_ne_zero (ht1.sub ht2) fun j hj0 ↦ by
      dsimp only [A, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
      rw [show x0 + (j : ℝ) + 2 * (y0 + j) = 3 * j + (x0 + 2 * y0) by ring,
        show x0 + (j : ℝ) + (y0 + j) = 2 * j + (x0 + y0) by ring,
        show y0 + (j : ℝ) = 1 * j + y0 by ring,
        show 2 * (1 * (j : ℝ) + y0) + 1 = 2 * j + (2 * y0 + 1) by ring,
        show 2 * (x0 + (j : ℝ)) + 2 * (1 * j + y0) + 1 = 4 * j + (2 * x0 + 2 * y0 + 1) by ring,
        show 1 * (j : ℝ) + y0 + 1 + 2 * (x0 + j) = 3 * j + (2 * x0 + y0 + 1) by ring,
        show 2 * (j : ℝ) + (x0 + y0) + 1 = 2 * j + (x0 + y0 + 1) by ring]
      field_simp [hj0]
  simpa [f] using hasSum_twoTermRecurrence_of_tendsto_g2 hrec hg2_lim (by norm_num) hf_bdd hg1_bdd

/-- Concluding series evaluation for `√2 / 2` derived via symmetry of the `{}_3F_2(1)`
recurrence (Section 5, p. 23 of `arXiv:2305.00626`). -/
theorem hasSum_concluding_sqrt2_div_two :
    HasSum
      (fun j : ℕ ↦
        ((3 + 184 * (j : ℝ) - 336 * (j : ℝ) ^ 2) / ((4 * (j : ℝ) - 1) * (4 * (j : ℝ) - 3))) *
          ((Nat.choose (4 * j) (2 * j) : ℝ) / (2 : ℝ) ^ (10 * j)))
      (Real.sqrt 2 / 2) := by
  have hacc :=
    hasSum_three_two_half_diag_accel (x0 := 1 / 4) (y0 := 3 / 4) (by norm_num) (by norm_num)
  have hseed :
      genHypergeom [1 / 4, 3 / 4, 1] [1 / 4 + 3 / 4 + 1 / 2, 1 / 4 + 3 / 4 + 1 / 2] 1 =
        4 - 2 * Real.sqrt 2 := by
    rw [genHypergeom_three_two_half_eq_tsum, show (1 / 4 : ℝ) + 3 / 4 + 1 / 2 = 3 / 2 by norm_num]
    exact tsum_poch_fourth_three_fourths_div_three_halves_sq
  rw [hseed] at hacc
  let u : ℕ → ℝ := fun j ↦
    ((3 + 184 * (j : ℝ) - 336 * (j : ℝ) ^ 2) / ((4 * (j : ℝ) - 1) * (4 * (j : ℝ) - 3))) *
      ((Nat.choose (4 * j) (2 * j) : ℝ) / (2 : ℝ) ^ (10 * j))
  have hshift := hasSum_shift_one (u := u) (c := -4) (by norm_num) (hacc.congr_fun fun j ↦ ?_)
  · have hu0 : u 0 = 1 := by simp [u]
    rwa [hu0, show (1 : ℝ) + (4 - 2 * Real.sqrt 2) / (-4) = Real.sqrt 2 / 2 by ring] at hshift
  · let B : ℕ → ℝ := fun i ↦
      let x := (1 / 4 : ℝ) + (i : ℝ); let y := (3 / 4 : ℝ) + (i : ℝ)
      (y * (2 * y + 1) ^ 2 / ((2 * x + 2 * y + 1) ^ 2 * (x + y))) *
        (x * (2 * x + 1) ^ 2 / ((2 * x + 2 * y + 3) ^ 2 * (x + y + 1)))
    let w : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ (10 * i) / (Nat.choose (4 * i) (2 * i) : ℝ)
    have hprod := prod_range_eq_pow_div_of_step (g := B) (w := w) 1
      (fun i ↦ by dsimp only [w]; have := choose_ne_zero (by omega : 2 * i ≤ 4 * i); positivity)
      (by simp [w]) (fun i ↦ by
        dsimp only [B, w]
        rw [choose_four_mul_succ i, show 10 * (i + 1) = 10 * i + 10 by omega, pow_add]
        field_simp [choose_ne_zero (by omega : 2 * i ≤ 4 * i)]; ring) j
    change -4 * u (j + 1) = (∏ i ∈ Finset.range j, B i) * _
    rw [hprod]; dsimp only [B, w, u]
    rw [choose_four_mul_succ j, show 10 * (j + 1) = 10 * j + 10 by omega, pow_add]; push_cast
    rw [show 4 * ((j : ℝ) + 1) - 1 = 4 * j + 3 by ring,
      show 4 * ((j : ℝ) + 1) - 3 = 4 * j + 1 by ring]
    field_simp [choose_ne_zero (by omega : 2 * j ≤ 4 * j)]; ring

/-- Concluding series evaluation for `π^2 / 2` derived via symmetry of the `{}_3F_2(1)`
recurrence (Section 5, p. 23 of `arXiv:2305.00626`). -/
theorem hasSum_concluding_pi_sq_div_two :
    HasSum
      (fun j : ℕ ↦ ((14 * ((j : ℝ) + 1) - 3) * (3 * ((j : ℝ) + 1) - 1) /
          (((j : ℝ) + 1) ^ 3 * (2 * ((j : ℝ) + 1) - 1))) *
        ((16 : ℝ) ^ (j + 1) / ((Nat.choose (4 * (j + 1)) (2 * (j + 1)) : ℝ) ^ 2 *
          (Nat.choose (2 * (j + 1)) (j + 1) : ℝ))))
      (Real.pi ^ 2 / 2) := by
  have hacc := (hasSum_three_two_half_diag_accel (x0 := 1 / 2) (y0 := 1 / 2)
    (by norm_num) (by norm_num)).mul_left 4
  have hseed :
      genHypergeom [1 / 2, 1 / 2, 1] [1 / 2 + 1 / 2 + 1 / 2, 1 / 2 + 1 / 2 + 1 / 2] 1 =
        Real.pi ^ 2 / 8 := by
    rw [genHypergeom_three_two_half_eq_tsum, show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num]
    simp only [← sq]; exact tsum_poch_half_sq_div_three_halves_sq
  rw [hseed, show (4 : ℝ) * (Real.pi ^ 2 / 8) = Real.pi ^ 2 / 2 by ring] at hacc
  refine hacc.congr_fun fun j ↦ ?_
  let B : ℕ → ℝ := fun i ↦
    let x := (1 / 2 : ℝ) + (i : ℝ); let y := (1 / 2 : ℝ) + (i : ℝ)
    (y * (2 * y + 1) ^ 2 / ((2 * x + 2 * y + 1) ^ 2 * (x + y))) *
      (x * (2 * x + 1) ^ 2 / ((2 * x + 2 * y + 3) ^ 2 * (x + y + 1)))
  let w : ℕ → ℝ := fun i ↦
    (Nat.choose (4 * (i + 1)) (2 * (i + 1)) : ℝ) ^ 2 *
      (Nat.choose (2 * (i + 1)) (i + 1) : ℝ) * (2 * (i : ℝ) + 1) * ((i : ℝ) + 1) ^ 3 /
      (8 * (4 * (i : ℝ) + 3) ^ 2)
  have hprod := prod_range_eq_pow_div_of_step (g := B) (w := w) 16
    (fun i ↦ by
      dsimp only [w]; have := choose_ne_zero (by omega : 2 * (i + 1) ≤ 4 * (i + 1))
      have := choose_ne_zero (by omega : i + 1 ≤ 2 * (i + 1)); positivity)
    (by dsimp only [w]; rw [show 4 * (0 + 1) = 4 by rfl, show 2 * (0 + 1) = 2 by rfl]
        norm_num [Nat.choose])
    (fun i ↦ by
      dsimp only [B, w]
      rw [choose_four_mul_succ (i + 1), choose_two_mul_succ (i + 1)]; push_cast
      field_simp [choose_ne_zero (by omega : 2 * (i + 1) ≤ 4 * (i + 1)),
        choose_ne_zero (by omega : i + 1 ≤ 2 * (i + 1))]; ring) j
  change _ = 4 * ((∏ i ∈ Finset.range j, B i) * _)
  rw [hprod, pow_succ]; dsimp only [w]
  have h1 := choose_ne_zero (by omega : 2 * (j + 1) ≤ 4 * (j + 1))
  have h2 := choose_ne_zero (by omega : j + 1 ≤ 2 * (j + 1))
  have h2j1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * ((j : ℝ) + 1) - 1 = 2 * j + 1 by ring]; field_simp [h1, h2, h2j1]; ring

end Conclusion

end Papers.arxiv_2305_00626

end
