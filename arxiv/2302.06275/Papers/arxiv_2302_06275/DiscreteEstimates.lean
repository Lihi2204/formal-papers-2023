module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275,
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.DiscreteWalk

/-!
# Discrete Energy, Finite-Support, $\ell^1$, and Second-Moment Estimates

Quadratic energy monotonicity, compact-support finite propagation, $\ell^1$ contraction, and
discrete second-moment bounds for the reduced Markovian walk `discreteW`, supporting the
parabolic-scale convergence and energy decay results (`Theorem 4.2`) in
Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee, *Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **Discrete $\ell^2$ energy monotonicity**:
  `sq_markovStep_le_markovStep_sq`, `summable_sq_markovStep`, `tsum_sq_markovStep_le`,
  `summable_sq_discreteInitW_of_integrable_memLp`, `summable_sq_discreteW`,
  `tsum_sq_discreteW_succ_le`, `tsum_sq_discreteW_le`.
- **Finite propagation and $\ell^1$ contraction**:
  `discreteW_eq_zero_of_support_subset`, `discreteW_eq_zero_of_large_abs`,
  `finite_support_discreteW`, `summable_sq_discreteW_of_hasCompactSupport`,
  `tsum_abs_discreteW_le`, `tsum_abs_discreteW_le_of_hasCompactSupport`.
- **Discrete second-moment bounds**:
  `summable_gridY_sq_mul_abs_markovStep`, `tsum_gridY_sq_mul_abs_markovStep_le`,
  `tsum_gridY_sq_mul_abs_discreteW_le`,
  `tsum_gridY_sq_mul_abs_discreteW_le_of_hasCompactSupport`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 4, `Theorem 4.2`,
  and discrete spatial tail bounds needed for `w_1^{ε_i}(t, ·) → w(t, ·)` in `L^1(ℝ)`).

## Formalization Notes

- In the proof of `Theorem 4.2`(2), the discrete energy display omits a factor of
  `1 / (2 * ε)` when passing from `∑ (w_ℓ^j)^2 (Δy^j τ)` to `∑ (\tilde p_ℓ^j)^2`; discrete
  energy monotonicity holds directly for `∑' j, (discreteW w₀ ε ℓ j) ^ 2`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2302_06275

/-! ### Discrete `ℓ²` Energy Monotonicity -/

section DiscreteEnergy

private lemma sq_convex_three {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    (a * x + b * y + c * z) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 := by
  have hid :
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 - (a * x + b * y + c * z) ^ 2 =
        (a + b + c) * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) - (a * x + b * y + c * z) ^ 2 := by
    rw [hsum, one_mul]
  have hid2 :
      (a + b + c) * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) - (a * x + b * y + c * z) ^ 2 =
        a * b * (x - y) ^ 2 + b * c * (y - z) ^ 2 + c * a * (z - x) ^ 2 := by
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)),
    mul_nonneg (mul_nonneg hb hc) (sq_nonneg (y - z)),
    mul_nonneg (mul_nonneg hc ha) (sq_nonneg (z - x))]

/-- Pointwise quadratic convexity inequality for `markovStep`. -/
theorem sq_markovStep_le_markovStep_sq (u : ℤ → ℝ) (j : ℤ) :
    (markovStep u j) ^ 2 ≤ markovStep (fun k ↦ (u k) ^ 2) j := by
  rw [markovStep_def, markovStep_def]
  split_ifs
  · exact sq_convex_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sq_convex_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa using sq_convex_three (a := (1 / 2 : ℝ)) (b := 0) (c := 1 / 2)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (y := 0)

/-- `ℓ²` summability preservation for `markovStep`. -/
theorem summable_sq_markovStep {u : ℤ → ℝ} (hu : Summable (fun j ↦ (u j) ^ 2)) :
    Summable (fun j ↦ (markovStep u j) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (sq_markovStep_le_markovStep_sq u)
    (summable_markovStep hu)

/-- Discrete `ℓ²` energy contraction for `markovStep`. -/
theorem tsum_sq_markovStep_le {u : ℤ → ℝ} (hu : Summable (fun j ↦ (u j) ^ 2)) :
    ∑' j, (markovStep u j) ^ 2 ≤ ∑' j, (u j) ^ 2 := by
  have hs := summable_markovStep hu
  exact ((summable_sq_markovStep hu).tsum_le_tsum (sq_markovStep_le_markovStep_sq u) hs).trans_eq
    (tsum_markovStep hu)

/-- Initial discrete `ℓ²` summability from `w₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)`. -/
theorem summable_sq_discreteInitW_of_integrable_memLp {w₀ : ℝ → ℝ}
    (hw₀_int : Integrable w₀) (hw₀_inf : MemLp w₀ ∞ volume) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun j : ℤ ↦ (discreteW w₀ ε 0 j) ^ 2) := by
  have hlt : eLpNormEssSup w₀ volume < ⊤ := by
    simpa [eLpNorm_exponent_top hw₀_inf.aestronglyMeasurable] using hw₀_inf.eLpNorm_lt_top
  obtain ⟨M, hM⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  have hM_ae : ∀ᵐ x, ‖w₀ x‖ ≤ (M : ℝ) := hM
  have hbdd : ∀ j : ℤ, |discreteW w₀ ε 0 j| ≤ (M : ℝ) := by
    intro j
    rw [discreteW_zero, discreteInitW_def, abs_mul, abs_inv,
      abs_of_pos (gridY_succ_sub_pos hε j)]
    have hint : ‖∫ x in gridY ε j..gridY ε (j + 1), w₀ x‖ ≤
        (M : ℝ) * |gridY ε (j + 1) - gridY ε j| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (hM_ae.mono fun x hx _ ↦ hx)
    rw [Real.norm_eq_abs, abs_of_pos (gridY_succ_sub_pos hε j)] at hint
    calc
      (gridY ε (j + 1) - gridY ε j)⁻¹ * |∫ x in gridY ε j..gridY ε (j + 1), w₀ x|
        ≤ (gridY ε (j + 1) - gridY ε j)⁻¹ * ((M : ℝ) * (gridY ε (j + 1) - gridY ε j)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (gridY_succ_sub_pos hε j).le)
      _ = (M : ℝ) := by
          rw [mul_left_comm, inv_mul_cancel₀ (gridY_succ_sub_ne_zero hε.ne' j), mul_one]
  have hs1 : Summable (fun j : ℤ ↦ |discreteW w₀ ε 0 j|) := by
    simpa only [discreteW_zero] using (summable_discreteInitW_of_integrable hw₀_int hε).abs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) (hs1.mul_left (M : ℝ))
  calc
    (discreteW w₀ ε 0 j) ^ 2 = |discreteW w₀ ε 0 j| * |discreteW w₀ ε 0 j| := by
      rw [← sq_abs, sq]
    _ ≤ (M : ℝ) * |discreteW w₀ ε 0 j| := mul_le_mul_of_nonneg_right (hbdd j) (abs_nonneg _)

/-- Propagation of discrete `ℓ²` summability along time steps `ℓ`. -/
theorem summable_sq_discreteW {w₀ : ℝ → ℝ} {ε : ℝ}
    (hs : Summable (fun j : ℤ ↦ (discreteW w₀ ε 0 j) ^ 2)) (ℓ : ℕ) :
    Summable (fun j : ℤ ↦ (discreteW w₀ ε ℓ j) ^ 2) := by
  induction ℓ with
  | zero => exact hs
  | succ ℓ ih => simpa only [discreteW_succ] using summable_sq_markovStep ih

/-- One-step discrete energy monotonicity `∑_j (w_{ℓ+1}^j)^2 ≤ ∑_j (w_ℓ^j)^2`. -/
theorem tsum_sq_discreteW_succ_le {w₀ : ℝ → ℝ} {ε : ℝ}
    (hs : Summable (fun j : ℤ ↦ (discreteW w₀ ε 0 j) ^ 2)) (ℓ : ℕ) :
    ∑' j : ℤ, (discreteW w₀ ε (ℓ + 1) j) ^ 2 ≤ ∑' j : ℤ, (discreteW w₀ ε ℓ j) ^ 2 := by
  simpa only [discreteW_succ] using tsum_sq_markovStep_le (summable_sq_discreteW hs ℓ)

/-- Global discrete energy monotonicity `∑_j (w_ℓ^j)^2 ≤ ∑_j (w_0^j)^2`. -/
theorem tsum_sq_discreteW_le {w₀ : ℝ → ℝ} {ε : ℝ}
    (hs : Summable (fun j : ℤ ↦ (discreteW w₀ ε 0 j) ^ 2)) (ℓ : ℕ) :
    ∑' j : ℤ, (discreteW w₀ ε ℓ j) ^ 2 ≤ ∑' j : ℤ, (discreteW w₀ ε 0 j) ^ 2 := by
  induction ℓ with
  | zero => exact le_rfl
  | succ ℓ ih => exact (tsum_sq_discreteW_succ_le hs ℓ).trans ih

end DiscreteEnergy

/-! ### Finite-Propagation Vanishing and `ℓ¹` Contraction -/

section FiniteSupportAndL1

/-- Explicit finite-propagation vanishing bound when `w₀` vanishes for `R ≤ |x|`. -/
theorem discreteW_eq_zero_of_support_subset {w₀ : ℝ → ℝ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hsupp : ∀ x, R ≤ |x| → w₀ x = 0) (ℓ : ℕ) {j : ℤ}
    (hj : R / ε + 1 + (ℓ : ℝ) ≤ |(j : ℝ)|) :
    discreteW w₀ ε ℓ j = 0 := by
  induction ℓ generalizing j with
  | zero =>
    rw [discreteW_zero, discreteInitW_def]
    have hzero : ∫ x in gridY ε j..gridY ε (j + 1), w₀ x = 0 := by
      have h0 : ∫ x in gridY ε j..gridY ε (j + 1), w₀ x =
          ∫ _ in gridY ε j..gridY ε (j + 1), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ hsupp x ?_
        rw [uIcc_of_le (gridY_lt_succ hε j).le] at hx
        rcases le_or_gt 0 j with hjnn | hjneg
        · have hge : R ≤ (j : ℝ) * ε := by
            have : R / ε ≤ (j : ℝ) := by
              have h1 : (j : ℝ) = |(j : ℝ)| := (abs_of_nonneg (Int.cast_nonneg hjnn)).symm
              linarith
            exact (div_le_iff₀ hε).mp this
          have hxge : R ≤ x := by
            rw [gridY_of_nonneg hjnn] at hx
            exact hge.trans hx.1
          exact hxge.trans (le_abs_self x)
        · have hjle : (j : ℝ) ≤ -(R / ε + 1) := by
            have h1 : |(j : ℝ)| = -(j : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hjneg)
            linarith
          have hj1le : j + 1 ≤ 0 := by omega
          have hy1 : gridY ε (j + 1) = 2 * ((j + 1 : ℤ) : ℝ) * ε := by
            rcases eq_or_lt_of_le hj1le with h0 | hlt
            · simp [h0]
            · rw [gridY_of_neg hlt]
          have hle : x ≤ -R := by
            calc
              x ≤ gridY ε (j + 1) := hx.2
              _ = 2 * ((j : ℝ) + 1) * ε := by rw [hy1, Int.cast_add, Int.cast_one]
              _ ≤ 2 * (-(R / ε)) * ε := by
                have : (j : ℝ) + 1 ≤ -(R / ε) := by linarith
                nlinarith
              _ = -2 * R := by field_simp [hε.ne']
              _ ≤ -R := by linarith
          exact (by linarith : R ≤ -x).trans (neg_le_abs x)
      rw [h0, intervalIntegral.integral_zero]
    rw [hzero, mul_zero]
  | succ ℓ ih =>
    have hj_pos : (1 : ℝ) < |(j : ℝ)| := by
      have : 0 ≤ R / ε := div_nonneg hR hε.le
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      rw [Nat.cast_add, Nat.cast_one] at hj
      linarith
    have hjne : j ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, abs_zero] at hj_pos
      linarith
    have hj_m : R / ε + 1 + (ℓ : ℝ) ≤ |((j - 1 : ℤ) : ℝ)| := by
      rw [Nat.cast_add, Nat.cast_one] at hj
      rw [Int.cast_sub, Int.cast_one]
      have := abs_sub_abs_le_abs_sub (j : ℝ) 1
      linarith [abs_of_pos (one_pos : (0 : ℝ) < 1)]
    have hj_p : R / ε + 1 + (ℓ : ℝ) ≤ |((j + 1 : ℤ) : ℝ)| := by
      rw [Nat.cast_add, Nat.cast_one] at hj
      rw [Int.cast_add, Int.cast_one]
      have := abs_sub_abs_le_abs_sub (j : ℝ) (-1)
      simp only [sub_neg_eq_add, abs_neg, abs_one] at this
      linarith
    have hj_c : R / ε + 1 + (ℓ : ℝ) ≤ |(j : ℝ)| := by
      rw [Nat.cast_add, Nat.cast_one] at hj
      linarith
    rw [discreteW_succ, markovStep_def]
    rcases lt_trichotomy j 0 with hjneg | rfl | hjpos
    · simp only [hjneg, ↓reduceIte, ih hj_m, ih hj_c, ih hj_p]; ring
    · exact absurd rfl hjne
    · simp only [hjpos.not_gt, hjpos.ne', ↓reduceIte, ih hj_m, ih hj_p]; ring

private lemma exists_radius_vanish_of_hasCompactSupport {w₀ : ℝ → ℝ}
    (hw₀ : HasCompactSupport w₀) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R ≤ |x| → w₀ x = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hw₀.isCompact.isBounded
  refine ⟨max r 0 + 1, by positivity, fun x hx ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hball := hr hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
  linarith [le_max_left r 0]

/-- Explicit vanishing index bound `discreteW w₀ ε ℓ j = 0` for large `j.natAbs` under
`HasCompactSupport w₀`. -/
theorem discreteW_eq_zero_of_large_abs {w₀ : ℝ → ℝ} (hw₀ : HasCompactSupport w₀)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    ∃ N : ℕ, ∀ j : ℤ, N ≤ j.natAbs → discreteW w₀ ε ℓ j = 0 := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_vanish_of_hasCompactSupport hw₀
  obtain ⟨N, hN⟩ := exists_nat_ge (R / ε + 1 + (ℓ : ℝ))
  refine ⟨N, fun j hj ↦ discreteW_eq_zero_of_support_subset hR hε hsupp ℓ ?_⟩
  have hcast : (N : ℝ) ≤ (j.natAbs : ℝ) := Nat.cast_le.mpr hj
  have habs : |(j : ℝ)| = (j.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  linarith

/-- Finite support of `discreteW w₀ ε ℓ` when `HasCompactSupport w₀` and `0 < ε`. -/
theorem finite_support_discreteW {w₀ : ℝ → ℝ} (hw₀ : HasCompactSupport w₀)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    (Function.support (discreteW w₀ ε ℓ)).Finite := by
  obtain ⟨N, hN⟩ := discreteW_eq_zero_of_large_abs hw₀ hε ℓ
  have hsub : Function.support (discreteW w₀ ε ℓ) ⊆ Set.Icc (-(N : ℤ)) (N : ℤ) := by
    intro j hj
    by_contra hmem
    rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    have hnat : N ≤ j.natAbs := by omega
    exact hj (hN j hnat)
  exact (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset hsub

private lemma summable_of_finite_support_fun {f : ℤ → ℝ}
    (hf : (Function.support f).Finite) : Summable f :=
  ⟨∑ j ∈ hf.toFinset, f j, hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    by_contra hne
    exact hj (hf.mem_toFinset.mpr hne)⟩

/-- Discrete `ℓ²` summability of `discreteW w₀ ε ℓ` when `HasCompactSupport w₀` and `0 < ε`. -/
theorem summable_sq_discreteW_of_hasCompactSupport {w₀ : ℝ → ℝ} (hw₀ : HasCompactSupport w₀)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    Summable (fun j : ℤ ↦ (discreteW w₀ ε ℓ j) ^ 2) := by
  refine summable_of_finite_support_fun ((finite_support_discreteW hw₀ hε ℓ).subset fun j hj ↦ ?_)
  simpa only [Function.mem_support, ne_eq, sq_eq_zero_iff] using hj

/-- Discrete `ℓ¹` contraction `∑_j |w_ℓ^j| ≤ ∑_j |w_0^j|` under initial summability. -/
theorem tsum_abs_discreteW_le {w₀ : ℝ → ℝ} {ε : ℝ}
    (hs : Summable (discreteW w₀ ε 0)) (ℓ : ℕ) :
    ∑' j : ℤ, |discreteW w₀ ε ℓ j| ≤ ∑' j : ℤ, |discreteW w₀ ε 0 j| := by
  induction ℓ with
  | zero => exact le_rfl
  | succ ℓ ih =>
    have hsℓ : Summable (discreteW w₀ ε ℓ) := by
      clear ih
      induction ℓ with
      | zero => exact hs
      | succ k ihk =>
        simpa only [show discreteW w₀ ε (k + 1) = markovStep (discreteW w₀ ε k) from
          funext (discreteW_succ w₀ ε k)] using summable_markovStep ihk
    simpa only [discreteW_succ] using (tsum_abs_markovStep_le hsℓ).trans ih

/-- Discrete `ℓ¹` contraction `∑_j |w_ℓ^j| ≤ ∑_j |w_0^j|` under `HasCompactSupport w₀`. -/
theorem tsum_abs_discreteW_le_of_hasCompactSupport {w₀ : ℝ → ℝ}
    (hw₀ : HasCompactSupport w₀) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    ∑' j : ℤ, |discreteW w₀ ε ℓ j| ≤ ∑' j : ℤ, |discreteW w₀ ε 0 j| :=
  tsum_abs_discreteW_le (summable_of_finite_support_fun (finite_support_discreteW hw₀ hε 0)) ℓ

end FiniteSupportAndL1

/-! ### Discrete Second-Moment Bounds -/

section SecondMomentBounds

private def wLeft (k : ℤ) : ℝ :=
  if k < 0 then 1 / 4 else 1 / 2

private def wMid (k : ℤ) : ℝ :=
  if k < 0 then 1 / 2 else if k = 0 then 1 / 4 else 0

private def wRight (k : ℤ) : ℝ :=
  if k ≤ 0 then 1 / 4 else 1 / 2

private lemma wLeft_nonneg (k : ℤ) : 0 ≤ wLeft k := by
  unfold wLeft; split_ifs <;> norm_num

private lemma wMid_nonneg (k : ℤ) : 0 ≤ wMid k := by
  unfold wMid; split_ifs <;> norm_num

private lemma wRight_nonneg (k : ℤ) : 0 ≤ wRight k := by
  unfold wRight; split_ifs <;> norm_num

private lemma wLeft_le_one (k : ℤ) : wLeft k ≤ 1 := by
  unfold wLeft; split_ifs <;> norm_num

private lemma wMid_le_one (k : ℤ) : wMid k ≤ 1 := by
  unfold wMid; split_ifs <;> norm_num

private lemma wRight_le_one (k : ℤ) : wRight k ≤ 1 := by
  unfold wRight; split_ifs <;> norm_num

private lemma markovStep_eq_weighted_decomp (u : ℤ → ℝ) (j : ℤ) :
    markovStep u j =
      wLeft (j - 1) * u (j - 1) + wMid j * u j + wRight (j + 1) * u (j + 1) := by
  rw [markovStep_def]
  unfold wLeft wMid wRight
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hj1 : j - 1 < 0 := by omega
    have hj2 : j + 1 ≤ 0 := by omega
    simp only [hj, hj1, hj2, ↓reduceIte]
  · norm_num
  · have hj1 : ¬j - 1 < 0 := by omega
    have hj2 : ¬j + 1 ≤ 0 := by omega
    simp only [hj.not_gt, hj.ne', hj1, hj2, ↓reduceIte]
    ring

private lemma gridY_weighted_sq_le (ε : ℝ) (k : ℤ) :
    wLeft k * (gridY ε (k + 1)) ^ 2 + wMid k * (gridY ε k) ^ 2 +
        wRight k * (gridY ε (k - 1)) ^ 2 ≤
      (gridY ε k) ^ 2 + 2 * ε ^ 2 := by
  unfold wLeft wMid wRight
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hksub : gridY ε (k + 1) = gridY ε k + 2 * ε := by
      have h := gridY_succ_sub ε k
      simp only [hk, ↓reduceIte] at h
      linarith
    have hkpred : gridY ε (k - 1) = gridY ε k - 2 * ε := by
      have h := gridY_sub_pred ε k
      simp only [hk.le, ↓reduceIte] at h
      linarith
    simp only [hk, hk.le, ↓reduceIte, hksub, hkpred]
    linarith [show (1 / 4 : ℝ) * (gridY ε k + 2 * ε) ^ 2 + (1 / 2 : ℝ) * (gridY ε k) ^ 2 +
        (1 / 4 : ℝ) * (gridY ε k - 2 * ε) ^ 2 = (gridY ε k) ^ 2 + 2 * ε ^ 2 by ring]
  · norm_num
    nlinarith [sq_nonneg ε]
  · have hknneg : ¬k < 0 := hk.not_gt
    have hknle : ¬k ≤ 0 := hk.not_ge
    have hksub : gridY ε (k + 1) = gridY ε k + ε := by
      have h := gridY_succ_sub ε k
      simp only [hknneg, ↓reduceIte] at h
      linarith
    have hkpred : gridY ε (k - 1) = gridY ε k - ε := by
      have h := gridY_sub_pred ε k
      simp only [hknle, ↓reduceIte] at h
      linarith
    simp only [hknneg, hk.ne', hknle, ↓reduceIte, hksub, hkpred]
    nlinarith [sq_nonneg ε]

private lemma gridY_succ_sq_le (ε : ℝ) (k : ℤ) :
    (gridY ε (k + 1)) ^ 2 ≤ 2 * (gridY ε k) ^ 2 + 8 * ε ^ 2 := by
  have h : |gridY ε (k + 1) - gridY ε k| ≤ 2 * |ε| := abs_gridY_sub_succ_le ε k
  have hsq : (gridY ε (k + 1) - gridY ε k) ^ 2 ≤ 4 * ε ^ 2 := by
    have hpow := sq_le_sq.mpr (h.trans_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * |ε|)]))
    rw [mul_pow, sq_abs] at hpow
    linarith
  nlinarith [sq_nonneg (gridY ε k - (gridY ε (k + 1) - gridY ε k))]

private lemma gridY_pred_sq_le (ε : ℝ) (k : ℤ) :
    (gridY ε (k - 1)) ^ 2 ≤ 2 * (gridY ε k) ^ 2 + 8 * ε ^ 2 := by
  have h : |gridY ε k - gridY ε (k - 1)| ≤ 2 * |ε| := by
    simpa [sub_add_cancel] using abs_gridY_sub_succ_le ε (k - 1)
  have hsq : (gridY ε k - gridY ε (k - 1)) ^ 2 ≤ 4 * ε ^ 2 := by
    have hpow := sq_le_sq.mpr (h.trans_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * |ε|)]))
    rw [mul_pow, sq_abs] at hpow
    linarith
  nlinarith [sq_nonneg (gridY ε k + (gridY ε k - gridY ε (k - 1)))]

private lemma summable_gridY_shifted_left_base {u : ℤ → ℝ} (ε : ℝ)
    (hu1 : Summable (fun k ↦ |u k|))
    (hu2 : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k|)) :
    Summable (fun k : ℤ ↦ (gridY ε (k + 1)) ^ 2 * (wLeft k * |u k|)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [wLeft_nonneg k]) (fun k ↦ ?_)
    ((hu2.mul_left 2).add (hu1.mul_left (8 * ε ^ 2)))
  calc
    (gridY ε (k + 1)) ^ 2 * (wLeft k * |u k|)
      ≤ (gridY ε (k + 1)) ^ 2 * (1 * |u k|) := by
        gcongr; exact wLeft_le_one k
    _ = (gridY ε (k + 1)) ^ 2 * |u k| := by rw [one_mul]
    _ ≤ (2 * (gridY ε k) ^ 2 + 8 * ε ^ 2) * |u k| :=
        mul_le_mul_of_nonneg_right (gridY_succ_sq_le ε k) (abs_nonneg _)
    _ = 2 * ((gridY ε k) ^ 2 * |u k|) + 8 * ε ^ 2 * |u k| := by ring

private lemma summable_gridY_shifted_mid {u : ℤ → ℝ} (ε : ℝ)
    (hu2 : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k|)) :
    Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * (wMid j * |u j|)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity [wMid_nonneg j]) (fun j ↦ ?_) hu2
  calc
    (gridY ε j) ^ 2 * (wMid j * |u j|)
      ≤ (gridY ε j) ^ 2 * (1 * |u j|) := by
        gcongr; exact wMid_le_one j
    _ = (gridY ε j) ^ 2 * |u j| := by rw [one_mul]

private lemma summable_gridY_shifted_right_base {u : ℤ → ℝ} (ε : ℝ)
    (hu1 : Summable (fun k ↦ |u k|))
    (hu2 : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k|)) :
    Summable (fun k : ℤ ↦ (gridY ε (k - 1)) ^ 2 * (wRight k * |u k|)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [wRight_nonneg k]) (fun k ↦ ?_)
    ((hu2.mul_left 2).add (hu1.mul_left (8 * ε ^ 2)))
  calc
    (gridY ε (k - 1)) ^ 2 * (wRight k * |u k|)
      ≤ (gridY ε (k - 1)) ^ 2 * (1 * |u k|) := by
        gcongr; exact wRight_le_one k
    _ = (gridY ε (k - 1)) ^ 2 * |u k| := by rw [one_mul]
    _ ≤ (2 * (gridY ε k) ^ 2 + 8 * ε ^ 2) * |u k| :=
        mul_le_mul_of_nonneg_right (gridY_pred_sq_le ε k) (abs_nonneg _)
    _ = 2 * ((gridY ε k) ^ 2 * |u k|) + 8 * ε ^ 2 * |u k| := by ring

private lemma summable_gridY_shifted_left {u : ℤ → ℝ} (ε : ℝ)
    (hu1 : Summable (fun k ↦ |u k|))
    (hu2 : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k|)) :
    Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * (wLeft (j - 1) * |u (j - 1)|)) := by
  have h := (Equiv.summable_iff (Equiv.subRight (1 : ℤ))).mpr
    (summable_gridY_shifted_left_base ε hu1 hu2)
  dsimp [Function.comp_def, Equiv.subRight] at h
  simpa only [sub_add_cancel] using h

private def shiftAddOne : ℤ ≃ ℤ :=
  ⟨fun j ↦ j + 1, fun k ↦ k - 1, fun j ↦ add_sub_cancel_right j 1, fun k ↦ sub_add_cancel k 1⟩

private lemma summable_gridY_shifted_right {u : ℤ → ℝ} (ε : ℝ)
    (hu1 : Summable (fun k ↦ |u k|))
    (hu2 : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k|)) :
    Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * (wRight (j + 1) * |u (j + 1)|)) := by
  have h := (Equiv.summable_iff shiftAddOne).mpr
    (summable_gridY_shifted_right_base ε hu1 hu2)
  dsimp [Function.comp_def, shiftAddOne] at h
  simpa only [add_sub_cancel_right] using h

/-- Summability of the second moment under one `markovStep`. -/
theorem summable_gridY_sq_mul_abs_markovStep {u : ℤ → ℝ} (ε : ℝ)
    (hu1 : Summable (fun k ↦ |u k|))
    (hu2 : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k|)) :
    Summable (fun j ↦ (gridY ε j) ^ 2 * |markovStep u j|) := by
  have hL := summable_gridY_shifted_left ε hu1 hu2
  have hM := summable_gridY_shifted_mid ε hu2
  have hR := summable_gridY_shifted_right ε hu1 hu2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) ((hL.add hM).add hR)
  calc
    (gridY ε j) ^ 2 * |markovStep u j|
      ≤ (gridY ε j) ^ 2 * markovStep (fun k ↦ |u k|) j :=
        mul_le_mul_of_nonneg_left (abs_markovStep_le_markovStep_abs u j) (sq_nonneg _)
    _ = (gridY ε j) ^ 2 * (wLeft (j - 1) * |u (j - 1)|) +
          (gridY ε j) ^ 2 * (wMid j * |u j|) +
          (gridY ε j) ^ 2 * (wRight (j + 1) * |u (j + 1)|) := by
        rw [markovStep_eq_weighted_decomp (fun k ↦ |u k|) j]
        ring

/-- One-step discrete second-moment bound for `markovStep`. -/
theorem tsum_gridY_sq_mul_abs_markovStep_le {u : ℤ → ℝ} (ε : ℝ)
    (hu1 : Summable (fun k ↦ |u k|))
    (hu2 : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k|)) :
    ∑' j, (gridY ε j) ^ 2 * |markovStep u j| ≤
      ∑' j, (gridY ε j) ^ 2 * |u j| + 2 * ε ^ 2 * ∑' j, |u j| := by
  have hL := summable_gridY_shifted_left ε hu1 hu2
  have hM := summable_gridY_shifted_mid ε hu2
  have hR := summable_gridY_shifted_right ε hu1 hu2
  have hsL := summable_gridY_shifted_left_base ε hu1 hu2
  have hsR := summable_gridY_shifted_right_base ε hu1 hu2
  have hstep1 :
      ∑' j, (gridY ε j) ^ 2 * |markovStep u j| ≤
        ∑' j, ((gridY ε j) ^ 2 * (wLeft (j - 1) * |u (j - 1)|) +
          (gridY ε j) ^ 2 * (wMid j * |u j|) +
          (gridY ε j) ^ 2 * (wRight (j + 1) * |u (j + 1)|)) := by
    refine (summable_gridY_sq_mul_abs_markovStep ε hu1 hu2).tsum_le_tsum (fun j ↦ ?_)
      ((hL.add hM).add hR)
    calc
      (gridY ε j) ^ 2 * |markovStep u j|
        ≤ (gridY ε j) ^ 2 * markovStep (fun k ↦ |u k|) j :=
          mul_le_mul_of_nonneg_left (abs_markovStep_le_markovStep_abs u j) (sq_nonneg _)
      _ = (gridY ε j) ^ 2 * (wLeft (j - 1) * |u (j - 1)|) +
            (gridY ε j) ^ 2 * (wMid j * |u j|) +
            (gridY ε j) ^ 2 * (wRight (j + 1) * |u (j + 1)|) := by
          rw [markovStep_eq_weighted_decomp (fun k ↦ |u k|) j]
          ring
  have hshift :
      ∑' j, ((gridY ε j) ^ 2 * (wLeft (j - 1) * |u (j - 1)|) +
        (gridY ε j) ^ 2 * (wMid j * |u j|) +
        (gridY ε j) ^ 2 * (wRight (j + 1) * |u (j + 1)|)) =
        ∑' k, ((wLeft k * (gridY ε (k + 1)) ^ 2 + wMid k * (gridY ε k) ^ 2 +
          wRight k * (gridY ε (k - 1)) ^ 2) * |u k|) := by
    rw [(hL.add hM).tsum_add hR, hL.tsum_add hM]
    have eL :
        (∑' j : ℤ, (gridY ε j) ^ 2 * (wLeft (j - 1) * |u (j - 1)|)) =
          ∑' k : ℤ, (gridY ε (k + 1)) ^ 2 * (wLeft k * |u k|) := by
      have h := (Equiv.subRight (1 : ℤ)).tsum_eq
        (fun k ↦ (gridY ε (k + 1)) ^ 2 * (wLeft k * |u k|))
      dsimp [Equiv.subRight] at h
      simpa only [sub_add_cancel] using h
    have eR :
        (∑' j : ℤ, (gridY ε j) ^ 2 * (wRight (j + 1) * |u (j + 1)|)) =
          ∑' k : ℤ, (gridY ε (k - 1)) ^ 2 * (wRight k * |u k|) := by
      have h := shiftAddOne.tsum_eq
        (fun k ↦ (gridY ε (k - 1)) ^ 2 * (wRight k * |u k|))
      dsimp [shiftAddOne] at h
      simpa only [add_sub_cancel_right] using h
    rw [eL, eR, ← hsL.tsum_add hM, ← (hsL.add hM).tsum_add hsR]
    refine tsum_congr fun k ↦ ?_
    ring
  have hs_rhs : Summable (fun k ↦ (gridY ε k) ^ 2 * |u k| + 2 * ε ^ 2 * |u k|) :=
    hu2.add (hu1.mul_left (2 * ε ^ 2))
  have hmid_eq :
      (fun k ↦ (wLeft k * (gridY ε (k + 1)) ^ 2 + wMid k * (gridY ε k) ^ 2 +
        wRight k * (gridY ε (k - 1)) ^ 2) * |u k|) =
      (fun k ↦ (gridY ε (k + 1)) ^ 2 * (wLeft k * |u k|) +
        (gridY ε k) ^ 2 * (wMid k * |u k|) +
        (gridY ε (k - 1)) ^ 2 * (wRight k * |u k|)) :=
    funext fun k ↦ by ring
  have hs_mid :
      Summable (fun k ↦ (wLeft k * (gridY ε (k + 1)) ^ 2 + wMid k * (gridY ε k) ^ 2 +
        wRight k * (gridY ε (k - 1)) ^ 2) * |u k|) := by
    rw [hmid_eq]
    exact (hsL.add hM).add hsR
  have hstep2 :
      ∑' k, ((wLeft k * (gridY ε (k + 1)) ^ 2 + wMid k * (gridY ε k) ^ 2 +
          wRight k * (gridY ε (k - 1)) ^ 2) * |u k|) ≤
        ∑' k, ((gridY ε k) ^ 2 * |u k| + 2 * ε ^ 2 * |u k|) := by
    refine hs_mid.tsum_le_tsum (fun k ↦ ?_) hs_rhs
    calc
      (wLeft k * (gridY ε (k + 1)) ^ 2 + wMid k * (gridY ε k) ^ 2 +
          wRight k * (gridY ε (k - 1)) ^ 2) * |u k|
        ≤ ((gridY ε k) ^ 2 + 2 * ε ^ 2) * |u k| :=
          mul_le_mul_of_nonneg_right (gridY_weighted_sq_le ε k) (abs_nonneg _)
      _ = (gridY ε k) ^ 2 * |u k| + 2 * ε ^ 2 * |u k| := by ring
  calc
    ∑' j, (gridY ε j) ^ 2 * |markovStep u j|
      ≤ _ := hstep1
    _ = _ := hshift
    _ ≤ ∑' k, ((gridY ε k) ^ 2 * |u k| + 2 * ε ^ 2 * |u k|) := hstep2
    _ = ∑' k, (gridY ε k) ^ 2 * |u k| + 2 * ε ^ 2 * ∑' k, |u k| := by
        rw [hu2.tsum_add (hu1.mul_left (2 * ε ^ 2)), tsum_mul_left]

/-- Discrete second-moment bound
`∑_j (y^j)^2 |w_ℓ^j| ≤ ∑_j (y^j)^2 |w_0^j| + 2 ℓ ε^2 ∑_j |w_0^j|`
under initial `ℓ¹` and second-moment summability. -/
theorem tsum_gridY_sq_mul_abs_discreteW_le {w₀ : ℝ → ℝ} {ε : ℝ}
    (hs1 : Summable (fun j : ℤ ↦ |discreteW w₀ ε 0 j|))
    (hs2 : Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j|)) (ℓ : ℕ) :
    ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j| ≤
      ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j| +
        2 * (ℓ : ℝ) * ε ^ 2 * ∑' j : ℤ, |discreteW w₀ ε 0 j| := by
  have hs_pair : ∀ m : ℕ,
      Summable (fun j : ℤ ↦ |discreteW w₀ ε m j|) ∧
        Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * |discreteW w₀ ε m j|) := by
    intro m
    induction m with
    | zero => exact ⟨hs1, hs2⟩
    | succ m ihm =>
      refine ⟨?_, ?_⟩
      · simpa only [discreteW_succ] using (summable_markovStep (summable_abs_iff.mp ihm.1)).abs
      · simpa only [discreteW_succ] using summable_gridY_sq_mul_abs_markovStep ε ihm.1 ihm.2
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have ⟨hℓ1, hℓ2⟩ := hs_pair ℓ
    have hstep : ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε (ℓ + 1) j| ≤
        ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j| +
          2 * ε ^ 2 * ∑' j : ℤ, |discreteW w₀ ε ℓ j| := by
      simpa only [discreteW_succ] using tsum_gridY_sq_mul_abs_markovStep_le ε hℓ1 hℓ2
    have hℓ1_le : ∑' j : ℤ, |discreteW w₀ ε ℓ j| ≤ ∑' j : ℤ, |discreteW w₀ ε 0 j| :=
      tsum_abs_discreteW_le (summable_abs_iff.mp hs1) ℓ
    have h2ε : 0 ≤ 2 * ε ^ 2 := by positivity
    rw [Nat.cast_add, Nat.cast_one]
    calc
      ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε (ℓ + 1) j|
        ≤ ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j| +
            2 * ε ^ 2 * ∑' j : ℤ, |discreteW w₀ ε ℓ j| := hstep
      _ ≤ (∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j| +
            2 * (ℓ : ℝ) * ε ^ 2 * ∑' j : ℤ, |discreteW w₀ ε 0 j|) +
            2 * ε ^ 2 * ∑' j : ℤ, |discreteW w₀ ε 0 j| := by
          gcongr
      _ = ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j| +
            2 * ((ℓ : ℝ) + 1) * ε ^ 2 * ∑' j : ℤ, |discreteW w₀ ε 0 j| := by ring

/-- Discrete second-moment bound under `HasCompactSupport w₀` and `0 < ε`. -/
theorem tsum_gridY_sq_mul_abs_discreteW_le_of_hasCompactSupport {w₀ : ℝ → ℝ}
    (hw₀ : HasCompactSupport w₀) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j| ≤
      ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j| +
        2 * (ℓ : ℝ) * ε ^ 2 * ∑' j : ℤ, |discreteW w₀ ε 0 j| := by
  have hfin := finite_support_discreteW hw₀ hε 0
  have hs1 : Summable (fun j : ℤ ↦ |discreteW w₀ ε 0 j|) := by
    refine summable_of_finite_support_fun (hfin.subset fun j hj ↦ ?_)
    simpa only [Function.mem_support, ne_eq, abs_eq_zero] using hj
  have hs2 : Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j|) := by
    refine summable_of_finite_support_fun (hfin.subset fun j hj ↦ ?_)
    intro h0
    simp only [Function.mem_support, ne_eq, mul_eq_zero, abs_eq_zero, not_or] at hj
    exact hj.2 h0
  exact tsum_gridY_sq_mul_abs_discreteW_le hs1 hs2 ℓ

end SecondMomentBounds

end Papers.arxiv_2302_06275
