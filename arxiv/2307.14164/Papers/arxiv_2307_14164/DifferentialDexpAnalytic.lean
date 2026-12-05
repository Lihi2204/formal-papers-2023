module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivesh Kumar, Andreas Mueller, Patrick
   Wensing, Frank Kirchner, "Towards Continuous Time Finite Horizon LQR Control in SE(3)",
   arXiv:2307.14164 (v1), https://arxiv.org/abs/2307.14164. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2307_14164.DifferentialDexp

/-!
# Analytic Limits and Directional Derivatives of `dexp⁻¹` on `SO(3)` and `SE(3)`

Analytic proofs accompanying `Papers.«arxiv-2307.14164».DifferentialDexp` for Section II.B
(line 245) and Section II.C (Equations (12)–(13) and lines 249–322) of Shivesh Kumar, Andreas
Mueller, Patrick Wensing, and Frank Kirchner, *"Towards Continuous Time Finite Horizon LQR Control
in SE(3)"* (`arXiv:2307.14164v1`):

1. **Removable singularity limits as `‖x‖ → 0`** (Section II.B, main.tex:245):
   entrywise `Filter.Tendsto` convergence of both the block formula `dexpInvSE3` (Equation (9))
   and the Bottasso–Bullo–Murray quartic polynomial `dexpInvSE3Quartic` (Equation (11)) to
   `I - (1 / 2) ad_{(0, y)}` as `x → 0`.
2. **Analytic directional derivatives of `dexp⁻¹`** (Section II.C, Equation (12)
   `\label{diffDexpInvSE3}`, Equation (13), and lines 280–322):
   exact `HasDerivAt` proofs that `dDexpInvSO3`, the repaired bilinear formula `dDdexpInvSE3`, and
   `dDexpInvSE3` are the exact directional derivatives of `dexpInvSO3`, `dDexpInvSO3`, and
   `dexpInvSE3` respectively whenever `x ≠ 0` and `β(x) ≠ 0`.

## Main declarations

- `Papers.«arxiv-2307.14164».tendsto_dexpInvSE3_rotPart_zero`,
  `Papers.«arxiv-2307.14164».tendsto_dexpInvSE3Quartic_rotPart_zero`.
- `Papers.«arxiv-2307.14164».hasDerivAt_dexpInvSO3_line`,
  `Papers.«arxiv-2307.14164».hasDerivAt_dDexpInvSO3_line`,
  `Papers.«arxiv-2307.14164».hasDerivAt_dexpInvSE3_line`.
-/

public section

open Filter Matrix Finset
open scoped Matrix Topology

namespace Papers.arxiv_2307_14164

/-! ### 1. Removable Singularity Limits as `‖x‖ → 0` -/

private lemma gammaSO3_eq_cot_form {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    gammaSO3 x = (norm3 x / 2) * Real.cos (norm3 x / 2) / Real.sin (norm3 x / 2) := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hr : norm3 x ≠ 0 := by
    intro h0
    apply hr2
    rw [← norm3_sq, h0, sq, mul_zero]
  have hr2' : norm3 x / 2 ≠ 0 := div_ne_zero hr two_ne_zero
  rw [gammaSO3_def, alphaSO3_def, betaSO3_def, Real.sinc_of_ne_zero hr, Real.sinc_of_ne_zero hr2']
  have hsin : Real.sin (norm3 x) = 2 * Real.sin (norm3 x / 2) * Real.cos (norm3 x / 2) := by
    have h2 : norm3 x = 2 * (norm3 x / 2) := by ring
    conv_lhs => rw [h2]
    exact Real.sin_two_mul (norm3 x / 2)
  rw [hsin]
  by_cases hs : Real.sin (norm3 x / 2) = 0
  · simp [hs]
  · field_simp [hr, hs]

private lemma inv_betaSO3_eq_div_sin_sq {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    1 / betaSO3 x = (norm3 x / 2) ^ 2 / (Real.sin (norm3 x / 2)) ^ 2 := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hr : norm3 x ≠ 0 := by
    intro h0
    apply hr2
    rw [← norm3_sq, h0, sq, mul_zero]
  have hr2' : norm3 x / 2 ≠ 0 := div_ne_zero hr two_ne_zero
  rw [betaSO3_def, Real.sinc_of_ne_zero hr2', div_pow, one_div_div]

private lemma cos_bounds_of_pos_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 - u ^ 2 / 2 ≤ Real.cos u ∧ Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have hcos : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
    have h2 : u = 2 * (u / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  have hu2_pos : 0 < u / 2 := half_pos hu0
  have hsin_le : Real.sin (u / 2) ≤ u / 2 := Real.sin_le (le_of_lt hu2_pos)
  have hsin_gt : u / 2 - (u / 2) ^ 3 / 6 < Real.sin (u / 2) := Real.sin_gt_sub_cube hu2_pos
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have hu_cube : u ^ 3 ≤ u := by
    have := mul_le_mul_of_nonneg_left hu_sq (le_of_lt hu0)
    nlinarith
  have hlow_nonneg : 0 ≤ u / 2 - (u / 2) ^ 3 / 6 := by nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (u / 2) := le_trans hlow_nonneg (le_of_lt hsin_gt)
  rw [hcos]
  constructor
  · nlinarith [sq_nonneg (u / 2 - Real.sin (u / 2))]
  · have hsq : (u / 2 - (u / 2) ^ 3 / 6) ^ 2 ≤ (Real.sin (u / 2)) ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg (u ^ 3)]

private lemma abs_one_sub_gammaSO3_div_normSq3_le {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (hnorm : norm3 x ≤ 2) :
    |(1 - gammaSO3 x) / normSq3 x| ≤ 1 / 4 := by
  have hr2_pos : 0 < normSq3 x :=
    lt_of_le_of_ne (normSq3_nonneg x) (Ne.symm (mt (normSq3_eq_zero_iff x).mp hx))
  have hr_pos : 0 < norm3 x := by
    rw [norm3_def]
    exact Real.sqrt_pos.mpr hr2_pos
  set u := norm3 x / 2 with hu_def
  have hu0 : 0 < u := half_pos hr_pos
  have hu1 : u ≤ 1 := by rw [hu_def]; linarith
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have hu_cube : u ^ 3 ≤ u := by
    have := mul_le_mul_of_nonneg_left hu_sq (le_of_lt hu0)
    nlinarith
  have hu5 : u ^ 5 ≤ u ^ 3 := by
    have := mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ u ^ 3 by positivity)
    nlinarith
  have hsin_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu0
  have hsin_le : Real.sin u ≤ u := Real.sin_le (le_of_lt hu0)
  have hsin_half : u / 2 ≤ Real.sin u := by nlinarith
  have hsin_pos : 0 < Real.sin u := by linarith
  obtain ⟨hcos_lo, hcos_hi⟩ := cos_bounds_of_pos_le_one hu0 hu1
  have hnum_lo : 0 ≤ Real.sin u - u * Real.cos u := by nlinarith
  have hnum_hi : Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := by nlinarith
  have h1γ : 1 - gammaSO3 x = (Real.sin u - u * Real.cos u) / Real.sin u := by
    rw [gammaSO3_eq_cot_form hx, ← hu_def]
    field_simp [ne_of_gt hsin_pos]
  have hr2_eq : normSq3 x = 4 * u ^ 2 := by
    have : normSq3 x = (norm3 x) ^ 2 := (norm3_sq x).symm
    rw [this, hu_def]
    ring
  rw [h1γ, hr2_eq, abs_of_nonneg (by positivity)]
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma abs_inv_beta_add_gamma_sub_two_le {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (hnorm : norm3 x ≤ 2) :
    |1 / betaSO3 x + gammaSO3 x - 2| ≤ normSq3 x := by
  have hr2_pos : 0 < normSq3 x :=
    lt_of_le_of_ne (normSq3_nonneg x) (Ne.symm (mt (normSq3_eq_zero_iff x).mp hx))
  have hr_pos : 0 < norm3 x := by
    rw [norm3_def]
    exact Real.sqrt_pos.mpr hr2_pos
  set u := norm3 x / 2 with hu_def
  have hu0 : 0 < u := half_pos hr_pos
  have hu1 : u ≤ 1 := by rw [hu_def]; linarith
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have hu_cube : u ^ 3 ≤ u := by
    have := mul_le_mul_of_nonneg_left hu_sq (le_of_lt hu0)
    nlinarith
  have hsin_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu0
  have hsin_le : Real.sin u ≤ u := Real.sin_le (le_of_lt hu0)
  have hsin_half : u / 2 ≤ Real.sin u := by nlinarith
  have hsin_pos : 0 < Real.sin u := by linarith
  obtain ⟨hcos_lo, hcos_hi⟩ := cos_bounds_of_pos_le_one hu0 hu1
  have hcos_nonneg : 0 ≤ Real.cos u := by nlinarith
  have hform : 1 / betaSO3 x + gammaSO3 x - 2 =
      (u ^ 2 + u * Real.sin u * Real.cos u - 2 * (Real.sin u) ^ 2) / (Real.sin u) ^ 2 := by
    rw [inv_betaSO3_eq_div_sin_sq hx, gammaSO3_eq_cot_form hx, ← hu_def]
    field_simp [ne_of_gt hsin_pos]
  have hnum_hi : u ^ 2 + u * Real.sin u * Real.cos u - 2 * (Real.sin u) ^ 2 ≤ u ^ 4 := by
    have h1 : u * Real.sin u * Real.cos u ≤ u * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) := by
      have hsc : Real.sin u * Real.cos u ≤ u * (1 - u ^ 2 / 2 + u ^ 4 / 24) :=
        mul_le_mul hsin_le hcos_hi hcos_nonneg (le_of_lt hu0)
      nlinarith
    have h2 : (u - u ^ 3 / 6) ^ 2 ≤ (Real.sin u) ^ 2 := by
      have : 0 ≤ u - u ^ 3 / 6 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (u ^ 3)]
  have hnum_lo : -(u ^ 4) ≤ u ^ 2 + u * Real.sin u * Real.cos u - 2 * (Real.sin u) ^ 2 := by
    have h1 : u * (u - u ^ 3 / 6) * (1 - u ^ 2 / 2) ≤ u * Real.sin u * Real.cos u := by
      have hsc : (u - u ^ 3 / 6) * (1 - u ^ 2 / 2) ≤ Real.sin u * Real.cos u :=
        mul_le_mul (le_of_lt hsin_gt) hcos_lo (by nlinarith) (le_of_lt hsin_pos)
      nlinarith
    have h2 : (Real.sin u) ^ 2 ≤ u ^ 2 := by nlinarith
    nlinarith [sq_nonneg (u ^ 3)]
  have hr2_eq : normSq3 x = 4 * u ^ 2 := by
    have : normSq3 x = (norm3 x) ^ 2 := (norm3_sq x).symm
    rw [this, hu_def]
    ring
  rw [hform, hr2_eq, abs_div, abs_of_pos (sq_pos_of_pos hsin_pos),
    div_le_iff₀ (sq_pos_of_pos hsin_pos)]
  have hden : u ^ 2 / 4 ≤ (Real.sin u) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma abs_skew3_sq_le (x : Fin 3 → ℝ) (i j : Fin 3) :
    |((skew3 x) ^ 2) i j| ≤ normSq3 x := by
  have hab : ∀ a b : ℝ, |a * b| ≤ a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  rw [normSq3_def, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [skew3_def, pow_two, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · exact le_trans (hab (x 1) (x 0)) (by nlinarith [sq_nonneg (x 2)])
  · exact le_trans (hab (x 2) (x 0)) (by nlinarith [sq_nonneg (x 1)])
  · exact le_trans (hab (x 0) (x 1)) (by nlinarith [sq_nonneg (x 2)])
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · exact le_trans (hab (x 2) (x 1)) (by nlinarith [sq_nonneg (x 0)])
  · exact le_trans (hab (x 0) (x 2)) (by nlinarith [sq_nonneg (x 1)])
  · exact le_trans (hab (x 1) (x 2)) (by nlinarith [sq_nonneg (x 0)])
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma abs_dotProduct_le_norm3 (x y : Fin 3 → ℝ) :
    |x ⬝ᵥ y| ≤ norm3 x * (|y 0| + |y 1| + |y 2|) := by
  have hx0 : |x 0| ≤ norm3 x := by
    rw [← Real.sqrt_sq_eq_abs, norm3_def, normSq3_def, dotProduct, Fin.sum_univ_three]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
  have hx1 : |x 1| ≤ norm3 x := by
    rw [← Real.sqrt_sq_eq_abs, norm3_def, normSq3_def, dotProduct, Fin.sum_univ_three]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)])
  have hx2 : |x 2| ≤ norm3 x := by
    rw [← Real.sqrt_sq_eq_abs, norm3_def, normSq3_def, dotProduct, Fin.sum_univ_three]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  rw [dotProduct, Fin.sum_univ_three]
  have htri : |x 0 * y 0 + x 1 * y 1 + x 2 * y 2| ≤ |x 0 * y 0| + |x 1 * y 1| + |x 2 * y 2| :=
    linarith_tri (x 0 * y 0) (x 1 * y 1) (x 2 * y 2)
  calc
    |x 0 * y 0 + x 1 * y 1 + x 2 * y 2|
        ≤ |x 0 * y 0| + |x 1 * y 1| + |x 2 * y 2| := htri
    _ = |x 0| * |y 0| + |x 1| * |y 1| + |x 2| * |y 2| := by
      simp only [abs_mul]
    _ ≤ norm3 x * |y 0| + norm3 x * |y 1| + norm3 x * |y 2| := by
      gcongr
    _ = norm3 x * (|y 0| + |y 1| + |y 2|) := by ring
where
  linarith_tri (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
    le_trans (abs_add_le (a + b) c) (by linarith [abs_add_le a b])

private lemma continuous_normSq3 : Continuous normSq3 := by
  have h : normSq3 = fun x : Fin 3 → ℝ ↦ x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    ext x
    simp [normSq3_def, dotProduct, Fin.sum_univ_three]
  rw [h]
  fun_prop

private lemma continuous_norm3 : Continuous norm3 := by
  have h : norm3 = fun x : Fin 3 → ℝ ↦ Real.sqrt (normSq3 x) := by
    ext x
    exact norm3_def x
  rw [h]
  exact Real.continuous_sqrt.comp continuous_normSq3

private lemma continuous_skew3_entry (i j : Fin 3) :
    Continuous (fun x : Fin 3 → ℝ ↦ skew3 x i j) := by
  fin_cases i <;> fin_cases j <;>
    · simp only [skew3_def, Matrix.of_apply]
      fun_prop

private lemma tendsto_dexpInvSO3_zero (i j : Fin 3) :
    Tendsto (fun x : Fin 3 → ℝ ↦ dexpInvSO3 x i j) (𝓝 0)
      (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) := by
  have hnorm_ev : ∀ᶠ x : Fin 3 → ℝ in 𝓝 0, norm3 x ≤ 2 := by
    have hcont : Tendsto norm3 (𝓝 0) (𝓝 (norm3 0)) := continuous_norm3.continuousAt (x := 0)
    rw [norm3_zero] at hcont
    exact (hcont.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))).mono fun _ hx ↦ le_of_lt hx
  have hterm1 : Tendsto (fun x : Fin 3 → ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
      (1 / 2 : ℝ) * skew3 x i j) (𝓝 0) (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) := by
    have hskew : Tendsto (fun x : Fin 3 → ℝ ↦ skew3 x i j) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun x : Fin 3 → ℝ ↦ skew3 x i j) (𝓝 0) (𝓝 (skew3 0 i j)) :=
        (continuous_skew3_entry i j).continuousAt (x := 0)
      simpa [skew3_zero] using h0
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hskew)
  have hterm2 : Tendsto (fun x : Fin 3 → ℝ ↦
      if x = 0 then (0 : ℝ) else ((1 - gammaSO3 x) / normSq3 x) * ((skew3 x) ^ 2) i j)
      (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ (1 / 4 : ℝ) * normSq3 x) ?_ ?_
    · refine hnorm_ev.mono fun x hx ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_one_sub_gammaSO3_div_normSq3_le hx0 hx)
          (abs_skew3_sq_le x i j) (abs_nonneg _) (by norm_num)
    · have h0 : Tendsto normSq3 (𝓝 0) (𝓝 0) := by
        have hc : Tendsto normSq3 (𝓝 0) (𝓝 (normSq3 0)) := continuous_normSq3.continuousAt (x := 0)
        simpa [normSq3_zero] using hc
      simpa using tendsto_const_nhds.mul h0
  have heq : (fun x : Fin 3 → ℝ ↦ dexpInvSO3 x i j) =
      fun x ↦ ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 / 2 : ℝ) * skew3 x i j) +
        (if x = 0 then (0 : ℝ) else ((1 - gammaSO3 x) / normSq3 x) * ((skew3 x) ^ 2) i j) := by
    ext x
    by_cases hx0 : x = 0
    · simp [dexpInvSO3_def, hx0]
    · simp [dexpInvSO3_def, hx0]
  rw [heq]
  simpa using hterm1.add hterm2

private lemma tendsto_dDexpInvSO3_zero (y : Fin 3 → ℝ) (i j : Fin 3) :
    Tendsto (fun x : Fin 3 → ℝ ↦ dDexpInvSO3 x y i j) (𝓝 0)
      (𝓝 ((-(1 / 2 : ℝ) • skew3 y) i j)) := by
  have hnorm_ev : ∀ᶠ x : Fin 3 → ℝ in 𝓝 0, norm3 x ≤ 2 := by
    have hcont : Tendsto norm3 (𝓝 0) (𝓝 (norm3 0)) := continuous_norm3.continuousAt (x := 0)
    rw [norm3_zero] at hcont
    exact (hcont.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))).mono fun _ hx ↦ le_of_lt hx
  have hlin_cont : Continuous (fun x : Fin 3 → ℝ ↦
      (skew3 x * skew3 y + skew3 y * skew3 x) i j) := by
    have hfun : (fun x : Fin 3 → ℝ ↦ (skew3 x * skew3 y + skew3 y * skew3 x) i j) =
        fun x ↦ (∑ k : Fin 3, skew3 x i k * skew3 y k j) +
          (∑ k : Fin 3, skew3 y i k * skew3 x k j) := by
      ext x; simp [Matrix.add_apply, Matrix.mul_apply]
    rw [hfun]
    have hc1 : Continuous (fun x : Fin 3 → ℝ ↦ ∑ k : Fin 3, skew3 x i k * skew3 y k j) := by
      simp only [Fin.sum_univ_three]
      exact (((continuous_skew3_entry i 0).mul continuous_const).add
        ((continuous_skew3_entry i 1).mul continuous_const)).add
        ((continuous_skew3_entry i 2).mul continuous_const)
    have hc2 : Continuous (fun x : Fin 3 → ℝ ↦ ∑ k : Fin 3, skew3 y i k * skew3 x k j) := by
      simp only [Fin.sum_univ_three]
      exact ((continuous_const.mul (continuous_skew3_entry 0 j)).add
        (continuous_const.mul (continuous_skew3_entry 1 j))).add
        (continuous_const.mul (continuous_skew3_entry 2 j))
    exact hc1.add hc2
  have hlin_zero : Tendsto (fun x : Fin 3 → ℝ ↦
      |(skew3 x * skew3 y + skew3 y * skew3 x) i j|) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : Fin 3 → ℝ ↦ (skew3 x * skew3 y + skew3 y * skew3 x) i j)
        (𝓝 0) (𝓝 0) := by
      have hc : Tendsto (fun x : Fin 3 → ℝ ↦ (skew3 x * skew3 y + skew3 y * skew3 x) i j)
          (𝓝 0) (𝓝 ((skew3 0 * skew3 y + skew3 y * skew3 0) i j)) :=
        hlin_cont.continuousAt (x := 0)
      simpa [skew3_zero] using hc
    simpa using h0.abs
  have hterm1 : Tendsto (fun x : Fin 3 → ℝ ↦
      if x = 0 then (0 : ℝ)
      else ((1 - gammaSO3 x) / normSq3 x) * (skew3 x * skew3 y + skew3 y * skew3 x) i j)
      (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun x ↦ (1 / 4 : ℝ) * |(skew3 x * skew3 y + skew3 y * skew3 x) i j|) ?_ ?_
    · refine hnorm_ev.mono fun x hx ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_one_sub_gammaSO3_div_normSq3_le hx0 hx)
          le_rfl (abs_nonneg _) (by norm_num)
    · simpa using tendsto_const_nhds.mul hlin_zero
  have hterm2 : Tendsto (fun x : Fin 3 → ℝ ↦
      if x = 0 then (0 : ℝ)
      else (((x ⬝ᵥ y) / (normSq3 x) ^ 2) * (1 / betaSO3 x + gammaSO3 x - 2)) *
        ((skew3 x) ^ 2) i j) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ norm3 x * (|y 0| + |y 1| + |y 2|)) ?_ ?_
    · refine hnorm_ev.mono fun x hx ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hr2_pos : 0 < normSq3 x :=
          lt_of_le_of_ne (normSq3_nonneg x) (Ne.symm (mt (normSq3_eq_zero_iff x).mp hx0))
        have hr_nonneg : 0 ≤ norm3 x := norm3_nonneg x
        have hy_nonneg : 0 ≤ |y 0| + |y 1| + |y 2| := by positivity
        simp only [hx0, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (sq_pos_of_pos hr2_pos)]
        have hdot := abs_dotProduct_le_norm3 x y
        have hbg := abs_inv_beta_add_gamma_sub_two_le hx0 hx
        have hsq := abs_skew3_sq_le x i j
        have hnum1 : |x ⬝ᵥ y| * |1 / betaSO3 x + gammaSO3 x - 2| ≤
            (norm3 x * (|y 0| + |y 1| + |y 2|)) * normSq3 x :=
          mul_le_mul hdot hbg (abs_nonneg _) (mul_nonneg hr_nonneg hy_nonneg)
        have hnum : |x ⬝ᵥ y| * |1 / betaSO3 x + gammaSO3 x - 2| * |((skew3 x) ^ 2) i j| ≤
            (norm3 x * (|y 0| + |y 1| + |y 2|)) * normSq3 x * normSq3 x :=
          mul_le_mul hnum1 hsq (abs_nonneg _)
            (mul_nonneg (mul_nonneg hr_nonneg hy_nonneg) (le_of_lt hr2_pos))
        have hr2_sq : (normSq3 x) ^ 2 = normSq3 x * normSq3 x := sq _
        calc
          |x ⬝ᵥ y| / (normSq3 x) ^ 2 * |1 / betaSO3 x + gammaSO3 x - 2| * |((skew3 x) ^ 2) i j|
              = (|x ⬝ᵥ y| * |1 / betaSO3 x + gammaSO3 x - 2| * |((skew3 x) ^ 2) i j|) /
                (normSq3 x) ^ 2 := by ring
          _ ≤ ((norm3 x * (|y 0| + |y 1| + |y 2|)) * normSq3 x * normSq3 x) /
                (normSq3 x) ^ 2 := by gcongr
          _ = norm3 x * (|y 0| + |y 1| + |y 2|) := by
            rw [hr2_sq]
            field_simp [ne_of_gt hr2_pos]
    · have h0 : Tendsto norm3 (𝓝 0) (𝓝 0) := by
        have hc : Tendsto norm3 (𝓝 0) (𝓝 (norm3 0)) := continuous_norm3.continuousAt (x := 0)
        simpa [norm3_zero] using hc
      simpa using h0.mul tendsto_const_nhds
  have heq : (fun x : Fin 3 → ℝ ↦ dDexpInvSO3 x y i j) =
      fun x ↦ (-(1 / 2 : ℝ) • skew3 y) i j +
        (if x = 0 then (0 : ℝ)
          else ((1 - gammaSO3 x) / normSq3 x) * (skew3 x * skew3 y + skew3 y * skew3 x) i j) +
        (if x = 0 then (0 : ℝ)
          else (((x ⬝ᵥ y) / (normSq3 x) ^ 2) * (1 / betaSO3 x + gammaSO3 x - 2)) *
            ((skew3 x) ^ 2) i j) := by
    ext x
    by_cases hx0 : x = 0
    · simp [dDexpInvSO3_def, hx0]
    · simp [dDexpInvSO3_def, hx0]
      ring
  rw [heq]
  simpa using (tendsto_const_nhds.add hterm1).add hterm2

/-- **Removable singularity limit of `\mathbf{dexp}_{\mathbf{X}}^{-1}` as `\|\mathbf{x}\| \to 0`**
(main.tex:245): for every matrix entry `(i, j)`,
`\lim_{\mathbf{x} \to \mathbf{0}} (\mathbf{dexp}_{(\mathbf{x}, \mathbf{y})}^{-1})_{ij} =
(\mathbf{I} - \tfrac{1}{2}\mathbf{ad}_{(0, \mathbf{y})})_{ij}`. -/
theorem tendsto_dexpInvSE3_rotPart_zero (y : Fin 3 → ℝ) (i j : ScrewIdx) :
    Tendsto (fun x : Fin 3 → ℝ ↦ dexpInvSE3 (screwVec x y) i j) (𝓝 0)
      (𝓝 ((1 - (1 / 2 : ℝ) • adSE3 (screwVec 0 y)) i j)) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa [dexpInvSE3_def, adSE3_def, Matrix.one_apply] using tendsto_dexpInvSO3_zero i j
    | inr j =>
      simp [dexpInvSE3_def, adSE3_def]
  | inr i =>
    cases j with
    | inl j =>
      simpa [dexpInvSE3_def, adSE3_def, Matrix.one_apply] using tendsto_dDexpInvSO3_zero y i j
    | inr j =>
      simpa [dexpInvSE3_def, adSE3_def, Matrix.one_apply] using tendsto_dexpInvSO3_zero i j

/-- **Removable singularity limit of the quartic formula (11) (`\label{dexpInvSE3ad2}`)** as
`\|\mathbf{x}\| \to 0` (main.tex:245). -/
theorem tendsto_dexpInvSE3Quartic_rotPart_zero (y : Fin 3 → ℝ) (i j : ScrewIdx) :
    Tendsto (fun x : Fin 3 → ℝ ↦ dexpInvSE3Quartic (screwVec x y) i j) (𝓝 0)
      (𝓝 ((1 - (1 / 2 : ℝ) • adSE3 (screwVec 0 y)) i j)) := by
  simpa only [dexpInvSE3Quartic_eq_dexpInvSE3] using tendsto_dexpInvSE3_rotPart_zero y i j

/-! ### 2. Analytic Directional Derivatives of `dexp⁻¹` on `SO(3)` and `SE(3)` -/

private lemma hasDerivAt_normSq3_line (x u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ normSq3 (x + t • u)) (2 * (x ⬝ᵥ u)) 0 := by
  have hfun : (fun t : ℝ ↦ normSq3 (x + t • u)) =
      fun t ↦ normSq3 x + t * (2 * (x ⬝ᵥ u)) + t ^ 2 * normSq3 u := by
    ext t
    simp [normSq3_def, dotProduct, Fin.sum_univ_three]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ normSq3 x) 0 0 := hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (2 * (x ⬝ᵥ u))) (1 * (2 * (x ⬝ᵥ u))) 0 :=
    (hasDerivAt_id 0).mul_const _
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * normSq3 u)
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * normSq3 u) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  convert (h1.add h2).add h3 using 1
  ring

private lemma eventually_add_smul_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) (u : Fin 3 → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • u ≠ 0 := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hr2_pos : 0 < normSq3 x := lt_of_le_of_ne (normSq3_nonneg x) hr2.symm
  have hcont : Continuous (fun t : ℝ ↦ normSq3 (x + t • u)) :=
    continuous_normSq3.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hpos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < normSq3 (x + t • u) :=
    (hcont.continuousAt (x := 0)).eventually (lt_mem_nhds (by simpa using hr2_pos))
  exact hpos.mono fun t ht h0 ↦ by simp [h0] at ht

private lemma norm3_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < norm3 x := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  rw [norm3_def]
  exact Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nonneg x) hr2.symm)

private lemma hasDerivAt_norm3_line {x : Fin 3 → ℝ} (hx : x ≠ 0) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ norm3 (x + t • u)) ((x ⬝ᵥ u) / norm3 x) 0 := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hr_pos : 0 < norm3 x := norm3_pos_of_ne_zero hx
  have hfun : (fun t : ℝ ↦ norm3 (x + t • u)) =
      fun t : ℝ ↦ Real.sqrt (normSq3 (x + t • u)) := by
    ext t
    exact norm3_def _
  rw [hfun]
  have h0 : normSq3 (x + (0 : ℝ) • u) ≠ 0 := by simpa using hr2
  have hsq := (hasDerivAt_normSq3_line x u).sqrt h0
  refine hsq.congr_deriv ?_
  have hr_eq : Real.sqrt (normSq3 (x + (0 : ℝ) • u)) = norm3 x := by
    simp [norm3_def]
  rw [hr_eq]
  field_simp [ne_of_gt hr_pos]

private lemma sin_half_norm3_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) (hβ : betaSO3 x ≠ 0) :
    Real.sin (norm3 x / 2) ≠ 0 := by
  have hr : norm3 x ≠ 0 := ne_of_gt (norm3_pos_of_ne_zero hx)
  intro hs
  apply hβ
  rw [betaSO3_def, Real.sinc_of_ne_zero (div_ne_zero hr two_ne_zero), hs, zero_div, sq, mul_zero]

private lemma hasDerivAt_gammaSO3_line {x : Fin 3 → ℝ} (hx : x ≠ 0) (hβ : betaSO3 x ≠ 0)
    (u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ gammaSO3 (x + t • u))
      (((x ⬝ᵥ u) / normSq3 x) * (gammaSO3 x - 1 / betaSO3 x)) 0 := by
  have hr_pos : 0 < norm3 x := norm3_pos_of_ne_zero hx
  have hs : Real.sin (norm3 x / 2) ≠ 0 := sin_half_norm3_ne_zero hx hβ
  have hev_eq : (fun t : ℝ ↦ gammaSO3 (x + t • u)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (norm3 (x + t • u) / 2) * Real.cos (norm3 (x + t • u) / 2) /
        Real.sin (norm3 (x + t • u) / 2) :=
    (eventually_add_smul_ne_zero hx u).mono fun t ht ↦ gammaSO3_eq_cot_form ht
  have hr_d : HasDerivAt (fun t : ℝ ↦ norm3 (x + t • u) / 2) ((x ⬝ᵥ u) / (2 * norm3 x)) 0 := by
    convert (hasDerivAt_norm3_line hx u).div_const 2 using 1
    ring
  have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (norm3 (x + t • u) / 2))
      (-Real.sin (norm3 x / 2) * ((x ⬝ᵥ u) / (2 * norm3 x))) 0 := by
    simpa using hr_d.cos
  have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (norm3 (x + t • u) / 2))
      (Real.cos (norm3 x / 2) * ((x ⬝ᵥ u) / (2 * norm3 x))) 0 := by
    simpa using hr_d.sin
  have hnum_d := hr_d.mul hcos_d
  have hquot := hnum_d.div hsin_d (by simpa using hs)
  refine (hquot.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hγ := gammaSO3_eq_cot_form hx
  have hβinv := inv_betaSO3_eq_div_sin_sq hx
  have hr_sq : (norm3 x) ^ 2 = normSq3 x := norm3_sq x
  have htrig : (Real.cos (norm3 x / 2)) ^ 2 + (Real.sin (norm3 x / 2)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  simp only [Pi.mul_apply, zero_smul, add_zero]
  rw [hγ, hβinv, ← hr_sq]
  field_simp [ne_of_gt hr_pos, hs]
  linear_combination -(norm3 x * (x ⬝ᵥ u) * htrig)

private lemma hasDerivAt_inv_betaSO3_line {x : Fin 3 → ℝ} (hx : x ≠ 0) (hβ : betaSO3 x ≠ 0)
    (u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / betaSO3 (x + t • u))
      (((x ⬝ᵥ u) / normSq3 x) * (2 * (1 - gammaSO3 x) / betaSO3 x)) 0 := by
  have hr_pos : 0 < norm3 x := norm3_pos_of_ne_zero hx
  have hs : Real.sin (norm3 x / 2) ≠ 0 := sin_half_norm3_ne_zero hx hβ
  have hev_eq : (fun t : ℝ ↦ 1 / betaSO3 (x + t • u)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (norm3 (x + t • u) / 2) ^ 2 / (Real.sin (norm3 (x + t • u) / 2)) ^ 2 :=
    (eventually_add_smul_ne_zero hx u).mono fun t ht ↦ inv_betaSO3_eq_div_sin_sq ht
  have hr_d : HasDerivAt (fun t : ℝ ↦ norm3 (x + t • u) / 2) ((x ⬝ᵥ u) / (2 * norm3 x)) 0 := by
    convert (hasDerivAt_norm3_line hx u).div_const 2 using 1
    ring
  have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (norm3 (x + t • u) / 2))
      (Real.cos (norm3 x / 2) * ((x ⬝ᵥ u) / (2 * norm3 x))) 0 := by
    simpa using hr_d.sin
  have hnum_d : HasDerivAt (fun t : ℝ ↦ (norm3 (x + t • u) / 2) ^ 2)
      (2 * (norm3 x / 2) * ((x ⬝ᵥ u) / (2 * norm3 x))) 0 := by
    simpa [pow_one] using hr_d.fun_pow 2
  have hden_d : HasDerivAt (fun t : ℝ ↦ (Real.sin (norm3 (x + t • u) / 2)) ^ 2)
      (2 * Real.sin (norm3 x / 2) * (Real.cos (norm3 x / 2) * ((x ⬝ᵥ u) / (2 * norm3 x)))) 0 := by
    simpa [pow_one] using hsin_d.fun_pow 2
  have hquot := hnum_d.div hden_d (by simpa using pow_ne_zero 2 hs)
  refine (hquot.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hγ := gammaSO3_eq_cot_form hx
  have hβinv := inv_betaSO3_eq_div_sin_sq hx
  have hr_sq : (norm3 x) ^ 2 = normSq3 x := norm3_sq x
  simp only [zero_smul, add_zero]
  have hdiv : 2 * (1 - gammaSO3 x) / betaSO3 x = 2 * (1 - gammaSO3 x) * (1 / betaSO3 x) := by ring
  rw [hdiv, hγ, hβinv, ← hr_sq]
  field_simp [ne_of_gt hr_pos, hs]

private lemma hasDerivAt_skew3_line (x u : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ skew3 (x + t • u) i j) (skew3 u i j) 0 := by
  have hfun : (fun t : ℝ ↦ skew3 (x + t • u) i j) =
      fun t ↦ skew3 x i j + t * skew3 u i j := by
    ext t
    simp [skew3_add, skew3_smul]
  rw [hfun]
  have h2 : HasDerivAt (fun t : ℝ ↦ t * skew3 u i j) (skew3 u i j) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (skew3 u i j)
  exact h2.const_add (skew3 x i j)

private lemma hasDerivAt_f1_line {x : Fin 3 → ℝ} (hx : x ≠ 0) (hβ : betaSO3 x ≠ 0)
    (u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - gammaSO3 (x + t • u)) / normSq3 (x + t • u))
      (((x ⬝ᵥ u) / (normSq3 x) ^ 2) * (1 / betaSO3 x + gammaSO3 x - 2)) 0 := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - gammaSO3 (x + t • u))
      (-(((x ⬝ᵥ u) / normSq3 x) * (gammaSO3 x - 1 / betaSO3 x))) 0 :=
    (hasDerivAt_gammaSO3_line hx hβ u).const_sub (1 : ℝ)
  have hden := hasDerivAt_normSq3_line x u
  refine (hnum.div hden (by simpa using hr2)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  field_simp [hr2]
  ring

private lemma hasDerivAt_f2_line {x : Fin 3 → ℝ} (hx : x ≠ 0) (hβ : betaSO3 x ≠ 0)
    (u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / betaSO3 (x + t • u) + gammaSO3 (x + t • u) - 2) /
        (normSq3 (x + t • u)) ^ 2)
      (((x ⬝ᵥ u) / (normSq3 x) ^ 3) *
        (8 - 3 * gammaSO3 x - (gammaSO3 x) ^ 2 - normSq3 x / 4 -
          (2 / (betaSO3 x) ^ 2) * (alphaSO3 x + betaSO3 x))) 0 := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 / betaSO3 (x + t • u) + gammaSO3 (x + t • u) - 2)
      (((x ⬝ᵥ u) / normSq3 x) * (2 * (1 - gammaSO3 x) / betaSO3 x) +
        ((x ⬝ᵥ u) / normSq3 x) * (gammaSO3 x - 1 / betaSO3 x)) 0 :=
    ((hasDerivAt_inv_betaSO3_line hx hβ u).add (hasDerivAt_gammaSO3_line hx hβ u)).sub_const 2
  have hden : HasDerivAt (fun t : ℝ ↦ (normSq3 (x + t • u)) ^ 2)
      (2 * normSq3 x * (2 * (x ⬝ᵥ u))) 0 := by
    simpa [pow_one] using (hasDerivAt_normSq3_line x u).fun_pow 2
  refine (hnum.div hden (by simpa using pow_ne_zero 2 hr2)).congr_deriv ?_
  have hγ_sq' : (gammaSO3 x) ^ 2 * betaSO3 x + (normSq3 x / 4) * betaSO3 x = 1 := by
    have h := gammaSO3_sq_add_quarter_normSq3 hβ
    field_simp [hβ] at h ⊢
    linarith
  have hα : alphaSO3 x = gammaSO3 x * betaSO3 x := by
    rw [gammaSO3_def, div_mul_cancel₀ _ hβ]
  simp only [zero_smul, add_zero]
  rw [hα]
  field_simp [hr2, hβ]
  linear_combination 4 * (x ⬝ᵥ u) * hγ_sq'

/-- **Analytic directional derivative of `\mathbf{dexp}_{\mathbf{x}}^{-1}` on `SO(3)`**
(main.tex:210–220, Equation (13) main.tex:318–322): for every `\mathbf{x} \neq 0` with
`\beta(\mathbf{x}) \neq 0` and every direction `\mathbf{y} \in \mathbb{R}^3`,
`\left.\frac{d}{dt}\right|_{t=0} \mathbf{dexp}_{\mathbf{x} + t\mathbf{y}}^{-1} =
(\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})`. -/
theorem hasDerivAt_dexpInvSO3_line {x : Fin 3 → ℝ} (hx : x ≠ 0) (hβ : betaSO3 x ≠ 0)
    (y : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ dexpInvSO3 (x + t • y) i j) (dDexpInvSO3 x y i j) 0 := by
  have hev_eq : (fun t : ℝ ↦ dexpInvSO3 (x + t • y) i j) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 / 2 : ℝ) * skew3 (x + t • y) i j +
        ((1 - gammaSO3 (x + t • y)) / normSq3 (x + t • y)) * ((skew3 (x + t • y)) ^ 2) i j :=
    (eventually_add_smul_ne_zero hx y).mono fun t ht ↦ by
      simp [dexpInvSO3_def, ht]
      ring
  have hsq_d : HasDerivAt (fun t : ℝ ↦ ((skew3 (x + t • y)) ^ 2) i j)
      ((skew3 x * skew3 y + skew3 y * skew3 x) i j) 0 := by
    have hfun : (fun t : ℝ ↦ ((skew3 (x + t • y)) ^ 2) i j) =
        fun t ↦ ∑ k : Fin 3, skew3 (x + t • y) i k * skew3 (x + t • y) k j := by
      ext t; simp [pow_two, Matrix.mul_apply]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun (k : Fin 3) (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_skew3_line x y i k).mul (hasDerivAt_skew3_line x y k j)
    refine hsum.congr_deriv ?_
    simp only [zero_smul, add_zero, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    exact add_comm _ _
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
      (1 / 2 : ℝ) * skew3 (x + t • y) i j) (-(1 / 2 : ℝ) * skew3 y i j) 0 := by
    convert ((hasDerivAt_skew3_line x y i j).const_mul (1 / 2 : ℝ)).const_sub
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) using 1
    ring
  have h2 := (hasDerivAt_f1_line hx hβ y).mul hsq_d
  refine ((h1.add h2).congr_of_eventuallyEq hev_eq).congr_deriv ?_
  simp only [zero_smul, add_zero, dDexpInvSO3_def, hx, ↓reduceIte, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Analytic directional derivative of `(\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})`**
(unnumbered display `\label{diff2dexpInvSO31}`, main.tex:280–314): for every
`\mathbf{X} = (\mathbf{x}, \mathbf{y})` with `\mathbf{x} \neq 0` and `\beta(\mathbf{x}) \neq 0`,
and every direction `\mathbf{U} = (\mathbf{u}, \mathbf{v})`,
`\left.\frac{d}{dt}\right|_{t=0} (\mathrm{D}_{\mathbf{x} + t\mathbf{u}}\mathbf{dexp}^{-1})
(\mathbf{y} + t\mathbf{v}) = (\mathrm{D}_{\mathbf{X}}\mathbf{Ddexp}^{-1})(\mathbf{U})`,
confirming that the repaired bilinear formula `dDdexpInvSE3` is the exact derivative. -/
theorem hasDerivAt_dDexpInvSO3_line {X : ScrewIdx → ℝ} (hx : rotPart X ≠ 0)
    (hβ : betaSO3 (rotPart X) ≠ 0) (U : ScrewIdx → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ dDexpInvSO3 (rotPart (X + t • U)) (transPart (X + t • U)) i j)
      (dDdexpInvSE3 X U i j) 0 := by
  set x := rotPart X
  set y := transPart X
  set u := rotPart U
  set v := transPart U
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hev_eq :
      (fun t : ℝ ↦ dDexpInvSO3 (rotPart (X + t • U)) (transPart (X + t • U)) i j) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦
        -(1 / 2 : ℝ) * skew3 (y + t • v) i j +
          ((1 - gammaSO3 (x + t • u)) / normSq3 (x + t • u)) *
            (skew3 (x + t • u) * skew3 (y + t • v) +
              skew3 (y + t • v) * skew3 (x + t • u)) i j +
          ((x + t • u) ⬝ᵥ (y + t • v)) *
            ((1 / betaSO3 (x + t • u) + gammaSO3 (x + t • u) - 2) /
              (normSq3 (x + t • u)) ^ 2) *
            ((skew3 (x + t • u)) ^ 2) i j :=
    (eventually_add_smul_ne_zero hx u).mono fun t ht ↦ by
      simp only [rotPart_add, rotPart_smul, transPart_add, transPart_smul, dDexpInvSO3_def,
        show rotPart X + t • rotPart U ≠ 0 from ht, ↓reduceIte, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * skew3 (y + t • v) i j)
      (-(1 / 2 : ℝ) * skew3 v i j) 0 :=
    (hasDerivAt_skew3_line y v i j).const_mul (-(1 / 2 : ℝ))
  have hxy_mat : HasDerivAt
      (fun t : ℝ ↦ (skew3 (x + t • u) * skew3 (y + t • v) +
        skew3 (y + t • v) * skew3 (x + t • u)) i j)
      ((skew3 x * skew3 v + skew3 v * skew3 x + skew3 y * skew3 u + skew3 u * skew3 y) i j) 0 := by
    have hfun : (fun t : ℝ ↦ (skew3 (x + t • u) * skew3 (y + t • v) +
          skew3 (y + t • v) * skew3 (x + t • u)) i j) =
        fun t ↦ ∑ k : Fin 3, (skew3 (x + t • u) i k * skew3 (y + t • v) k j +
          skew3 (y + t • v) i k * skew3 (x + t • u) k j) := by
      ext t; simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun (k : Fin 3) (_ : k ∈ Finset.univ) ↦
      ((hasDerivAt_skew3_line x u i k).mul (hasDerivAt_skew3_line y v k j)).add
        ((hasDerivAt_skew3_line y v i k).mul (hasDerivAt_skew3_line x u k j))
    refine hsum.congr_deriv ?_
    simp only [zero_smul, add_zero, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    ring
  have h2 := (hasDerivAt_f1_line hx hβ u).mul hxy_mat
  have hdot_d : HasDerivAt (fun t : ℝ ↦ (x + t • u) ⬝ᵥ (y + t • v)) (x ⬝ᵥ v + y ⬝ᵥ u) 0 := by
    have hfun : (fun t : ℝ ↦ (x + t • u) ⬝ᵥ (y + t • v)) =
        fun t ↦ (x ⬝ᵥ y + t * (x ⬝ᵥ v + y ⬝ᵥ u)) + t ^ 2 * (u ⬝ᵥ v) := by
      ext t; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hfun]
    have hab : HasDerivAt (fun t : ℝ ↦ x ⬝ᵥ y + t * (x ⬝ᵥ v + y ⬝ᵥ u)) (x ⬝ᵥ v + y ⬝ᵥ u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x ⬝ᵥ v + y ⬝ᵥ u)).const_add (x ⬝ᵥ y)
    have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (u ⬝ᵥ v)) (0 : ℝ) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (u ⬝ᵥ v)
    simpa using hab.fun_add hc
  have hsq_d : HasDerivAt (fun t : ℝ ↦ ((skew3 (x + t • u)) ^ 2) i j)
      ((skew3 x * skew3 u + skew3 u * skew3 x) i j) 0 := by
    have hfun : (fun t : ℝ ↦ ((skew3 (x + t • u)) ^ 2) i j) =
        fun t ↦ ∑ k : Fin 3, skew3 (x + t • u) i k * skew3 (x + t • u) k j := by
      ext t; simp [pow_two, Matrix.mul_apply]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun (k : Fin 3) (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_skew3_line x u i k).mul (hasDerivAt_skew3_line x u k j)
    refine hsum.congr_deriv ?_
    simp only [zero_smul, add_zero, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    exact add_comm _ _
  have h3 := (hdot_d.mul (hasDerivAt_f2_line hx hβ u)).mul hsq_d
  refine (((h1.add h2).add h3).congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hrot : rotPart X ≠ 0 := hx
  have hβ' : betaSO3 (rotPart X) ≠ 0 := hβ
  have hr2' : normSq3 (rotPart X) ≠ 0 := hr2
  have h1β : 1 / betaSO3 (rotPart X) =
      (gammaSO3 (rotPart X)) ^ 2 + normSq3 (rotPart X) / 4 :=
    (gammaSO3_sq_add_quarter_normSq3 hβ').symm
  rw [dDdexpInvSE3_def]
  simp only [hrot, ↓reduceIte, Pi.mul_apply, zero_smul, add_zero, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change _ = _
  dsimp only [x, y, u, v]
  rw [h1β]
  field_simp [hr2', hβ']
  ring

/-- **Analytic directional derivative of `\mathbf{dexp}_{\mathbf{X}}^{-1}` on `SE(3)`**
(Equation (12), `\label{diffDexpInvSE3}`, main.tex:249–277): for every `\mathbf{X}` with
`\mathbf{x} \neq 0` and `\beta(\mathbf{x}) \neq 0` and every direction `\mathbf{U}`,
`\left.\frac{d}{dt}\right|_{t=0} \mathbf{dexp}_{\mathbf{X} + t\mathbf{U}}^{-1} =
(\mathrm{D}_{\mathbf{X}}\mathbf{dexp}^{-1})(\mathbf{U})`. -/
theorem hasDerivAt_dexpInvSE3_line {X : ScrewIdx → ℝ} (hx : rotPart X ≠ 0)
    (hβ : betaSO3 (rotPart X) ≠ 0) (U : ScrewIdx → ℝ) (i j : ScrewIdx) :
    HasDerivAt (fun t : ℝ ↦ dexpInvSE3 (X + t • U) i j) (dDexpInvSE3 X U i j) 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa [dexpInvSE3_def, dDexpInvSE3_def] using
        hasDerivAt_dexpInvSO3_line hx hβ (rotPart U) i j
    | inr j =>
      simpa [dexpInvSE3_def, dDexpInvSE3_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | inr i =>
    cases j with
    | inl j =>
      simpa [dexpInvSE3_def, dDexpInvSE3_def] using
        hasDerivAt_dDexpInvSO3_line hx hβ U i j
    | inr j =>
      simpa [dexpInvSE3_def, dDexpInvSE3_def] using
        hasDerivAt_dexpInvSO3_line hx hβ (rotPart U) i j

end Papers.arxiv_2307_14164
