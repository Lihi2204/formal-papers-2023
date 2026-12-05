module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Theorem3

/-!
# Left-Boundary Sharpness at `(b, c) = (0, 0)` for Theorem 3

Extremal witness `k3SharpZero` in `InClassK3 0 0` and exact sharpness of the six left-boundary
starlike radius estimates of Theorem 3 (`(i)`, `(ii)`, `(iv)`, `(v)`, `(vii)`, and `(viii)`) at
`b = c = 0` along the imaginary axis `z = -I * r`.

## Main declarations

- `Papers.arxiv_2305_16210.k3SharpZero`, `k3SharpZero_def`, `k3SharpZero_mem_inClassK3`,
  `logDerivNormalized_k3SharpZero`: extremal function `z (1 + z ^ 2) ^ 2 / (1 - z ^ 2) ^ 2`
  in `InClassK3 0 0` and its imaginary-axis logarithmic derivative evaluation.
- `Papers.arxiv_2305_16210.thm3_starlikeRadius_parabolic_zero`,
  `thm3_starlikeRadius_starlikeOrder_zero`, `thm3_starlikeRadius_exponential_zero`,
  `thm3_starlikeRadius_cardioid_zero`, `thm3_starlikeRadius_lune_zero`, and
  `thm3_starlikeRadius_rational_zero`: exact `starlikeRadius` equalities at `b = c = 0`.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- Theorem 3 (`L878-1190`), left-boundary cases `(i)`, `(ii)`, `(iv)`, `(v)`, `(vii)`, `(viii)`.

## Formalization Notes

None (the four right-boundary cases `(iii)`, `(vi)`, `(ix)`, `(x)` are omitted here since they are
not attained at `(b, c) = (0, 0)`).
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Extremal witness at `b = c = 0` -/

section Witness

/-- Extremal witness `f₀(z) = z (1 + z ^ 2) ^ 2 / (1 - z ^ 2) ^ 2 ∈ InClassK3 0 0` achieving the
left boundary `(1 - 8 r ^ 2 - r ^ 4) / (1 - r ^ 4)` along the imaginary axis `z = -I * r`. -/
noncomputable def k3SharpZero (z : ℂ) : ℂ :=
  z * (1 + z ^ 2) ^ 2 / (1 - z ^ 2) ^ 2

theorem k3SharpZero_def (z : ℂ) :
    k3SharpZero z = z * (1 + z ^ 2) ^ 2 / (1 - z ^ 2) ^ 2 := by rw [k3SharpZero]

private lemma isNormalized_and_taylorTwo_zero {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1) (hpd0 : HasDerivAt p 0 0) :
    IsNormalizedAnalytic (fun z ↦ z * p z) ∧ taylorCoeffZero (fun z ↦ z * p z) 2 = 0 := by
  let f : ℂ → ℂ := fun z ↦ z * p z
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_id.mul hp_diff
  have hf_d0 : deriv f 0 = 1 := by
    have hmul := (hasDerivAt_id' (0 : ℂ)).fun_mul hpd0
    rw [show f = fun z ↦ z * p z from rfl, hmul.deriv, hp0]
    ring
  have hfA : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hf_d0⟩
  have heq : Set.EqOn (dslope f 0) p (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero, hp0]
    · rw [hfA.dslope_eq_div hz0]; dsimp only [f]; field_simp [hz0]
  have hd : deriv (dslope f 0) 0 = 0 := by
    rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq, hpd0.deriv]
  exact ⟨hfA, (deriv_dslope_zero_eq_taylorCoeffZero_two hfA).symm.trans hd⟩

private lemma one_add_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 : ℂ) + z ^ 2 ≠ 0 := by
  have hz2 : ‖-(z ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hz2).ne_zero

/-- The extremal witness `k3SharpZero` belongs to `InClassK3 0 0`. -/
theorem k3SharpZero_mem_inClassK3 : InClassK3 0 0 k3SharpZero := by
  let p₁ : ℂ → ℂ := fun z ↦ (1 + z ^ 2) ^ 2 / (1 - z ^ 2) ^ 2
  let p₂ : ℂ → ℂ := fun z ↦ (1 + z ^ 2) / (1 - z ^ 2) ^ 2
  let g : ℂ → ℂ := fun z ↦ z * p₂ z
  have hf_eq : k3SharpZero = fun z ↦ z * p₁ z := funext fun z ↦ by
    rw [k3SharpZero_def]; dsimp only [p₁]; ring
  have hd_add : HasDerivAt (fun z : ℂ ↦ 1 + z ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_add 1)
  have hd_sub : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_sub 1)
  have hd_den : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ 2) 0 0 := by
    simpa using (hd_sub.fun_pow 2)
  have hp₁_diff : DifferentiableOn ℂ p₁ (Metric.ball 0 1) :=
    (((differentiableOn_const 1).add (differentiableOn_id.pow 2)).pow 2).div
      (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 2)
      fun _ hz ↦ pow_ne_zero 2 (one_sub_sq_ne_zero hz)
  have hp₂_diff : DifferentiableOn ℂ p₂ (Metric.ball 0 1) :=
    ((differentiableOn_const 1).add (differentiableOn_id.pow 2)).div
      (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 2)
      fun _ hz ↦ pow_ne_zero 2 (one_sub_sq_ne_zero hz)
  have hp₁_d0 : HasDerivAt p₁ 0 0 := by
    have hd_num : HasDerivAt (fun z : ℂ ↦ (1 + z ^ 2) ^ 2) 0 0 := by
      simpa using (hd_add.fun_pow 2)
    simpa [p₁] using hd_num.fun_div hd_den (by norm_num)
  have hp₂_d0 : HasDerivAt p₂ 0 0 := by simpa [p₂] using hd_add.fun_div hd_den (by norm_num)
  obtain ⟨hfA, hfc2⟩ := isNormalized_and_taylorTwo_zero hp₁_diff (by norm_num [p₁]) hp₁_d0
  obtain ⟨hgA, hgc2⟩ := isNormalized_and_taylorTwo_zero hp₂_diff (by norm_num [p₂]) hp₂_d0
  have hp0 : IsCaratheodoryOrder 0 (mccartyExtremal 0 0) :=
    isCaratheodoryOrder_mccartyExtremal zero_lt_one (by norm_num)
  rw [hf_eq, inClassK3_iff]
  refine ⟨hfA, by simpa using hfc2, g, hgA, by simpa using hgc2, fun z hz hz0 ↦ ?_,
    fun z hz hz0 ↦ ?_⟩
  · have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
    have h1az2 : 1 + z ^ 2 ≠ 0 := one_add_sq_ne_zero hz
    have hquot : (z * p₁ z) / g z = 1 + z ^ 2 := by
      dsimp only [g, p₁, p₂]; field_simp [hz0, h1z2, h1az2]
    rw [hquot, add_sub_cancel_left, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  · have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
    have heq : g z * (1 - z ^ 2) / z = mccartyExtremal 0 0 z := by
      rw [← ofReal_zero, mccartyExtremal_ofReal_eq]
      dsimp only [g, p₂]
      push_cast
      field_simp [hz0, h1z2]
      ring
    rw [heq]
    exact hp0.lt_re hz

/-- Along the negative imaginary axis `z = -I * r` (`0 < r < 1`),
`logDerivNormalized k3SharpZero (-I * r) = (1 - 8 * r ^ 2 - r ^ 4) / (1 - r ^ 4)`. -/
theorem logDerivNormalized_k3SharpZero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    logDerivNormalized k3SharpZero (-I * (r : ℂ)) =
      (((1 - 8 * r ^ 2 - r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ) := by
  let z : ℂ := -I * (r : ℂ)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simpa [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1
  have hz0 : z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hr0.ne')
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz_ball
  have h1az2 : 1 + z ^ 2 ≠ 0 := one_add_sq_ne_zero hz_ball
  have h1r4 : (1 : ℝ) - r ^ 4 ≠ 0 := by
    have : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
    linarith
  have hfz : k3SharpZero z ≠ 0 := by
    rw [k3SharpZero_def]
    exact div_ne_zero (mul_ne_zero hz0 (pow_ne_zero 2 h1az2)) (pow_ne_zero 2 h1z2)
  have hd_num : HasDerivAt (fun w : ℂ ↦ w * (1 + w ^ 2) ^ 2)
      ((1 + z ^ 2) ^ 2 + z * (2 * (1 + z ^ 2) ^ 1 * (2 * z))) z := by
    have ha : HasDerivAt (fun w : ℂ ↦ (1 + w ^ 2) ^ 2) (2 * (1 + z ^ 2) ^ 1 * (2 * z)) z := by
      simpa using (((hasDerivAt_pow 2 z).const_add 1).fun_pow 2)
    simpa using (hasDerivAt_id' z).fun_mul ha
  have hd_den : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ 2)
      (2 * (1 - z ^ 2) ^ 1 * -(2 * z)) z := by
    simpa using (((hasDerivAt_pow 2 z).const_sub 1).fun_pow 2)
  have hd_f : HasDerivAt k3SharpZero
      ((((1 + z ^ 2) ^ 2 + z * (2 * (1 + z ^ 2) ^ 1 * (2 * z))) * (1 - z ^ 2) ^ 2 -
        z * (1 + z ^ 2) ^ 2 * (2 * (1 - z ^ 2) ^ 1 * -(2 * z))) / ((1 - z ^ 2) ^ 2) ^ 2) z := by
    have hfun : k3SharpZero = fun w ↦ w * (1 + w ^ 2) ^ 2 / (1 - w ^ 2) ^ 2 :=
      funext k3SharpZero_def
    rw [hfun]
    exact hd_num.fun_div hd_den (pow_ne_zero 2 h1z2)
  have hlog := logDerivNormalized_eq_mul_deriv_div hd_f.differentiableAt
    (k3SharpZero_mem_inClassK3.isNormalizedAnalytic.map_zero) hz0 hfz
  rw [hlog, hd_f.deriv, k3SharpZero_def]
  have hz2 : z ^ 2 = -((r : ℂ) ^ 2) := by
    dsimp only [z]; rw [mul_pow, neg_sq, I_sq]; ring
  have hz4 : z ^ 4 = (r : ℂ) ^ 4 := by
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (-((r : ℂ) ^ 2)) ^ 2 := by rw [hz2]
      _ = (r : ℂ) ^ 4 := by ring
  have h1r4c : (1 : ℂ) - (r : ℂ) ^ 4 ≠ 0 := by exact_mod_cast h1r4
  have hstep :
      z * ((((1 + z ^ 2) ^ 2 + z * (2 * (1 + z ^ 2) ^ 1 * (2 * z))) * (1 - z ^ 2) ^ 2 -
          z * (1 + z ^ 2) ^ 2 * (2 * (1 - z ^ 2) ^ 1 * -(2 * z))) / ((1 - z ^ 2) ^ 2) ^ 2) /
        (z * (1 + z ^ 2) ^ 2 / (1 - z ^ 2) ^ 2) =
      (1 + 8 * z ^ 2 - z ^ 4) / (1 - z ^ 4) := by
    have hfac : 1 - z ^ 4 = (1 - z ^ 2) * (1 + z ^ 2) := by ring
    have h1z4 : 1 - z ^ 4 ≠ 0 := hfac ▸ mul_ne_zero h1z2 h1az2
    field_simp [hz0, h1z2, h1az2, h1z4]; ring
  rw [hstep, hz2, hz4]
  push_cast
  field_simp [h1r4c]
  ring

end Witness

/-! ### Exact left-boundary sharpness at `b = c = 0` -/

section SharpnessTheorems

private lemma k3SharpZero_starlikeRadius_le {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {r₀ c : ℝ}
    (hr0 : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpoly : (1 + r₀ ^ 2) * ((1 - 8 * r₀ ^ 2 - r₀ ^ 4) - c * (1 - r₀ ^ 4)) = 0)
    (hnot : (c : ℂ) ∉ φ '' Metric.ball 0 1) :
    starlikeRadius φ {f | InClassK3 0 0 f} ≤ r₀ := by
  have h1r2 : 1 + r₀ ^ 2 ≠ 0 := by positivity
  have h1r4 : 1 - r₀ ^ 4 ≠ 0 := by
    have : r₀ ^ 4 < 1 := pow_lt_one₀ hr0.1.le hr0.2 (by norm_num)
    linarith
  have hsub : 1 - 8 * r₀ ^ 2 - r₀ ^ 4 - c * (1 - r₀ ^ 4) = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left h1r2
  have hval : (1 - 8 * r₀ ^ 2 - r₀ ^ 4) / (1 - r₀ ^ 4) = c := by
    field_simp [h1r4]; linarith
  have hnorm : ‖-I * (r₀ : ℂ)‖ = r₀ := by
    rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0.1.le]
  have hnot_z : logDerivNormalized k3SharpZero (-I * (r₀ : ℂ)) ∉ φ '' Metric.ball 0 1 := by
    rwa [logDerivNormalized_k3SharpZero hr0.1 hr0.2, hval]
  exact starlikeRadius_le_of_logDerivNormalized_not_mem hφ_diff hφ_inj hφ0
    k3SharpZero_mem_inClassK3 hr0.1.le hnorm hnot_z

/-- **Theorem 3(i) sharpness at `b = c = 0`:** exact `parabolicKernel` starlike radius of
`InClassK3 0 0`. -/
theorem thm3_starlikeRadius_parabolic_zero :
    starlikeRadius parabolicKernel {f | InClassK3 0 0 f} = thm3RadiusParabolic 0 0 := by
  refine le_antisymm ?_ (by simpa using thm3RadiusParabolic_le_starlikeRadius 0 0)
  have heq := thm3RadiusParabolic_eq_zero le_rfl le_rfl
  rw [thm3PolyParabolic_def] at heq
  refine k3SharpZero_starlikeRadius_le differentiableOn_parabolicKernel injOn_parabolicKernel
    parabolicKernel_zero (thm3RadiusParabolic_mem_Ioo le_rfl le_rfl) ?_
    (ofReal_not_mem_image_parabolicKernel le_rfl)
  linear_combination (1 / 2 : ℝ) * heq

/-- **Theorem 3(ii) sharpness at `b = c = 0`:** exact `starlikeOrderKernel α` starlike radius of
`InClassK3 0 0` for `0 ≤ α < 1`. -/
theorem thm3_starlikeRadius_starlikeOrder_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    starlikeRadius (starlikeOrderKernel α) {f | InClassK3 0 0 f} =
      thm3RadiusStarlikeOrder α 0 0 := by
  refine le_antisymm ?_ (by simpa using thm3RadiusStarlikeOrder_le_starlikeRadius hα0 hα1 0 0)
  have heq := thm3RadiusStarlikeOrder_eq_zero hα0 hα1 le_rfl le_rfl
  rw [thm3PolyStarlikeOrder_def] at heq
  refine k3SharpZero_starlikeRadius_le (differentiableOn_starlikeOrderKernel α)
    (injOn_starlikeOrderKernel hα1) (starlikeOrderKernel_zero α)
    (thm3RadiusStarlikeOrder_mem_Ioo hα0 hα1 le_rfl le_rfl) ?_
    (ofReal_not_mem_image_starlikeOrderKernel hα1 le_rfl)
  linear_combination heq

/-- **Theorem 3(iv) sharpness at `b = c = 0`:** exact `exponentialKernel` starlike radius of
`InClassK3 0 0`. -/
theorem thm3_starlikeRadius_exponential_zero :
    starlikeRadius exponentialKernel {f | InClassK3 0 0 f} = thm3RadiusExponential 0 0 := by
  refine le_antisymm ?_ (by simpa using thm3RadiusExponential_le_starlikeRadius 0 0)
  have heq := thm3RadiusExponential_eq_zero le_rfl le_rfl
  rw [thm3PolyExponential_def] at heq
  refine k3SharpZero_starlikeRadius_le differentiableOn_exponentialKernel injOn_exponentialKernel
    exponentialKernel_zero (thm3RadiusExponential_mem_Ioo le_rfl le_rfl) ?_
    (ofReal_not_mem_image_exponentialKernel le_rfl)
  have he : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hepos : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  set r₀ := thm3RadiusExponential 0 0
  apply mul_left_cancel₀ hepos
  linear_combination -heq - (1 + r₀ ^ 2) * (1 - r₀ ^ 4) * he

/-- **Theorem 3(v) sharpness at `b = c = 0`:** exact `cardioidKernel` starlike radius of
`InClassK3 0 0`. -/
theorem thm3_starlikeRadius_cardioid_zero :
    starlikeRadius cardioidKernel {f | InClassK3 0 0 f} = thm3RadiusCardioid 0 0 := by
  refine le_antisymm ?_ (by simpa using thm3RadiusCardioid_le_starlikeRadius 0 0)
  have heq := thm3RadiusCardioid_eq_zero le_rfl le_rfl
  rw [thm3PolyCardioid_def] at heq
  refine k3SharpZero_starlikeRadius_le differentiableOn_cardioidKernel injOn_cardioidKernel
    cardioidKernel_zero (thm3RadiusCardioid_mem_Ioo le_rfl le_rfl) ?_
    (ofReal_not_mem_image_cardioidKernel le_rfl)
  linear_combination (1 / 3 : ℝ) * heq

/-- **Theorem 3(vii) sharpness at `b = c = 0`:** exact `luneKernel` starlike radius of
`InClassK3 0 0`. -/
theorem thm3_starlikeRadius_lune_zero :
    starlikeRadius luneKernel {f | InClassK3 0 0 f} = thm3RadiusLune 0 0 := by
  refine le_antisymm ?_ (by simpa using thm3RadiusLune_le_starlikeRadius 0 0)
  have heq := thm3RadiusLune_eq_zero le_rfl le_rfl
  rw [thm3PolyLune_def] at heq
  refine k3SharpZero_starlikeRadius_le differentiableOn_luneKernel injOn_luneKernel
    luneKernel_zero (thm3RadiusLune_mem_Ioo le_rfl le_rfl) ?_
    (ofReal_not_mem_image_luneKernel le_rfl)
  linear_combination heq

/-- **Theorem 3(viii) sharpness at `b = c = 0`:** exact `rationalStarKernel` starlike radius of
`InClassK3 0 0`. -/
theorem thm3_starlikeRadius_rational_zero :
    starlikeRadius rationalStarKernel {f | InClassK3 0 0 f} = thm3RadiusRational 0 0 := by
  refine le_antisymm ?_ (by simpa using thm3RadiusRational_le_starlikeRadius 0 0)
  have heq := thm3RadiusRational_eq_zero le_rfl le_rfl
  rw [thm3PolyRational_def] at heq
  refine k3SharpZero_starlikeRadius_le differentiableOn_rationalStarKernel injOn_rationalStarKernel
    rationalStarKernel_zero (thm3RadiusRational_mem_Ioo le_rfl le_rfl) ?_
    (ofReal_not_mem_image_rationalStarKernel le_rfl)
  linear_combination heq

end SharpnessTheorems

end Papers.arxiv_2305_16210
