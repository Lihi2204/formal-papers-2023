module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi Zhou, "Finite-sample analysis of
   rotation operator under $l_2$ norm and $l_\infty$ norm", arXiv:2309.04867 (v1),
   https://arxiv.org/abs/2309.04867. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_04867/README.md.
-/

public import Papers.arxiv_2309_04867.LinfRates

/-!
# Exact Quarter-Turn Contraction Factor and Source Counterexamples

This module establishes the exact quarter-turn pseudo-period contraction constant and provides
constructive counterexamples to the unguarded lower-bound and numerical table claims in Section 2.3:

- Exact evaluation `linfBetaU_pi_div_two : linfBetaU (Real.pi / 2) = 1 / 2`.
- Counterexample `not_linf_lemma3_general_lower_bound_witness` at $\theta = 5\pi / 12$, showing that
  the unconditional $T$-step lower bound $\beta_l(\theta) \|x_i\|_\infty \le \|x_{i+T}\|_\infty$
  fails when the orbit crosses a corner strictly before step $i + T - 1$.
- Counterexamples `not_table1_pi_div_three_bound_witness`,
  `not_table1_pi_div_four_bound_witness`, and `not_table1_pi_div_six_bound_witness` showing that
  the four-decimal values $0.6830$, $0.7504$, and $0.8211$ reported in Table 1 strictly
  underestimate $\beta_u(\theta)$ at $\theta = \pi / 3$, $\pi / 4$, and $\pi / 6$ (respectively).

## Main declarations

- `linfBetaU_pi_div_two`
- `not_linf_lemma3_general_lower_bound_witness`
- `not_table1_pi_div_three_bound_witness`
- `not_table1_pi_div_four_bound_witness`
- `not_table1_pi_div_six_bound_witness`

## Source correspondence

Anchored to Section 2.3 (Lemma 3 and Table 1) of Mi Zhou,
*"Finite-sample analysis of rotation operator under $l_2$ norm and $l_\infty$ norm"*
(`arXiv:2309.04867v1`):
- Quarter-turn exact constant $\beta_u(\pi / 2) = 1 / 2$ (`root.tex` lines 446, 461):
  `linfBetaU_pi_div_two`.
- Unconditional $T$-step lower-bound discrepancy in Lemma 3 (`root.tex` lines 395–397):
  `not_linf_lemma3_general_lower_bound_witness`.
- Numerical precision discrepancies in Table 1 (`root.tex` lines 452–465):
  `not_table1_pi_div_three_bound_witness`, `not_table1_pi_div_four_bound_witness`,
  `not_table1_pi_div_six_bound_witness`.

## Formalization Notes

- Lemma 3 (`root.tex` lines 395–397) asserts $\beta_l(\theta) \|x_i\|_\infty \le \|x_{i+T}\|_\infty$
  for all $i > 0$ and $\theta \in (0, \pi / 2)$. When the orbit turns past a corner strictly before
  step $i + T - 1$ (e.g., $\theta = 5\pi / 12$, $T = 3$, $x_1 = (1, 0)^\top$, $i = 1$),
  $\|x_4\|_\infty < 1/2 < \beta_l(5\pi/12) \|x_1\|_\infty$.
- Table 1 (`root.tex` lines 452–465) reports four-decimal search approximations for
  $\beta_u(\theta)$ at $\theta \in \{\pi/12, \pi/6, \pi/4, \pi/3, \pi/2\}$ with stated precision
  $0.0001$: `0.8974`, `0.8211`, `0.7504`, `0.6830`, and `0.5`. While all five entries agree with
  $\beta_u(\theta)$ within `0.0001` (with `0.8974` at $\pi / 12$ rounding upward above
  $\beta_u(\pi / 12) \approx 0.897394$ and `0.5` exact at $\pi / 2$), the rounded-down values
  `0.8211` ($\pi / 6$), `0.7504` ($\pi / 4$), and `0.6830` ($\pi / 3$) lie strictly below
  $\beta_u(\theta)$, since $\beta_u(\pi / 3) \ge (1 + \sqrt{3})/4 \approx 0.6830127 > 0.6830$,
  $\beta_u(\pi / 4) > 0.750400 > 0.7504$, and $\beta_u(\pi / 6) > 0.82116 > 0.8211$.
-/

public section

namespace Papers.arxiv_2309_04867

noncomputable section

private lemma mkLinf2_zero (x y : ℝ) : mkLinf2 x y 0 = x :=
  rfl

private lemma mkLinf2_one (x y : ℝ) : mkLinf2 x y 1 = y :=
  rfl

/-! ### Exact Quarter-Turn Contraction Constant `linfBetaU (π / 2) = 1 / 2` -/

section QuarterTurnExact

private lemma kmLinfStep_pi_div_two_half_mk (x y : ℝ) :
    kmLinfStep (Real.pi / 2) (1 / 2) (mkLinf2 x y) = mkLinf2 ((x - y) / 2) ((y + x) / 2) := by
  have hnorm : ‖rotLinf (Real.pi / 2) (mkLinf2 x y)‖ = ‖mkLinf2 x y‖ := by
    rw [norm_linf2_eq, norm_linf2_eq, rotLinf_zero, rotLinf_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mkLinf2_zero, mkLinf2_one]
    simp only [zero_mul, one_mul, zero_sub, add_zero, abs_neg, max_comm]
  apply linf2_ext
  · simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotLinfNormed_apply, gammaLinf_def, hnorm, rotLinf_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mkLinf2_zero, mkLinf2_one, zero_mul, one_mul, zero_sub]
    rcases eq_or_ne (mkLinf2 x y) 0 with h0 | hne
    · have hx : x = 0 := by simpa [mkLinf2_zero] using congr_arg (fun v : Linf2 ↦ v 0) h0
      have hy : y = 0 := by simpa [mkLinf2_one] using congr_arg (fun v : Linf2 ↦ v 1) h0
      subst hx hy
      norm_num
    · rw [div_self (norm_ne_zero_iff.mpr hne)]
      ring
  · simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotLinfNormed_apply, gammaLinf_def, hnorm, rotLinf_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mkLinf2_zero, mkLinf2_one, zero_mul, one_mul, add_zero]
    rcases eq_or_ne (mkLinf2 x y) 0 with h0 | hne
    · have hx : x = 0 := by simpa [mkLinf2_zero] using congr_arg (fun v : Linf2 ↦ v 0) h0
      have hy : y = 0 := by simpa [mkLinf2_one] using congr_arg (fun v : Linf2 ↦ v 1) h0
      subst hx hy
      norm_num
    · rw [div_self (norm_ne_zero_iff.mpr hne)]
      ring

/-- Exact evaluation of the lateral-face contraction factor at $\theta = \pi / 2$:
$\beta_u(\pi / 2) = 1 / 2$. -/
theorem linfBetaU_pi_div_two : linfBetaU (Real.pi / 2) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine linfBetaU_le_of_forall_lateralLinf2 fun y hy ↦ ?_
    have hbd := linf_finite_sample_bound_pi_div_two_half y (k := 3) (by norm_num)
    rw [sub_zero, dist_zero_right, norm_eq_one_of_mem_lateralLinf2 hy, mul_one,
      kmLinfSeq_const_eq_iterate] at hbd
    simpa [pseudoPeriod_pi_div_two] using hbd
  · have hy : mkLinf2 1 0 ∈ lateralLinf2 :=
      mem_lateralLinf2_iff.mpr ⟨mkLinf2_zero 1 0, by rw [mkLinf2_one, abs_zero]; norm_num⟩
    have hit :
        (kmLinfStep (Real.pi / 2) (1 / 2))^[pseudoPeriod (Real.pi / 2)] (mkLinf2 1 0) =
          mkLinf2 0 (1 / 2) := by
      rw [pseudoPeriod_pi_div_two, Function.iterate_succ_apply', Function.iterate_one,
        kmLinfStep_pi_div_two_half_mk, kmLinfStep_pi_div_two_half_mk]
      apply linf2_ext <;> simp
    have hle := le_linfBetaU_of_mem_lateralLinf2 (θ := Real.pi / 2) hy
    rw [hit, norm_linf2_eq, mkLinf2_zero, mkLinf2_one] at hle
    norm_num at hle
    exact hle

end QuarterTurnExact

/-! ### Interval Helpers for $\sqrt{3}$ and Scaled $\ell_\infty$ KM Steps -/

section Helpers

private lemma sqrt_three_gt_173 : (173 / 100 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_three_lt_174 : Real.sqrt 3 < (174 / 100 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma sqrt_three_gt_173205 : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_three_lt_173206 : Real.sqrt 3 < (173206 / 100000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Factoring out a common positive scalar `t` from `(cos θ, sin θ)` in `kmLinfStep θ (1 / 2)`. -/
private lemma kmLinfStep_half_scaled_rot {θ t c d x₀ x₁ : ℝ} (ht : 0 < t)
    (hcos : Real.cos θ = t * c) (hsin : Real.sin θ = t * d)
    (hx_ne : mkLinf2 x₀ x₁ ≠ 0) :
    kmLinfStep θ (1 / 2) (mkLinf2 x₀ x₁) =
      mkLinf2
        ((x₀ + (max |x₀| |x₁| / max |c * x₀ - d * x₁| |d * x₀ + c * x₁|) *
          (c * x₀ - d * x₁)) / 2)
        ((x₁ + (max |x₀| |x₁| / max |c * x₀ - d * x₁| |d * x₀ + c * x₁|) *
          (d * x₀ + c * x₁)) / 2) := by
  set rx₀ := c * x₀ - d * x₁
  set rx₁ := d * x₀ + c * x₁
  have hrot0 : rotLinf θ (mkLinf2 x₀ x₁) 0 = t * rx₀ := by
    rw [rotLinf_zero, mkLinf2_zero, mkLinf2_one, hcos, hsin]
    dsimp [rx₀]
    ring
  have hrot1 : rotLinf θ (mkLinf2 x₀ x₁) 1 = t * rx₁ := by
    rw [rotLinf_one, mkLinf2_zero, mkLinf2_one, hcos, hsin]
    dsimp [rx₁]
    ring
  have hrx_pos : 0 < max |rx₀| |rx₁| := by
    have hrot_ne : rotLinf θ (mkLinf2 x₀ x₁) ≠ 0 :=
      (rotLinf_eq_zero_iff θ _).not.mpr hx_ne
    have hrot_norm_pos : 0 < ‖rotLinf θ (mkLinf2 x₀ x₁)‖ := norm_pos_iff.mpr hrot_ne
    rw [norm_linf2_eq, hrot0, hrot1, abs_mul, abs_mul, abs_of_pos ht,
      ← mul_max_of_nonneg _ _ ht.le] at hrot_norm_pos
    exact pos_of_mul_pos_right hrot_norm_pos ht.le
  have hrot_norm : ‖rotLinf θ (mkLinf2 x₀ x₁)‖ = t * max |rx₀| |rx₁| := by
    rw [norm_linf2_eq, hrot0, hrot1, abs_mul, abs_mul, abs_of_pos ht, mul_max_of_nonneg _ _ ht.le]
  have hx_norm : ‖mkLinf2 x₀ x₁‖ = max |x₀| |x₁| := by
    rw [norm_linf2_eq, mkLinf2_zero, mkLinf2_one]
  have hγ : gammaLinf θ (mkLinf2 x₀ x₁) = (max |x₀| |x₁| / max |rx₀| |rx₁|) / t := by
    rw [gammaLinf_def, hx_norm, hrot_norm]
    ring
  apply linf2_ext
  · simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotLinfNormed_apply, mkLinf2_zero, hγ, hrot0]
    field_simp [ht.ne', hrx_pos.ne']
    ring
  · simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotLinfNormed_apply, mkLinf2_one, hγ, hrot1]
    field_simp [ht.ne', hrx_pos.ne']
    ring

private lemma mkLinf2_ne_zero_of_first_ne {x₀ x₁ : ℝ} (h : x₀ ≠ 0) : mkLinf2 x₀ x₁ ≠ 0 := by
  intro heq
  have h0 : mkLinf2 x₀ x₁ 0 = (0 : Linf2) 0 := congr_arg (fun v ↦ v 0) heq
  simp only [mkLinf2_zero, PiLp.zero_apply] at h0
  exact h h0

private lemma mkLinf2_ne_zero_of_second_ne {x₀ x₁ : ℝ} (h : x₁ ≠ 0) : mkLinf2 x₀ x₁ ≠ 0 := by
  intro heq
  have h1 : mkLinf2 x₀ x₁ 1 = (0 : Linf2) 1 := congr_arg (fun v ↦ v 1) heq
  simp only [mkLinf2_one, PiLp.zero_apply] at h1
  exact h h1

end Helpers

/-! ### Lemma 3 Lower-Bound Counterexample at $\theta = 5\pi / 12$ -/

section Lemma3Counterexample

private lemma cos_five_pi_div_twelve :
    Real.cos (5 * Real.pi / 12) = (Real.sqrt 2 / 4) * (Real.sqrt 3 - 1) := by
  rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 4 + Real.pi / 6 by ring, Real.cos_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private lemma sin_five_pi_div_twelve :
    Real.sin (5 * Real.pi / 12) = (Real.sqrt 2 / 4) * (Real.sqrt 3 + 1) := by
  rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 4 + Real.pi / 6 by ring, Real.sin_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private lemma five_pi_div_twelve_coeff_bounds :
    (73 / 100 : ℝ) < Real.sqrt 3 - 1 ∧ Real.sqrt 3 - 1 < (74 / 100 : ℝ) ∧
      (273 / 100 : ℝ) < Real.sqrt 3 + 1 ∧ Real.sqrt 3 + 1 < (274 / 100 : ℝ) :=
  ⟨by linarith [sqrt_three_gt_173], by linarith [sqrt_three_lt_174],
   by linarith [sqrt_three_gt_173], by linarith [sqrt_three_lt_174]⟩

private lemma kmLinfStep_five_pi_div_twelve {x₀ x₁ : ℝ} (hne : mkLinf2 x₀ x₁ ≠ 0) :
    let c : ℝ := Real.sqrt 3 - 1
    let d : ℝ := Real.sqrt 3 + 1
    kmLinfStep (5 * Real.pi / 12) (1 / 2) (mkLinf2 x₀ x₁) =
      mkLinf2
        ((x₀ + (max |x₀| |x₁| / max |c * x₀ - d * x₁| |d * x₀ + c * x₁|) *
          (c * x₀ - d * x₁)) / 2)
        ((x₁ + (max |x₀| |x₁| / max |c * x₀ - d * x₁| |d * x₀ + c * x₁|) *
          (d * x₀ + c * x₁)) / 2) :=
  kmLinfStep_half_scaled_rot (by positivity : 0 < Real.sqrt 2 / 4)
    cos_five_pi_div_twelve sin_five_pi_div_twelve hne

private lemma five_pi_div_twelve_step1 :
    ∃ x₂0 : ℝ, kmLinfStep (5 * Real.pi / 12) (1 / 2) (mkLinf2 1 0) = mkLinf2 x₂0 (1 / 2) ∧
      (633 / 1000 : ℝ) < x₂0 ∧ x₂0 < (636 / 1000 : ℝ) := by
  obtain ⟨hc_lo, hc_hi, hd_lo, hd_hi⟩ := five_pi_div_twelve_coeff_bounds
  set c : ℝ := Real.sqrt 3 - 1
  set d : ℝ := Real.sqrt 3 + 1
  have hstep := kmLinfStep_five_pi_div_twelve (x₀ := 1) (x₁ := 0)
    (mkLinf2_ne_zero_of_first_ne one_ne_zero)
  have hrx : c * (1 : ℝ) - d * 0 = c := by ring
  have hry : d * (1 : ℝ) + c * 0 = d := by ring
  have hnx : max |(1 : ℝ)| |0| = 1 := by norm_num
  have hnr : max |c * (1 : ℝ) - d * 0| |d * (1 : ℝ) + c * 0| = d := by
    rw [hrx, hry, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  dsimp only at hstep
  rw [hstep, hnx, hnr, hrx, hry]
  refine ⟨(1 + (1 / d) * c) / 2, ?_, ?_, ?_⟩
  · apply linf2_ext
    · rfl
    · rw [mkLinf2_one, mkLinf2_one, zero_add, one_div_mul_cancel (by linarith)]
  · have h1 : (100 / 274 : ℝ) < 1 / d := by
      simpa [one_div_div] using one_div_lt_one_div_of_lt (by linarith) hd_hi
    have hmul : (100 / 274 : ℝ) * (73 / 100) < (1 / d) * c := by nlinarith
    linarith
  · have h1 : 1 / d < (100 / 273 : ℝ) := by
      simpa [one_div_div] using one_div_lt_one_div_of_lt (by norm_num) hd_lo
    have hmul : (1 / d) * c < (100 / 273 : ℝ) * (74 / 100) := by nlinarith
    linarith

private lemma five_pi_div_twelve_step2 {x₂0 : ℝ}
    (hx_lo : (633 / 1000 : ℝ) < x₂0) (hx_hi : x₂0 < (636 / 1000 : ℝ)) :
    ∃ x₃0 x₃1 : ℝ,
      kmLinfStep (5 * Real.pi / 12) (1 / 2) (mkLinf2 x₂0 (1 / 2)) = mkLinf2 x₃0 x₃1 ∧
        (175 / 1000 : ℝ) < x₃0 ∧ x₃0 < (187 / 1000 : ℝ) ∧
        (566 / 1000 : ℝ) < x₃1 ∧ x₃1 < (568 / 1000 : ℝ) := by
  obtain ⟨hc_lo, hc_hi, hd_lo, hd_hi⟩ := five_pi_div_twelve_coeff_bounds
  set c : ℝ := Real.sqrt 3 - 1
  set d : ℝ := Real.sqrt 3 + 1
  have hstep := kmLinfStep_five_pi_div_twelve (x₀ := x₂0) (x₁ := 1 / 2)
    (mkLinf2_ne_zero_of_first_ne (by linarith))
  set rx₀ : ℝ := c * x₂0 - d * (1 / 2)
  set rx₁ : ℝ := d * x₂0 + c * (1 / 2)
  have hrx0_lo : (-92 / 100 : ℝ) < rx₀ := by dsimp [rx₀]; nlinarith
  have hrx0_hi : rx₀ < (-88 / 100 : ℝ) := by dsimp [rx₀]; nlinarith
  have hrx1_lo : (209 / 100 : ℝ) < rx₁ := by dsimp [rx₁]; nlinarith
  have hrx1_hi : rx₁ < (212 / 100 : ℝ) := by dsimp [rx₁]; nlinarith
  have hnx : max |x₂0| |(1 / 2 : ℝ)| = x₂0 := by
    rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)]
    exact max_eq_left (by linarith)
  have hnr : max |rx₀| |rx₁| = rx₁ := by
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  change kmLinfStep (5 * Real.pi / 12) (1 / 2) (mkLinf2 x₂0 (1 / 2)) =
      mkLinf2 ((x₂0 + (max |x₂0| |(1 / 2 : ℝ)| / max |rx₀| |rx₁|) * rx₀) / 2)
        ((1 / 2 + (max |x₂0| |(1 / 2 : ℝ)| / max |rx₀| |rx₁|) * rx₁) / 2) at hstep
  rw [hstep, hnx, hnr, div_mul_cancel₀ _ (by linarith)]
  refine ⟨(x₂0 + (x₂0 / rx₁) * rx₀) / 2, (1 / 2 + x₂0) / 2, rfl, ?_, ?_, by linarith,
    by linarith⟩
  · have hg_hi : x₂0 / rx₁ < (636 / 1000 : ℝ) / (209 / 100) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hg_pos : 0 < x₂0 / rx₁ := div_pos (by linarith) (by linarith)
    nlinarith
  · have hg_lo : (633 / 1000 : ℝ) / (212 / 100) < x₂0 / rx₁ := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hg_pos : 0 < x₂0 / rx₁ := div_pos (by linarith) (by linarith)
    nlinarith

private lemma five_pi_div_twelve_step3 {x₃0 x₃1 : ℝ}
    (hx0_lo : (175 / 1000 : ℝ) < x₃0) (hx0_hi : x₃0 < (187 / 1000 : ℝ))
    (hx1_lo : (566 / 1000 : ℝ) < x₃1) (hx1_hi : x₃1 < (568 / 1000 : ℝ)) :
    ‖kmLinfStep (5 * Real.pi / 12) (1 / 2) (mkLinf2 x₃0 x₃1)‖ < 1 / 2 := by
  obtain ⟨hc_lo, hc_hi, hd_lo, hd_hi⟩ := five_pi_div_twelve_coeff_bounds
  set c : ℝ := Real.sqrt 3 - 1
  set d : ℝ := Real.sqrt 3 + 1
  have hstep := kmLinfStep_five_pi_div_twelve (x₀ := x₃0) (x₁ := x₃1)
    (mkLinf2_ne_zero_of_second_ne (by linarith))
  set rx₀ : ℝ := c * x₃0 - d * x₃1
  set rx₁ : ℝ := d * x₃0 + c * x₃1
  have hrx0_lo : (-143 / 100 : ℝ) < rx₀ := by dsimp [rx₀]; nlinarith
  have hrx0_hi : rx₀ < (-140 / 100 : ℝ) := by dsimp [rx₀]; nlinarith
  have hrx1_lo : (89 / 100 : ℝ) < rx₁ := by dsimp [rx₁]; nlinarith
  have hrx1_hi : rx₁ < (94 / 100 : ℝ) := by dsimp [rx₁]; nlinarith
  have hnx : max |x₃0| |x₃1| = x₃1 := by
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  have hnr : max |rx₀| |rx₁| = -rx₀ := by
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    exact max_eq_left (by linarith)
  change kmLinfStep (5 * Real.pi / 12) (1 / 2) (mkLinf2 x₃0 x₃1) =
      mkLinf2 ((x₃0 + (max |x₃0| |x₃1| / max |rx₀| |rx₁|) * rx₀) / 2)
        ((x₃1 + (max |x₃0| |x₃1| / max |rx₀| |rx₁|) * rx₁) / 2) at hstep
  rw [hstep, hnx, hnr, show (x₃1 / -rx₀) * rx₀ = -x₃1 from by
    rw [div_neg, neg_mul, div_mul_cancel₀ _ (by linarith : rx₀ ≠ 0)]]
  rw [norm_linf2_eq, mkLinf2_zero, mkLinf2_one]
  have hb0 : |(x₃0 + -x₃1) / 2| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  have hb1 : |(x₃1 + (x₃1 / -rx₀) * rx₁) / 2| < 1 / 2 := by
    have hg_lo : (566 / 1000 : ℝ) / (143 / 100) < x₃1 / (-rx₀) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hg_hi : x₃1 / (-rx₀) < (568 / 1000 : ℝ) / (140 / 100) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    rw [abs_lt]
    constructor <;> nlinarith
  exact max_lt hb0 hb1

/-- Counterexample witness showing that the unconditional $T(\theta)$-step lower bound
$\beta_l(\theta) \|x_i\|_\infty \le \|x_{i + T(\theta)}\|_\infty$ fails when the trajectory turns
across a corner strictly before step $i + T(\theta) - 1$, witnessed at $\theta = 5\pi / 12$
($T = 3$), $x_1 = (1, 0)^\top$, and $i = 1$, where
$\|x_4\|_\infty < 1/2 < \beta_l(5\pi / 12) \|x_1\|_\infty$. -/
theorem not_linf_lemma3_general_lower_bound_witness :
    ∃ (θ : ℝ) (x₁ : Linf2) (i : ℕ),
      θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      x₁ ≠ 0 ∧
      1 ≤ i ∧
      ¬ (linfBetaL θ * ‖kmLinfSeq θ (1 / 2) x₁ i‖ ≤
          ‖kmLinfSeq θ (1 / 2) x₁ (i + pseudoPeriod θ)‖) := by
  have hθ : 5 * Real.pi / 12 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx1_ne : mkLinf2 1 0 ≠ 0 := mkLinf2_ne_zero_of_first_ne one_ne_zero
  obtain ⟨x₂0, hstep1, hx20_lo, hx20_hi⟩ := five_pi_div_twelve_step1
  obtain ⟨x₃0, x₃1, hstep2, hx30_lo, hx30_hi, hx31_lo, hx31_hi⟩ :=
    five_pi_div_twelve_step2 hx20_lo hx20_hi
  have hnorm_x4 :
      ‖kmLinfSeq (5 * Real.pi / 12) (1 / 2) (mkLinf2 1 0)
        (1 + pseudoPeriod (5 * Real.pi / 12))‖ < 1 / 2 := by
    rw [pseudoPeriod_five_pi_div_twelve, kmLinfSeq_const_eq_iterate]
    change ‖(kmLinfStep (5 * Real.pi / 12) (1 / 2))^[3] (mkLinf2 1 0)‖ < 1 / 2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      hstep1, hstep2]
    exact five_pi_div_twelve_step3 hx30_lo hx30_hi hx31_lo hx31_hi
  have hnorm_x1 : ‖kmLinfSeq (5 * Real.pi / 12) (1 / 2) (mkLinf2 1 0) 1‖ = 1 := by
    rw [kmLinfSeq_one, norm_linf2_eq, mkLinf2_zero, mkLinf2_one]
    simp
  have hβ : 1 / 2 < linfBetaL (5 * Real.pi / 12) := linfBetaL_gt_half hθ
  refine ⟨5 * Real.pi / 12, mkLinf2 1 0, 1, hθ, hx1_ne, le_rfl, ?_⟩
  rw [hnorm_x1, mul_one]
  linarith

end Lemma3Counterexample

/-! ### Table 1 Counterexamples at $\theta \in \{\pi/3, \pi/4, \pi/6\}$ -/

section Table1Counterexamples

/-- Strict lower-bound witness at $\theta = \pi / 3$ ($T = 3$) showing
$0.6830 < (1 + \sqrt{3}) / 4 \le \beta_u(\pi / 3)$, witnessed by
$x_1 = (1, \sqrt{3} - 2)^\top \in \mathrm{lateralLinf2}$. -/
theorem not_table1_pi_div_three_bound_witness :
    ∃ x₁ : Linf2, x₁ ∈ lateralLinf2 ∧
      (6830 / 10000 : ℝ) * ‖x₁‖ <
        ‖kmLinfSeq (Real.pi / 3) (1 / 2) x₁ (1 + pseudoPeriod (Real.pi / 3))‖ ∧
      (6830 / 10000 : ℝ) < linfBetaU (Real.pi / 3) := by
  have hs_lo := sqrt_three_gt_173205
  have hs_hi := sqrt_three_lt_173206
  set s : ℝ := Real.sqrt 3
  have hs_sq : s * s = 3 := Real.mul_self_sqrt (by norm_num)
  set y₀ : ℝ := s - 2
  set x₁ : Linf2 := mkLinf2 1 y₀
  have hx1_lat : x₁ ∈ lateralLinf2 := by
    refine mem_lateralLinf2_iff.mpr ⟨mkLinf2_zero 1 y₀, ?_⟩
    rw [mkLinf2_one, abs_le]
    constructor <;> linarith
  have hx1_norm : ‖x₁‖ = 1 := norm_eq_one_of_mem_lateralLinf2 hx1_lat
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hcos : Real.cos (Real.pi / 3) = (1 / 2 : ℝ) * 1 := by
    rw [Real.cos_pi_div_three, mul_one]
  have hsin : Real.sin (Real.pi / 3) = (1 / 2 : ℝ) * s := by
    rw [Real.sin_pi_div_three]
    ring
  -- Step 1: x₁ = (1, s - 2) -> x₂ = (1, (s - 1) / 2)
  have hstep1 := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := 1) (x₁ := y₀)
    (mkLinf2_ne_zero_of_first_ne one_ne_zero)
  have hrx1_eq : (1 : ℝ) * 1 - s * y₀ = 2 * s - 2 := by dsimp [y₀]; nlinarith [hs_sq]
  have hry1_eq : s * (1 : ℝ) + 1 * y₀ = 2 * s - 2 := by dsimp [y₀]; ring
  have hnx1 : max |(1 : ℝ)| |y₀| = 1 := by
    rw [abs_one, abs_of_neg (by dsimp [y₀]; linarith)]
    exact max_eq_left (by dsimp [y₀]; linarith)
  have hnr1 : max |(1 : ℝ) * 1 - s * y₀| |s * (1 : ℝ) + 1 * y₀| = 2 * s - 2 := by
    rw [hrx1_eq, hry1_eq, abs_of_pos (by linarith), max_self]
  have hx2_eq : kmLinfStep (Real.pi / 3) (1 / 2) x₁ = mkLinf2 1 ((s - 1) / 2) := by
    rw [show x₁ = mkLinf2 1 y₀ from rfl, hstep1, hnx1, hnr1, hrx1_eq, hry1_eq]
    have hpos : (0 : ℝ) < 2 * s - 2 := by linarith
    apply linf2_ext
    · simp only [mkLinf2_zero]
      rw [one_div_mul_cancel hpos.ne']
      norm_num
    · simp only [mkLinf2_one]
      rw [one_div_mul_cancel hpos.ne']
      dsimp [y₀]
      ring
  -- Step 2: x₂ = (1, (s - 1) / 2) -> x₃
  set y₂ : ℝ := (s - 1) / 2
  have hstep2 := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := 1) (x₁ := y₂)
    (mkLinf2_ne_zero_of_first_ne one_ne_zero)
  have hrx20_eq : (1 : ℝ) * 1 - s * y₂ = (s - 1) / 2 := by dsimp [y₂]; nlinarith [hs_sq]
  have hrx21_eq : s * (1 : ℝ) + 1 * y₂ = (3 * s - 1) / 2 := by dsimp [y₂]; ring
  have hnx2 : max |(1 : ℝ)| |y₂| = 1 := by
    rw [abs_one, abs_of_pos (by dsimp [y₂]; linarith)]
    exact max_eq_left (by dsimp [y₂]; linarith)
  have hnr2 : max |(1 : ℝ) * 1 - s * y₂| |s * (1 : ℝ) + 1 * y₂| = (3 * s - 1) / 2 := by
    rw [hrx20_eq, hrx21_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  set x₃0 : ℝ := (1 + (1 / ((3 * s - 1) / 2)) * ((s - 1) / 2)) / 2
  set x₃1 : ℝ := (1 + s) / 4
  have hx3_eq : kmLinfStep (Real.pi / 3) (1 / 2) (mkLinf2 1 y₂) = mkLinf2 x₃0 x₃1 := by
    rw [hstep2, hnx2, hnr2, hrx20_eq, hrx21_eq]
    apply linf2_ext
    · rfl
    · simp only [mkLinf2_one]
      rw [div_mul_cancel₀ _ (by linarith)]
      dsimp [y₂, x₃1]
      ring
  have hx30_lo : (5 / 10 : ℝ) < x₃0 := by
    dsimp [x₃0]
    have hpos : (0 : ℝ) < (3 * s - 1) / 2 := by linarith
    have hmul : (0 : ℝ) < (1 / ((3 * s - 1) / 2)) * ((s - 1) / 2) :=
      mul_pos (one_div_pos.mpr hpos) (by linarith)
    linarith
  have hx30_hi : x₃0 < (6 / 10 : ℝ) := by
    dsimp [x₃0]
    have hpos : (0 : ℝ) < (3 * s - 1) / 2 := by linarith
    have hlt : (s - 1) / 2 < (2 / 10 : ℝ) * ((3 * s - 1) / 2) := by linarith
    have hmul : (1 / ((3 * s - 1) / 2)) * ((s - 1) / 2) < 2 / 10 := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hpos]
      exact hlt
    linarith
  -- Step 3: x₃ -> x₄ has x₄1 = (1 + s) / 4 > 0.6830!
  have hstep3 := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := x₃0) (x₁ := x₃1)
    (mkLinf2_ne_zero_of_first_ne (by linarith))
  set rx30 : ℝ := 1 * x₃0 - s * x₃1
  set rx31 : ℝ := s * x₃0 + 1 * x₃1
  have hrx30_lo : (-7 / 10 : ℝ) < rx30 := by dsimp [rx30, x₃1]; nlinarith
  have hrx30_hi : rx30 < (-5 / 10 : ℝ) := by dsimp [rx30, x₃1]; nlinarith
  have hrx31_lo : (15 / 10 : ℝ) < rx31 := by dsimp [rx31, x₃1]; nlinarith
  have hnx3 : max |x₃0| |x₃1| = x₃1 := by
    rw [abs_of_pos (by linarith), abs_of_pos (by dsimp [x₃1]; linarith)]
    dsimp [x₃1]
    exact max_eq_right (by linarith)
  have hnr3 : max |rx30| |rx31| = rx31 := by
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  have hx41_eq : kmLinfStep (Real.pi / 3) (1 / 2) (mkLinf2 x₃0 x₃1) 1 = (1 + s) / 4 := by
    rw [hstep3, mkLinf2_one]
    change (x₃1 + (max |x₃0| |x₃1| / max |rx30| |rx31|) * rx31) / 2 = (1 + s) / 4
    rw [hnx3, hnr3, div_mul_cancel₀ _ (by linarith)]
    dsimp [x₃1]
    ring
  have hnorm_it : (6830 / 10000 : ℝ) <
      ‖(kmLinfStep (Real.pi / 3) (1 / 2))^[pseudoPeriod (Real.pi / 3)] x₁‖ := by
    rw [pseudoPeriod_pi_div_three, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_one, hx2_eq, hx3_eq]
    have hlt1 : (6830 / 10000 : ℝ) < kmLinfStep (Real.pi / 3) (1 / 2) (mkLinf2 x₃0 x₃1) 1 := by
      rw [hx41_eq]
      linarith
    calc (6830 / 10000 : ℝ)
        < |kmLinfStep (Real.pi / 3) (1 / 2) (mkLinf2 x₃0 x₃1) 1| :=
          hlt1.trans_le (le_abs_self _)
      _ ≤ ‖kmLinfStep (Real.pi / 3) (1 / 2) (mkLinf2 x₃0 x₃1)‖ := by
          rw [norm_linf2_eq]
          exact le_max_right _ _
  have hseq_eq : kmLinfSeq (Real.pi / 3) (1 / 2) x₁ (1 + pseudoPeriod (Real.pi / 3)) =
      (kmLinfStep (Real.pi / 3) (1 / 2))^[pseudoPeriod (Real.pi / 3)] x₁ := by
    rw [kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel_left]
  refine ⟨x₁, hx1_lat, ?_, hnorm_it.trans_le (le_linfBetaU_of_mem_lateralLinf2 hx1_lat)⟩
  rw [hx1_norm, mul_one, hseq_eq]
  exact hnorm_it

private lemma pi_div_four_preserve_y {x₀ : ℝ}
    (hx_lo : (0 : ℝ) ≤ x₀) (hx_hi : x₀ < (7 / 10 : ℝ)) :
    kmLinfStep (Real.pi / 4) (1 / 2) (mkLinf2 x₀ (1501 / 2000)) =
      mkLinf2 ((x₀ + (1501 / 2000 : ℝ) / (x₀ + 1501 / 2000) * (x₀ - 1501 / 2000)) / 2)
        (1501 / 2000) := by
  have ht : 0 < Real.sqrt 2 / 2 := by positivity
  have hcos : Real.cos (Real.pi / 4) = (Real.sqrt 2 / 2) * 1 := by
    rw [Real.cos_pi_div_four, mul_one]
  have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2 / 2) * 1 := by
    rw [Real.sin_pi_div_four, mul_one]
  have h := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := x₀) (x₁ := 1501 / 2000)
    (mkLinf2_ne_zero_of_second_ne (by norm_num))
  have hrx : (1 : ℝ) * x₀ - 1 * (1501 / 2000) = x₀ - 1501 / 2000 := by ring
  have hry : (1 : ℝ) * x₀ + 1 * (1501 / 2000) = x₀ + 1501 / 2000 := by ring
  have hnx : max |x₀| |(1501 / 2000 : ℝ)| = 1501 / 2000 := by
    rw [abs_of_nonneg hx_lo, abs_of_pos (by norm_num)]
    exact max_eq_right (by linarith)
  have hnr : max |(1 : ℝ) * x₀ - 1 * (1501 / 2000)|
      |(1 : ℝ) * x₀ + 1 * (1501 / 2000)| = x₀ + 1501 / 2000 := by
    rw [hrx, hry, abs_of_neg (by linarith), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  rw [h, hnx, hnr, hrx, hry]
  apply linf2_ext
  · rfl
  · simp only [mkLinf2_one]
    rw [div_mul_cancel₀ _ (by linarith)]
    ring

/-- Strict lower-bound witness at $\theta = \pi / 4$ ($T = 4$) showing
$0.7504 < \beta_u(\pi / 4)$, witnessed by $x_1 = (1, 501/1000)^\top \in \mathrm{lateralLinf2}$,
along whose trajectory $x_2, x_3, x_4$ keep second coordinate $1501 / 2000 = 0.7505$ and
$\|(P_{1/2})^4 x_1\|_\infty > 0.7504$. -/
theorem not_table1_pi_div_four_bound_witness :
    ∃ x₁ : Linf2, x₁ ∈ lateralLinf2 ∧
      (7504 / 10000 : ℝ) * ‖x₁‖ <
        ‖kmLinfSeq (Real.pi / 4) (1 / 2) x₁ (1 + pseudoPeriod (Real.pi / 4))‖ ∧
      (7504 / 10000 : ℝ) < linfBetaU (Real.pi / 4) := by
  set x₁ : Linf2 := mkLinf2 1 (501 / 1000)
  have hx1_lat : x₁ ∈ lateralLinf2 :=
    mem_lateralLinf2_iff.mpr ⟨mkLinf2_zero 1 (501 / 1000), by rw [mkLinf2_one]; norm_num⟩
  have hx1_norm : ‖x₁‖ = 1 := norm_eq_one_of_mem_lateralLinf2 hx1_lat
  have ht : 0 < Real.sqrt 2 / 2 := by positivity
  have hcos : Real.cos (Real.pi / 4) = (Real.sqrt 2 / 2) * 1 := by
    rw [Real.cos_pi_div_four, mul_one]
  have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2 / 2) * 1 := by
    rw [Real.sin_pi_div_four, mul_one]
  -- Step 1: (1, 501/1000) -> (1000/1501, 1501/2000)
  have hstep1 : kmLinfStep (Real.pi / 4) (1 / 2) x₁ =
      mkLinf2 (1000 / 1501) (1501 / 2000) := by
    have h := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := 1) (x₁ := 501 / 1000)
      (mkLinf2_ne_zero_of_first_ne one_ne_zero)
    have hnx : max |(1 : ℝ)| |(501 / 1000 : ℝ)| = 1 := by norm_num
    have hnr : max |(1 : ℝ) * 1 - 1 * (501 / 1000)|
        |(1 : ℝ) * 1 + 1 * (501 / 1000)| = 1501 / 1000 := by norm_num
    rw [show x₁ = mkLinf2 1 (501 / 1000) from rfl, h, hnx, hnr]
    apply linf2_ext <;> simp only [mkLinf2_zero, mkLinf2_one] <;> norm_num
  set y : ℝ := 1501 / 2000
  have pi4_step : ∀ {u a b c d : ℝ}, 0 ≤ a → b < 7 / 10 →
      a < u → u < b →
      (∀ z ∈ Set.Ioo a b, c * 2 * (z + y) < z * (z + y) + y * (z - y)) →
      (∀ z ∈ Set.Ioo a b, z * (z + y) + y * (z - y) < d * 2 * (z + y)) →
      c < (u + y / (u + y) * (u - y)) / 2 ∧ (u + y / (u + y) * (u - y)) / 2 < d := by
    intro u a b c d ha _ hu_lo hu_hi hc hd
    have hden : 0 < u + y := by dsimp [y]; linarith
    have hid : u + y / (u + y) * (u - y) = (u * (u + y) + y * (u - y)) / (u + y) := by
      field_simp [hden.ne']
    have hc' := hc u ⟨hu_lo, hu_hi⟩
    have hd' := hd u ⟨hu_lo, hu_hi⟩
    constructor
    · have : c * 2 < u + y / (u + y) * (u - y) := by
        rw [hid, lt_div_iff₀ hden]; exact hc'
      linarith
    · have : u + y / (u + y) * (u - y) < d * 2 := by
        rw [hid, div_lt_iff₀ hden]; exact hd'
      linarith
  -- Step 2: (1000/1501, y) -> (x₃0, y) with 31078/100000 < x₃0 < 31080/100000
  obtain ⟨x₃0, hstep2, hx30_lo, hx30_hi⟩ : ∃ x₃0 : ℝ,
      kmLinfStep (Real.pi / 4) (1 / 2) (mkLinf2 (1000 / 1501) y) = mkLinf2 x₃0 y ∧
        (31078 / 100000 : ℝ) < x₃0 ∧ x₃0 < (31080 / 100000 : ℝ) :=
    ⟨((1000 / 1501 : ℝ) + y / (1000 / 1501 + y) * (1000 / 1501 - y)) / 2,
      pi_div_four_preserve_y (by norm_num) (by norm_num),
      by dsimp [y]; norm_num, by dsimp [y]; norm_num⟩
  -- Step 3: (x₃0, y) -> (x₄0, y) with -1/10000 < x₄0 < 0
  obtain ⟨x₄0, hstep3, hx40_lo, hx40_hi⟩ : ∃ x₄0 : ℝ,
      kmLinfStep (Real.pi / 4) (1 / 2) (mkLinf2 x₃0 y) = mkLinf2 x₄0 y ∧
        (-1 / 10000 : ℝ) < x₄0 ∧ x₄0 < 0 := by
    refine ⟨(x₃0 + y / (x₃0 + y) * (x₃0 - y)) / 2,
      pi_div_four_preserve_y (by linarith only [hx30_lo]) (by linarith only [hx30_hi]), ?_⟩
    exact pi4_step (by norm_num) (by norm_num) hx30_lo hx30_hi
      (fun z hz ↦ by dsimp [y]; nlinarith [hz.1, hz.2])
      (fun z hz ↦ by dsimp [y]; nlinarith [hz.1, hz.2])
  -- Step 4: (x₄0, y) -> x₅ with x₅1 > 7504/10000
  have hstep4 := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := x₄0) (x₁ := y)
    (mkLinf2_ne_zero_of_second_ne (by dsimp [y]; norm_num))
  have hrx4 : (1 : ℝ) * x₄0 - 1 * y = x₄0 - y := by ring
  have hry4 : (1 : ℝ) * x₄0 + 1 * y = x₄0 + y := by ring
  have hnx4 : max |x₄0| |y| = y := by
    rw [abs_of_neg hx40_hi, show |y| = y from abs_of_pos (by dsimp [y]; norm_num)]
    exact max_eq_right (by dsimp [y]; linarith)
  have hnr4 : max |(1 : ℝ) * x₄0 - 1 * y| |(1 : ℝ) * x₄0 + 1 * y| = y - x₄0 := by
    rw [hrx4, hry4, abs_of_neg (by dsimp [y]; linarith),
      abs_of_pos (by dsimp [y]; linarith), neg_sub]
    exact max_eq_left (by linarith)
  have hx51_gt : (7504 / 10000 : ℝ) < kmLinfStep (Real.pi / 4) (1 / 2) (mkLinf2 x₄0 y) 1 := by
    rw [hstep4, mkLinf2_one, hnx4, hnr4, hry4]
    have hden : 0 < y - x₄0 := by dsimp [y]; linarith
    have hpoly : (7504 / 10000 : ℝ) * 2 * (y - x₄0) < y * (y - x₄0) + y * (x₄0 + y) := by
      dsimp [y]
      linarith
    have hid : y + y / (y - x₄0) * (x₄0 + y) = (y * (y - x₄0) + y * (x₄0 + y)) / (y - x₄0) := by
      field_simp [hden.ne']
    have hdiv : (7504 / 10000 : ℝ) * 2 < y + y / (y - x₄0) * (x₄0 + y) := by
      rw [hid, lt_div_iff₀ hden]
      exact hpoly
    linarith
  have hnorm_it : (7504 / 10000 : ℝ) <
      ‖(kmLinfStep (Real.pi / 4) (1 / 2))^[pseudoPeriod (Real.pi / 4)] x₁‖ := by
    rw [pseudoPeriod_pi_div_four, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2, hstep3]
    calc (7504 / 10000 : ℝ)
        < |kmLinfStep (Real.pi / 4) (1 / 2) (mkLinf2 x₄0 y) 1| :=
          hx51_gt.trans_le (le_abs_self _)
      _ ≤ ‖kmLinfStep (Real.pi / 4) (1 / 2) (mkLinf2 x₄0 y)‖ := by
          rw [norm_linf2_eq]
          exact le_max_right _ _
  have hseq_eq : kmLinfSeq (Real.pi / 4) (1 / 2) x₁ (1 + pseudoPeriod (Real.pi / 4)) =
      (kmLinfStep (Real.pi / 4) (1 / 2))^[pseudoPeriod (Real.pi / 4)] x₁ := by
    rw [kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel_left]
  refine ⟨x₁, hx1_lat, ?_, hnorm_it.trans_le (le_linfBetaU_of_mem_lateralLinf2 hx1_lat)⟩
  rw [hx1_norm, mul_one, hseq_eq]
  exact hnorm_it

private lemma kmLinfStep_pi_div_six_preserve_y {x₀ : ℝ}
    (hs_lo : (173205 / 100000 : ℝ) < Real.sqrt 3)
    (hs_hi : Real.sqrt 3 < (173206 / 100000 : ℝ))
    (hx_lo : (0 : ℝ) < x₀) (hx_hi : x₀ < (80 / 100 : ℝ)) :
    kmLinfStep (Real.pi / 6) (1 / 2) (mkLinf2 x₀ (2053 / 2500)) =
      mkLinf2
        ((x₀ + ((2053 / 2500 : ℝ) / (x₀ + Real.sqrt 3 * (2053 / 2500))) *
          (Real.sqrt 3 * x₀ - 2053 / 2500)) / 2)
        (2053 / 2500) := by
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hcos : Real.cos (Real.pi / 6) = (1 / 2 : ℝ) * Real.sqrt 3 := by
    rw [Real.cos_pi_div_six]
    ring
  have hsin : Real.sin (Real.pi / 6) = (1 / 2 : ℝ) * 1 := by
    rw [Real.sin_pi_div_six, mul_one]
  have h := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := x₀) (x₁ := 2053 / 2500)
    (mkLinf2_ne_zero_of_second_ne (by norm_num))
  have hrx : Real.sqrt 3 * x₀ - (1 : ℝ) * (2053 / 2500) = Real.sqrt 3 * x₀ - 2053 / 2500 := by
    ring
  have hry : (1 : ℝ) * x₀ + Real.sqrt 3 * (2053 / 2500) = x₀ + Real.sqrt 3 * (2053 / 2500) := by
    ring
  have hrx0_lo : (-83 / 100 : ℝ) < Real.sqrt 3 * x₀ - 2053 / 2500 := by
    nlinarith only [hx_lo, hs_lo]
  have hrx0_hi : Real.sqrt 3 * x₀ - 2053 / 2500 < (60 / 100 : ℝ) := by
    nlinarith only [hx_hi, hs_lo, hs_hi]
  have hrx1_lo : (140 / 100 : ℝ) < x₀ + Real.sqrt 3 * (2053 / 2500) := by
    nlinarith only [hx_lo, hs_lo]
  have hrx1_pos : 0 < x₀ + Real.sqrt 3 * (2053 / 2500) := by
    linarith only [hrx1_lo]
  have hnx : max |x₀| |(2053 / 2500 : ℝ)| = 2053 / 2500 := by
    rw [abs_of_pos hx_lo, show |(2053 / 2500 : ℝ)| = 2053 / 2500 from abs_of_pos (by norm_num)]
    exact max_eq_right (by linarith only [hx_hi])
  have hnr : max |Real.sqrt 3 * x₀ - (1 : ℝ) * (2053 / 2500)|
      |(1 : ℝ) * x₀ + Real.sqrt 3 * (2053 / 2500)| = x₀ + Real.sqrt 3 * (2053 / 2500) := by
    rw [hrx, hry, abs_of_pos hrx1_pos]
    exact max_eq_right
      (abs_le.mpr ⟨by linarith only [hrx0_lo, hrx1_lo], by linarith only [hrx0_hi, hrx1_lo]⟩)
  rw [h, hnx, hnr, hrx, hry]
  apply linf2_ext
  · rfl
  · simp only [mkLinf2_one]
    rw [div_mul_cancel₀ _ hrx1_pos.ne']
    ring

private lemma pi_div_six_orbit_step
    (hs_lo : (173205 / 100000 : ℝ) < Real.sqrt 3)
    (hs_hi : Real.sqrt 3 < (173206 / 100000 : ℝ))
    {x₀ a b c d : ℝ} (ha : (0 : ℝ) ≤ a) (hb : b < (80 / 100 : ℝ))
    (hx_lo : a < x₀) (hx_hi : x₀ < b)
    (hlo : ∀ u ∈ Set.Ioo a b, ∀ s' ∈ Set.Ioo (173205 / 100000 : ℝ) (173206 / 100000),
      c * 2 * (u + s' * (2053 / 2500)) <
        u * (u + s' * (2053 / 2500)) + (2053 / 2500) * (s' * u - 2053 / 2500))
    (hhi : ∀ u ∈ Set.Ioo a b, ∀ s' ∈ Set.Ioo (173205 / 100000 : ℝ) (173206 / 100000),
      u * (u + s' * (2053 / 2500)) + (2053 / 2500) * (s' * u - 2053 / 2500) <
        d * 2 * (u + s' * (2053 / 2500))) :
    ∃ x₀' : ℝ,
      kmLinfStep (Real.pi / 6) (1 / 2) (mkLinf2 x₀ (2053 / 2500)) =
        mkLinf2 x₀' (2053 / 2500) ∧ c < x₀' ∧ x₀' < d := by
  have hx0_pos : 0 < x₀ := lt_of_le_of_lt ha hx_lo
  have hx0_lt : x₀ < 80 / 100 := lt_trans hx_hi hb
  have hden : 0 < x₀ + Real.sqrt 3 * (2053 / 2500) := by
    nlinarith only [hx0_pos, hs_lo]
  have hid :
      x₀ + ((2053 / 2500 : ℝ) / (x₀ + Real.sqrt 3 * (2053 / 2500))) *
          (Real.sqrt 3 * x₀ - 2053 / 2500) =
        (x₀ * (x₀ + Real.sqrt 3 * (2053 / 2500)) +
          (2053 / 2500) * (Real.sqrt 3 * x₀ - 2053 / 2500)) /
          (x₀ + Real.sqrt 3 * (2053 / 2500)) := by
    rw [div_mul_eq_mul_div, add_div, mul_div_cancel_right₀ _ hden.ne']
  have hp_lo := hlo x₀ ⟨hx_lo, hx_hi⟩ (Real.sqrt 3) ⟨hs_lo, hs_hi⟩
  have hp_hi := hhi x₀ ⟨hx_lo, hx_hi⟩ (Real.sqrt 3) ⟨hs_lo, hs_hi⟩
  refine ⟨(x₀ + ((2053 / 2500 : ℝ) / (x₀ + Real.sqrt 3 * (2053 / 2500))) *
      (Real.sqrt 3 * x₀ - 2053 / 2500)) / 2,
    kmLinfStep_pi_div_six_preserve_y hs_lo hs_hi hx0_pos hx0_lt, ?_, ?_⟩
  · have hdiv : c * 2 <
        x₀ + ((2053 / 2500 : ℝ) / (x₀ + Real.sqrt 3 * (2053 / 2500))) *
          (Real.sqrt 3 * x₀ - 2053 / 2500) := by
      rw [hid, lt_div_iff₀ hden]
      exact hp_lo
    linarith only [hdiv]
  · have hdiv :
        x₀ + ((2053 / 2500 : ℝ) / (x₀ + Real.sqrt 3 * (2053 / 2500))) *
          (Real.sqrt 3 * x₀ - 2053 / 2500) < d * 2 := by
      rw [hid, div_lt_iff₀ hden]
      exact hp_hi
    linarith only [hdiv]

/-- Strict lower-bound witness at $\theta = \pi / 6$ ($T = 6$) showing
$0.8211 < \beta_u(\pi / 6)$, witnessed by $x_1 = (1, 803/1250)^\top \in \mathrm{lateralLinf2}$,
along whose trajectory $x_2, \dots, x_6$ keep second coordinate $2053 / 2500 = 0.8212$ exactly
and $\|x_7\|_\infty > 0.82116 > 0.8211$. -/
theorem not_table1_pi_div_six_bound_witness :
    ∃ x₁ : Linf2, x₁ ∈ lateralLinf2 ∧
      (8211 / 10000 : ℝ) * ‖x₁‖ <
        ‖kmLinfSeq (Real.pi / 6) (1 / 2) x₁ (1 + pseudoPeriod (Real.pi / 6))‖ ∧
      (8211 / 10000 : ℝ) < linfBetaU (Real.pi / 6) := by
  have hs_lo := sqrt_three_gt_173205
  have hs_hi := sqrt_three_lt_173206
  set x₁ : Linf2 := mkLinf2 1 (803 / 1250)
  have hx1_lat : x₁ ∈ lateralLinf2 :=
    mem_lateralLinf2_iff.mpr ⟨mkLinf2_zero 1 (803 / 1250), by rw [mkLinf2_one]; norm_num⟩
  have hx1_norm : ‖x₁‖ = 1 := norm_eq_one_of_mem_lateralLinf2 hx1_lat
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hcos : Real.cos (Real.pi / 6) = (1 / 2 : ℝ) * Real.sqrt 3 := by
    rw [Real.cos_pi_div_six]
    ring
  have hsin : Real.sin (Real.pi / 6) = (1 / 2 : ℝ) * 1 := by
    rw [Real.sin_pi_div_six, mul_one]
  -- Step 1: x₁ = (1, 803/1250) -> x₂ = (x₂0, 2053/2500)
  obtain ⟨x₂0, hx2_eq, hx20_lo, hx20_hi⟩ : ∃ x₂0 : ℝ,
      kmLinfStep (Real.pi / 6) (1 / 2) x₁ = mkLinf2 x₂0 (2053 / 2500) ∧
        (75788 / 100000 : ℝ) < x₂0 ∧ x₂0 < (75789 / 100000 : ℝ) := by
    have hstep1 := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := 1) (x₁ := 803 / 1250)
      (mkLinf2_ne_zero_of_first_ne one_ne_zero)
    set rx10 : ℝ := Real.sqrt 3 * (1 : ℝ) - 1 * (803 / 1250)
    set rx11 : ℝ := 1 * (1 : ℝ) + Real.sqrt 3 * (803 / 1250)
    have hnx1 : max |(1 : ℝ)| |(803 / 1250 : ℝ)| = 1 := by norm_num
    have hnr1 : max |rx10| |rx11| = rx11 := by
      have hrx10_pos : 0 < rx10 := by dsimp [rx10]; linarith
      have hrx11_pos : 0 < rx11 := by dsimp [rx11]; linarith
      rw [abs_of_pos hrx10_pos, abs_of_pos hrx11_pos]
      exact max_eq_right (by dsimp [rx10, rx11]; linarith)
    refine ⟨(1 + (1 / rx11) * rx10) / 2, ?_, ?_, ?_⟩
    · rw [show x₁ = mkLinf2 1 (803 / 1250) from rfl, hstep1, hnx1, hnr1]
      apply linf2_ext
      · rfl
      · simp only [mkLinf2_one]
        rw [div_mul_cancel₀ _ (by dsimp [rx11]; linarith)]
        norm_num
    · have hden_pos : 0 < (1 : ℝ) + Real.sqrt 3 * (803 / 1250) := by linarith
      have h1 : (51576 / 100000 : ℝ) <
          (1 / ((1 : ℝ) + Real.sqrt 3 * (803 / 1250))) *
            (Real.sqrt 3 * 1 - 1 * (803 / 1250)) := by
        rw [one_div_mul_eq_div, lt_div_iff₀ hden_pos]
        linarith
      dsimp [rx10, rx11]
      linarith only [h1]
    · have hden_pos : 0 < (1 : ℝ) + Real.sqrt 3 * (803 / 1250) := by linarith
      have h2 : (1 / ((1 : ℝ) + Real.sqrt 3 * (803 / 1250))) *
          (Real.sqrt 3 * 1 - 1 * (803 / 1250)) < (51578 / 100000 : ℝ) := by
        rw [one_div_mul_eq_div, div_lt_iff₀ hden_pos]
        linarith
      dsimp [rx10, rx11]
      linarith only [h2]
  -- Steps 2..5: opaque orbit progression preserving second coordinate 2053 / 2500
  obtain ⟨x₃0, hx3_eq, hx30_lo, hx30_hi⟩ := pi_div_six_orbit_step hs_lo hs_hi
    (a := 75788 / 100000) (b := 75789 / 100000) (c := 47149 / 100000) (d := 47152 / 100000)
    (by norm_num) (by norm_num) hx20_lo hx20_hi
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
  obtain ⟨x₄0, hx4_eq, hx40_lo, hx40_hi⟩ := pi_div_six_orbit_step hs_lo hs_hi
    (a := 47149 / 100000) (b := 47152 / 100000) (c := 23475 / 100000) (d := 23479 / 100000)
    (by norm_num) (by norm_num) hx30_lo hx30_hi
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
  obtain ⟨x₅0, hx5_eq, hx50_lo, hx50_hi⟩ := pi_div_six_orbit_step hs_lo hs_hi
    (a := 23475 / 100000) (b := 23479 / 100000) (c := 1464 / 100000) (d := 1469 / 100000)
    (by norm_num) (by norm_num) hx40_lo hx40_hi
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
  obtain ⟨x₆0, hx6_eq, hx60_lo, hx60_hi⟩ := pi_div_six_orbit_step hs_lo hs_hi
    (a := 1464 / 100000) (b := 1469 / 100000) (c := -22008 / 100000) (d := -22002 / 100000)
    (by norm_num) (by norm_num) hx50_lo hx50_hi
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
    (fun u hu s' hs' ↦ by nlinarith [hu.1, hu.2, hs'.1, hs'.2])
  -- Step 6: x₆ -> x₇ has x₇1 > 8211 / 10000
  have hstep6 := kmLinfStep_half_scaled_rot ht hcos hsin (x₀ := x₆0) (x₁ := 2053 / 2500)
    (mkLinf2_ne_zero_of_second_ne (by norm_num))
  set rx60 : ℝ := Real.sqrt 3 * x₆0 - 1 * (2053 / 2500)
  set rx61 : ℝ := 1 * x₆0 + Real.sqrt 3 * (2053 / 2500)
  have hrx60_lo : (-12024 / 10000 : ℝ) < rx60 := by
    dsimp [rx60]
    nlinarith only [hx60_lo, hs_lo, hs_hi]
  have hrx60_neg : rx60 < 0 := by
    dsimp [rx60]
    nlinarith only [hx60_hi, hs_lo]
  have hrx61_lo : (120227 / 100000 : ℝ) < rx61 := by
    dsimp [rx61]
    nlinarith only [hx60_lo, hs_lo]
  have hnx6 : max |x₆0| |(2053 / 2500 : ℝ)| = 2053 / 2500 := by
    rw [show |(2053 / 2500 : ℝ)| = 2053 / 2500 from abs_of_pos (by norm_num)]
    exact max_eq_right (abs_le.mpr
      ⟨by linarith only [hx60_lo], by linarith only [hx60_hi]⟩)
  have hnr6_le : max |rx60| |rx61| ≤ (12024 / 10000 : ℝ) := by
    have hrx61_hi : rx61 < (120235 / 100000 : ℝ) := by
      dsimp [rx61]
      nlinarith only [hx60_hi, hs_hi]
    rw [abs_of_neg hrx60_neg, abs_of_pos (by linarith only [hrx61_lo])]
    exact max_le (by linarith only [hrx60_lo]) (by linarith only [hrx61_hi])
  have hnr6_pos : 0 < max |rx60| |rx61| :=
    lt_of_lt_of_le (abs_pos.mpr (by linarith only [hrx61_lo])) (le_max_right _ _)
  have hx71_gt :
      (8211 / 10000 : ℝ) < kmLinfStep (Real.pi / 6) (1 / 2) (mkLinf2 x₆0 (2053 / 2500)) 1 := by
    rw [hstep6, mkLinf2_one, hnx6]
    have hdiv_ge : (120227 / 100000 : ℝ) / (12024 / 10000 : ℝ) < rx61 / max |rx60| |rx61| := by
      have h1 : (120227 / 100000 : ℝ) / (12024 / 10000 : ℝ) ≤
          (120227 / 100000 : ℝ) / max |rx60| |rx61| :=
        div_le_div_of_nonneg_left (by norm_num) hnr6_pos hnr6_le
      have h2 : (120227 / 100000 : ℝ) / max |rx60| |rx61| < rx61 / max |rx60| |rx61| :=
        div_lt_div_of_pos_right hrx61_lo hnr6_pos
      exact h1.trans_lt h2
    have hmul :
        (2053 / 2500 : ℝ) / max |rx60| |rx61| * rx61 =
          (2053 / 2500) * (rx61 / max |rx60| |rx61|) := by
      ring
    rw [hmul]
    linarith only [hdiv_ge]
  have hnorm_it : (8211 / 10000 : ℝ) <
      ‖(kmLinfStep (Real.pi / 6) (1 / 2))^[pseudoPeriod (Real.pi / 6)] x₁‖ := by
    rw [pseudoPeriod_pi_div_six]
    change (8211 / 10000 : ℝ) <
      ‖kmLinfStep (Real.pi / 6) (1 / 2)
        (kmLinfStep (Real.pi / 6) (1 / 2)
          (kmLinfStep (Real.pi / 6) (1 / 2)
            (kmLinfStep (Real.pi / 6) (1 / 2)
              (kmLinfStep (Real.pi / 6) (1 / 2)
                (kmLinfStep (Real.pi / 6) (1 / 2) x₁)))))‖
    rw [hx2_eq, hx3_eq, hx4_eq, hx5_eq, hx6_eq]
    calc (8211 / 10000 : ℝ)
        < |kmLinfStep (Real.pi / 6) (1 / 2) (mkLinf2 x₆0 (2053 / 2500)) 1| :=
          hx71_gt.trans_le (le_abs_self _)
      _ ≤ ‖kmLinfStep (Real.pi / 6) (1 / 2) (mkLinf2 x₆0 (2053 / 2500))‖ := by
          rw [norm_linf2_eq]
          exact le_max_right _ _
  have hseq_eq : kmLinfSeq (Real.pi / 6) (1 / 2) x₁ (1 + pseudoPeriod (Real.pi / 6)) =
      (kmLinfStep (Real.pi / 6) (1 / 2))^[pseudoPeriod (Real.pi / 6)] x₁ := by
    rw [kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel_left]
  refine ⟨x₁, hx1_lat, ?_, hnorm_it.trans_le (le_linfBetaU_of_mem_lateralLinf2 hx1_lat)⟩
  rw [hx1_norm, mul_one, hseq_eq]
  exact hnorm_it

end Table1Counterexamples

end

end Papers.arxiv_2309_04867
