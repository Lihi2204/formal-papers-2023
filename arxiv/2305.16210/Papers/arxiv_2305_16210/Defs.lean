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

public import PaperLib.Analysis.Complex.StarlikeRadius.CaratheodoryOrder
public import PaperLib.Analysis.Complex.StarlikeRadius.StarlikeClass

/-!
# Constrained Analytic Function Classes and Logarithmic Derivative Disc Bounds

Definitions and foundational analytic properties of the three constrained analytic function
classes `InClassK1`, `InClassK2`, and `InClassK3` on the open unit disc
`Metric.ball (0 : ℂ) 1`, their Carathéodory factorizations, universal non-emptiness witnesses via
`Complex.mccartyExtremal`, the transform disc identity for `(1 + z²) / (1 - z²)`, and the
resulting McCarty-type Euclidean disc bounds for `Complex.logDerivNormalized f`.

## Main declarations

- `Papers.arxiv_2305_16210.InClassK1`, `Papers.arxiv_2305_16210.InClassK2`,
  `Papers.arxiv_2305_16210.InClassK3`: the constrained classes $\mathcal{K}^1_b$,
  $\mathcal{K}^2_{b,c}$, and $\mathcal{K}^3_{b,c}$, with definitional equivalences, projections,
  congruence, automatic coefficient bounds, and Carathéodory factorizations.
- `Papers.arxiv_2305_16210.nonempty_inClassK1`,
  `Papers.arxiv_2305_16210.nonempty_inClassK2`,
  `Papers.arxiv_2305_16210.nonempty_inClassK3`: non-emptiness of each class across the full
  admissible complex parameter domain using `Complex.mccartyExtremal`.
- `Papers.arxiv_2305_16210.norm_one_add_sq_div_one_sub_sq_sub`,
  `Papers.arxiv_2305_16210.InClassK1.norm_logDerivNormalized_sub_le`,
  `Papers.arxiv_2305_16210.InClassK2.norm_logDerivNormalized_sub_le`,
  `Papers.arxiv_2305_16210.InClassK3.norm_logDerivNormalized_sub_le`: sharp disc containment
  bounds for the logarithmic derivative `Complex.logDerivNormalized f`.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- Section 2, Definition 1 (`L126-129`): `Papers.arxiv_2305_16210.InClassK1` and
  `Papers.arxiv_2305_16210.nonempty_inClassK1`.
- Section 2, Definition 2 (`L148-151`): `Papers.arxiv_2305_16210.InClassK2` and
  `Papers.arxiv_2305_16210.nonempty_inClassK2`.
- Section 2, Definition 3 (`L169-172`): `Papers.arxiv_2305_16210.InClassK3` and
  `Papers.arxiv_2305_16210.nonempty_inClassK3`.
- Section 3:
  `Papers.arxiv_2305_16210.norm_one_add_sq_div_one_sub_sq_sub`,
  `Papers.arxiv_2305_16210.InClassK1.norm_logDerivNormalized_sub_le`,
  `Papers.arxiv_2305_16210.InClassK2.norm_logDerivNormalized_sub_le`,
  `Papers.arxiv_2305_16210.InClassK2.re_logDerivNormalized_ge`,
  `Papers.arxiv_2305_16210.InClassK3.norm_logDerivNormalized_sub_le`,
  `Papers.arxiv_2305_16210.InClassK3.re_logDerivNormalized_ge`.

## Formalization Notes

See `README.md#formalization-notes` for witness sign/factor discrepancies in the source
equations for non-emptiness; here `nonempty_inClassK1`, `nonempty_inClassK2`, and
`nonempty_inClassK3` use corrected `Complex.mccartyExtremal` constructions.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Auxiliary holomorphic quotient and coefficient identities -/

section Helpers

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `1 - z ^ 2 ≠ 0`. -/
theorem one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (1 : ℂ) - z ^ 2 ≠ 0 := by
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  exact (isUnit_one_sub_of_norm_lt_one hz2).ne_zero

private lemma one_sub_pow_pos_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 ∧ 0 < 1 - ‖z‖ ^ 4 := by
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact ⟨by nlinarith [norm_nonneg z],
    by have : ‖z‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg z) hr1 (by norm_num); linarith⟩

/-- For a normalized analytic function `f`, `deriv (dslope f 0) 0 = taylorCoeffZero f 2`. -/
theorem deriv_dslope_zero_eq_taylorCoeffZero_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv (dslope f 0) 0 = taylorCoeffZero f 2 := by
  let g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_dslope
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | n + 1 => taylorCoeffZero g n
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z) := by
    intro z hz
    have hmul : HasSum (fun n : ℕ ↦ taylorCoeffZero g n * z ^ (n + 1)) (f z) := by
      have h1 := (hasSum_taylorCoeffZero_mul_pow hg_diff hz).mul_left z
      rw [← hf.eq_mul_dslope z] at h1
      exact h1.congr_fun fun n ↦ by rw [pow_succ]; ring
    exact (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp
      (by simpa [a, Finset.sum_range_one] using hmul)
  have h2 := taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  simpa [a, taylorCoeffZero_one, g] using h2.symm

/-- For `w : ℂ` with `‖w - 1‖ < 1`, `(w⁻¹).re > 1 / 2`, and conversely when `w ≠ 0`. -/
theorem inv_re_gt_half_iff {w : ℂ} (hw : w ≠ 0) :
    (1 / 2 : ℝ) < (w⁻¹).re ↔ ‖w - 1‖ < 1 := by
  rw [inv_re, lt_div_iff₀ (normSq_pos.mpr hw)]
  have hnorm : ‖w - 1‖ ^ 2 = normSq w - 2 * w.re + 1 := by
    rw [Complex.sq_norm, normSq_apply, normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
    ring
  constructor
  · intro h
    have hsq : ‖w - 1‖ ^ 2 < 1 ^ 2 := by linarith
    exact (sq_lt_sq.mp hsq).trans_eq (by simp) |>.trans_le' (le_abs_self _)
  · intro h
    have hsq : ‖w - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w - 1)]
    linarith

private lemma deriv_dslope_mul_one_sub_sq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv (fun z ↦ dslope f 0 z * (1 - z ^ 2)) 0 = taylorCoeffZero f 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd1 : HasDerivAt (dslope f 0) (deriv (dslope f 0) 0) 0 :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd2 : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-(2 * (0 : ℂ))) 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_sub 1)
  have hprod := (hd1.fun_mul hd2).deriv
  rw [hprod, deriv_dslope_zero_eq_taylorCoeffZero_two hf]
  norm_num

private lemma deriv_dslope_div_dslope {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsNormalizedAnalytic g) (hg0 : dslope g 0 0 ≠ 0) :
    deriv (fun z ↦ dslope f 0 z / dslope g 0 z) 0 =
      taylorCoeffZero f 2 - taylorCoeffZero g 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdf : HasDerivAt (dslope f 0) (deriv (dslope f 0) 0) 0 :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hdg : HasDerivAt (dslope g 0) (deriv (dslope g 0) 0) 0 :=
    (hg.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hdiv := (hdf.fun_div hdg hg0).deriv
  rw [hdiv, dslope_same, dslope_same, hf.deriv_zero, hg.deriv_zero,
    deriv_dslope_zero_eq_taylorCoeffZero_two hf, deriv_dslope_zero_eq_taylorCoeffZero_two hg]
  ring

private lemma deriv_mul_one_sub_sq_zero {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = 1) :
    taylorCoeffZero (fun z ↦ z * p z / (1 - z ^ 2)) 2 = deriv p 0 ∧
      IsNormalizedAnalytic (fun z ↦ z * p z / (1 - z ^ 2)) := by
  let f : ℂ → ℂ := fun z ↦ z * p z / (1 - z ^ 2)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (differentiableOn_id.mul hp).div ((differentiableOn_const 1).sub (differentiableOn_id.pow 2))
      fun _ hz ↦ one_sub_sq_ne_zero hz
  have hpd0 : HasDerivAt p (deriv p 0) 0 :=
    (hp.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hnum0 : HasDerivAt (fun z : ℂ ↦ z * p z) (1 * p 0 + 0 * deriv p 0) 0 :=
    (hasDerivAt_id' 0).fun_mul hpd0
  have hden0 : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-(2 * (0 : ℂ) ^ 1)) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_sub 1
  have hdiv0 := hnum0.fun_div hden0 (by norm_num)
  have hf_d0 : deriv f 0 = 1 := by
    rw [show f = fun z ↦ z * p z / (1 - z ^ 2) from rfl, hdiv0.deriv]
    simp [hp0]
  have hfA : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hf_d0⟩
  have heq_dslope : Set.EqOn (dslope f 0) (fun z ↦ p z / (1 - z ^ 2)) (Metric.ball 0 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; simp [hp0]
    · rw [hfA.dslope_eq_div hz0]
      dsimp only [f]
      field_simp [hz0, one_sub_sq_ne_zero hz]
  have hds_d : HasDerivAt (fun z ↦ p z / (1 - z ^ 2))
      ((deriv p 0 * (1 - (0 : ℂ) ^ 2) - p 0 * (-(2 * (0 : ℂ) ^ 1))) / (1 - (0 : ℂ) ^ 2) ^ 2)
      0 :=
    hpd0.div hden0 (by norm_num)
  have hds_deriv : deriv (dslope f 0) 0 = deriv p 0 := by
    rw [(heq_dslope.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq, hds_d.deriv]
    simp
  exact ⟨(deriv_dslope_zero_eq_taylorCoeffZero_two hfA).symm.trans hds_deriv, hfA⟩

end Helpers

/-! ### Transform disc identity -/

section TransformDisc

/-- **Transform disc identity.** For every `z ∈ Metric.ball (0 : ℂ) 1`,
`(1 + z²) / (1 - z²)` lies at distance `2 * ‖z‖² / (1 - ‖z‖⁴)` from `(1 + ‖z‖⁴) / (1 - ‖z‖⁴)`. -/
theorem norm_one_add_sq_div_one_sub_sq_sub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(1 + z ^ 2) / (1 - z ^ 2) -
        (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ =
      2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 4) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  have hr4_pos : 0 < 1 - ‖z‖ ^ 4 := by
    have h4 : ‖z‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
    linarith
  have hr4c : ((1 - ‖z‖ ^ 4 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr4_pos.ne'
  have hdiff : (1 + z ^ 2) / (1 - z ^ 2) - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ) =
      2 * (z ^ 2 - (‖z‖ ^ 4 : ℂ)) / ((1 - z ^ 2) * ((1 - ‖z‖ ^ 4 : ℝ) : ℂ)) := by
    rw [ofReal_div]
    have hden_ne : (1 - z ^ 2) * ((1 - ‖z‖ ^ 4 : ℝ) : ℂ) ≠ 0 := mul_ne_zero h1z2 hr4c
    rw [div_sub_div _ _ h1z2 hr4c, div_eq_div_iff (mul_ne_zero h1z2 hr4c) hden_ne]
    push_cast
    ring
  have hnum_sq : ‖z ^ 2 - (‖z‖ ^ 4 : ℂ)‖ ^ 2 = (‖z‖ ^ 2 * ‖1 - z ^ 2‖) ^ 2 := by
    let w : ℂ := z ^ 2
    have hw : ‖w‖ = ‖z‖ ^ 2 := norm_pow z 2
    have h1 : ‖w - ((‖w‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2 * w.re + ‖w‖ ^ 4 := by
      rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring]
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
      ring
    have h2 : (‖w‖ * ‖1 - w‖) ^ 2 = ‖w‖ ^ 2 * (1 - 2 * w.re + ‖w‖ ^ 2) := by
      rw [mul_pow]
      simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]
      ring
    have h4 : (‖z‖ ^ 4 : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw]; push_cast; ring
    rw [show z ^ 2 - (‖z‖ ^ 4 : ℂ) = w - ((‖w‖ ^ 2 : ℝ) : ℂ) from by rw [h4],
      show ‖z‖ ^ 2 * ‖1 - z ^ 2‖ = ‖w‖ * ‖1 - w‖ from by rw [hw], h1, h2]
    ring
  have hnum : ‖z ^ 2 - (‖z‖ ^ 4 : ℂ)‖ = ‖z‖ ^ 2 * ‖1 - z ^ 2‖ := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hnum_sq with h | h
    · exact h
    · have hnn1 : 0 ≤ ‖z ^ 2 - (‖z‖ ^ 4 : ℂ)‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖z‖ ^ 2 * ‖1 - z ^ 2‖ := by positivity
      linarith
  rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hr4_pos.le, hnum]
  have h1z2_norm : ‖1 - z ^ 2‖ ≠ 0 := norm_ne_zero_iff.mpr h1z2
  rw [div_eq_div_iff (mul_ne_zero h1z2_norm hr4_pos.ne') hr4_pos.ne']
  ring

end TransformDisc

/-! ### The class $\mathcal{K}^1_b$ -/

section ClassK1

/-- The constrained analytic class $\mathcal{K}^1_b$ of normalized analytic functions
`f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with `taylorCoeffZero f 2 = 2 * b` and
`0 < (f z * (1 - z ^ 2) / z).re` for every nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
def InClassK1 (b : ℂ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 2 * b ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (f z * (1 - z ^ 2) / z).re

/-- Definitional formula for `InClassK1`. -/
theorem inClassK1_def (b : ℂ) (f : ℂ → ℂ) :
    InClassK1 b f =
      (IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 2 * b ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (f z * (1 - z ^ 2) / z).re) := by
  rfl

/-- Definitional characterization of `InClassK1`. -/
@[simp, grind =]
theorem inClassK1_iff {b : ℂ} {f : ℂ → ℂ} :
    InClassK1 b f ↔
      IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 2 * b ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (f z * (1 - z ^ 2) / z).re :=
  Iff.rfl

/-- Every `f ∈ InClassK1 b` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem InClassK1.isNormalizedAnalytic {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- Every `f ∈ InClassK1 b` has second Taylor coefficient `2 * b`. -/
theorem InClassK1.taylorCoeffZero_two {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f) :
    taylorCoeffZero f 2 = 2 * b :=
  hf.2.1

/-- Every `f ∈ InClassK1 b` satisfies `0 < (f z * (1 - z ^ 2) / z).re` away from `0`. -/
theorem InClassK1.re_pos {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : 0 < (f z * (1 - z ^ 2) / z).re :=
  hf.2.2 z hz hz0

/-- Membership in `InClassK1 b` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassK1.congr {b : ℂ} {f₁ f₂ : ℂ → ℂ} (hf : InClassK1 b f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : InClassK1 b f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  refine ⟨hf.isNormalizedAnalytic.congr heq, ?_, fun z hz hz0 ↦ ?_⟩
  · rw [← hf.taylorCoeffZero_two, taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  · rw [← heq hz]; exact hf.re_pos hz hz0

/-- For `f ∈ InClassK1 b`, the function `p z := dslope f 0 z * (1 - z ^ 2)` belongs to
`Complex.IsNormalizedCaratheodory` and satisfies `deriv p 0 = 2 * b`. -/
theorem InClassK1.isNormalizedCaratheodory {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f) :
    IsNormalizedCaratheodory (fun z ↦ dslope f 0 z * (1 - z ^ 2)) ∧
      deriv (fun z ↦ dslope f 0 z * (1 - z ^ 2)) 0 = 2 * b := by
  let p : ℂ → ℂ := fun z ↦ dslope f 0 z * (1 - z ^ 2)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.mul
      ((differentiableOn_const 1).sub (differentiableOn_id.pow 2))
  have hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (p z).re := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      dsimp only [p]
      rw [hf.isNormalizedAnalytic.dslope_zero]
      norm_num
    · dsimp only [p]
      rw [hf.isNormalizedAnalytic.dslope_eq_div hz0, div_mul_eq_mul_div]
      exact (hf.re_pos hz hz0).le
  refine ⟨isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, hp_re⟩, ?_⟩, ?_⟩
  · rw [hf.isNormalizedAnalytic.dslope_zero]
    norm_num
  · rw [deriv_dslope_mul_one_sub_sq hf.isNormalizedAnalytic, hf.taylorCoeffZero_two]

/-- Every `f ∈ InClassK1 b` automatically forces `‖b‖ ≤ 1`. -/
theorem InClassK1.norm_le_one {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f) : ‖b‖ ≤ 1 := by
  obtain ⟨hp, hderiv⟩ := hf.isNormalizedCaratheodory
  have hp0 := isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp
  have hle := hp0.norm_deriv_zero_le
  rw [hderiv, norm_mul, Complex.norm_ofNat] at hle
  linarith

/-- For `f ∈ InClassK1 b`, `dslope f 0` does not vanish anywhere on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassK1.dslope_ne_zero {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  obtain ⟨hp, _⟩ := hf.isNormalizedCaratheodory
  intro h0
  exact hp.ne_zero hz (by simp [h0])

/-- Logarithmic derivative identity for `f ∈ InClassK1 b`. -/
theorem InClassK1.logDerivNormalized_eq {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let p : ℂ → ℂ := fun w ↦ dslope f 0 w * (1 - w ^ 2)
    logDerivNormalized f z = z * deriv p z / p z + (1 + z ^ 2) / (1 - z ^ 2) := by
  intro p
  obtain ⟨hp, _⟩ := hf.isNormalizedCaratheodory
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  have hds_ne : dslope f 0 z ≠ 0 := hf.dslope_ne_zero hz
  have hpz : p z ≠ 0 := mul_ne_zero hds_ne h1z2
  have hds_d : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    (hf.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h1_d : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have hp_d : deriv p z = deriv (dslope f 0) z * (1 - z ^ 2) + dslope f 0 z * -(2 * z) :=
    (hds_d.fun_mul h1_d).deriv
  rw [logDerivNormalized_def, hp_d]
  dsimp only [p]
  field_simp [hds_ne, h1z2]
  ring

/-- **Euclidean disc bound for `InClassK1 b`.**
For every `f ∈ InClassK1 b` and `z ∈ Metric.ball (0 : ℂ) 1`, writing `r = ‖z‖` and
`ñ = ‖2 * b‖`, `logDerivNormalized f z` lies in the closed disc centered at
`(1 + r ^ 4) / (1 - r ^ 4)` of radius
`(ñ * r + 6 * r ^ 2 + 4 * ñ * r ^ 3 + 6 * r ^ 4 + ñ * r ^ 5) /`
`((1 + ñ * r + r ^ 2) * (1 - r ^ 4))`. -/
theorem InClassK1.norm_logDerivNormalized_sub_le {b : ℂ} {f : ℂ → ℂ} (hf : InClassK1 b f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let r : ℝ := ‖z‖
    let n : ℝ := ‖2 * b‖
    ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖ ≤
      (n * r + 6 * r ^ 2 + 4 * n * r ^ 3 + 6 * r ^ 4 + n * r ^ 5) /
        ((1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
  intro r n
  obtain ⟨hp, hderiv⟩ := hf.isNormalizedCaratheodory
  have hb : ‖b‖ ≤ 1 := hf.norm_le_one
  have hmcc := PaperLib.Complex.IsNormalizedCaratheodory.norm_mul_deriv_div_le hp hderiv hb hz
  have htrans := norm_one_add_sq_div_one_sub_sq_sub hz
  obtain ⟨h1r2_pos, h1r4_pos⟩ := one_sub_pow_pos_of_mem_ball hz
  have hn_eq : n = 2 * ‖b‖ := by simp [n]
  have hden_pos : 0 < 1 + n * r + r ^ 2 := by positivity
  have hden_b : r ^ 2 + 2 * ‖b‖ * r + 1 ≠ 0 := by positivity
  have hprod_ne : (1 + n * r + r ^ 2) * (1 - r ^ 4) ≠ 0 :=
    mul_ne_zero hden_pos.ne' h1r4_pos.ne'
  have h_mcc_eq :
      (2 * r / (1 - r ^ 2)) * (‖b‖ * r ^ 2 + 2 * r + ‖b‖) / (r ^ 2 + 2 * ‖b‖ * r + 1) =
        (n * r + 4 * r ^ 2 + 2 * n * r ^ 3 + 4 * r ^ 4 + n * r ^ 5) /
          ((1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero h1r2_pos.ne' hden_b) hprod_ne,
      hn_eq]
    ring
  have h_tr_eq : 2 * r ^ 2 / (1 - r ^ 4) =
      (2 * r ^ 2 + 2 * n * r ^ 3 + 2 * r ^ 4) / ((1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
    rw [div_eq_div_iff h1r4_pos.ne' hprod_ne]
    ring
  calc ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖
      = ‖z * deriv (fun w ↦ dslope f 0 w * (1 - w ^ 2)) z / (dslope f 0 z * (1 - z ^ 2)) +
          ((1 + z ^ 2) / (1 - z ^ 2) - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ))‖ := by
        rw [hf.logDerivNormalized_eq hz]; ring_nf
    _ ≤ ‖z * deriv (fun w ↦ dslope f 0 w * (1 - w ^ 2)) z / (dslope f 0 z * (1 - z ^ 2))‖ +
          ‖(1 + z ^ 2) / (1 - z ^ 2) - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (2 * r / (1 - r ^ 2)) * (‖b‖ * r ^ 2 + 2 * r + ‖b‖) / (r ^ 2 + 2 * ‖b‖ * r + 1) +
          2 * r ^ 2 / (1 - r ^ 4) := add_le_add hmcc htrans.le
    _ = (n * r + 6 * r ^ 2 + 4 * n * r ^ 3 + 6 * r ^ 4 + n * r ^ 5) /
          ((1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
        rw [h_mcc_eq, h_tr_eq, ← add_div]
        congr 1
        ring

/-- Non-emptiness of `InClassK1 b` for every `b : ℂ` with `‖b‖ ≤ 1`, witnessed by
`z ↦ z * mccartyExtremal 0 b z / (1 - z ^ 2)`. -/
theorem nonempty_inClassK1 {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ∃ f : ℂ → ℂ, InClassK1 b f := by
  let p : ℂ → ℂ := mccartyExtremal 0 b
  let f : ℂ → ℂ := fun z ↦ z * p z / (1 - z ^ 2)
  have hp0 : IsCaratheodoryOrder 0 p := isCaratheodoryOrder_mccartyExtremal zero_lt_one hb
  have hp : IsNormalizedCaratheodory p :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mp hp0
  have hderiv : deriv p 0 = 2 * b := by simpa [p] using deriv_mccartyExtremal_zero 0 b
  obtain ⟨hc2, hfA⟩ := deriv_mul_one_sub_sq_zero hp0.differentiableOn hp0.map_zero
  refine ⟨f, hfA, hc2.trans hderiv, fun z hz hz0 ↦ ?_⟩
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  have heq : f z * (1 - z ^ 2) / z = p z := by
    dsimp only [f]
    field_simp [hz0, h1z2]
  rw [heq]
  exact hp.re_pos hz

end ClassK1

/-! ### The class $\mathcal{K}^2_{b,c}$ -/

section ClassK2

/-- The constrained analytic class $\mathcal{K}^2_{b,c}$ of normalized analytic functions
`f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with `taylorCoeffZero f 2 = 4 * b` for which there exists
`g : ℂ → ℂ` normalized analytic with `taylorCoeffZero g 2 = 2 * c` such that
`0 < (f z / g z).re` and `0 < (g z * (1 - z ^ 2) / z).re` on `Metric.ball 0 1 \ {0}`. -/
def InClassK2 (b c : ℂ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 4 * b ∧
    ∃ g : ℂ → ℂ, IsNormalizedAnalytic g ∧ taylorCoeffZero g 2 = 2 * c ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (f z / g z).re) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (g z * (1 - z ^ 2) / z).re)

/-- Definitional formula for `InClassK2`. -/
theorem inClassK2_def (b c : ℂ) (f : ℂ → ℂ) :
    InClassK2 b c f =
      (IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 4 * b ∧
        ∃ g : ℂ → ℂ, IsNormalizedAnalytic g ∧ taylorCoeffZero g 2 = 2 * c ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (f z / g z).re) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (g z * (1 - z ^ 2) / z).re)) := by
  rfl

/-- Definitional characterization of `InClassK2`. -/
@[simp, grind =]
theorem inClassK2_iff {b c : ℂ} {f : ℂ → ℂ} :
    InClassK2 b c f ↔
      IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 4 * b ∧
        ∃ g : ℂ → ℂ, IsNormalizedAnalytic g ∧ taylorCoeffZero g 2 = 2 * c ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (f z / g z).re) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (g z * (1 - z ^ 2) / z).re) :=
  Iff.rfl

/-- Every `f ∈ InClassK2 b c` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem InClassK2.isNormalizedAnalytic {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK2 b c f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- Every `f ∈ InClassK2 b c` has second Taylor coefficient `4 * b`. -/
theorem InClassK2.taylorCoeffZero_two {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK2 b c f) :
    taylorCoeffZero f 2 = 4 * b :=
  hf.2.1

/-- Membership in `InClassK2 b c` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassK2.congr {b c : ℂ} {f₁ f₂ : ℂ → ℂ} (hf : InClassK2 b c f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : InClassK2 b c f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  obtain ⟨g, hgA, hgc, hfg, hgr⟩ := hf.2.2
  refine ⟨hf.isNormalizedAnalytic.congr heq, ?_, g, hgA, hgc, fun z hz hz0 ↦ ?_, hgr⟩
  · rw [← hf.taylorCoeffZero_two, taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  · rw [← heq hz]; exact hfg z hz hz0

/-- Carathéodory factorization for `f ∈ InClassK2 b c`:
there exist `p₁, p₂ ∈ Complex.IsNormalizedCaratheodory` with `deriv p₁ 0 = 4 * b - 2 * c` and
`deriv p₂ 0 = 2 * c` such that `dslope f 0 z = p₁ z * p₂ z / (1 - z ^ 2)` and
`logDerivNormalized f z = z * deriv p₁ z / p₁ z + z * deriv p₂ z / p₂ z + (1 + z ^ 2) / (1 - z ^ 2)`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem InClassK2.exists_caratheodory {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK2 b c f) :
    ∃ p₁ p₂ : ℂ → ℂ, IsNormalizedCaratheodory p₁ ∧ IsNormalizedCaratheodory p₂ ∧
      deriv p₁ 0 = 4 * b - 2 * c ∧ deriv p₂ 0 = 2 * c ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z = p₁ z * p₂ z / (1 - z ^ 2)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized f z =
          z * deriv p₁ z / p₁ z + z * deriv p₂ z / p₂ z + (1 + z ^ 2) / (1 - z ^ 2)) := by
  obtain ⟨g, hgA, hgc, hfg, hgr⟩ := hf.2.2
  have hgK1 : InClassK1 c g := ⟨hgA, hgc, hgr⟩
  obtain ⟨hp₂, hp₂_d⟩ := hgK1.isNormalizedCaratheodory
  let p₁ : ℂ → ℂ := fun z ↦ dslope f 0 z / dslope g 0 z
  let p₂ : ℂ → ℂ := fun z ↦ dslope g 0 z * (1 - z ^ 2)
  have hg_dne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 :=
    fun z hz ↦ hgK1.dslope_ne_zero hz
  have hp₁_diff : DifferentiableOn ℂ p₁ (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.div hgA.differentiableOn_dslope hg_dne
  have hp₁_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (p₁ z).re := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      dsimp only [p₁]
      rw [hf.isNormalizedAnalytic.dslope_zero, hgA.dslope_zero, div_one]
      norm_num
    · dsimp only [p₁]
      rw [hf.isNormalizedAnalytic.dslope_eq_div hz0, hgA.dslope_eq_div hz0,
        div_div_div_cancel_right₀ hz0]
      exact (hfg z hz hz0).le
  have hp₁ : IsNormalizedCaratheodory p₁ :=
    isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp₁_diff, hp₁_re⟩, by
      dsimp only [p₁]; rw [hf.isNormalizedAnalytic.dslope_zero, hgA.dslope_zero, div_one]⟩
  have hp₁_d : deriv p₁ 0 = 4 * b - 2 * c := by
    rw [show p₁ = fun z ↦ dslope f 0 z / dslope g 0 z from rfl,
      deriv_dslope_div_dslope hf.isNormalizedAnalytic hgA (hg_dne 0 (mem_ball_self one_pos)),
      hf.taylorCoeffZero_two, hgc]
  have hds_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z = p₁ z * p₂ z / (1 - z ^ 2) := by
    intro z hz
    have h1z2 := one_sub_sq_ne_zero hz
    have hgd := hg_dne z hz
    dsimp only [p₁, p₂]
    field_simp [h1z2, hgd]
  have hf_dne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z hz
    rw [hds_eq z hz]
    exact div_ne_zero (mul_ne_zero (hp₁.ne_zero hz) (hp₂.ne_zero hz)) (one_sub_sq_ne_zero hz)
  refine ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, hds_eq, hf_dne, fun z hz ↦ ?_⟩
  have h1z2 := one_sub_sq_ne_zero hz
  have hp₁z : p₁ z ≠ 0 := hp₁.ne_zero hz
  have hp₂z : p₂ z ≠ 0 := hp₂.ne_zero hz
  have hp₁' := isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp₁
  have hp₂' := isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp₂
  have hp₁_at : HasDerivAt p₁ (deriv p₁ z) z :=
    (hp₁'.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hp₂_at : HasDerivAt p₂ (deriv p₂ z) z :=
    (hp₂'.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h1_at : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have hrhs_at : HasDerivAt (fun w ↦ p₁ w * p₂ w / (1 - w ^ 2))
      (((deriv p₁ z * p₂ z + p₁ z * deriv p₂ z) * (1 - z ^ 2) -
          p₁ z * p₂ z * -(2 * z)) / (1 - z ^ 2) ^ 2) z :=
    ((hp₁_at.fun_mul hp₂_at).div h1_at h1z2)
  have hds_deriv : deriv (dslope f 0) z =
      ((deriv p₁ z * p₂ z + p₁ z * deriv p₂ z) * (1 - z ^ 2) -
          p₁ z * p₂ z * -(2 * z)) / (1 - z ^ 2) ^ 2 := by
    have hev : Set.EqOn (dslope f 0) (fun w ↦ p₁ w * p₂ w / (1 - w ^ 2)) (Metric.ball 0 1) :=
      fun _ hw ↦ hds_eq _ hw
    rw [(hev.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, hrhs_at.deriv]
  rw [logDerivNormalized_def, hds_deriv, hds_eq z hz]
  field_simp [hp₁z, hp₂z, h1z2]
  ring

/-- Every `f ∈ InClassK2 b c` has nonvanishing `dslope f 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassK2.dslope_ne_zero {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK2 b c f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, hne, _⟩ := hf.exists_caratheodory
  exact hne z hz

/-- Every `f ∈ InClassK2 b c` automatically satisfies `‖c‖ ≤ 1`, `‖4 * b - 2 * c‖ ≤ 2`,
and `‖b‖ ≤ 1`. -/
theorem InClassK2.bounds {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK2 b c f) :
    ‖c‖ ≤ 1 ∧ ‖4 * b - 2 * c‖ ≤ 2 ∧ ‖b‖ ≤ 1 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, _, _, _⟩ := hf.exists_caratheodory
  have h1 : ‖4 * b - 2 * c‖ ≤ 2 := by
    have hle := (isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp₁).norm_deriv_zero_le
    rw [hp₁_d] at hle
    linarith
  have h2 : ‖c‖ ≤ 1 := by
    have hle := (isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp₂).norm_deriv_zero_le
    rw [hp₂_d, norm_mul, Complex.norm_ofNat] at hle
    linarith
  have h3 : ‖b‖ ≤ 1 := by
    have h4b : ‖4 * b‖ ≤ 4 := calc
      ‖4 * b‖ = ‖(4 * b - 2 * c) + 2 * c‖ := by ring_nf
      _ ≤ ‖4 * b - 2 * c‖ + ‖2 * c‖ := norm_add_le _ _
      _ = ‖4 * b - 2 * c‖ + 2 * ‖c‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 2 + 2 * 1 := by linarith
      _ = 4 := by norm_num
    rw [norm_mul, Complex.norm_ofNat] at h4b
    linarith
  exact ⟨h2, h1, h3⟩

/-- **Euclidean disc bound for `InClassK2 b c`.**
For every `f ∈ InClassK2 b c` and `z ∈ Metric.ball (0 : ℂ) 1`, writing `r = ‖z‖`,
`m = ‖4 * b - 2 * c‖`, and `n = ‖2 * c‖`, `logDerivNormalized f z` lies in the closed disc
centered at `(1 + r ^ 4) / (1 - r ^ 4)` of radius
`((m + n) * r + (10 + 2 * m * n) * r ^ 2 + (9 * m + 9 * n) * r ^ 3 + (20 + 6 * m * n) * r ^ 4 +`
`(9 * m + 9 * n) * r ^ 5 + (10 + 2 * m * n) * r ^ 6 + (m + n) * r ^ 7) /`
`((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4))`. -/
theorem InClassK2.norm_logDerivNormalized_sub_le {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK2 b c f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let r : ℝ := ‖z‖
    let m : ℝ := ‖4 * b - 2 * c‖
    let n : ℝ := ‖2 * c‖
    ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖ ≤
      ((m + n) * r + (10 + 2 * m * n) * r ^ 2 + (9 * m + 9 * n) * r ^ 3 +
          (20 + 6 * m * n) * r ^ 4 + (9 * m + 9 * n) * r ^ 5 + (10 + 2 * m * n) * r ^ 6 +
          (m + n) * r ^ 7) /
        ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
  intro r m n
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, _, _, hlog⟩ := hf.exists_caratheodory
  obtain ⟨hc_le, hm_le, _⟩ := hf.bounds
  have hb₁ : ‖2 * b - c‖ ≤ 1 := by
    have h4 : 4 * b - 2 * c = 2 * (2 * b - c) := by ring
    rw [h4, norm_mul, Complex.norm_ofNat] at hm_le
    linarith
  have hm_eq : m = 2 * ‖2 * b - c‖ := by
    have h4 : 4 * b - 2 * c = 2 * (2 * b - c) := by ring
    simp [m, h4]
  have hn_eq : n = 2 * ‖c‖ := by simp [n]
  have hp₁_d' : deriv p₁ 0 = 2 * (2 * b - c) := by rw [hp₁_d]; ring
  have hmcc₁ := PaperLib.Complex.IsNormalizedCaratheodory.norm_mul_deriv_div_le hp₁ hp₁_d' hb₁ hz
  have hmcc₂ := PaperLib.Complex.IsNormalizedCaratheodory.norm_mul_deriv_div_le hp₂ hp₂_d hc_le hz
  have htrans := norm_one_add_sq_div_one_sub_sq_sub hz
  obtain ⟨h1r2_pos, h1r4_pos⟩ := one_sub_pow_pos_of_mem_ball hz
  have hm_den_pos : 0 < 1 + m * r + r ^ 2 := by positivity
  have hn_den_pos : 0 < 1 + n * r + r ^ 2 := by positivity
  have hm_b_ne : r ^ 2 + 2 * ‖2 * b - c‖ * r + 1 ≠ 0 := by positivity
  have hc_b_ne : r ^ 2 + 2 * ‖c‖ * r + 1 ≠ 0 := by positivity
  have hprod_ne : (1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm_den_pos.ne' hn_den_pos.ne') h1r4_pos.ne'
  have hmcc₁_eq :
      (2 * r / (1 - r ^ 2)) * (‖2 * b - c‖ * r ^ 2 + 2 * r + ‖2 * b - c‖) /
          (r ^ 2 + 2 * ‖2 * b - c‖ * r + 1) =
        (m * r ^ 2 + 4 * r + m) * r * (1 + r ^ 2) * (1 + n * r + r ^ 2) /
          ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero h1r2_pos.ne' hm_b_ne) hprod_ne,
      hm_eq]
    ring
  have hmcc₂_eq :
      (2 * r / (1 - r ^ 2)) * (‖c‖ * r ^ 2 + 2 * r + ‖c‖) / (r ^ 2 + 2 * ‖c‖ * r + 1) =
        (n * r ^ 2 + 4 * r + n) * r * (1 + r ^ 2) * (1 + m * r + r ^ 2) /
          ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero h1r2_pos.ne' hc_b_ne) hprod_ne,
      hn_eq]
    ring
  have htr_eq : 2 * r ^ 2 / (1 - r ^ 4) =
      2 * r ^ 2 * (1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) /
        ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
    rw [div_eq_div_iff h1r4_pos.ne' hprod_ne]
    ring
  calc ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖
      = ‖z * deriv p₁ z / p₁ z + (z * deriv p₂ z / p₂ z +
          ((1 + z ^ 2) / (1 - z ^ 2) - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)))‖ := by
        rw [hlog z hz]; ring_nf
    _ ≤ ‖z * deriv p₁ z / p₁ z‖ +
          (‖z * deriv p₂ z / p₂ z‖ +
            ‖(1 + z ^ 2) / (1 - z ^ 2) - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (2 * r / (1 - r ^ 2)) * (‖2 * b - c‖ * r ^ 2 + 2 * r + ‖2 * b - c‖) /
            (r ^ 2 + 2 * ‖2 * b - c‖ * r + 1) +
          ((2 * r / (1 - r ^ 2)) * (‖c‖ * r ^ 2 + 2 * r + ‖c‖) / (r ^ 2 + 2 * ‖c‖ * r + 1) +
            2 * r ^ 2 / (1 - r ^ 4)) :=
        add_le_add hmcc₁ (add_le_add hmcc₂ htrans.le)
    _ = ((m + n) * r + (10 + 2 * m * n) * r ^ 2 + (9 * m + 9 * n) * r ^ 3 +
            (20 + 6 * m * n) * r ^ 4 + (9 * m + 9 * n) * r ^ 5 + (10 + 2 * m * n) * r ^ 6 +
            (m + n) * r ^ 7) /
          ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
        rw [hmcc₁_eq, hmcc₂_eq, htr_eq, ← add_div, ← add_div]
        congr 1
        ring

/-- Real-part lower bound for `f ∈ InClassK2 b c`. -/
theorem InClassK2.re_logDerivNormalized_ge {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK2 b c f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let r : ℝ := ‖z‖
    let m : ℝ := ‖4 * b - 2 * c‖
    let n : ℝ := ‖2 * c‖
    (r ^ 8 - (8 + m * n) * r ^ 6 - 8 * (m + n) * r ^ 5 - 6 * (3 + m * n) * r ^ 4 -
        8 * (m + n) * r ^ 3 - (8 + m * n) * r ^ 2 + 1) /
      ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) ≤
      (logDerivNormalized f z).re := by
  intro r m n
  have hle := hf.norm_logDerivNormalized_sub_le hz
  have hre : (1 + r ^ 4) / (1 - r ^ 4) - (logDerivNormalized f z).re ≤
      ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖ := by
    have h0 := Complex.re_le_norm ((((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ) - logDerivNormalized f z)
    rw [norm_sub_rev, sub_re, ofReal_re] at h0
    linarith
  have h1r4_pos : 0 < 1 - r ^ 4 := by
    have : r ^ 4 < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by norm_num)
    linarith
  have hm_den_pos : 0 < 1 + m * r + r ^ 2 := by positivity
  have hn_den_pos : 0 < 1 + n * r + r ^ 2 := by positivity
  have hprod_ne : (1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm_den_pos.ne' hn_den_pos.ne') h1r4_pos.ne'
  have hid :
      (1 + r ^ 4) / (1 - r ^ 4) -
        ((m + n) * r + (10 + 2 * m * n) * r ^ 2 + (9 * m + 9 * n) * r ^ 3 +
          (20 + 6 * m * n) * r ^ 4 + (9 * m + 9 * n) * r ^ 5 + (10 + 2 * m * n) * r ^ 6 +
          (m + n) * r ^ 7) /
        ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) =
      (r ^ 8 - (8 + m * n) * r ^ 6 - 8 * (m + n) * r ^ 5 - 6 * (3 + m * n) * r ^ 4 -
          8 * (m + n) * r ^ 3 - (8 + m * n) * r ^ 2 + 1) /
        ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
    rw [div_sub_div _ _ h1r4_pos.ne' hprod_ne,
      div_eq_div_iff (mul_ne_zero h1r4_pos.ne' hprod_ne) hprod_ne]
    ring
  linarith

/-- Non-emptiness of `InClassK2 b c` whenever `‖c‖ ≤ 1` and `‖4 * b - 2 * c‖ ≤ 2`. -/
theorem nonempty_inClassK2 {b c : ℂ} (hc : ‖c‖ ≤ 1) (hm : ‖4 * b - 2 * c‖ ≤ 2) :
    ∃ f : ℂ → ℂ, InClassK2 b c f := by
  have hb₁ : ‖2 * b - c‖ ≤ 1 := by
    have h4 : 4 * b - 2 * c = 2 * (2 * b - c) := by ring
    rw [h4, norm_mul, Complex.norm_ofNat] at hm
    linarith
  let p₁ : ℂ → ℂ := mccartyExtremal 0 (2 * b - c)
  let p₂ : ℂ → ℂ := mccartyExtremal 0 c
  let g : ℂ → ℂ := fun z ↦ z * p₂ z / (1 - z ^ 2)
  let f : ℂ → ℂ := fun z ↦ z * (p₁ z * p₂ z) / (1 - z ^ 2)
  have hp₁₀ : IsCaratheodoryOrder 0 p₁ := isCaratheodoryOrder_mccartyExtremal zero_lt_one hb₁
  have hp₂₀ : IsCaratheodoryOrder 0 p₂ := isCaratheodoryOrder_mccartyExtremal zero_lt_one hc
  have hp₁ : IsNormalizedCaratheodory p₁ :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mp hp₁₀
  have hp₂ : IsNormalizedCaratheodory p₂ :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mp hp₂₀
  have hgp₂ : InClassK1 c g := by
    obtain ⟨hgc2, hgA⟩ := deriv_mul_one_sub_sq_zero hp₂₀.differentiableOn hp₂₀.map_zero
    have hdp₂ : deriv p₂ 0 = 2 * c := by simpa [p₂] using deriv_mccartyExtremal_zero 0 c
    refine ⟨hgA, hgc2.trans hdp₂, fun z hz hz0 ↦ ?_⟩
    have h1z2 := one_sub_sq_ne_zero hz
    have heq : g z * (1 - z ^ 2) / z = p₂ z := by dsimp only [g]; field_simp [hz0, h1z2]
    rw [heq]
    exact hp₂.re_pos hz
  have hp12_diff : DifferentiableOn ℂ (fun z ↦ p₁ z * p₂ z) (Metric.ball 0 1) :=
    hp₁₀.differentiableOn.mul hp₂₀.differentiableOn
  have hp12_0 : (fun z ↦ p₁ z * p₂ z) 0 = 1 := by simp [hp₁₀.map_zero, hp₂₀.map_zero]
  obtain ⟨hfc2, hfA⟩ := deriv_mul_one_sub_sq_zero hp12_diff hp12_0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd12 : deriv (fun z ↦ p₁ z * p₂ z) 0 = 4 * b := by
    have h1 : HasDerivAt p₁ (deriv p₁ 0) 0 :=
      (hp₁₀.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt p₂ (deriv p₂ 0) 0 :=
      (hp₂₀.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    rw [(h1.fun_mul h2).deriv, hp₁₀.map_zero, hp₂₀.map_zero, mul_one, one_mul]
    have hdp₁ : deriv p₁ 0 = 2 * (2 * b - c) := by
      simpa [p₁] using deriv_mccartyExtremal_zero 0 (2 * b - c)
    have hdp₂ : deriv p₂ 0 = 2 * c := by simpa [p₂] using deriv_mccartyExtremal_zero 0 c
    rw [hdp₁, hdp₂]
    ring
  refine ⟨f, hfA, hfc2.trans hd12, g, hgp₂.isNormalizedAnalytic, hgp₂.taylorCoeffZero_two,
    fun z hz hz0 ↦ ?_, fun z hz hz0 ↦ hgp₂.re_pos hz hz0⟩
  have h1z2 := one_sub_sq_ne_zero hz
  have hp₂z := hp₂.ne_zero hz
  have heq : f z / g z = p₁ z := by dsimp only [f, g]; field_simp [hz0, h1z2, hp₂z]
  rw [heq]
  exact hp₁.re_pos hz

end ClassK2

/-! ### The class $\mathcal{K}^3_{b,c}$ -/

section ClassK3

/-- The constrained analytic class $\mathcal{K}^3_{b,c}$ of normalized analytic functions
`f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with `taylorCoeffZero f 2 = 3 * b` for which there exists
`g : ℂ → ℂ` normalized analytic with `taylorCoeffZero g 2 = 2 * c` such that
`‖f z / g z - 1‖ < 1` and `0 < (g z * (1 - z ^ 2) / z).re` on `Metric.ball 0 1 \ {0}`. -/
def InClassK3 (b c : ℂ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 3 * b ∧
    ∃ g : ℂ → ℂ, IsNormalizedAnalytic g ∧ taylorCoeffZero g 2 = 2 * c ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖f z / g z - 1‖ < 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (g z * (1 - z ^ 2) / z).re)

/-- Definitional formula for `InClassK3`. -/
theorem inClassK3_def (b c : ℂ) (f : ℂ → ℂ) :
    InClassK3 b c f =
      (IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 3 * b ∧
        ∃ g : ℂ → ℂ, IsNormalizedAnalytic g ∧ taylorCoeffZero g 2 = 2 * c ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖f z / g z - 1‖ < 1) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (g z * (1 - z ^ 2) / z).re)) := by
  rfl

/-- Definitional characterization of `InClassK3`. -/
@[simp, grind =]
theorem inClassK3_iff {b c : ℂ} {f : ℂ → ℂ} :
    InClassK3 b c f ↔
      IsNormalizedAnalytic f ∧ taylorCoeffZero f 2 = 3 * b ∧
        ∃ g : ℂ → ℂ, IsNormalizedAnalytic g ∧ taylorCoeffZero g 2 = 2 * c ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖f z / g z - 1‖ < 1) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (g z * (1 - z ^ 2) / z).re) :=
  Iff.rfl

/-- Every `f ∈ InClassK3 b c` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem InClassK3.isNormalizedAnalytic {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK3 b c f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- Every `f ∈ InClassK3 b c` has second Taylor coefficient `3 * b`. -/
theorem InClassK3.taylorCoeffZero_two {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK3 b c f) :
    taylorCoeffZero f 2 = 3 * b :=
  hf.2.1

/-- Membership in `InClassK3 b c` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassK3.congr {b c : ℂ} {f₁ f₂ : ℂ → ℂ} (hf : InClassK3 b c f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : InClassK3 b c f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  obtain ⟨g, hgA, hgc, hfg, hgr⟩ := hf.2.2
  refine ⟨hf.isNormalizedAnalytic.congr heq, ?_, g, hgA, hgc, fun z hz hz0 ↦ ?_, hgr⟩
  · rw [← hf.taylorCoeffZero_two, taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  · rw [← heq hz]; exact hfg z hz hz0

/-- Carathéodory factorization for `f ∈ InClassK3 b c`:
there exist `p₁ ∈ Complex.IsNormalizedCaratheodory` and `p₂ ∈ Complex.IsCaratheodoryOrder (1 / 2)`
with `deriv p₁ 0 = 2 * c` and `deriv p₂ 0 = 2 * c - 3 * b` such that
`dslope f 0 z = p₁ z / ((1 - z ^ 2) * p₂ z)` and
`logDerivNormalized f z = z * deriv p₁ z / p₁ z - z * deriv p₂ z / p₂ z + (1 + z ^ 2) / (1 - z ^ 2)`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem InClassK3.exists_caratheodory {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK3 b c f) :
    ∃ p₁ p₂ : ℂ → ℂ, IsNormalizedCaratheodory p₁ ∧ IsCaratheodoryOrder (1 / 2) p₂ ∧
      deriv p₁ 0 = 2 * c ∧ deriv p₂ 0 = 2 * c - 3 * b ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z = p₁ z / ((1 - z ^ 2) * p₂ z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized f z =
          z * deriv p₁ z / p₁ z - z * deriv p₂ z / p₂ z + (1 + z ^ 2) / (1 - z ^ 2)) := by
  obtain ⟨g, hgA, hgc, hfg, hgr⟩ := hf.2.2
  have hgK1 : InClassK1 c g := ⟨hgA, hgc, hgr⟩
  obtain ⟨hp₁, hp₁_d⟩ := hgK1.isNormalizedCaratheodory
  let p₁ : ℂ → ℂ := fun z ↦ dslope g 0 z * (1 - z ^ 2)
  let p₂ : ℂ → ℂ := fun z ↦ dslope g 0 z / dslope f 0 z
  have hg_dne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 :=
    fun z hz ↦ hgK1.dslope_ne_zero hz
  have hf_dne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [hf.isNormalizedAnalytic.dslope_zero]
      exact one_ne_zero
    · intro h0
      have hfz : f z = 0 := by
        have := hf.isNormalizedAnalytic.eq_mul_dslope z
        rw [h0, mul_zero] at this
        exact this
      have hbd := hfg z hz hz0
      rw [hfz, zero_div, zero_sub, norm_neg, norm_one] at hbd
      exact lt_irrefl 1 hbd
  have hp₂_diff : DifferentiableOn ℂ p₂ (Metric.ball 0 1) :=
    hgA.differentiableOn_dslope.div hf.isNormalizedAnalytic.differentiableOn_dslope hf_dne
  have hp₂_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) ≤ (p₂ z).re := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      dsimp only [p₂]
      rw [hf.isNormalizedAnalytic.dslope_zero, hgA.dslope_zero, div_one]
      norm_num
    · have hqz_norm : ‖f z / g z - 1‖ < 1 := hfg z hz hz0
      have hqz_ne : f z / g z ≠ 0 := fun h0 ↦ by
        rw [h0, zero_sub, norm_neg, norm_one] at hqz_norm
        exact lt_irrefl 1 hqz_norm
      have hinv := (inv_re_gt_half_iff hqz_ne).mpr hqz_norm
      have hp₂_eq : p₂ z = (f z / g z)⁻¹ := by
        dsimp only [p₂]
        rw [hgA.dslope_eq_div hz0, hf.isNormalizedAnalytic.dslope_eq_div hz0,
          div_div_div_cancel_right₀ hz0, inv_div]
      rw [hp₂_eq]
      exact hinv.le
  have hp₂ : IsCaratheodoryOrder (1 / 2) p₂ :=
    isCaratheodoryOrder_iff.mpr ⟨by norm_num, hp₂_diff, by
      dsimp only [p₂]; rw [hf.isNormalizedAnalytic.dslope_zero, hgA.dslope_zero, div_one],
      hp₂_re⟩
  have hp₂_d : deriv p₂ 0 = 2 * c - 3 * b := by
    rw [show p₂ = fun z ↦ dslope g 0 z / dslope f 0 z from rfl,
      deriv_dslope_div_dslope hgA hf.isNormalizedAnalytic
        (hf_dne 0 (mem_ball_self one_pos)),
      hgc, hf.taylorCoeffZero_two]
  have hds_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z = p₁ z / ((1 - z ^ 2) * p₂ z) := by
    intro z hz
    have h1z2 := one_sub_sq_ne_zero hz
    have hfd := hf_dne z hz
    have hgd := hg_dne z hz
    dsimp only [p₁, p₂]
    field_simp [h1z2, hfd, hgd]
  refine ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, hds_eq, hf_dne, fun z hz ↦ ?_⟩
  have h1z2 := one_sub_sq_ne_zero hz
  have hp₁z : p₁ z ≠ 0 := hp₁.ne_zero hz
  have hp₂z : p₂ z ≠ 0 := hp₂.ne_zero (by norm_num) hz
  have hp₁' := isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp₁
  have hp₁_at : HasDerivAt p₁ (deriv p₁ z) z :=
    (hp₁'.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hp₂_at : HasDerivAt p₂ (deriv p₂ z) z :=
    (hp₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h1_at : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have hden_at : HasDerivAt (fun w ↦ (1 - w ^ 2) * p₂ w)
      (-(2 * z) * p₂ z + (1 - z ^ 2) * deriv p₂ z) z :=
    h1_at.fun_mul hp₂_at
  have hrhs_at : HasDerivAt (fun w ↦ p₁ w / ((1 - w ^ 2) * p₂ w))
      ((deriv p₁ z * ((1 - z ^ 2) * p₂ z) -
          p₁ z * (-(2 * z) * p₂ z + (1 - z ^ 2) * deriv p₂ z)) /
        ((1 - z ^ 2) * p₂ z) ^ 2) z :=
    hp₁_at.div hden_at (mul_ne_zero h1z2 hp₂z)
  have hds_deriv : deriv (dslope f 0) z =
      (deriv p₁ z * ((1 - z ^ 2) * p₂ z) -
          p₁ z * (-(2 * z) * p₂ z + (1 - z ^ 2) * deriv p₂ z)) /
        ((1 - z ^ 2) * p₂ z) ^ 2 := by
    have hev : Set.EqOn (dslope f 0) (fun w ↦ p₁ w / ((1 - w ^ 2) * p₂ w)) (Metric.ball 0 1) :=
      fun _ hw ↦ hds_eq _ hw
    rw [(hev.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, hrhs_at.deriv]
  rw [logDerivNormalized_def, hds_deriv, hds_eq z hz]
  field_simp [hp₁z, hp₂z, h1z2]
  ring

/-- Every `f ∈ InClassK3 b c` has nonvanishing `dslope f 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassK3.dslope_ne_zero {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK3 b c f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, hne, _⟩ := hf.exists_caratheodory
  exact hne z hz

/-- Every `f ∈ InClassK3 b c` automatically satisfies `‖c‖ ≤ 1`, `‖2 * c - 3 * b‖ ≤ 1`,
and `‖b‖ ≤ 1`. -/
theorem InClassK3.bounds {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK3 b c f) :
    ‖c‖ ≤ 1 ∧ ‖2 * c - 3 * b‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, _, _, _⟩ := hf.exists_caratheodory
  have h1 : ‖c‖ ≤ 1 := by
    have hle := (isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp₁).norm_deriv_zero_le
    rw [hp₁_d, norm_mul, Complex.norm_ofNat] at hle
    linarith
  have h2 : ‖2 * c - 3 * b‖ ≤ 1 := by
    have hle := hp₂.norm_deriv_zero_le
    rw [hp₂_d] at hle
    linarith
  have h3 : ‖b‖ ≤ 1 := by
    have h3b : ‖3 * b‖ ≤ 3 := calc
      ‖3 * b‖ = ‖2 * c - (2 * c - 3 * b)‖ := by ring_nf
      _ ≤ ‖2 * c‖ + ‖2 * c - 3 * b‖ := norm_sub_le _ _
      _ = 2 * ‖c‖ + ‖2 * c - 3 * b‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * 1 + 1 := by linarith
      _ = 3 := by norm_num
    rw [norm_mul, Complex.norm_ofNat] at h3b
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Euclidean disc bound for `InClassK3 b c`.**
For every `f ∈ InClassK3 b c` and `z ∈ Metric.ball (0 : ℂ) 1`, writing `r = ‖z‖`,
`u = ‖2 * c - 3 * b‖`, and `v = ‖2 * c‖`, `logDerivNormalized f z` lies in the closed disc
centered at `(1 + r ^ 4) / (1 - r ^ 4)` of radius
`((u + v) * r + (8 + 2 * u * v) * r ^ 2 + (9 * u + 6 * v) * r ^ 3 + (10 + 6 * u * v) * r ^ 4 +`
`(9 * u + 3 * v) * r ^ 5 + (2 + 2 * u * v) * r ^ 6 + u * r ^ 7) /`
`((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4))`. -/
theorem InClassK3.norm_logDerivNormalized_sub_le {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK3 b c f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let r : ℝ := ‖z‖
    let u : ℝ := ‖2 * c - 3 * b‖
    let v : ℝ := ‖2 * c‖
    ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖ ≤
      ((u + v) * r + (8 + 2 * u * v) * r ^ 2 + (9 * u + 6 * v) * r ^ 3 +
          (10 + 6 * u * v) * r ^ 4 + (9 * u + 3 * v) * r ^ 5 + (2 + 2 * u * v) * r ^ 6 +
          u * r ^ 7) /
        ((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4)) := by
  intro r u v
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, _, _, hlog⟩ := hf.exists_caratheodory
  obtain ⟨hc_le, hu_le, _⟩ := hf.bounds
  have hv_eq : v = 2 * ‖c‖ := by simp [v]
  have hp₂_d' : deriv p₂ 0 = 2 * (2 * c - 3 * b) * ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hp₂_d]
    push_cast
    ring
  have hmcc₁ := PaperLib.Complex.IsNormalizedCaratheodory.norm_mul_deriv_div_le hp₁ hp₁_d hc_le hz
  have hmcc₂ := hp₂.norm_mul_deriv_div_le (by norm_num) hp₂_d' hu_le hz
  have htrans := norm_one_add_sq_div_one_sub_sq_sub hz
  obtain ⟨h1r2_pos, h1r4_pos⟩ := one_sub_pow_pos_of_mem_ball hz
  have hu_den_pos : 0 < 1 + r * u := by positivity
  have hv_den_pos : 0 < 1 + r ^ 2 + r * v := by positivity
  have hc_b_ne : r ^ 2 + 2 * ‖c‖ * r + 1 ≠ 0 := by positivity
  have hu_b_ne : (1 - 2 * (1 / 2 : ℝ)) * r ^ 2 + 2 * (1 - 1 / 2 : ℝ) * u * r + 1 ≠ 0 := by
    nlinarith [norm_nonneg z, norm_nonneg (2 * c - 3 * b)]
  have hprod_ne : (1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hu_den_pos.ne' hv_den_pos.ne') h1r4_pos.ne'
  have hmcc₁_eq :
      (2 * r / (1 - r ^ 2)) * (‖c‖ * r ^ 2 + 2 * r + ‖c‖) / (r ^ 2 + 2 * ‖c‖ * r + 1) =
        r * (v * r ^ 2 + v + 4 * r) * (1 + r ^ 2) * (1 + r * u) /
          ((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4)) := by
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero h1r2_pos.ne' hc_b_ne) hprod_ne,
      hv_eq]
    ring
  have hmcc₂_eq :
      (2 * (1 - 1 / 2 : ℝ) * r / (1 - r ^ 2)) * (u * r ^ 2 + 2 * r + u) /
          ((1 - 2 * (1 / 2 : ℝ)) * r ^ 2 + 2 * (1 - 1 / 2 : ℝ) * u * r + 1) =
        r * (u * r ^ 2 + u + 2 * r) * (1 + r ^ 2) * (1 + r ^ 2 + r * v) /
          ((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4)) := by
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero h1r2_pos.ne' hu_b_ne) hprod_ne]
    ring
  have htr_eq : 2 * r ^ 2 / (1 - r ^ 4) =
      2 * r ^ 2 * (1 + r * u) * (1 + r ^ 2 + r * v) /
        ((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4)) := by
    rw [div_eq_div_iff h1r4_pos.ne' hprod_ne]
    ring
  calc ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖
      = ‖z * deriv p₁ z / p₁ z + (-(z * deriv p₂ z / p₂ z) +
          ((1 + z ^ 2) / (1 - z ^ 2) - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)))‖ := by
        rw [hlog z hz]; ring_nf
    _ ≤ ‖z * deriv p₁ z / p₁ z‖ +
          (‖-(z * deriv p₂ z / p₂ z)‖ +
            ‖(1 + z ^ 2) / (1 - z ^ 2) - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = ‖z * deriv p₁ z / p₁ z‖ +
          (‖z * deriv p₂ z / p₂ z‖ +
            ‖(1 + z ^ 2) / (1 - z ^ 2) - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖) := by
        rw [norm_neg]
    _ ≤ (2 * r / (1 - r ^ 2)) * (‖c‖ * r ^ 2 + 2 * r + ‖c‖) / (r ^ 2 + 2 * ‖c‖ * r + 1) +
          ((2 * (1 - 1 / 2 : ℝ) * r / (1 - r ^ 2)) * (u * r ^ 2 + 2 * r + u) /
            ((1 - 2 * (1 / 2 : ℝ)) * r ^ 2 + 2 * (1 - 1 / 2 : ℝ) * u * r + 1) +
            2 * r ^ 2 / (1 - r ^ 4)) :=
        add_le_add hmcc₁ (add_le_add hmcc₂ htrans.le)
    _ = ((u + v) * r + (8 + 2 * u * v) * r ^ 2 + (9 * u + 6 * v) * r ^ 3 +
            (10 + 6 * u * v) * r ^ 4 + (9 * u + 3 * v) * r ^ 5 + (2 + 2 * u * v) * r ^ 6 +
            u * r ^ 7) /
          ((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4)) := by
        rw [hmcc₁_eq, hmcc₂_eq, htr_eq, ← add_div, ← add_div]
        congr 1
        ring

/-- Real-part lower bound for `f ∈ InClassK3 b c`. -/
theorem InClassK3.re_logDerivNormalized_ge {b c : ℂ} {f : ℂ → ℂ} (hf : InClassK3 b c f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let r : ℝ := ‖z‖
    let u : ℝ := ‖2 * c - 3 * b‖
    let v : ℝ := ‖2 * c‖
    (1 - (7 + u * v) * r ^ 2 - (8 * u + 6 * v) * r ^ 3 - (9 + 6 * u * v) * r ^ 4 -
        2 * (4 * u + v) * r ^ 5 - (1 + u * v) * r ^ 6) /
      ((1 - r ^ 4) * (1 + r * u) * (1 + r ^ 2 + r * v)) ≤
      (logDerivNormalized f z).re := by
  intro r u v
  have hle := hf.norm_logDerivNormalized_sub_le hz
  have hre : (1 + r ^ 4) / (1 - r ^ 4) - (logDerivNormalized f z).re ≤
      ‖logDerivNormalized f z - (((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ)‖ := by
    have h0 := Complex.re_le_norm ((((1 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ) - logDerivNormalized f z)
    rw [norm_sub_rev, sub_re, ofReal_re] at h0
    linarith
  have h1r4_pos : 0 < 1 - r ^ 4 := by
    have : r ^ 4 < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by norm_num)
    linarith
  have hu_den_pos : 0 < 1 + r * u := by positivity
  have hv_den_pos : 0 < 1 + r ^ 2 + r * v := by positivity
  have hprod_ne : (1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hu_den_pos.ne' hv_den_pos.ne') h1r4_pos.ne'
  have hprod_ne' : (1 - r ^ 4) * (1 + r * u) * (1 + r ^ 2 + r * v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1r4_pos.ne' hu_den_pos.ne') hv_den_pos.ne'
  have hid :
      (1 + r ^ 4) / (1 - r ^ 4) -
        ((u + v) * r + (8 + 2 * u * v) * r ^ 2 + (9 * u + 6 * v) * r ^ 3 +
          (10 + 6 * u * v) * r ^ 4 + (9 * u + 3 * v) * r ^ 5 + (2 + 2 * u * v) * r ^ 6 +
          u * r ^ 7) /
        ((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4)) =
      (1 - (7 + u * v) * r ^ 2 - (8 * u + 6 * v) * r ^ 3 - (9 + 6 * u * v) * r ^ 4 -
          2 * (4 * u + v) * r ^ 5 - (1 + u * v) * r ^ 6) /
        ((1 - r ^ 4) * (1 + r * u) * (1 + r ^ 2 + r * v)) := by
    rw [div_sub_div _ _ h1r4_pos.ne' hprod_ne,
      div_eq_div_iff (mul_ne_zero h1r4_pos.ne' hprod_ne) hprod_ne']
    ring
  linarith

/-- Non-emptiness of `InClassK3 b c` whenever `‖c‖ ≤ 1` and `‖2 * c - 3 * b‖ ≤ 1`. -/
theorem nonempty_inClassK3 {b c : ℂ} (hc : ‖c‖ ≤ 1) (hu : ‖2 * c - 3 * b‖ ≤ 1) :
    ∃ f : ℂ → ℂ, InClassK3 b c f := by
  let p₁ : ℂ → ℂ := mccartyExtremal 0 c
  let p₂ : ℂ → ℂ := mccartyExtremal (1 / 2) (2 * c - 3 * b)
  let g : ℂ → ℂ := fun z ↦ z * p₁ z / (1 - z ^ 2)
  let q : ℂ → ℂ := fun z ↦ p₁ z / p₂ z
  let f : ℂ → ℂ := fun z ↦ z * q z / (1 - z ^ 2)
  have hp₁₀ : IsCaratheodoryOrder 0 p₁ := isCaratheodoryOrder_mccartyExtremal zero_lt_one hc
  have hp₁ : IsNormalizedCaratheodory p₁ :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mp hp₁₀
  have hp₂ : IsCaratheodoryOrder (1 / 2) p₂ :=
    isCaratheodoryOrder_mccartyExtremal (by norm_num) hu
  have hgp₁ : InClassK1 c g := by
    obtain ⟨hgc2, hgA⟩ := deriv_mul_one_sub_sq_zero hp₁₀.differentiableOn hp₁₀.map_zero
    have hdp₁ : deriv p₁ 0 = 2 * c := by simpa [p₁] using deriv_mccartyExtremal_zero 0 c
    refine ⟨hgA, hgc2.trans hdp₁, fun z hz hz0 ↦ ?_⟩
    have h1z2 := one_sub_sq_ne_zero hz
    have heq : g z * (1 - z ^ 2) / z = p₁ z := by dsimp only [g]; field_simp [hz0, h1z2]
    rw [heq]
    exact hp₁.re_pos hz
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hp₁₀.differentiableOn.div hp₂.differentiableOn fun _ hz ↦ hp₂.ne_zero (by norm_num) hz
  have hq0 : q 0 = 1 := by simp [q, hp₁₀.map_zero, hp₂.map_zero]
  obtain ⟨hfc2, hfA⟩ := deriv_mul_one_sub_sq_zero hq_diff hq0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdq : deriv q 0 = 3 * b := by
    have h1 : HasDerivAt p₁ (deriv p₁ 0) 0 :=
      (hp₁₀.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt p₂ (deriv p₂ 0) 0 :=
      (hp₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    rw [show q = fun z ↦ p₁ z / p₂ z from rfl,
      (h1.fun_div h2 (hp₂.ne_zero (by norm_num) h0)).deriv, hp₁₀.map_zero, hp₂.map_zero,
      one_mul, mul_one, one_pow, div_one]
    have hdp₁ : deriv p₁ 0 = 2 * c := by simpa [p₁] using deriv_mccartyExtremal_zero 0 c
    have hdp₂ : deriv p₂ 0 = 2 * c - 3 * b := by
      have h := deriv_mccartyExtremal_zero (1 / 2) (2 * c - 3 * b)
      dsimp only [p₂]
      rw [h]
      push_cast
      ring
    rw [hdp₁, hdp₂]
    ring
  refine ⟨f, hfA, hfc2.trans hdq, g, hgp₁.isNormalizedAnalytic, hgp₁.taylorCoeffZero_two,
    fun z hz hz0 ↦ ?_, fun z hz hz0 ↦ hgp₁.re_pos hz hz0⟩
  have h1z2 := one_sub_sq_ne_zero hz
  have hp₁z := hp₁.ne_zero hz
  have hp₂z := hp₂.ne_zero (by norm_num) hz
  have heq : f z / g z = (p₂ z)⁻¹ := by
    dsimp only [f, g, q]
    field_simp [hz0, h1z2, hp₁z, hp₂z]
  rw [heq]
  exact (inv_re_gt_half_iff (inv_ne_zero hp₂z)).mp
    (by simpa using hp₂.lt_re hz)

end ClassK3

end Papers.arxiv_2305_16210
