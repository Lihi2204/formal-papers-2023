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

public import Papers.arxiv_2309_04867.LinfConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# $\ell_\infty$ Pseudo-Period, Self-Similarity, and Lower Bounds

This module defines the pseudo-period and $\ell_\infty$ contraction constants for acute angles
$\theta \in (0, \pi / 2)$ at step size $\alpha = 1 / 2$, proves compactness attainment and
self-similarity on the unit $\ell_\infty$ sphere, and establishes all valid lower-bound
inequalities:

- The pseudo-period `pseudoPeriod θ = ⌈π / θ⌉₊`, its specialization to rational multiples of $\pi$
  (`pseudoPeriod_rat_mul_pi`), positivity `pseudoPeriod_pos`, `pi_le_pseudoPeriod_mul`, and exact
  values at $\pi / 2$, $\pi / 3$, $\pi / 4$, $\pi / 6$, and $5\pi / 12$.
- The single-corner lower-bound factor `linfBetaL θ = (1 + tan (π / 4 - θ / 2)) / 2` and its
  bounds `linfBetaL_gt_half`, `linfBetaL_pos`, and `linfBetaL_lt_one`.
- The lateral-face pseudo-period contraction factor `linfBetaU θ`, compactness of `lateralLinf2`,
  attainment (`exists_mem_lateralLinf2_norm_iterate_eq_linfBetaU`), self-similarity equivalence to
  the unit sphere (`linfBetaU_eq_sSup_sphere`), `norm_iterate_pseudoPeriod_le_linfBetaU`, and
  `norm_kmLinfSeq_add_pseudoPeriod_le`.
- Valid lower bounds: the unconditional one-step lower bound `linfBetaL_mul_norm_le_kmLinfStep`,
  its iterate version `linfBetaL_pow_mul_norm_le_iterate`, `linfBetaL_pow_le_linfBetaU`,
  positivity `linfBetaU_pos`, and the conditional single-corner $T$-step lower bound
  `norm_kmLinfSeq_add_pseudoPeriod_ge_of_eq`.

## Main declarations

- `pseudoPeriod`, `pseudoPeriod_def`, `pseudoPeriod_rat_mul_pi`, `pseudoPeriod_pos`,
  `pi_le_pseudoPeriod_mul`, `pseudoPeriod_pi_div_two`, `pseudoPeriod_pi_div_three`,
  `pseudoPeriod_pi_div_four`, `pseudoPeriod_pi_div_six`, `pseudoPeriod_five_pi_div_twelve`
- `linfBetaL`, `linfBetaL_def`, `linfBetaL_gt_half`, `linfBetaL_pos`, `linfBetaL_lt_one`
- `linfBetaU`, `linfBetaU_def`, `isCompact_lateralLinf2`, `linfBetaU_eq_sSup_sphere`,
  `exists_mem_lateralLinf2_norm_iterate_eq_linfBetaU`, `le_linfBetaU_of_mem_lateralLinf2`,
  `le_linfBetaU_of_norm_eq_one`, `linfBetaU_le_of_forall_lateralLinf2`, `linfBetaU_le_one`,
  `norm_iterate_pseudoPeriod_le_linfBetaU`, `norm_kmLinfSeq_add_pseudoPeriod_le`
- `linfBetaL_mul_norm_le_kmLinfStep`, `linfBetaL_pow_mul_norm_le_iterate`,
  `linfBetaL_pow_le_linfBetaU`, `linfBetaU_pos`, `norm_kmLinfSeq_add_pseudoPeriod_ge_of_eq`

## Source correspondence

Anchored to Section 2.3 (`\label{sec:problem}`, Definition 6, and Lemma 3) of Mi Zhou,
*"Finite-sample analysis of rotation operator under $l_2$ norm and $l_\infty$ norm"*
(`arXiv:2309.04867v1`):
- Pseudo-period $T = \lceil 1 / (p / q) \rceil$: `pseudoPeriod`, `pseudoPeriod_rat_mul_pi`.
- Lower bound factor $\beta_l = \frac{1}{2}(1 + \tan(\pi/4 - \theta/2))$ and upper bound factor
  $\beta_u$: `linfBetaL`, `linfBetaU`.
- Self-similarity reduction (Definition 6): `linfBetaU_eq_sSup_sphere`,
  `exists_mem_lateralLinf2_norm_iterate_eq_linfBetaU`, `norm_iterate_pseudoPeriod_le_linfBetaU`,
  `norm_kmLinfSeq_add_pseudoPeriod_le`.
- Valid lower bounds from Lemma 3: `linfBetaL_mul_norm_le_kmLinfStep`,
  `linfBetaL_pow_mul_norm_le_iterate`, `linfBetaL_pow_le_linfBetaU`,
  `norm_kmLinfSeq_add_pseudoPeriod_ge_of_eq`.

## Formalization Notes

Lemma 3 (`root.tex` lines 395–396) writes $\|x_{i+T}\| = \|P_{i+T} \cdots P_i x_i\|_\infty$ with
$T + 1$ factors instead of $T$ factors $P_{i+T-1} \cdots P_i$, and its unconditional $T$-step
lower bound $\beta_l \|x_i\|_\infty \le \|x_{i+T}\|_\infty$ only holds conditionally under the
single-corner-crossing invariant $\|x_{i+T-1}\|_\infty = \|x_i\|_\infty$
(`norm_kmLinfSeq_add_pseudoPeriod_ge_of_eq`), while the unconditional 1-step lower bound
$\beta_l \|x\|_\infty \le \|P_{1/2} x\|_\infty$ (`linfBetaL_mul_norm_le_kmLinfStep`) yields
$\beta_l^T \|x_i\|_\infty \le \|x_{i+T}\|_\infty$. See `LinfCounterexamples.lean` for the
explicit counterexample at $\theta = 5\pi/12$.
-/

public section

namespace Papers.arxiv_2309_04867

noncomputable section

/-! ### Pseudo-Period and Rate Constants `linfBetaL`, `linfBetaU` -/

section Constants

/-- Pseudo-period $T(\theta) = \lceil \pi / \theta \rceil_+$ for a rotation angle $\theta$. -/
@[expose] def pseudoPeriod (θ : ℝ) : ℕ :=
  Nat.ceil (Real.pi / θ)

/-- Definitional equality for `pseudoPeriod`. -/
theorem pseudoPeriod_def (θ : ℝ) : pseudoPeriod θ = Nat.ceil (Real.pi / θ) :=
  rfl

/-- For integers $p, q$ with $\theta = \frac{p}{q} \pi$, `pseudoPeriod θ` equals
$\lceil 1 / ((p : \mathbb{R}) / q) \rceil_+$. -/
theorem pseudoPeriod_rat_mul_pi {p q : ℤ} :
    pseudoPeriod (((p : ℝ) / q) * Real.pi) = Nat.ceil (1 / ((p : ℝ) / q)) := by
  rw [pseudoPeriod_def, show Real.pi / ((p : ℝ) / q * Real.pi) = 1 / ((p : ℝ) / q) by
    field_simp [Real.pi_pos.ne']]

/-- For every positive angle $\theta > 0$, `pseudoPeriod θ` is positive. -/
theorem pseudoPeriod_pos {θ : ℝ} (hθ : 0 < θ) : 0 < pseudoPeriod θ := by
  rw [pseudoPeriod_def, Nat.ceil_pos]
  exact div_pos Real.pi_pos hθ

/-- Lower bound $\pi \le T(\theta) \theta$ for every $\theta > 0$. -/
theorem pi_le_pseudoPeriod_mul {θ : ℝ} (hθ : 0 < θ) : Real.pi ≤ (pseudoPeriod θ : ℝ) * θ := by
  rw [pseudoPeriod_def]
  exact (div_le_iff₀ hθ).mp (Nat.le_ceil (Real.pi / θ))

/-- Exact value of `pseudoPeriod θ` when $n - 1 < \pi / \theta \le n$ for $n \ge 1$. -/
lemma pseudoPeriod_eq_of_bounds {θ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlo : ((n - 1 : ℕ) : ℝ) < Real.pi / θ) (hhi : Real.pi / θ ≤ n) :
    pseudoPeriod θ = n := by
  rw [pseudoPeriod_def]
  apply le_antisymm
  · exact Nat.ceil_le.mpr hhi
  · rw [← Nat.sub_add_cancel hn]
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa [Nat.cast_sub hn] using hlo))

/-- Exact pseudo-period at $\theta = \pi / 2$: `pseudoPeriod (Real.pi / 2) = 2`. -/
theorem pseudoPeriod_pi_div_two : pseudoPeriod (Real.pi / 2) = 2 :=
  pseudoPeriod_eq_of_bounds (n := 2) (by norm_num)
    (by rw [show Real.pi / (Real.pi / 2) = (2 : ℝ) by field_simp [Real.pi_pos.ne']]; norm_num)
    (by rw [show Real.pi / (Real.pi / 2) = ((2 : ℕ) : ℝ) by
      field_simp [Real.pi_pos.ne']; norm_num])

/-- Exact pseudo-period at $\theta = \pi / 3$: `pseudoPeriod (Real.pi / 3) = 3`. -/
theorem pseudoPeriod_pi_div_three : pseudoPeriod (Real.pi / 3) = 3 :=
  pseudoPeriod_eq_of_bounds (n := 3) (by norm_num)
    (by rw [show Real.pi / (Real.pi / 3) = (3 : ℝ) by field_simp [Real.pi_pos.ne']]; norm_num)
    (by rw [show Real.pi / (Real.pi / 3) = ((3 : ℕ) : ℝ) by
      field_simp [Real.pi_pos.ne']; norm_num])

/-- Exact pseudo-period at $\theta = \pi / 4$: `pseudoPeriod (Real.pi / 4) = 4`. -/
theorem pseudoPeriod_pi_div_four : pseudoPeriod (Real.pi / 4) = 4 :=
  pseudoPeriod_eq_of_bounds (n := 4) (by norm_num)
    (by rw [show Real.pi / (Real.pi / 4) = (4 : ℝ) by field_simp [Real.pi_pos.ne']]; norm_num)
    (by rw [show Real.pi / (Real.pi / 4) = ((4 : ℕ) : ℝ) by
      field_simp [Real.pi_pos.ne']; norm_num])

/-- Exact pseudo-period at $\theta = \pi / 6$: `pseudoPeriod (Real.pi / 6) = 6`. -/
theorem pseudoPeriod_pi_div_six : pseudoPeriod (Real.pi / 6) = 6 :=
  pseudoPeriod_eq_of_bounds (n := 6) (by norm_num)
    (by rw [show Real.pi / (Real.pi / 6) = (6 : ℝ) by field_simp [Real.pi_pos.ne']]; norm_num)
    (by rw [show Real.pi / (Real.pi / 6) = ((6 : ℕ) : ℝ) by
      field_simp [Real.pi_pos.ne']; norm_num])

/-- Exact pseudo-period at $\theta = 5\pi / 12$: `pseudoPeriod (5 * Real.pi / 12) = 3`. -/
theorem pseudoPeriod_five_pi_div_twelve : pseudoPeriod (5 * Real.pi / 12) = 3 :=
  pseudoPeriod_eq_of_bounds (n := 3) (by norm_num)
    (by
      rw [show Real.pi / (5 * Real.pi / 12) = 12 / 5 by field_simp [Real.pi_pos.ne']]
      norm_num)
    (by
      rw [show Real.pi / (5 * Real.pi / 12) = 12 / 5 by field_simp [Real.pi_pos.ne']]
      norm_num)

/-- Single-corner lower-bound factor $\beta_l(\theta) = \frac{1 + \tan(\pi/4 - \theta/2)}{2}$ for
acute angles $\theta \in (0, \pi/2)$ at step size $\alpha = 1/2$. -/
@[expose] def linfBetaL (θ : ℝ) : ℝ :=
  (1 + Real.tan (Real.pi / 4 - θ / 2)) / 2

/-- Definitional equality for `linfBetaL`. -/
theorem linfBetaL_def (θ : ℝ) :
    linfBetaL θ = (1 + Real.tan (Real.pi / 4 - θ / 2)) / 2 :=
  rfl

/-- For every $\theta \in (0, \pi/2)$, `linfBetaL θ > 1 / 2`. -/
theorem linfBetaL_gt_half {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 / 2 < linfBetaL θ := by
  have harg_pos : 0 < Real.pi / 4 - θ / 2 := by linarith [hθ.2]
  have harg_lt : Real.pi / 4 - θ / 2 < Real.pi / 2 := by linarith [hθ.1, Real.pi_pos]
  have htan : 0 < Real.tan (Real.pi / 4 - θ / 2) := by
    rw [← Real.tan_zero]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], harg_lt⟩ harg_pos
  rw [linfBetaL_def]
  linarith

/-- For every $\theta \in (0, \pi/2)$, `linfBetaL θ > 0`. -/
theorem linfBetaL_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < linfBetaL θ :=
  lt_trans (by norm_num) (linfBetaL_gt_half hθ)

/-- For every $\theta \in (0, \pi/2)$, `linfBetaL θ < 1`. -/
theorem linfBetaL_lt_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    linfBetaL θ < 1 := by
  have harg_lo : -(Real.pi / 2) < Real.pi / 4 - θ / 2 := by linarith [hθ.2, Real.pi_pos]
  have harg_lt : Real.pi / 4 - θ / 2 < Real.pi / 4 := by linarith [hθ.1]
  have htan : Real.tan (Real.pi / 4 - θ / 2) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨harg_lo, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_lt
  rw [linfBetaL_def]
  linarith

/-- Lateral-face pseudo-period contraction factor
$\beta_u(\theta) = \sup_{x \in \mathrm{lateralLinf2}} \|(P_{1/2})^{T(\theta)} x\|_\infty$. -/
@[expose] def linfBetaU (θ : ℝ) : ℝ :=
  sSup ((fun x : Linf2 ↦ ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖) '' lateralLinf2)

/-- Definitional equality for `linfBetaU`. -/
theorem linfBetaU_def (θ : ℝ) :
    linfBetaU θ =
      sSup ((fun x : Linf2 ↦ ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖) '' lateralLinf2) :=
  rfl

end Constants

/-! ### Self-Similarity, Compactness, and Lateral-Face Reduction -/

section SelfSimilarity

private lemma mkLinf2_zero (x y : ℝ) : mkLinf2 x y 0 = x :=
  rfl

private lemma mkLinf2_one (x y : ℝ) : mkLinf2 x y 1 = y :=
  rfl

private lemma mkLinf2_one_eq_affine (t : ℝ) :
    mkLinf2 1 t = mkLinf2 1 0 + t • mkLinf2 0 1 := by
  apply linf2_ext <;> simp

private lemma continuous_mkLinf2_one : Continuous (fun t : ℝ ↦ mkLinf2 1 t) := by
  have hfun : (fun t : ℝ ↦ mkLinf2 1 t) = fun t ↦ mkLinf2 1 0 + t • mkLinf2 0 1 :=
    funext mkLinf2_one_eq_affine
  rw [hfun]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma lateralLinf2_eq_image_Icc :
    lateralLinf2 = (fun t : ℝ ↦ mkLinf2 1 t) '' Set.Icc (-1) 1 := by
  ext x
  rw [mem_lateralLinf2_iff, Set.mem_image]
  constructor
  · rintro ⟨hx0, hx1⟩
    refine ⟨x 1, abs_le.mp hx1, ?_⟩
    exact linf2_ext (by rw [mkLinf2_zero, hx0]) (by rw [mkLinf2_one])
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mkLinf2_zero 1 t, by rw [mkLinf2_one]; exact abs_le.mpr ht⟩

private lemma lateralLinf2_nonempty : lateralLinf2.Nonempty :=
  ⟨mkLinf2 1 0,
    mem_lateralLinf2_iff.mpr ⟨mkLinf2_zero 1 0, by rw [mkLinf2_one, abs_zero]; norm_num⟩⟩

/-- The right lateral face `lateralLinf2` of the unit $\ell_\infty$ square is compact. -/
theorem isCompact_lateralLinf2 : IsCompact lateralLinf2 := by
  rw [lateralLinf2_eq_image_Icc]
  exact isCompact_Icc.image continuous_mkLinf2_one

private lemma norm_iterate_kmLinfStep_half_le_one {θ : ℝ} (n : ℕ) {y : Linf2} (hy : ‖y‖ ≤ 1) :
    ‖(kmLinfStep θ (1 / 2))^[n] y‖ ≤ 1 := by
  induction n with
  | zero => simpa using hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_kmLinfStep_le θ ⟨by norm_num, by norm_num⟩ _).trans ih

private lemma bddAbove_image_lateral (θ : ℝ) :
    BddAbove
      ((fun x : Linf2 ↦ ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖) '' lateralLinf2) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact norm_iterate_kmLinfStep_half_le_one (pseudoPeriod θ)
    (norm_eq_one_of_mem_lateralLinf2 hy).le

/-- Attainment of `linfBetaU θ` on the compact lateral face `lateralLinf2`. -/
theorem exists_mem_lateralLinf2_norm_iterate_eq_linfBetaU (θ : ℝ) :
    ∃ y ∈ lateralLinf2, ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] y‖ = linfBetaU θ := by
  let f : Linf2 → ℝ := fun x ↦ ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖
  have hf : Continuous f := ((continuous_kmLinfStep θ (1 / 2)).iterate (pseudoPeriod θ)).norm
  obtain ⟨y, hy_mem, hy_max⟩ :=
    isCompact_lateralLinf2.exists_isMaxOn lateralLinf2_nonempty hf.continuousOn
  refine ⟨y, hy_mem, le_antisymm ?_ ?_⟩
  · rw [linfBetaU_def]
    exact le_csSup (bddAbove_image_lateral θ) ⟨y, hy_mem, rfl⟩
  · rw [linfBetaU_def]
    refine csSup_le (lateralLinf2_nonempty.image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hy_max hz

/-- Any vector $y$ on `lateralLinf2` provides a lower bound on `linfBetaU θ`. -/
theorem le_linfBetaU_of_mem_lateralLinf2 {θ : ℝ} {y : Linf2} (hy : y ∈ lateralLinf2) :
    ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] y‖ ≤ linfBetaU θ := by
  rw [linfBetaU_def]
  exact le_csSup (bddAbove_image_lateral θ) ⟨y, hy, rfl⟩

/-- If every vector $y$ on `lateralLinf2` satisfies `‖P^[T] y‖ ≤ C`, then `linfBetaU θ ≤ C`. -/
theorem linfBetaU_le_of_forall_lateralLinf2 {θ C : ℝ}
    (h : ∀ y ∈ lateralLinf2, ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] y‖ ≤ C) :
    linfBetaU θ ≤ C := by
  rw [linfBetaU_def]
  refine csSup_le (lateralLinf2_nonempty.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

/-- Self-similarity upper bound for the $T(\theta)$-fold iterate:
$\|(P_{1/2})^{T(\theta)} x\|_\infty \le \beta_u(\theta) \|x\|_\infty$ for every
$x \in \mathbb{R}^2$. -/
theorem norm_iterate_pseudoPeriod_le_linfBetaU (θ : ℝ) (x : Linf2) :
    ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖ ≤ linfBetaU θ * ‖x‖ :=
  forall_norm_iterate_kmLinfStep_le_of_lateral
    (fun _ hy ↦ le_linfBetaU_of_mem_lateralLinf2 hy) x

/-- Any unit vector $x$ on the unit $\ell_\infty$ sphere provides a lower bound on
`linfBetaU θ`. -/
theorem le_linfBetaU_of_norm_eq_one {θ : ℝ} {x : Linf2} (hx : ‖x‖ = 1) :
    ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖ ≤ linfBetaU θ := by
  simpa [hx] using norm_iterate_pseudoPeriod_le_linfBetaU θ x

/-- Self-similarity equivalence: the supremum over `lateralLinf2` equals the supremum over the
entire unit $\ell_\infty$ sphere. -/
theorem linfBetaU_eq_sSup_sphere (θ : ℝ) :
    linfBetaU θ =
      sSup ((fun x : Linf2 ↦ ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖) ''
        Metric.sphere (0 : Linf2) 1) := by
  have hS_ne :
      ((fun x : Linf2 ↦ ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖) ''
        Metric.sphere (0 : Linf2) 1).Nonempty := by
    refine ⟨_, ⟨mkLinf2 1 0, ?_, rfl⟩⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_linf2_eq, mkLinf2_zero, mkLinf2_one]
    simp
  have hS_bdd :
      BddAbove
        ((fun x : Linf2 ↦ ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] x‖) ''
          Metric.sphere (0 : Linf2) 1) := by
    refine ⟨linfBetaU θ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hx
    exact le_linfBetaU_of_norm_eq_one hx
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · rw [linfBetaU_def]
    refine csSup_le (lateralLinf2_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact le_csSup hS_bdd ⟨y, by simpa [Metric.mem_sphere, dist_zero_right] using
      norm_eq_one_of_mem_lateralLinf2 hy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hx
    exact le_linfBetaU_of_norm_eq_one hx

/-- Universal upper bound `linfBetaU θ ≤ 1`. -/
theorem linfBetaU_le_one (θ : ℝ) : linfBetaU θ ≤ 1 := by
  refine linfBetaU_le_of_forall_lateralLinf2 fun y hy ↦ ?_
  exact norm_iterate_kmLinfStep_half_le_one (pseudoPeriod θ)
    (norm_eq_one_of_mem_lateralLinf2 hy).le

/-- Along any `kmLinfSeq θ (1 / 2) x₁` orbit with $i \ge 1$,
$\|x_{i + T(\theta)}\|_\infty \le \beta_u(\theta) \|x_i\|_\infty$. -/
theorem norm_kmLinfSeq_add_pseudoPeriod_le (θ : ℝ) (x₁ : Linf2) {i : ℕ} (hi : 1 ≤ i) :
    ‖kmLinfSeq θ (1 / 2) x₁ (i + pseudoPeriod θ)‖ ≤
      linfBetaU θ * ‖kmLinfSeq θ (1 / 2) x₁ i‖ := by
  have hit :
      kmLinfSeq θ (1 / 2) x₁ (i + pseudoPeriod θ) =
        (kmLinfStep θ (1 / 2))^[pseudoPeriod θ] (kmLinfSeq θ (1 / 2) x₁ i) := by
    rw [kmLinfSeq_const_eq_iterate, kmLinfSeq_const_eq_iterate,
      show i + pseudoPeriod θ - 1 = pseudoPeriod θ + (i - 1) by omega,
      Function.iterate_add_apply]
  rw [hit]
  exact norm_iterate_pseudoPeriod_le_linfBetaU θ _

end SelfSimilarity

/-! ### Lower Bounds on the Lateral Face and Along Orbits -/

section LowerBounds

/-- Coordinates of `rotLinf θ (mkLinf2 1 (Real.tan φ))` when $\cos \varphi \ne 0$. -/
lemma rotLinf_lateral_coords (θ φ : ℝ) (hcos_φ : Real.cos φ ≠ 0) :
    rotLinf θ (mkLinf2 1 (Real.tan φ)) 0 = Real.cos (φ + θ) / Real.cos φ ∧
      rotLinf θ (mkLinf2 1 (Real.tan φ)) 1 = Real.sin (φ + θ) / Real.cos φ := by
  refine ⟨?_, ?_⟩
  · rw [rotLinf_zero, mkLinf2_zero, mkLinf2_one, Real.tan_eq_sin_div_cos, Real.cos_add]
    field_simp [hcos_φ]
  · rw [rotLinf_one, mkLinf2_zero, mkLinf2_one, Real.tan_eq_sin_div_cos, Real.sin_add]
    field_simp [hcos_φ]
    ring

private lemma linfBetaL_le_kmLinfStep_lateral {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {y : Linf2} (hy : y ∈ lateralLinf2) :
    linfBetaL θ ≤ ‖kmLinfStep θ (1 / 2) y‖ := by
  set φ : ℝ := Real.arctan (y 1)
  have hφ_lo : -(Real.pi / 4) ≤ φ := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_mono (abs_le.mp hy.2).1
  have hφ_hi : φ ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_mono (abs_le.mp hy.2).2
  have hy_eq : y = mkLinf2 1 (Real.tan φ) :=
    linf2_ext (by rw [mkLinf2_zero, hy.1]) (by rw [mkLinf2_one, Real.tan_arctan])
  have hcos_φ : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hrx0, hrx1⟩ := rotLinf_lateral_coords θ φ hcos_φ.ne'
  rw [← hy_eq] at hrx0 hrx1
  have hy_norm : ‖y‖ = 1 := norm_eq_one_of_mem_lateralLinf2 hy
  by_cases hstay : φ + θ ≤ Real.pi / 4
  · have hcos_pt : 0 < Real.cos (φ + θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_le : |Real.sin (φ + θ)| ≤ Real.cos (φ + θ) :=
      abs_sin_le_cos_of_mem_Icc (by linarith [hθ.1]) hstay
    have hrot_norm : ‖rotLinf θ y‖ = Real.cos (φ + θ) / Real.cos φ := by
      rw [norm_linf2_eq, hrx0, hrx1, abs_div, abs_div, abs_of_pos hcos_φ, abs_of_pos hcos_pt,
        max_eq_left (div_le_div_of_nonneg_right hsin_le hcos_φ.le)]
    have hγ : gammaLinf θ y = Real.cos φ / Real.cos (φ + θ) := by
      rw [gammaLinf_def, hy_norm, hrot_norm, one_div, inv_div]
    have hstep0 : kmLinfStep θ (1 / 2) y 0 = 1 := by
      simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply, hy.1, hγ, hrx0]
      field_simp [hcos_φ.ne', hcos_pt.ne']
      ring
    have hone_le : (1 : ℝ) ≤ ‖kmLinfStep θ (1 / 2) y‖ := by
      rw [norm_linf2_eq, hstep0, abs_one]
      exact le_max_left _ _
    exact (linfBetaL_lt_one hθ).le.trans hone_le
  · have hcross : Real.pi / 4 < φ + θ := lt_of_not_ge hstay
    have hshift_lo : -(Real.pi / 4) < φ + θ - Real.pi / 2 := by linarith
    have hshift_hi : φ + θ - Real.pi / 2 < Real.pi / 4 := by linarith [hθ.2]
    have hsin_eq : Real.sin (φ + θ) = Real.cos (φ + θ - Real.pi / 2) :=
      (Real.cos_sub_pi_div_two (φ + θ)).symm
    have hcos_eq : Real.cos (φ + θ) = -Real.sin (φ + θ - Real.pi / 2) := by
      rw [Real.sin_sub_pi_div_two]
      ring
    have hsin_pt : 0 < Real.sin (φ + θ) := by
      rw [hsin_eq]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_le : |Real.cos (φ + θ)| ≤ Real.sin (φ + θ) := by
      rw [hcos_eq, abs_neg, hsin_eq]
      exact abs_sin_le_cos_of_mem_Icc hshift_lo.le hshift_hi.le
    have hrot_norm : ‖rotLinf θ y‖ = Real.sin (φ + θ) / Real.cos φ := by
      rw [norm_linf2_eq, hrx0, hrx1, abs_div, abs_div, abs_of_pos hcos_φ, abs_of_pos hsin_pt,
        max_eq_right (div_le_div_of_nonneg_right hcos_le hcos_φ.le)]
    have hγ : gammaLinf θ y = Real.cos φ / Real.sin (φ + θ) := by
      rw [gammaLinf_def, hy_norm, hrot_norm, one_div, inv_div]
    have hmid_lo : -(Real.pi / 2) < Real.pi / 4 - θ / 2 := by linarith [hθ.2, Real.pi_pos]
    have hmid_hi : Real.pi / 4 - θ / 2 < Real.pi / 2 := by linarith [hθ.1, Real.pi_pos]
    by_cases hcase : Real.pi / 4 - θ / 2 ≤ φ
    · have htan_le : Real.tan (Real.pi / 4 - θ / 2) ≤ Real.tan φ :=
        Real.strictMonoOn_tan.monotoneOn ⟨hmid_lo, hmid_hi⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcase
      have hcoord1 : kmLinfStep θ (1 / 2) y 1 = (Real.tan φ + 1) / 2 := by
        simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          rotLinfNormed_apply, hγ, hrx1]
        have hy1 : y 1 = Real.tan φ := by rw [hy_eq, mkLinf2_one]
        rw [hy1]
        field_simp [hcos_φ.ne', hsin_pt.ne']
        ring
      have hle1 : linfBetaL θ ≤ kmLinfStep θ (1 / 2) y 1 := by
        rw [linfBetaL_def, hcoord1]
        linarith
      calc linfBetaL θ ≤ |kmLinfStep θ (1 / 2) y 1| := hle1.trans (le_abs_self _)
        _ ≤ ‖kmLinfStep θ (1 / 2) y‖ := by
          rw [norm_linf2_eq]
          exact le_max_right _ _
    · have hother : Real.pi / 4 - θ / 2 ≤ Real.pi / 2 - (φ + θ) := by linarith
      have htan_le : Real.tan (Real.pi / 4 - θ / 2) ≤ Real.tan (Real.pi / 2 - (φ + θ)) :=
        Real.strictMonoOn_tan.monotoneOn ⟨hmid_lo, hmid_hi⟩
          ⟨by linarith [hθ.2, Real.pi_pos], by linarith [Real.pi_pos]⟩ hother
      have htan_eq : Real.cos (φ + θ) / Real.sin (φ + θ) = Real.tan (Real.pi / 2 - (φ + θ)) := by
        rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
      have hcoord0 : kmLinfStep θ (1 / 2) y 0 = (1 + Real.tan (Real.pi / 2 - (φ + θ))) / 2 := by
        simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          rotLinfNormed_apply, hy.1, hγ, hrx0]
        rw [← htan_eq]
        field_simp [hcos_φ.ne', hsin_pt.ne']
        ring
      have hle0 : linfBetaL θ ≤ kmLinfStep θ (1 / 2) y 0 := by
        rw [linfBetaL_def, hcoord0]
        linarith
      calc linfBetaL θ ≤ |kmLinfStep θ (1 / 2) y 0| := hle0.trans (le_abs_self _)
        _ ≤ ‖kmLinfStep θ (1 / 2) y‖ := by
          rw [norm_linf2_eq]
          exact le_max_left _ _

private lemma norm_iterate_rotQuarterLinf_rates (k : ℕ) (x : Linf2) :
    ‖(rotQuarterLinf : Linf2 → Linf2)^[k] x‖ = ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', norm_rotQuarterLinf, ih]

/-- Unconditional one-step $\ell_\infty$ lower bound for $\theta \in (0, \pi / 2)$ and step size
$\alpha = 1/2$: $\beta_l(\theta) \|x\|_\infty \le \|P_{1/2}(x)\|_\infty$ for every
$x \in \mathbb{R}^2$. -/
theorem linfBetaL_mul_norm_le_kmLinfStep {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (x : Linf2) :
    linfBetaL θ * ‖x‖ ≤ ‖kmLinfStep θ (1 / 2) x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : Linf2 := (‖x‖⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    obtain ⟨k, hk⟩ := exists_rotQuarterLinf_mem_lateralLinf2 hu
    have hlat : linfBetaL θ ≤ ‖kmLinfStep θ (1 / 2) u‖ := by
      have hcomm :
          ‖kmLinfStep θ (1 / 2) u‖ =
            ‖kmLinfStep θ (1 / 2) ((rotQuarterLinf : Linf2 → Linf2)^[k.1] u)‖ := by
        rw [← Function.iterate_one (kmLinfStep θ (1 / 2)), iterate_kmLinfStep_rotQuarterLinf,
          Function.iterate_one, norm_iterate_rotQuarterLinf_rates]
      rw [hcomm]
      exact linfBetaL_le_kmLinfStep_lateral hθ hk
    have hmul : x = ‖x‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
    calc linfBetaL θ * ‖x‖ = ‖x‖ * linfBetaL θ := mul_comm _ _
      _ ≤ ‖x‖ * ‖kmLinfStep θ (1 / 2) u‖ := mul_le_mul_of_nonneg_left hlat hxpos.le
      _ = ‖‖x‖ • kmLinfStep θ (1 / 2) u‖ := (norm_smul_of_nonneg hxpos.le _).symm
      _ = ‖kmLinfStep θ (1 / 2) (‖x‖ • u)‖ := by rw [kmLinfStep_smul_nonneg θ (1 / 2) hxpos.le]
      _ = ‖kmLinfStep θ (1 / 2) x‖ := by rw [← hmul]

/-- Iterated unconditional $\ell_\infty$ lower bound for $\theta \in (0, \pi / 2)$:
$\beta_l(\theta)^n \|x\|_\infty \le \|(P_{1/2})^n x\|_\infty$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}^2$. -/
theorem linfBetaL_pow_mul_norm_le_iterate {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (n : ℕ) (x : Linf2) :
    linfBetaL θ ^ n * ‖x‖ ≤ ‖(kmLinfStep θ (1 / 2))^[n] x‖ := by
  have hβ : 0 ≤ linfBetaL θ := (linfBetaL_pos hθ).le
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc linfBetaL θ * linfBetaL θ ^ m * ‖x‖
        = linfBetaL θ * (linfBetaL θ ^ m * ‖x‖) := mul_assoc _ _ _
      _ ≤ linfBetaL θ * ‖(kmLinfStep θ (1 / 2))^[m] x‖ := mul_le_mul_of_nonneg_left ih hβ
      _ ≤ ‖kmLinfStep θ (1 / 2) ((kmLinfStep θ (1 / 2))^[m] x)‖ :=
        linfBetaL_mul_norm_le_kmLinfStep hθ _

/-- Lower bound $\beta_l(\theta)^{T(\theta)} \le \beta_u(\theta)$ for every
$\theta \in (0, \pi / 2)$. -/
theorem linfBetaL_pow_le_linfBetaU {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    linfBetaL θ ^ pseudoPeriod θ ≤ linfBetaU θ := by
  have hy : mkLinf2 1 0 ∈ lateralLinf2 :=
    mem_lateralLinf2_iff.mpr ⟨mkLinf2_zero 1 0, by rw [mkLinf2_one, abs_zero]; norm_num⟩
  have hy_norm : ‖mkLinf2 1 0‖ = 1 := norm_eq_one_of_mem_lateralLinf2 hy
  have h1 := linfBetaL_pow_mul_norm_le_iterate hθ (pseudoPeriod θ) (mkLinf2 1 0)
  rw [hy_norm, mul_one] at h1
  exact h1.trans (le_linfBetaU_of_mem_lateralLinf2 hy)

/-- Strict positivity $0 < \beta_u(\theta)$ for every $\theta \in (0, \pi / 2)$. -/
theorem linfBetaU_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < linfBetaU θ :=
  lt_of_lt_of_le (pow_pos (linfBetaL_pos hθ) (pseudoPeriod θ)) (linfBetaL_pow_le_linfBetaU hθ)

/-- Conditional single-corner $T(\theta)$-step lower bound along any `kmLinfSeq θ (1 / 2) x₁`
orbit for $\theta \in (0, \pi / 2)$ and $i \ge 1$: if
$\|x_{i + T(\theta) - 1}\|_\infty = \|x_i\|_\infty$, then
$\beta_l(\theta) \|x_i\|_\infty \le \|x_{i + T(\theta)}\|_\infty$. -/
theorem norm_kmLinfSeq_add_pseudoPeriod_ge_of_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (x₁ : Linf2) {i : ℕ} (hi : 1 ≤ i)
    (heq :
      ‖kmLinfSeq θ (1 / 2) x₁ (i + pseudoPeriod θ - 1)‖ = ‖kmLinfSeq θ (1 / 2) x₁ i‖) :
    linfBetaL θ * ‖kmLinfSeq θ (1 / 2) x₁ i‖ ≤
      ‖kmLinfSeq θ (1 / 2) x₁ (i + pseudoPeriod θ)‖ := by
  have hT : 1 ≤ pseudoPeriod θ := pseudoPeriod_pos hθ.1
  have hsucc :
      kmLinfSeq θ (1 / 2) x₁ (i + pseudoPeriod θ) =
        kmLinfStep θ (1 / 2) (kmLinfSeq θ (1 / 2) x₁ (i + pseudoPeriod θ - 1)) := by
    have hp : 1 ≤ i + pseudoPeriod θ - 1 := by omega
    have hrec := kmLinfSeq_succ_of_pos θ (1 / 2) x₁ hp
    rwa [show i + pseudoPeriod θ - 1 + 1 = i + pseudoPeriod θ by omega] at hrec
  rw [← heq, hsucc]
  exact linfBetaL_mul_norm_le_kmLinfStep hθ _

end LowerBounds

end

end Papers.arxiv_2309_04867
