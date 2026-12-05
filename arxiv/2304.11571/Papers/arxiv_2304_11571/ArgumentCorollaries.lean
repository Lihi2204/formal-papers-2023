module

/- Source paper attribution (adapted work):
   Authors: Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Title: "Some m-Fold Symmetric Bi-Univalent Function Classes and Their Associated
   Taylor-Maclaurin Coefficient Bounds", arXiv:2304.11571 (v1, 2023-04-23),
   https://arxiv.org/abs/2304.11571v1.
   Copyright © 2023 Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0 §5).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adaptation does not imply endorsement by the original authors. -/

public import PaperLib.Analysis.Complex.BiUnivalent.MFold
public import Papers.arxiv_2304_11571.ArgumentClass
public import Papers.arxiv_2304_11571.Ruscheweyh

/-!
# Counterexamples, Non-Vacuity Witnesses, and Section 4 Specializations for $\mathcal{Q}_{\Sigma_m}$

This module complements `Papers.arxiv_2304_11571.ArgumentClass` for Srivastava, Sabir, Eker,
Wanas, Mohammed, Chorfi, and Baleanu, *Some $m$-Fold Symmetric Bi-Univalent Function Classes and
Their Associated Taylor-Maclaurin Coefficient Bounds* (`arXiv:2304.11571v1`), formalizing:

1. **Unit-disc counterexamples and quantified refutations for Theorem 1 and Corollary 5**:
   - `qResonantCounterexample` ($f(z) = z / (1 - z / 10)$ at $m = 1$, $\tau = -1 / 2$,
     $\lambda = \gamma = \delta = 0$, $\alpha = 1 / 2$) and the general resonant-denominator witness
     `exists_resonant_nontrivial_isInQBiUnivalent`, showing that `qDenom` can vanish on nontrivial
     members of $\mathcal{Q}_{\Sigma_m}$ with $a_{m+1} \ne 0$ and refuting the unguarded bound
     (`not_unguarded_bound_qResonantCounterexample`,
     `not_unguarded_one_bound_qResonantCounterexample`, `not_forall_unguarded_add_one_bound`,
     `not_forall_unguarded_one_two_bound`).
   - `qThirdCoeffCounterexample` ($f(z) = z (1 - \frac{19}{50} z^2)^{-1/2}$ at $m = 1$, $\tau = 1$,
     $\lambda = \gamma = \delta = 0$, $\alpha = 1 / 8$), refuting the unadjusted factor-$2$ leading
     numerator in `(2.4)` and Corollary 5 (`not_unadjusted_bound_qThirdCoeffCounterexample`,
     `not_unadjusted_one_three_bound_qThirdCoeffCounterexample`,
     `not_forall_unadjusted_two_mul_add_one_bound`, `not_forall_unadjusted_one_three_bound`).
2. **Intended-domain non-vacuity and proper-subclass separation**:
   - Nontrivial inhabitation `exists_nontrivial_isInQBiUnivalent` across all valid parameters,
     non-resonant joint inhabitation
     `exists_nontrivial_isInQBiUnivalent_of_re_nonneg_or_im_ne_zero_or_eq_one`,
     higher-symmetry ($m = 2$) witness `exists_nontrivial_isInQBiUnivalent_two_example`, and proper
     subclass witness `not_isInQBiUnivalent_mFoldBinomialFun_two_one` in
     $\Sigma_2 \setminus \mathcal{Q}_{\Sigma_2}(1, 1/2, 1/2, 1; 1/2)$.
3. **Section 4 specializations (Corollary 5, Remarks 1, 2, 7, and 8)**:
   - Reduced $1$-fold denominator `qDenomOne`, Corollary 5 bounds
     `norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one`,
     `norm_taylorCoeffZero_two_mul_sqrt_qDenomOne_le`, and
     `norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one`, all $8$ class-reduction equivalences
     (Remarks 1 and 7), and all $14$ specialized coefficient bounds (Remarks 2 and 8).

## Main declarations

- `Papers.arxiv_2304_11571.qResonantCounterexample`,
  `Papers.arxiv_2304_11571.isInQBiUnivalent_qResonantCounterexample`,
  `Papers.arxiv_2304_11571.qDenom_qResonantCounterexample_eq_zero`,
  `Papers.arxiv_2304_11571.not_unguarded_bound_qResonantCounterexample`,
  `Papers.arxiv_2304_11571.not_forall_unguarded_add_one_bound`,
  `Papers.arxiv_2304_11571.not_forall_unguarded_one_two_bound`.
- `Papers.arxiv_2304_11571.qThirdCoeffCounterexample`,
  `Papers.arxiv_2304_11571.isInQBiUnivalent_qThirdCoeffCounterexample`,
  `Papers.arxiv_2304_11571.not_unadjusted_bound_qThirdCoeffCounterexample`,
  `Papers.arxiv_2304_11571.not_forall_unadjusted_two_mul_add_one_bound`,
  `Papers.arxiv_2304_11571.not_forall_unadjusted_one_three_bound`.
- `Papers.arxiv_2304_11571.exists_resonant_nontrivial_isInQBiUnivalent`,
  `Papers.arxiv_2304_11571.exists_nontrivial_isInQBiUnivalent`,
  `Papers.arxiv_2304_11571.exists_nontrivial_isInQBiUnivalent_two_example`,
  `Papers.arxiv_2304_11571.not_isInQBiUnivalent_mFoldBinomialFun_two_one`, and
  `exists_nontrivial_isInQBiUnivalent_of_re_nonneg_or_im_ne_zero_or_eq_one`.
- `Papers.arxiv_2304_11571.qDenomOne`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_two_mul_sqrt_qDenomOne_le`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one`.

## Source correspondence

In `main.tex` (`arXiv:2304.11571v1`):

- Theorem 1 (`\label{th1}`, lines 281–309) counterexamples and
  non-vacuity: `qResonantCounterexample`, `qThirdCoeffCounterexample`,
  `exists_resonant_nontrivial_isInQBiUnivalent`, `exists_nontrivial_isInQBiUnivalent`,
  `not_forall_unguarded_add_one_bound`, `not_forall_unadjusted_two_mul_add_one_bound`.
- Remarks 1 and 7 (`\mathcal{Q}_{\Sigma_m}` class reductions, lines 653–666, 798–808):
  `isInQBiUnivalent_zero_iff`, `isInQBiUnivalent_zero_zero_iff`,
  `isInQBiUnivalent_one_zero_zero_iff`, `isInQBiUnivalent_one_one_zero_zero_iff`,
  `isInQBiUnivalent_one_iff`, `isInQBiUnivalent_one_zero_iff`,
  `isInQBiUnivalent_one_one_zero_zero_one_iff`,
  `isInQBiUnivalent_one_one_one_zero_zero_iff`.
- Remark 2 (lines 668–682): `norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_zero`,
  `norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_zero_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_zero_zero`,
  `norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_one_zero_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_one_zero_zero`,
  `norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_one_one_zero_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_one_one_zero_zero`.
- Corollary 5 (`\label{cor5}`, lines 810–824): `qDenomOne`,
  `norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one`,
  `norm_taylorCoeffZero_two_mul_sqrt_qDenomOne_le`,
  `norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one`.
- Remark 8 (lines 826–836): `norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one_zero`,
  `norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one_zero`,
  `norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one_one_zero_zero`,
  `norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one_one_zero_zero`,
  `norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one_one_one_zero_zero`,
  `norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one_one_one_zero_zero`.
-/

public section

namespace Papers.arxiv_2304_11571

open Complex PaperLib PaperLib.Complex Filter Metric Set Topology

/-! ### Unit-disc counterexamples and quantified refutations for Theorem 1 -/

section Counterexamples

/-- Möbius-geometric resonant counterexample $f(z) = z / (1 - z / 10)$ demonstrating that
`qDenom` can vanish on a nontrivial member of $\mathcal{Q}_{\Sigma_1}$ with `1 ≤ m`,
`τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam ≤ 1`, and `0 < α ≤ 1`. -/
noncomputable def qResonantCounterexample : ℂ → ℂ := biUnivalentGeom (1 / 10 : ℂ)

/-- Definitional formula for `qResonantCounterexample`. -/
theorem qResonantCounterexample_def :
    qResonantCounterexample = biUnivalentGeom (1 / 10 : ℂ) := by rfl

@[simp, grind =] theorem qResonantCounterexample_apply (z : ℂ) :
    qResonantCounterexample z = biUnivalentGeom (1 / 10 : ℂ) z := by rfl

private lemma sector_biUnivalentGeom_resonant {c : ℂ} (hc : ‖c‖ = 1 / 10) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    InOpenSector (1 / 2) (ruscheweyhLinearComb 1 (-1 / 2) 0 0 0 (biUnivalentGeom c) z) := by
  have hc1 : ‖c‖ ≤ 1 := by linarith
  have hf_symm : IsMFoldSymmetricAnalytic 1 (biUnivalentGeom c) :=
    isMFoldSymmetricAnalytic_one_iff.mpr (isSchlicht_biUnivalentGeom hc1).isNormalizedAnalytic
  have hcomb := ruscheweyhLinearComb_zero_zero_eqOn le_rfl (-1 / 2) 0
    hf_symm.isNormalizedAnalytic (fun _ hn ↦ hf_symm.taylorCoeffZero_eq_zero hn) hz
  dsimp only at hcomb
  have h1sub_gt : (9 / 10 : ℝ) < ‖1 - c * z‖ := by
    have hcz : ‖c * z‖ < 1 / 10 := by rw [norm_mul, hc]; linarith [mem_ball_zero_iff.mp hz]
    have htri := norm_sub_norm_le (1 : ℂ) (c * z); rw [norm_one] at htri; linarith
  have h1sub_ne : 1 - c * z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdslope : dslope (biUnivalentGeom c) 0 z = (1 - c * z)⁻¹ := by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hf_symm.isNormalizedAnalytic.deriv_zero, mul_zero, sub_zero,
        inv_one]
    · rw [hf_symm.isNormalizedAnalytic.dslope_eq_div hz0, biUnivalentGeom_apply, div_div,
        mul_comm, div_mul_eq_div_div, div_self hz0, one_div]
  have hdiff_eq : ruscheweyhLinearComb 1 (-1 / 2) 0 0 0 (biUnivalentGeom c) z - 1 =
      (-2 * c * z) / (1 - c * z) := by rw [hcomb, hdslope]; push_cast; field_simp [h1sub_ne]; ring
  refine inOpenSector_of_norm_sub_one_lt (by norm_num) ?_
  rw [show min (1 / 2 : ℝ) 1 * Real.pi / 2 = Real.pi / 4 by rw [min_eq_left (by norm_num)]; ring,
    Real.sin_pi_div_four, hdiff_eq, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hc]
  have hlt_29 : 2 * (1 / 10) * ‖z‖ / ‖1 - c * z‖ < 2 / 9 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  refine hlt_29.trans (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_)
  rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- `qResonantCounterexample` belongs to
`IsInQBiUnivalent 1 (-1 / 2) 0 0 0 (1 / 2)`. -/
theorem isInQBiUnivalent_qResonantCounterexample :
    IsInQBiUnivalent 1 (-1 / 2) 0 0 0 (1 / 2) qResonantCounterexample := by
  rw [qResonantCounterexample_def]
  have hc : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
  have hnc : ‖-(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
  exact isInQBiUnivalent_iff_exists_inverse.mpr ⟨isMFoldSymmetricAnalytic_one_iff.mpr
    (isSchlicht_biUnivalentGeom (by linarith)).isNormalizedAnalytic,
    fun _ hz ↦ sector_biUnivalentGeom_resonant hc hz, biUnivalentGeom (-(1 / 10 : ℂ)),
    isBiUnivalentInverse_biUnivalentGeom (by linarith),
    fun _ hw ↦ sector_biUnivalentGeom_resonant hnc hw⟩

/-- At `m = 1, τ = -1 / 2, lam = 0, gam = 0, δ = 0, α = 1 / 2`, `qDenom` vanishes. -/
theorem qDenom_qResonantCounterexample_eq_zero : qDenom 1 (-1 / 2) 0 0 0 (1 / 2) = 0 := by
  rw [qDenom_apply, phiOne_one, phiTwo_one]; push_cast; ring

/-- The second Taylor coefficient of `qResonantCounterexample` equals `1 / 10`. -/
theorem taylorCoeffZero_qResonantCounterexample_two :
    taylorCoeffZero qResonantCounterexample 2 = 1 / 10 := by
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | k + 1 => (1 / 10 : ℂ) ^ k
  have hc10 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (qResonantCounterexample z) := fun z hz ↦ by
    have hcz : ‖(1 / 10 : ℂ) * z‖ < 1 := by
      rw [norm_mul, hc10]; linarith [mem_ball_zero_iff.mp hz]
    have hg : HasSum (fun k : ℕ ↦ (1 / 10 : ℂ) ^ k * z ^ (k + 1))
        (z * (1 - (1 / 10 : ℂ) * z)⁻¹) :=
      ((hasSum_geometric_of_norm_lt_one hcz).mul_left z).congr_fun fun _ ↦ by
        rw [mul_pow, pow_succ]; ring
    rw [qResonantCounterexample_apply, biUnivalentGeom_apply, div_eq_mul_inv]
    exact (hasSum_nat_add_iff' (f := fun n ↦ a n * z ^ n) 1).mp (by simpa [a] using hg)
  simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 2

/-- Without `qDenom ≠ 0`, the unguarded inequality for `‖taylorCoeffZero f (m + 1)‖` fails on
`qResonantCounterexample`. -/
theorem not_unguarded_bound_qResonantCounterexample :
    ¬ (‖taylorCoeffZero qResonantCounterexample 2‖ ≤
        2 * Real.sqrt 2 * ‖(-1 / 2 : ℂ)‖ * (1 / 2 : ℝ) /
          Real.sqrt (((0 + 1 : ℕ) : ℝ) * ‖qDenom 1 (-1 / 2) 0 0 0 (1 / 2)‖)) := by
  rw [qDenom_qResonantCounterexample_eq_zero, taylorCoeffZero_qResonantCounterexample_two,
    norm_zero, mul_zero, Real.sqrt_zero, div_zero]; norm_num

/-- Quantified refutation of the unguarded $(m + 1)$-th coefficient bound under all standing
hypotheses of Section 2 (`1 ≤ m`, `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam ≤ 1`, `0 < α ≤ 1`). -/
theorem not_forall_unguarded_add_one_bound :
    ¬ (∀ (m : ℕ) (_ : 1 ≤ m) (τ : ℂ) (_ : τ ≠ 0) (lam gam : ℝ) (_ : 0 ≤ lam) (_ : 0 ≤ gam)
        (_ : gam ≤ 1) (δ : ℕ) (α : ℝ) (_ : 0 < α) (_ : α ≤ 1) (f : ℂ → ℂ)
        (_ : IsInQBiUnivalent m τ lam gam δ α f),
      ‖taylorCoeffZero f (m + 1)‖ ≤
        2 * Real.sqrt 2 * ‖τ‖ * α / Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenom m τ lam gam δ α‖)) :=
  fun h ↦ not_unguarded_bound_qResonantCounterexample
    (h 1 le_rfl (-1 / 2) (by norm_num) 0 0 le_rfl le_rfl zero_le_one 0 (1 / 2) (by norm_num)
      (by norm_num) qResonantCounterexample isInQBiUnivalent_qResonantCounterexample)

/-- Odd $2$-fold binomial function $f(z) = z (1 - \frac{19}{50} z^2)^{-1/2}$ refuting the
unadjusted factor $2$ (in place of $4$) in the first term of the $(2m + 1)$-th coefficient
bound. -/
noncomputable def qThirdCoeffCounterexample : ℂ → ℂ := mFoldBinomialFun 2 (19 / 50 : ℂ)

/-- Definitional formula for `qThirdCoeffCounterexample`. -/
theorem qThirdCoeffCounterexample_def :
    qThirdCoeffCounterexample = mFoldBinomialFun 2 (19 / 50 : ℂ) := by rfl

@[simp, grind =] theorem qThirdCoeffCounterexample_apply (z : ℂ) :
    qThirdCoeffCounterexample z = mFoldBinomialFun 2 (19 / 50 : ℂ) z := by rfl

private lemma sector_mFoldBinomialFun_two_counterexample {c : ℂ} (hc : ‖c‖ = 19 / 50) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    InOpenSector (1 / 8) (ruscheweyhLinearComb 1 1 0 0 0 (mFoldBinomialFun 2 c) z) := by
  have hc1 : ‖c‖ ≤ 1 := by linarith
  have hf_norm := (isMFoldSymmetricSchlicht_mFoldBinomialFun (by omega : 1 ≤ 2)
    hc1).isSchlicht.isNormalizedAnalytic
  have hf_symm1 : IsMFoldSymmetricAnalytic 1 (mFoldBinomialFun 2 c) :=
    isMFoldSymmetricAnalytic_one_iff.mpr hf_norm
  have hcomb := ruscheweyhLinearComb_zero_zero_eqOn le_rfl 1 0 hf_norm
    (fun _ hn ↦ hf_symm1.taylorCoeffZero_eq_zero hn) hz
  dsimp only at hcomb; let u : ℂ := 1 - c * z ^ 2
  have hu_sec : InOpenSector (1 / 4) u := by
    refine inOpenSector_of_norm_sub_one_lt (by norm_num) ?_
    rw [show min (1 / 4 : ℝ) 1 * Real.pi / 2 = Real.pi / 8 by rw [min_eq_left (by norm_num)]; ring,
      Real.sin_pi_div_eight]
    have hnorm_u : ‖u - 1‖ < 19 / 50 := by
      dsimp only [u]; rw [sub_sub_cancel_left, norm_neg, norm_mul, hc, norm_pow]
      linarith [pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega : 2 ≠ 0)]
    have hsqrt2_lt : Real.sqrt 2 < 889 / 625 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
    have hlt_sqrt : (19 / 25 : ℝ) < Real.sqrt (2 - Real.sqrt 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 25)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  have hdslope : dslope (mFoldBinomialFun 2 c) 0 z = u ^ (-(1 / 2 : ℂ)) := by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hf_norm.deriv_zero]; dsimp only [u]; simp
    · rw [hf_norm.dslope_eq_div hz0, mFoldBinomialFun_apply, mul_div_cancel_left₀ _ hz0]
      dsimp only [u]; norm_num
  have hval : ruscheweyhLinearComb 1 1 0 0 0 (mFoldBinomialFun 2 c) z = u ^ ((-1 / 2 : ℝ) : ℂ) := by
    rw [hcomb, hdslope]; push_cast; ring_nf
  rw [hval, inOpenSector_iff]
  refine ⟨by rw [Complex.cpow_def_of_ne_zero hu_sec.ne_zero]; exact Complex.exp_ne_zero _, ?_⟩
  rw [arg_cpow_of_re_pos (by norm_num) (hu_sec.re_pos (by norm_num)), abs_mul,
    show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  linarith [hu_sec.abs_arg_lt]

/-- `qThirdCoeffCounterexample` belongs to
`IsInQBiUnivalent 1 1 0 0 0 (1 / 8)`. -/
theorem isInQBiUnivalent_qThirdCoeffCounterexample :
    IsInQBiUnivalent 1 1 0 0 0 (1 / 8) qThirdCoeffCounterexample := by
  rw [qThirdCoeffCounterexample_def]
  have hc : ‖(19 / 50 : ℂ)‖ = 19 / 50 := by norm_num
  have hnc : ‖-(19 / 50 : ℂ)‖ = 19 / 50 := by norm_num
  exact isInQBiUnivalent_iff_exists_inverse.mpr ⟨isMFoldSymmetricAnalytic_one_iff.mpr
    (isMFoldSymmetricSchlicht_mFoldBinomialFun (by omega : 1 ≤ 2)
      (by linarith)).isSchlicht.isNormalizedAnalytic,
    fun _ hz ↦ sector_mFoldBinomialFun_two_counterexample hc hz,
    mFoldBinomialFun 2 (-(19 / 50 : ℂ)),
    isBiUnivalentInverse_mFoldBinomialFun (by omega : 1 ≤ 2) (by linarith),
    fun _ hw ↦ sector_mFoldBinomialFun_two_counterexample hnc hw⟩

/-- The third Taylor coefficient of `qThirdCoeffCounterexample` equals `19 / 100`. -/
theorem taylorCoeffZero_qThirdCoeffCounterexample_three :
    taylorCoeffZero qThirdCoeffCounterexample 3 = 19 / 100 := by
  rw [qThirdCoeffCounterexample_def, show (3 : ℕ) = 2 + 1 from rfl,
    taylorCoeffZero_mFoldBinomialFun_add_one (by omega : 1 ≤ 2) (by norm_num)]; norm_num

/-- At `m = 1, τ = 1, lam = 0, gam = 0, δ = 0, α = 1 / 8`, replacing the factor `4` by `2` in the
first numerator of `norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent` fails on
`qThirdCoeffCounterexample`. -/
theorem not_unadjusted_bound_qThirdCoeffCounterexample :
    ¬ (‖taylorCoeffZero qThirdCoeffCounterexample 3‖ ≤
        2 * ‖(1 : ℂ)‖ * (1 / 8 : ℝ) /
            (((0 + 1 : ℕ) : ℝ) * ((0 + 2 : ℕ) : ℝ) * phiOne 0 0 1) +
          2 * ‖(1 : ℂ)‖ ^ 2 * (1 / 8 : ℝ) ^ 2 * ((1 + 1 : ℕ) : ℝ) /
            (((0 + 1 : ℕ) : ℝ) ^ 2 * phiTwo 0 0 1)) := by
  rw [taylorCoeffZero_qThirdCoeffCounterexample_three, phiOne_one, phiTwo_one]; norm_num

/-- Quantified refutation of the unadjusted $(2m + 1)$-th coefficient bound (with leading numerator
`2 * ‖τ‖ * α` instead of `4 * ‖τ‖ * α`) under all standing hypotheses of Section 2
(`1 ≤ m`, `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam ≤ 1`, `0 < α ≤ 1`). -/
theorem not_forall_unadjusted_two_mul_add_one_bound :
    ¬ (∀ (m : ℕ) (_ : 1 ≤ m) (τ : ℂ) (_ : τ ≠ 0) (lam gam : ℝ) (_ : 0 ≤ lam) (_ : 0 ≤ gam)
        (_ : gam ≤ 1) (δ : ℕ) (α : ℝ) (_ : 0 < α) (_ : α ≤ 1) (f : ℂ → ℂ)
        (_ : IsInQBiUnivalent m τ lam gam δ α f),
      ‖taylorCoeffZero f (2 * m + 1)‖ ≤
        2 * ‖τ‖ * α / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * phiOne lam gam m) +
          2 * ‖τ‖ ^ 2 * α ^ 2 * ((m + 1 : ℕ) : ℝ) /
            (((δ + 1 : ℕ) : ℝ) ^ 2 * phiTwo lam gam m)) :=
  fun h ↦ not_unadjusted_bound_qThirdCoeffCounterexample
    (h 1 le_rfl 1 one_ne_zero 0 0 le_rfl le_rfl zero_le_one 0 (1 / 8) (by norm_num) (by norm_num)
      qThirdCoeffCounterexample isInQBiUnivalent_qThirdCoeffCounterexample)

end Counterexamples

/-! ### Intended-domain non-vacuity and proper-subclass separation -/

section NonVacuity

/-- **Nontrivial inhabitation of $\mathcal{Q}_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \alpha)$**:
for every `1 ≤ m`, `τ ≠ 0`, `lam gam : ℝ`, `δ : ℕ`, and `0 < α`, there exists
`f ∈ IsInQBiUnivalent m τ lam gam δ α` with `taylorCoeffZero f (m + 1) ≠ 0` and
`taylorCoeffZero f (2 * m + 1) ≠ 0`. -/
theorem exists_nontrivial_isInQBiUnivalent {m : ℕ} (hm : 1 ≤ m) {τ : ℂ} (hτ : τ ≠ 0)
    (lam gam : ℝ) (δ : ℕ) {α : ℝ} (hα0 : 0 < α) :
    ∃ f : ℂ → ℂ, IsInQBiUnivalent m τ lam gam δ α f ∧
      taylorCoeffZero f (m + 1) ≠ 0 ∧ taylorCoeffZero f (2 * m + 1) ≠ 0 := by
  let ε : ℝ := Real.sin (min α 1 * Real.pi / 2)
  have hε : 0 < ε := Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos (lt_min hα0 zero_lt_one) Real.pi_pos) two_pos) (by
      have := mul_le_mul_of_nonneg_right (min_le_right α 1) Real.pi_pos.le; linarith [Real.pi_pos])
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt1⟩, hr₀_spec⟩ :=
    exists_norm_ruscheweyhLinearComb_sub_one_lt hm hτ lam gam δ hε
  let c : ℂ := (r₀ : ℂ)
  have hc_norm : ‖c‖ = r₀ := by
    dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
  have hc_le : ‖c‖ ≤ 1 := hc_norm.trans_le hr₀_lt1.le
  have hnc_le : ‖-c‖ ≤ 1 := by rwa [norm_neg]
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℂ → ℂ := mFoldBinomialFun m c; let g : ℂ → ℂ := mFoldBinomialFun m (-c)
  have hf_sch := isMFoldSymmetricSchlicht_mFoldBinomialFun hm hc_le
  have hg_sch := isMFoldSymmetricSchlicht_mFoldBinomialFun hm hnc_le
  refine ⟨f, isInQBiUnivalent_iff_exists_inverse.mpr ⟨hf_sch.isMFoldSymmetricAnalytic,
    fun z hz ↦ inOpenSector_of_norm_sub_one_lt hα0
      (hr₀_spec r₀ ⟨hr₀_pos.le, le_rfl⟩ f hf_sch.isSchlicht.isNormalizedAnalytic
        (fun k _ ↦ by simpa [f, hc_norm] using norm_taylorCoeffZero_mFoldBinomialFun_le hm hc_le k)
        z hz), g, isBiUnivalentInverse_mFoldBinomialFun hm hc_le,
    fun w hw ↦ inOpenSector_of_norm_sub_one_lt hα0
      (hr₀_spec r₀ ⟨hr₀_pos.le, le_rfl⟩ g hg_sch.isSchlicht.isNormalizedAnalytic (fun k _ ↦ by
        simpa [g, norm_neg, hc_norm] using norm_taylorCoeffZero_mFoldBinomialFun_le hm hnc_le k)
        w hw)⟩, ?_, ?_⟩
  · dsimp only [f]; rw [taylorCoeffZero_mFoldBinomialFun_add_one hm hc_le]
    exact div_ne_zero hc_ne hm_ne
  · dsimp only [f]; rw [taylorCoeffZero_mFoldBinomialFun_two_mul_add_one hm hc_le]
    exact div_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (pow_ne_zero 2 hc_ne))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm_ne))

/-- General resonant-denominator witness: for every `1 ≤ m`, `0 ≤ lam`, `0 ≤ gam`, `δ : ℕ`,
and `0 < α < 1`, there exists a nonzero negative real parameter `τ` making
`qDenom m τ lam gam δ α` vanish while `IsInQBiUnivalent m τ lam gam δ α` still contains
nontrivial functions with nonvanishing `(m + 1)`-th and `(2 * m + 1)`-th Taylor coefficients. -/
theorem exists_resonant_nontrivial_isInQBiUnivalent {m : ℕ} (hm : 1 ≤ m) {lam gam : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (δ : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ τ : ℂ, τ ≠ 0 ∧ qDenom m τ lam gam δ α = 0 ∧
      ∃ f : ℂ → ℂ, IsInQBiUnivalent m τ lam gam δ α f ∧
        taylorCoeffZero f (m + 1) ≠ 0 ∧ taylorCoeffZero f (2 * m + 1) ≠ 0 := by
  have hphi1 : 0 < phiOne lam gam m := phiOne_pos hlam hgam m
  have hphi2 : 0 < phiTwo lam gam m := phiTwo_pos hlam hgam m
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let denR : ℝ := α * ((δ + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * phiOne lam gam m
  let numR : ℝ := 2 * (1 - α) * ((δ + 1 : ℕ) : ℝ) * phiTwo lam gam m
  have hdenR_pos : 0 < denR := by dsimp only [denR]; positivity
  have hnumR_pos : 0 < numR := by dsimp only [numR]; positivity
  let t₀ : ℝ := -(numR / denR)
  have ht₀_ne : t₀ ≠ 0 := neg_ne_zero.mpr (div_pos hnumR_pos hdenR_pos).ne'
  let τ : ℂ := (t₀ : ℂ)
  have hτ : τ ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_ne
  have hdenC_ne : (denR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenR_pos.ne'
  have hq0 : qDenom m τ lam gam δ α = 0 := by
    rw [qDenom_apply]
    have h1 : τ * (α : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) =
        (t₀ : ℂ) * (denR : ℂ) := by
      dsimp only [τ, denR]; push_cast; ring
    have h2 : 2 * ((1 - α : ℝ) : ℂ) * ((δ + 1 : ℕ) : ℂ) * (phiTwo lam gam m : ℂ) =
        (numR : ℂ) := by
      dsimp only [numR]; push_cast; ring
    rw [h1, h2]
    dsimp only [t₀]; push_cast; field_simp [hdenC_ne]; ring
  obtain ⟨f, hf, ha1, ha2⟩ := exists_nontrivial_isInQBiUnivalent hm hτ lam gam δ hα0
  exact ⟨τ, hτ, hq0, f, hf, ha1, ha2⟩

/-- Joint non-vacuity witness across the non-resonant parameter regime
`0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1`, simultaneously witnessing `IsInQBiUnivalent m τ lam gam δ α f`,
`qDenom m τ lam gam δ α ≠ 0`, `taylorCoeffZero f (m + 1) ≠ 0`, and
`taylorCoeffZero f (2 * m + 1) ≠ 0`. -/
theorem exists_nontrivial_isInQBiUnivalent_of_re_nonneg_or_im_ne_zero_or_eq_one {m : ℕ}
    (hm : 1 ≤ m) {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam)
    (δ : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h : 0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1) :
    ∃ f : ℂ → ℂ, IsInQBiUnivalent m τ lam gam δ α f ∧ qDenom m τ lam gam δ α ≠ 0 ∧
      taylorCoeffZero f (m + 1) ≠ 0 ∧ taylorCoeffZero f (2 * m + 1) ≠ 0 := by
  obtain ⟨f, hf, ha1, ha2⟩ := exists_nontrivial_isInQBiUnivalent hm hτ lam gam δ hα0
  exact ⟨f, hf, qDenom_ne_zero_of_re_nonneg_or_im_ne_zero_or_eq_one hτ hlam hgam hα0 hα1 h,
    ha1, ha2⟩

/-- Explicit higher-symmetry ($m = 2$, $\delta = 1$, $\lambda = 1 / 2$, $\gamma = 1 / 2$,
$\tau = 1$, $\alpha = 1 / 2$) joint non-vacuity witness with nonzero $a_3$ and $a_5$. -/
theorem exists_nontrivial_isInQBiUnivalent_two_example :
    ∃ f : ℂ → ℂ, IsInQBiUnivalent 2 1 (1 / 2) (1 / 2) 1 (1 / 2) f ∧
      qDenom 2 1 (1 / 2) (1 / 2) 1 (1 / 2) ≠ 0 ∧
      taylorCoeffZero f 3 ≠ 0 ∧ taylorCoeffZero f 5 ≠ 0 :=
  exists_nontrivial_isInQBiUnivalent_of_re_nonneg_or_im_ne_zero_or_eq_one (m := 2) (by omega)
    one_ne_zero (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num) (Or.inl (by simp))

/-- Proper-subclass witness in $\Sigma_2 \setminus \mathcal{Q}_{\Sigma_2}(1, 1/2, 1/2, 1; 1/2)$:
`mFoldBinomialFun 2 1` is $2$-fold symmetric bi-univalent, yet violates the third-coefficient bound
of `IsInQBiUnivalent 2 1 (1 / 2) (1 / 2) 1 (1 / 2)`. -/
theorem not_isInQBiUnivalent_mFoldBinomialFun_two_one :
    IsMFoldBiUnivalent 2 (mFoldBinomialFun 2 1) ∧
      ¬ IsInQBiUnivalent 2 1 (1 / 2) (1 / 2) 1 (1 / 2) (mFoldBinomialFun 2 1) := by
  have hm : 1 ≤ 2 := by decide
  have hc : ‖(1 : ℂ)‖ ≤ 1 := by simp
  refine ⟨isMFoldBiUnivalent_mFoldBinomialFun hm hc, fun hf ↦ ?_⟩
  have hle := norm_taylorCoeffZero_add_one_le_unconditional_of_isInQBiUnivalent one_ne_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf
  rw [sqrt_phiTwo (by norm_num) (by norm_num) 2, psiOne_apply] at hle
  have ha3 : ‖taylorCoeffZero (mFoldBinomialFun 2 1) 3‖ = 1 / 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, taylorCoeffZero_mFoldBinomialFun_add_one hm hc]; norm_num
  rw [show 2 + 1 = 3 from rfl, ha3, norm_one] at hle; norm_num at hle

end NonVacuity

/-! ### Section 4 specializations ($m = 1$ and reduced parameter families) -/

section SectionFourSpecializations

/-- The reduced $1$-fold ($m = 1$) denominator expression
$\tau \alpha (\delta + 2)(1 + 2(\lambda + \gamma + 5\lambda\gamma))
+ (1 - \alpha)(\delta + 1)(1 + \lambda + \gamma + 5\lambda\gamma)^2$. -/
def qDenomOne (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) : ℂ :=
  τ * (α : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((1 + 2 * (lam + gam + 5 * lam * gam) : ℝ) : ℂ) +
    ((1 - α : ℝ) : ℂ) * ((δ + 1 : ℕ) : ℂ) * (((1 + lam + gam + 5 * lam * gam) ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `qDenomOne`. -/
theorem qDenomOne_def (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) :
    qDenomOne τ lam gam δ α =
      τ * (α : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((1 + 2 * (lam + gam + 5 * lam * gam) : ℝ) : ℂ) +
        ((1 - α : ℝ) : ℂ) * ((δ + 1 : ℕ) : ℂ) *
          (((1 + lam + gam + 5 * lam * gam) ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem qDenomOne_apply (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) :
    qDenomOne τ lam gam δ α =
      τ * (α : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((1 + 2 * (lam + gam + 5 * lam * gam) : ℝ) : ℂ) +
        ((1 - α : ℝ) : ℂ) * ((δ + 1 : ℕ) : ℂ) *
          (((1 + lam + gam + 5 * lam * gam) ^ 2 : ℝ) : ℂ) := by rfl

/-- At `m = 1`, `qDenom 1 τ lam gam δ α` equals `2 * qDenomOne τ lam gam δ α`. -/
theorem qDenom_one_eq_two_mul_qDenomOne (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) :
    qDenom 1 τ lam gam δ α = 2 * qDenomOne τ lam gam δ α := by
  rw [qDenom_apply, qDenomOne_apply, phiOne_one, phiTwo_one]; push_cast; ring

/-- Non-vanishing of `qDenomOne` when `0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1`. -/
theorem qDenomOne_ne_zero_of_re_nonneg_or_im_ne_zero_or_eq_one {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h : 0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1) :
    qDenomOne τ lam gam δ α ≠ 0 := fun h0 ↦
  qDenom_ne_zero_of_re_nonneg_or_im_ne_zero_or_eq_one (m := 1) (δ := δ) hτ hlam hgam hα0 hα1 h
    (by rw [qDenom_one_eq_two_mul_qDenomOne, h0, mul_zero])

/-- **Bound on `‖taylorCoeffZero f 2‖` for $1$-fold functions
`f ∈ IsInQBiUnivalent 1 τ lam gam δ α`** under `qDenomOne τ lam gam δ α ≠ 0`. -/
theorem norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hDenom : qDenomOne τ lam gam δ α ≠ 0) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent 1 τ lam gam δ α f) :
    ‖taylorCoeffZero f 2‖ ≤
      2 * ‖τ‖ * α / Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenomOne τ lam gam δ α‖) := by
  have hDenom2 : qDenom 1 τ lam gam δ α ≠ 0 := by
    rw [qDenom_one_eq_two_mul_qDenomOne]; exact mul_ne_zero two_ne_zero hDenom
  have h := norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent hτ hα0 hα1 hDenom2 hf
  rw [qDenom_one_eq_two_mul_qDenomOne, norm_mul, Complex.norm_ofNat,
    show ((δ + 1 : ℕ) : ℝ) * (2 * ‖qDenomOne τ lam gam δ α‖) =
      2 * (((δ + 1 : ℕ) : ℝ) * ‖qDenomOne τ lam gam δ α‖) by ring,
    Real.sqrt_mul zero_le_two] at h
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rwa [show 2 * Real.sqrt 2 * ‖τ‖ * α = Real.sqrt 2 * (2 * ‖τ‖ * α) by ring,
    mul_div_mul_left _ _ hs2] at h

/-- Cleared-denominator form of the $1$-fold second-coefficient bound for
`f ∈ IsInQBiUnivalent 1 τ lam gam δ α`, valid unconditionally including when `qDenomOne = 0`. -/
theorem norm_taylorCoeffZero_two_mul_sqrt_qDenomOne_le {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ}
    {δ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent 1 τ lam gam δ α f) :
    ‖taylorCoeffZero f 2‖ * Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenomOne τ lam gam δ α‖) ≤
      2 * ‖τ‖ * α := by
  by_cases hDenom : qDenomOne τ lam gam δ α = 0
  · rw [hDenom, norm_zero, mul_zero, Real.sqrt_zero, mul_zero]
    positivity
  · have hpos : 0 < Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenomOne τ lam gam δ α‖) :=
      Real.sqrt_pos.mpr (mul_pos (by positivity) (norm_pos_iff.mpr hDenom))
    exact (le_div_iff₀ hpos).mp
      (norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one hτ hα0 hα1 hDenom hf)

/-- Without `qDenomOne ≠ 0`, the unguarded $1$-fold bound on `‖taylorCoeffZero f 2‖` fails on
`qResonantCounterexample`. -/
theorem not_unguarded_one_bound_qResonantCounterexample :
    ¬ (‖taylorCoeffZero qResonantCounterexample 2‖ ≤
        2 * ‖(-1 / 2 : ℂ)‖ * (1 / 2 : ℝ) /
          Real.sqrt (((0 + 1 : ℕ) : ℝ) * ‖qDenomOne (-1 / 2) 0 0 0 (1 / 2)‖)) := by
  have h0 : qDenomOne (-1 / 2) 0 0 0 (1 / 2) = 0 := by rw [qDenomOne_apply]; push_cast; ring
  rw [h0, taylorCoeffZero_qResonantCounterexample_two, norm_zero, mul_zero, Real.sqrt_zero,
    div_zero]; norm_num

/-- Quantified refutation of the unguarded Corollary 5 second-coefficient bound under all standing
hypotheses (`τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam ≤ 1`, `0 < α ≤ 1`). -/
theorem not_forall_unguarded_one_two_bound :
    ¬ (∀ (τ : ℂ) (_ : τ ≠ 0) (lam gam : ℝ) (_ : 0 ≤ lam) (_ : 0 ≤ gam) (_ : gam ≤ 1)
        (δ : ℕ) (α : ℝ) (_ : 0 < α) (_ : α ≤ 1) (f : ℂ → ℂ)
        (_ : IsInQBiUnivalent 1 τ lam gam δ α f),
      ‖taylorCoeffZero f 2‖ ≤
        2 * ‖τ‖ * α / Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenomOne τ lam gam δ α‖)) :=
  fun h ↦ not_unguarded_one_bound_qResonantCounterexample
    (h (-1 / 2) (by norm_num) 0 0 le_rfl le_rfl zero_le_one 0 (1 / 2) (by norm_num) (by norm_num)
      qResonantCounterexample isInQBiUnivalent_qResonantCounterexample)

/-- **Bound on `‖taylorCoeffZero f 3‖` for $1$-fold functions
`f ∈ IsInQBiUnivalent 1 τ lam gam δ α`**. -/
theorem norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent 1 τ lam gam δ α f) :
    ‖taylorCoeffZero f 3‖ ≤
      4 * ‖τ‖ * α /
          (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * (1 + 2 * (lam + gam + 5 * lam * gam))) +
        4 * ‖τ‖ ^ 2 * α ^ 2 /
          (((δ + 1 : ℕ) : ℝ) ^ 2 * (1 + lam + gam + 5 * lam * gam) ^ 2) := by
  have h := norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent hτ hlam hgam hα0 hα1 hf
  rw [show 2 * 1 + 1 = 3 from rfl, phiOne_one, phiTwo_one] at h
  exact h.trans_eq (by push_cast; ring)

/-- Without the factor-$4$ correction in the first numerator, the unadjusted $1$-fold bound on
`‖taylorCoeffZero f 3‖` fails on `qThirdCoeffCounterexample`. -/
theorem not_unadjusted_one_three_bound_qThirdCoeffCounterexample :
    ¬ (‖taylorCoeffZero qThirdCoeffCounterexample 3‖ ≤
        2 * ‖(1 : ℂ)‖ * (1 / 8 : ℝ) /
            (((0 + 1 : ℕ) : ℝ) * ((0 + 2 : ℕ) : ℝ) * (1 + 2 * (0 + 0 + 5 * 0 * 0))) +
          4 * ‖(1 : ℂ)‖ ^ 2 * (1 / 8 : ℝ) ^ 2 /
            (((0 + 1 : ℕ) : ℝ) ^ 2 * (1 + 0 + 0 + 5 * 0 * 0) ^ 2)) := by
  rw [taylorCoeffZero_qThirdCoeffCounterexample_three]; norm_num

/-- Quantified refutation of the unadjusted Corollary 5 third-coefficient bound (with leading
numerator `2 * ‖τ‖ * α` instead of `4 * ‖τ‖ * α`) under all standing hypotheses
(`τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam ≤ 1`, `0 < α ≤ 1`). -/
theorem not_forall_unadjusted_one_three_bound :
    ¬ (∀ (τ : ℂ) (_ : τ ≠ 0) (lam gam : ℝ) (_ : 0 ≤ lam) (_ : 0 ≤ gam) (_ : gam ≤ 1)
        (δ : ℕ) (α : ℝ) (_ : 0 < α) (_ : α ≤ 1) (f : ℂ → ℂ)
        (_ : IsInQBiUnivalent 1 τ lam gam δ α f),
      ‖taylorCoeffZero f 3‖ ≤
        2 * ‖τ‖ * α /
            (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * (1 + 2 * (lam + gam + 5 * lam * gam))) +
          4 * ‖τ‖ ^ 2 * α ^ 2 /
            (((δ + 1 : ℕ) : ℝ) ^ 2 * (1 + lam + gam + 5 * lam * gam) ^ 2)) :=
  fun h ↦ not_unadjusted_one_three_bound_qThirdCoeffCounterexample
    (h 1 one_ne_zero 0 0 le_rfl le_rfl zero_le_one 0 (1 / 8) (by norm_num) (by norm_num)
      qThirdCoeffCounterexample isInQBiUnivalent_qThirdCoeffCounterexample)

private lemma isInQBiUnivalent_congr_eqOn {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    {f : ℂ → ℂ} (F : (ℂ → ℂ) → ℂ → ℂ)
    (hF : ∀ g : ℂ → ℂ, IsMFoldSymmetricAnalytic m g →
      EqOn (ruscheweyhLinearComb m τ lam gam δ g) (F g) (ball 0 1)) :
    IsInQBiUnivalent m τ lam gam δ α f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (F f z)) ∧
      (∀ w ∈ ball (0 : ℂ) 1, InOpenSector α (F (biUnivalentInv f) w)) := by
  rw [isInQBiUnivalent_iff]
  refine and_congr_right fun hf ↦ and_congr ?_ ?_
  · refine ⟨fun h z hz ↦ hF f hf.isMFoldSymmetricAnalytic hz ▸ h z hz,
      fun h z hz ↦ (hF f hf.isMFoldSymmetricAnalytic hz).symm ▸ h z hz⟩
  · refine ⟨fun h w hw ↦ hF (biUnivalentInv f) hf.biUnivalentInv.isMFoldSymmetricAnalytic hw ▸
        h w hw,
      fun h w hw ↦ (hF (biUnivalentInv f) hf.biUnivalentInv.isMFoldSymmetricAnalytic hw).symm ▸
        h w hw⟩

/-- At `δ = 0`, `IsInQBiUnivalent m τ lam gam 0 α f` reduces to the second-order
differential sector condition for `f` and `biUnivalentInv f`. -/
theorem isInQBiUnivalent_zero_iff {m : ℕ} {τ : ℂ} {lam gam α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent m τ lam gam 0 α f ↔
      IsMFoldBiUnivalent m f ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          InOpenSector α
            (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope f 0 z +
              (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv f z +
              ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv f) z - 2) - 1))) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α
            (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
              (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (biUnivalentInv f) w +
              ((lam * gam : ℝ) : ℂ) *
                (w * deriv (deriv (biUnivalentInv f)) w - 2) - 1))) :=
  isInQBiUnivalent_congr_eqOn _ fun _ hg ↦ ruscheweyhLinearComb_zero_eqOn hg.one_le τ lam gam
    hg.isNormalizedAnalytic fun _ hn ↦ hg.taylorCoeffZero_eq_zero hn

/-- At `δ = 0` and `gam = 0`, `IsInQBiUnivalent m τ lam 0 0 α f` reduces to the
first-order differential sector condition for `f` and `biUnivalentInv f`. -/
theorem isInQBiUnivalent_zero_zero_iff {m : ℕ} {τ : ℂ} {lam α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent m τ lam 0 0 α f ↔
      IsMFoldBiUnivalent m f ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          InOpenSector α
            (1 + τ⁻¹ * (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z - 1))) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α
            (1 + τ⁻¹ * (((1 - lam : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
              (lam : ℂ) * deriv (biUnivalentInv f) w - 1))) :=
  isInQBiUnivalent_congr_eqOn _ fun _ hg ↦ ruscheweyhLinearComb_zero_zero_eqOn hg.one_le τ lam
    hg.isNormalizedAnalytic fun _ hn ↦ hg.taylorCoeffZero_eq_zero hn

/-- At `τ = 1`, `δ = 0`, and `gam = 0`, `IsInQBiUnivalent m 1 lam 0 0 α f` reduces to
`(1 - lam) * dslope f 0 z + lam * deriv f z ∈ InOpenSector α` and its inverse counterpart. -/
theorem isInQBiUnivalent_one_zero_zero_iff {m : ℕ} {lam α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent m 1 lam 0 0 α f ↔
      IsMFoldBiUnivalent m f ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          InOpenSector α (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z)) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α (((1 - lam : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
            (lam : ℂ) * deriv (biUnivalentInv f) w)) := by
  rw [isInQBiUnivalent_zero_zero_iff]
  have hsimp : ∀ a b : ℂ, 1 + (1 : ℂ)⁻¹ * (a + b - 1) = a + b := fun a b ↦ by ring
  simp only [hsimp]

/-- At `τ = 1`, `lam = 1`, `gam = 0`, and `δ = 0`, `IsInQBiUnivalent m 1 1 0 0 α f`
reduces to `deriv f` and `deriv (biUnivalentInv f)` mapping `ball 0 1` into `InOpenSector α`. -/
theorem isInQBiUnivalent_one_one_zero_zero_iff {m : ℕ} {α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent m 1 1 0 0 α f ↔
      IsMFoldBiUnivalent m f ∧ (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (deriv f z)) ∧
        (∀ w ∈ ball (0 : ℂ) 1, InOpenSector α (deriv (biUnivalentInv f) w)) :=
  isInQBiUnivalent_congr_eqOn _ fun _ hg ↦ ruscheweyhLinearComb_one_one_zero_zero_eqOn hg.one_le
    hg.isNormalizedAnalytic fun _ hn ↦ hg.taylorCoeffZero_eq_zero hn

/-- Identification of $1$-fold membership `IsInQBiUnivalent 1 τ lam gam δ α f` in terms of
`Complex.IsBiUnivalent f`. -/
theorem isInQBiUnivalent_one_iff {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent 1 τ lam gam δ α f ↔
      IsBiUnivalent f ∧
        (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (ruscheweyhLinearComb 1 τ lam gam δ f z)) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α (ruscheweyhLinearComb 1 τ lam gam δ (biUnivalentInv f) w)) := by
  rw [isInQBiUnivalent_iff, isMFoldBiUnivalent_one_iff]

/-- At `m = 1` and `δ = 0`, `IsInQBiUnivalent 1 τ lam gam 0 α f` reduces to
`IsBiUnivalent f` with the second-order differential sector condition for `f` and
`biUnivalentInv f`. -/
theorem isInQBiUnivalent_one_zero_iff {τ : ℂ} {lam gam α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent 1 τ lam gam 0 α f ↔
      IsBiUnivalent f ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          InOpenSector α
            (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope f 0 z +
              (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv f z +
              ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv f) z - 2) - 1))) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α
            (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
              (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (biUnivalentInv f) w +
              ((lam * gam : ℝ) : ℂ) *
                (w * deriv (deriv (biUnivalentInv f)) w - 2) - 1))) := by
  rw [isInQBiUnivalent_zero_iff, isMFoldBiUnivalent_one_iff]

/-- At `m = 1`, `τ = 1`, `gam = 0`, and `δ = 0`, `IsInQBiUnivalent 1 1 lam 0 0 α f`
reduces to `IsBiUnivalent f` with `(1 - lam) * dslope f 0 z + lam * deriv f z ∈ InOpenSector α`
and its inverse counterpart. -/
theorem isInQBiUnivalent_one_one_zero_zero_one_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent 1 1 lam 0 0 α f ↔
      IsBiUnivalent f ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          InOpenSector α (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z)) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α (((1 - lam : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
            (lam : ℂ) * deriv (biUnivalentInv f) w)) := by
  rw [isInQBiUnivalent_one_zero_zero_iff, isMFoldBiUnivalent_one_iff]

/-- At `m = 1`, `τ = 1`, `lam = 1`, `gam = 0`, and `δ = 0`,
`IsInQBiUnivalent 1 1 1 0 0 α f` reduces to `IsBiUnivalent f` with `deriv f` and
`deriv (biUnivalentInv f)` mapping `ball 0 1` into `InOpenSector α`. -/
theorem isInQBiUnivalent_one_one_one_zero_zero_iff {α : ℝ} {f : ℂ → ℂ} :
    IsInQBiUnivalent 1 1 1 0 0 α f ↔
      IsBiUnivalent f ∧ (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (deriv f z)) ∧
        (∀ w ∈ ball (0 : ℂ) 1, InOpenSector α (deriv (biUnivalentInv f) w)) := by
  rw [isInQBiUnivalent_one_one_zero_zero_iff, isMFoldBiUnivalent_one_iff]

/-- Specialization of the $(m + 1)$-th coefficient bound to `δ = 0` under non-vanishing of the
reduced denominator. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_zero {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hDenom : τ * (α : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) +
      ((1 - α : ℝ) : ℂ) * (phiTwo lam gam m : ℂ) ≠ 0)
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam 0 α f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤ 2 * ‖τ‖ * α / Real.sqrt
      ‖τ * (α : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) +
        ((1 - α : ℝ) : ℂ) * (phiTwo lam gam m : ℂ)‖ := by
  let D : ℂ := τ * (α : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) +
    ((1 - α : ℝ) : ℂ) * (phiTwo lam gam m : ℂ)
  have hq : qDenom m τ lam gam 0 α = 2 * D := by rw [qDenom_apply]; dsimp only [D]; push_cast; ring
  have h := norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent hτ hα0 hα1
    (hq ▸ mul_ne_zero two_ne_zero hDenom) hf
  rw [hq, norm_mul, Complex.norm_ofNat, Nat.zero_add, Nat.cast_one, one_mul,
    Real.sqrt_mul zero_le_two] at h
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rwa [show 2 * Real.sqrt 2 * ‖τ‖ * α = Real.sqrt 2 * (2 * ‖τ‖ * α) by ring,
    mul_div_mul_left _ _ hs2] at h

/-- Specialization of the $(2m + 1)$-th coefficient bound to `δ = 0`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_zero {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam 0 α f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤
      2 * ‖τ‖ * α / phiOne lam gam m +
        2 * ‖τ‖ ^ 2 * α ^ 2 * ((m + 1 : ℕ) : ℝ) / phiTwo lam gam m := by
  have h := norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent hτ hlam hgam hα0 hα1 hf
  have h1 : phiOne lam gam m ≠ 0 := (phiOne_pos hlam hgam m).ne'
  have h2 : phiTwo lam gam m ≠ 0 := (phiTwo_pos hlam hgam m).ne'
  refine h.trans_eq ?_; push_cast; field_simp [h1, h2]; ring

/-- Specialization of the $(m + 1)$-th coefficient bound to `gam = 0` and `δ = 0` under
non-vanishing of the reduced denominator. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_zero_zero {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hDenom : τ * (α : ℂ) * ((m + 1 : ℕ) : ℂ) * ((1 + 2 * (m : ℝ) * lam : ℝ) : ℂ) +
      ((1 - α : ℝ) : ℂ) * (((1 + (m : ℝ) * lam) ^ 2 : ℝ) : ℂ) ≠ 0)
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam 0 0 α f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤ 2 * ‖τ‖ * α / Real.sqrt
      ‖τ * (α : ℂ) * ((m + 1 : ℕ) : ℂ) * ((1 + 2 * (m : ℝ) * lam : ℝ) : ℂ) +
        ((1 - α : ℝ) : ℂ) * (((1 + (m : ℝ) * lam) ^ 2 : ℝ) : ℂ)‖ := by
  rw [← phiOne_zero_right lam m, ← phiTwo_zero_right lam m] at hDenom ⊢
  exact norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_zero hτ hα0 hα1 hDenom hf

/-- Specialization of the $(2m + 1)$-th coefficient bound to `gam = 0` and `δ = 0`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_zero_zero {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam 0 0 α f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤
      2 * ‖τ‖ * α / (1 + 2 * (m : ℝ) * lam) +
        2 * ‖τ‖ ^ 2 * α ^ 2 * ((m + 1 : ℕ) : ℝ) / (1 + (m : ℝ) * lam) ^ 2 := by
  have h := norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_zero hτ hlam le_rfl hα0 hα1
    hf
  rwa [phiOne_zero_right, phiTwo_zero_right] at h

/-- Specialization of the $(m + 1)$-th coefficient bound to `τ = 1`, `gam = 0`, `δ = 0`. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_one_zero_zero {m : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent m 1 lam 0 0 α f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤
      2 * α / Real.sqrt (α * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam) +
        (1 - α) * (1 + (m : ℝ) * lam) ^ 2) := by
  let D : ℝ := α * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam) +
    (1 - α) * (1 + (m : ℝ) * lam) ^ 2
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg _))
  have hDenom : (1 : ℂ) * (α : ℂ) * ((m + 1 : ℕ) : ℂ) * ((1 + 2 * (m : ℝ) * lam : ℝ) : ℂ) +
      ((1 - α : ℝ) : ℂ) * (((1 + (m : ℝ) * lam) ^ 2 : ℝ) : ℂ) = (D : ℂ) := by
    dsimp only [D]; push_cast; ring
  have h := norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_zero_zero one_ne_zero hα0 hα1
    (hDenom ▸ Complex.ofReal_ne_zero.mpr hD_pos.ne') hf
  rwa [hDenom, Complex.norm_real, Real.norm_of_nonneg hD_pos.le, norm_one, mul_one] at h

/-- Specialization of the $(2m + 1)$-th coefficient bound to `τ = 1`, `gam = 0`, `δ = 0`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_one_zero_zero {m : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent m 1 lam 0 0 α f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤
      2 * α / (1 + 2 * (m : ℝ) * lam) +
        2 * α ^ 2 * ((m + 1 : ℕ) : ℝ) / (1 + (m : ℝ) * lam) ^ 2 :=
  (norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_zero_zero one_ne_zero hlam hα0 hα1
    hf).trans_eq (by simp)

/-- Specialization of the $(m + 1)$-th coefficient bound to `τ = 1`, `lam = 1`, `gam = 0`, `δ = 0`.
-/
theorem norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_one_one_zero_zero {m : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent m 1 1 0 0 α f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤
      2 * α / Real.sqrt (((m + 1 : ℕ) : ℝ) * ((m : ℝ) * α + (m : ℝ) + 1)) :=
  (norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_one_zero_zero zero_le_one hα0 hα1
    hf).trans_eq (by congr 2; push_cast; ring)

/-- Specialization of the $(2m + 1)$-th coefficient bound to `τ = 1`, `lam = 1`, `gam = 0`,
`δ = 0`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_one_one_zero_zero {m : ℕ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent m 1 1 0 0 α f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤
      2 * α / (1 + 2 * (m : ℝ)) + 2 * α ^ 2 * ((m + 1 : ℕ) : ℝ) / (1 + (m : ℝ)) ^ 2 :=
  (norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_one_zero_zero zero_le_one hα0 hα1
    hf).trans_eq (by ring)

/-- Specialization of the $1$-fold second-coefficient bound to `δ = 0` under
`qDenomOne τ lam gam 0 α ≠ 0`. -/
theorem norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one_zero {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hDenom : qDenomOne τ lam gam 0 α ≠ 0)
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent 1 τ lam gam 0 α f) :
    ‖taylorCoeffZero f 2‖ ≤ 2 * ‖τ‖ * α / Real.sqrt
      ‖2 * τ * (α : ℂ) * ((1 + 2 * (lam + gam + 5 * lam * gam) : ℝ) : ℂ) +
        ((1 - α : ℝ) : ℂ) * (((1 + lam + gam + 5 * lam * gam) ^ 2 : ℝ) : ℂ)‖ := by
  have h := norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one hτ hα0 hα1 hDenom hf
  have hq : qDenomOne τ lam gam 0 α =
      2 * τ * (α : ℂ) * ((1 + 2 * (lam + gam + 5 * lam * gam) : ℝ) : ℂ) +
        ((1 - α : ℝ) : ℂ) * (((1 + lam + gam + 5 * lam * gam) ^ 2 : ℝ) : ℂ) := by
    rw [qDenomOne_apply]; push_cast; ring
  rwa [hq, Nat.zero_add, Nat.cast_one, one_mul] at h

/-- Specialization of the $1$-fold third-coefficient bound to `δ = 0`. -/
theorem norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one_zero {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent 1 τ lam gam 0 α f) :
    ‖taylorCoeffZero f 3‖ ≤
      2 * ‖τ‖ * α / (1 + 2 * (lam + gam + 5 * lam * gam)) +
        4 * ‖τ‖ ^ 2 * α ^ 2 / (1 + lam + gam + 5 * lam * gam) ^ 2 := by
  have h := norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one hτ hlam hgam hα0 hα1 hf
  have h1 : 1 + 2 * (lam + gam + 5 * lam * gam) ≠ 0 := by
    have hp := phiOne_pos hlam hgam 1; rw [phiOne_one] at hp; exact hp.ne'
  have h2 : (1 + lam + gam + 5 * lam * gam) ^ 2 ≠ 0 := by
    have hp := phiTwo_pos hlam hgam 1; rw [phiTwo_one] at hp; exact hp.ne'
  refine h.trans_eq ?_; push_cast; field_simp [h1, h2]; ring

/-- Specialization of the $1$-fold second-coefficient bound to `τ = 1`, `gam = 0`, `δ = 0`. -/
theorem norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one_one_zero_zero {lam : ℝ}
    (hlam : 0 ≤ lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent 1 1 lam 0 0 α f) :
    ‖taylorCoeffZero f 2‖ ≤
      2 * α / Real.sqrt (2 * α * (1 + 2 * lam) + (1 - α) * (1 + lam) ^ 2) :=
  (norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_one_zero_zero hlam hα0 hα1 hf).trans_eq
    (by congr 2; push_cast; ring)

/-- Specialization of the $1$-fold third-coefficient bound to `τ = 1`, `gam = 0`, `δ = 0`. -/
theorem norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one_one_zero_zero {lam : ℝ}
    (hlam : 0 ≤ lam) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent 1 1 lam 0 0 α f) :
    ‖taylorCoeffZero f 3‖ ≤ 2 * α / (1 + 2 * lam) + 4 * α ^ 2 / (1 + lam) ^ 2 := by
  have h := norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent_one_zero_zero hlam hα0 hα1
    hf
  rw [show 2 * 1 + 1 = 3 from rfl] at h; exact h.trans_eq (by push_cast; ring)

/-- Specialization of the $1$-fold second-coefficient bound to `τ = 1`, `lam = 1`, `gam = 0`,
`δ = 0`. -/
theorem norm_taylorCoeffZero_two_le_of_isInQBiUnivalent_one_one_one_zero_zero {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent 1 1 1 0 0 α f) :
    ‖taylorCoeffZero f 2‖ ≤ α * Real.sqrt (2 / (α + 2)) := by
  have h := norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent_one_one_zero_zero hα0 hα1 hf
  refine h.trans_eq ?_
  rw [show ((1 + 1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * α + ((1 : ℕ) : ℝ) + 1) = 2 * (α + 2) by
      push_cast; ring,
    Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two,
    show 2 * α / (Real.sqrt 2 * Real.sqrt (α + 2)) =
      (2 / Real.sqrt 2) * α / Real.sqrt (α + 2) by ring, Real.div_sqrt]; ring

/-- Specialization of the $1$-fold third-coefficient bound to `τ = 1`, `lam = 1`, `gam = 0`,
`δ = 0`. -/
theorem norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one_one_one_zero_zero {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent 1 1 1 0 0 α f) :
    ‖taylorCoeffZero f 3‖ ≤ 2 * α / 3 + α ^ 2 :=
  (norm_taylorCoeffZero_three_le_of_isInQBiUnivalent_one_one_zero_zero zero_le_one hα0 hα1
    hf).trans_eq (by ring)

end SectionFourSpecializations
end Papers.arxiv_2304_11571
