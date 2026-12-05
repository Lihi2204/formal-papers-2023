module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15578.DistributionalFourierCalculus

/-!
# Constant-Coefficient Global Hypoellipticity on $\mathbb{T}^1 \times \mathbb{R}$

This module formalizes Section 3.1 (lines 398–628) of `arXiv:2306.15578`, establishing
Schwartz global hypoellipticity (SGH) criteria and counterexamples for constant-coefficient
linear differential operators on $\mathbb{T}^1 \times \mathbb{R}$:

1. **Plane-wave distributions and Definition 3.1 counterexample**:
   non-regularity of monochromatic plane waves $(t, x) \mapsto e^{i(k_0 t + \xi_0 x)}$ in
   $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R}) \setminus \mathcal{S}(\mathbb{T}^1 \times
   \mathbb{R})$, and failure of SGH for $L = \partial_t + \partial_x$ via $v(t, x) \equiv 1$
   (`not_isSchwartzGloballyHypoelliptic_pderivT_add_pderivX`).
2. **Separable polynomial differential operators (Theorem 3.1, `\label{setZ}`)**:
   `polyPderivX`, `polyPderivT`, and `constCoeffPolyOp`, their mixed distributional Fourier
   multiplier identity `distribMixedPartialFourier_constCoeffPolyOp`, necessity of symbol
   non-vanishing (`not_isSchwartzGloballyHypoelliptic_constCoeffPolyOp_of_symbol_eq_zero`),
   the corrected equivalence `isSchwartzGloballyHypoelliptic_constCoeffPolyOp_iff` in terms of
   $p(i\xi) + q(ik) \neq 0$, and the explicit counterexample `theorem3_1_literal_counterexample`
   for $p(X) = X^2 + 1, q(X) = X^2 + 1$ refuting the literal zero set $\{p(\xi) + q(k) = 0\}$.
3. **First-order constant-coefficient operators (Corollary 3.1, `\label{coro_cte_cases}`)**:
   `firstOrderConstOp` and `isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff` characterizing
   SGH of $L = c_1 \partial_t + c_2 \partial_x + c_3$ by non-vanishing of
   $c_1 k + c_2 \xi - i c_3$ on $\mathbb{Z} \times \mathbb{R}$.
4. **Normal forms $\partial_t + (a + ib)\partial_x + q$ and $(a + ib)\partial_t + \partial_x + q$
   (Corollary 3.2, `\label{coro1}`)**:
   `isSchwartzGloballyHypoelliptic_firstOrderT_iff`,
   `isSchwartzGloballyHypoelliptic_firstOrderT_real_iff`, and
   `isSchwartzGloballyHypoelliptic_firstOrderX_iff`.
5. **Integer-coefficient operators (Example 3.1, `\label{exe1}`)**:
   `example3_1_operator2_iff`, `example3_1_operator1_iff`,
   `example3_1_operator1_iff_of_isCoprime`, and the explicit counterexample
   `example3_1_operator1_counterexample` at $a = 2, b = 2, q = 1$ showing that $L_1$ requires
   $b \nmid a\,\mathrm{Re}(q)$ rather than $b \nmid \mathrm{Re}(q)$.

## Main declarations

* `Papers.«arxiv-2306.15578».not_isSchwartzGloballyHypoelliptic_pderivT_add_pderivX`
* `Papers.«arxiv-2306.15578».polyPderivX`, `Papers.«arxiv-2306.15578».polyPderivT`,
  `Papers.«arxiv-2306.15578».constCoeffPolyOp`
* `Papers.«arxiv-2306.15578».distribMixedPartialFourier_constCoeffPolyOp`,
  `Papers.«arxiv-2306.15578».not_isSchwartzGloballyHypoelliptic_constCoeffPolyOp_of_symbol_eq_zero`,
  `Papers.«arxiv-2306.15578».isSchwartzGloballyHypoelliptic_constCoeffPolyOp_iff`,
  `Papers.«arxiv-2306.15578».theorem3_1_literal_counterexample`
* `Papers.«arxiv-2306.15578».firstOrderConstOp`,
  `Papers.«arxiv-2306.15578».isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff`
* `Papers.«arxiv-2306.15578».isSchwartzGloballyHypoelliptic_firstOrderT_iff`,
  `Papers.«arxiv-2306.15578».isSchwartzGloballyHypoelliptic_firstOrderT_real_iff`,
  `Papers.«arxiv-2306.15578».isSchwartzGloballyHypoelliptic_firstOrderX_iff`
* `Papers.«arxiv-2306.15578».example3_1_operator2_iff`,
  `Papers.«arxiv-2306.15578».example3_1_operator1_iff`,
  `Papers.«arxiv-2306.15578».example3_1_operator1_iff_of_isCoprime`,
  `Papers.«arxiv-2306.15578».example3_1_operator1_counterexample`

## Source correspondence

* Section 3, Definition 3.1 and lines 398–401 of `main_atual.tex`:
  Schwartz global hypoellipticity and counterexample $L = \partial_t + \partial_x$ with
  $v(t, x) \equiv 1$.
* Section 3.1, Theorem 3.1 (`\label{setZ}`, lines 466–519): constant-coefficient operators
  $L = p(\partial_x) + q(\partial_t)$ and symbol non-vanishing characterization.
* Section 3.1, Corollary 3.1 (`\label{coro_cte_cases}`, lines 527–536): first-order operators
  $L = c_1 \partial_t + c_2 \partial_x + c_3$.
* Section 3.1, Corollary 3.2 (`\label{coro1}`, lines 586–603): explicit algebraic criteria for
  $\partial_t + (a + ib)\partial_x + q$ and $(a + ib)\partial_t + \partial_x + q$.
* Section 3.1, Example 3.1 (`\label{exe1}`, lines 618–628): integer-parameter operators
  $L_1$ and $L_2$.

### Notes on source conventions

* **Section 3.1, Theorem 3.1 (`arXiv:2306.15578v1`, lines 468–474 and 515)**: For
  $L = p(\partial_x) + q(\partial_t)$, differentiation introduces factors of $i$, yielding the
  mixed Fourier multiplier $p(i\xi) + q(ik)$ rather than $p(\xi) + q(k)$ (and without an overall
  factor of $i$). For $p(X) = X^2 + 1$ and $q(X) = X^2 + 1$, $\{p(\xi) + q(k) = 0\} = \emptyset$
  yet $p(i\cdot 1) + q(i\cdot 1) = 0$, so $L = \partial_x^2 + \partial_t^2 + 2$ is not SGH
  (`theorem3_1_literal_counterexample`). Moreover, the uniform lower bound
  $\inf_{(k, \xi) \in \mathbb{Z} \times \mathbb{R}} |p(i\xi) + q(ik)| > 0$ requires $p(i\cdot)$ or
  $q(i\cdot)$ to take values on a real line through the origin in $\mathbb{C}$ (e.g., definite
  parity for real-coefficient polynomials).
* **Section 3.1, Example 3.1 (`arXiv:2306.15578v1`, lines 618–628)**: For
  $L_1 = \partial_t + (a + bi)\partial_x + q$ with $a, b, \mathrm{Re}(q), \mathrm{Im}(q) \in
  \mathbb{Z}$ and $b \neq 0$, SGH holds if and only if $\neg (b \mid a\,\mathrm{Re}(q))$ rather
  than $\neg (b \mid \mathrm{Re}(q))$ (`example3_1_operator1_iff`). At $a = 2, b = 2, q = 1$,
  $2 \nmid 1$ holds yet $L_1 = \partial_t + (2 + 2i)\partial_x + 1$ is not SGH
  (`example3_1_operator1_counterexample`).
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform Polynomial Real
  SchwartzMap
open scoped Papers.arxiv_2306_15578

/-! ### Section 1: Plane-Wave Distributions and Definition 3.1 Counterexample -/

private def planeWaveTempGrowth (k₀ : ℤ) (ξ₀ : ℝ) : TempGrowthContinuous 1 1 where
  toFun p := torusChar (fun _ : Fin 1 ↦ k₀) p.1 *
    euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) p.2
  continuous' :=
    ((continuous_torusChar _).comp continuous_fst).mul
      ((continuous_euclidChar _).comp continuous_snd)
  growth' := ⟨0, 1, zero_le_one, fun t x ↦ by simp⟩

private def planeWaveDistrib (k₀ : ℤ) (ξ₀ : ℝ) : TorusEuclidDistrib 1 1 :=
  tempGrowthToDistrib (planeWaveTempGrowth k₀ ξ₀)

private lemma planeWaveDistrib_apply (k₀ : ℤ) (ξ₀ : ℝ) (f : TorusEuclidSchwartz 1 1) :
    planeWaveDistrib k₀ ξ₀ f =
      ∫ p : Torus 1 × Euclid 1,
        (torusChar (fun _ : Fin 1 ↦ k₀) p.1 *
          euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) p.2) * f p := rfl

private def bump1D (r : ℝ) : ℝ :=
  Real.smoothTransition (r + 1) * Real.smoothTransition (1 - r)

private lemma bump1D_nonneg (r : ℝ) : 0 ≤ bump1D r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump1D_zero : bump1D 0 = 1 := by
  simp [bump1D, Real.smoothTransition.one]

private lemma bump1D_eq_zero_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|) : bump1D r = 0 := by
  rcases abs_cases r with ⟨_, h0⟩ | ⟨_, h0⟩
  · simp [bump1D, Real.smoothTransition.zero_of_nonpos (by linarith : 1 - r ≤ 0)]
  · simp [bump1D, Real.smoothTransition.zero_of_nonpos (by linarith : r + 1 ≤ 0)]

private lemma contDiff_bump1D : ContDiff ℝ ∞ bump1D :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma hasCompactSupport_bump1D : HasCompactSupport bump1D := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
    fun r hr ↦ ?_
  rw [Function.mem_support] at hr
  by_contra hnot
  apply hr
  exact bump1D_eq_zero_of_one_le_abs (not_lt.mp fun hlt ↦ hnot (abs_lt.mp hlt |>.imp le_of_lt
    le_of_lt))

private lemma integral_bump1D_pos : 0 < ∫ r : ℝ, bump1D r := by
  refine integral_pos_of_integrable_nonneg_ne_zero contDiff_bump1D.continuous
    (contDiff_bump1D.continuous.integrable_of_hasCompactSupport hasCompactSupport_bump1D)
    bump1D_nonneg (x := (0 : ℝ)) ?_
  simp [bump1D_zero]

private def shiftedBumpSchwartz (ξ₀ R : ℝ) : 𝓢(Euclid 1, ℂ) :=
  let g : Euclid 1 → ℂ := fun x ↦
    euclidChar (-EuclideanSpace.single (0 : Fin 1) ξ₀) x * (bump1D (x 0 - R) : ℂ)
  have hsupp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euclid 1) (|R| + 1)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hfar
    push Not at hfar
    have hcoord : |R| + 1 < |x 0| := by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hfar
    have hdiff : 1 ≤ |x 0 - R| := by
      have := abs_sub_abs_le_abs_sub (x 0) R
      linarith
    apply hx
    simp [g, bump1D_eq_zero_of_one_le_abs hdiff]
  have hsmooth : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fun x : Euclid 1 ↦
        euclidChar (-EuclideanSpace.single (0 : Fin 1) ξ₀) x) := by
      simp only [euclidChar_def]
      exact Complex.contDiff_exp.comp
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (ContDiff.inner ℝ contDiff_id contDiff_const)))
    have h2 : ContDiff ℝ ∞ (fun x : Euclid 1 ↦ (bump1D (x 0 - R) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_bump1D.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff).sub contDiff_const))
    exact h1.mul h2
  hsupp.toSchwartzMap hsmooth

private lemma shiftedBumpSchwartz_apply (ξ₀ R : ℝ) (x : Euclid 1) :
    shiftedBumpSchwartz ξ₀ R x =
      euclidChar (-EuclideanSpace.single (0 : Fin 1) ξ₀) x * (bump1D (x 0 - R) : ℂ) := rfl

private def euclid1MeasurableEquivReal : Euclid 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_euclid1MeasurableEquivReal :
    MeasurePreserving euclid1MeasurableEquivReal volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma integral_euclid1_bump1D_sub_real (R : ℝ) :
    ∫ x : Euclid 1, bump1D (x 0 - R) = ∫ r : ℝ, bump1D r := by
  have h1 : ∫ x : Euclid 1, bump1D (euclid1MeasurableEquivReal x - R) =
      ∫ r : ℝ, bump1D (r - R) :=
    volume_preserving_euclid1MeasurableEquivReal.integral_comp'
      (fun r : ℝ ↦ bump1D (r - R))
  have he : (fun x : Euclid 1 ↦ bump1D (euclid1MeasurableEquivReal x - R)) =
      fun x : Euclid 1 ↦ bump1D (x 0 - R) := rfl
  rw [he] at h1
  rw [h1, MeasureTheory.integral_sub_right_eq_self bump1D R]

private lemma integral_euclid1_bump1D_sub (R : ℝ) :
    ∫ x : Euclid 1, (bump1D (x 0 - R) : ℂ) = ((∫ r : ℝ, bump1D r : ℝ) : ℂ) := by
  have hint : Integrable (fun x : Euclid 1 ↦ bump1D (x 0 - R)) volume :=
    volume_preserving_euclid1MeasurableEquivReal.integrable_comp_of_integrable
      ((contDiff_bump1D.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_bump1D).comp_sub_right R)
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  exact hcomm.trans (by rw [integral_euclid1_bump1D_sub_real R]; rfl)

private lemma planeWaveDistrib_test_shiftedBump (k₀ : ℤ) (ξ₀ R : ℝ) :
    planeWaveDistrib k₀ ξ₀
        (charTensorSchwartz (fun _ : Fin 1 ↦ -k₀) (shiftedBumpSchwartz ξ₀ R)) =
      (2 * Real.pi : ℂ) * ((∫ r : ℝ, bump1D r : ℝ) : ℂ) := by
  rw [planeWaveDistrib_apply]
  have hpt : ∀ p : Torus 1 × Euclid 1,
      (torusChar (fun _ : Fin 1 ↦ k₀) p.1 *
        euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) p.2) *
      charTensorSchwartz (fun _ : Fin 1 ↦ -k₀) (shiftedBumpSchwartz ξ₀ R) p =
      (1 : ℂ) * (bump1D (p.2 0 - R) : ℂ) := by
    rintro ⟨t, x⟩
    simp only [charTensorSchwartz_apply, shiftedBumpSchwartz_apply]
    have ht : torusChar (fun _ : Fin 1 ↦ k₀) t * torusChar (fun _ : Fin 1 ↦ -k₀) t = 1 := by
      rw [← torusChar_add_freq]
      have hzero : (fun _ : Fin 1 ↦ k₀) + (fun _ : Fin 1 ↦ -k₀) = 0 := by
        ext i; simp
      rw [hzero, torusChar_zero_left]
    have hx : euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) x *
        euclidChar (-EuclideanSpace.single (0 : Fin 1) ξ₀) x = 1 := by
      simp only [euclidChar_def, inner_neg_right, Complex.ofReal_neg, mul_neg, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero]
    calc (torusChar (fun _ : Fin 1 ↦ k₀) t *
            euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) x) *
          (torusChar (fun _ : Fin 1 ↦ -k₀) t *
            (euclidChar (-EuclideanSpace.single (0 : Fin 1) ξ₀) x *
              (bump1D (x 0 - R) : ℂ)))
        = (torusChar (fun _ : Fin 1 ↦ k₀) t * torusChar (fun _ : Fin 1 ↦ -k₀) t) *
            (euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) x *
              euclidChar (-EuclideanSpace.single (0 : Fin 1) ξ₀) x) *
            (bump1D (x 0 - R) : ℂ) := by ring
      _ = (1 : ℂ) * (bump1D (x 0 - R) : ℂ) := by rw [ht, hx, mul_one]
  simp_rw [hpt]
  rw [Measure.volume_eq_prod (Torus 1) (Euclid 1),
    MeasureTheory.integral_prod_mul (fun _ : Torus 1 ↦ (1 : ℂ))
      (fun x : Euclid 1 ↦ (bump1D (x 0 - R) : ℂ)),
    integral_const, volume_real_torus_univ, pow_one, Complex.real_smul, mul_one,
    integral_euclid1_bump1D_sub R]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem not_isRegularSchwartzDistrib_planeWave (k₀ : ℤ) (ξ₀ : ℝ) :
    ¬ IsRegularSchwartzDistrib (planeWaveDistrib k₀ ξ₀) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨C, hC⟩ := φ.decay' 0 0 (fun _ : Fin 1 ↦ 1)
  let R : ℝ := 2 * |C| + 3
  let fR : TorusEuclidSchwartz 1 1 :=
    charTensorSchwartz (fun _ : Fin 1 ↦ -k₀) (shiftedBumpSchwartz ξ₀ R)
  have heval : schwartzToDistrib φ fR = planeWaveDistrib k₀ ξ₀ fR := by rw [hφ]
  have hnorm_rhs : ‖planeWaveDistrib k₀ ξ₀ fR‖ =
      (2 * Real.pi) * ∫ r : ℝ, bump1D r := by
    rw [planeWaveDistrib_test_shiftedBump, norm_mul, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg integral_bump1D_pos.le]
  have hpt_bound : ∀ p : Torus 1 × Euclid 1,
      ‖φ p * fR p‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ) * bump1D (p.2 0 - R)) := by
    rintro ⟨t, x⟩
    have hbump_nonneg : 0 ≤ bump1D (x 0 - R) := bump1D_nonneg (x 0 - R)
    by_cases hnear : |x 0 - R| < 1
    · have h1 := hC t x
      simp only [euclidMonomial_def, Fin.prod_univ_one, pow_one,
        partialDerivTorusEuclid_zero_zero] at h1
      have habs_x : 2 * |C| + 2 ≤ |x 0| := by
        have htri := abs_sub_abs_le_abs_sub R (x 0)
        rw [abs_sub_comm] at htri
        have hR : |R| = 2 * |C| + 3 := abs_of_pos (by dsimp only [R]; positivity)
        linarith [abs_nonneg C]
      have hφ_le : ‖φ (t, x)‖ ≤ 1 / 2 := by
        have h2 : |x 0| * ‖φ (t, x)‖ ≤ |C| := h1.trans (le_abs_self C)
        have h3 : (2 * |C| + 2) * ‖φ (t, x)‖ ≤ |C| :=
          (mul_le_mul_of_nonneg_right habs_x (norm_nonneg _)).trans h2
        nlinarith [norm_nonneg (φ (t, x)), abs_nonneg C]
      have hfR_norm : ‖fR (t, x)‖ = bump1D (x 0 - R) := by
        simp [fR, shiftedBumpSchwartz_apply, Real.norm_of_nonneg hbump_nonneg]
      rw [norm_mul, hfR_norm, one_mul]
      exact mul_le_mul_of_nonneg_right hφ_le hbump_nonneg
    · push Not at hnear
      have hzero : fR (t, x) = 0 := by
        simp [fR, shiftedBumpSchwartz_apply, bump1D_eq_zero_of_one_le_abs hnear]
      rw [hzero, mul_zero, norm_zero, bump1D_eq_zero_of_one_le_abs hnear]
      simp
  have hint_lhs : Integrable (fun p : Torus 1 × Euclid 1 ↦ ‖φ p * fR p‖) volume := by
    have hint_c : Integrable (fun p : Torus 1 × Euclid 1 ↦ φ p * fR p) volume := by
      refine Integrable.mono'
        ((integrable_torusEuclidSchwartz fR).norm.const_mul (schwartzTorusSeminorm 1 1 0 0 0 φ))
        (φ.continuous.mul fR.continuous).aestronglyMeasurable (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_apply_le_schwartzTorusSeminorm φ t x) (norm_nonneg _)
    exact hint_c.norm
  have heuclid_int : Integrable (fun x : Euclid 1 ↦ bump1D (x 0 - R)) volume := by
    have hsub : Integrable (fun r : ℝ ↦ bump1D (r - R)) volume :=
      (contDiff_bump1D.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_bump1D).comp_sub_right R
    exact volume_preserving_euclid1MeasurableEquivReal.integrable_comp_of_integrable hsub
  have hint_rhs : Integrable
      (fun p : Torus 1 × Euclid 1 ↦ (1 / 2 : ℝ) * ((1 : ℝ) * bump1D (p.2 0 - R))) volume := by
    rw [Measure.volume_eq_prod (Torus 1) (Euclid 1)]
    exact ((integrable_const (1 : ℝ)).mul_prod heuclid_int).const_mul (1 / 2 : ℝ)
  have hnorm_lhs :
      ‖schwartzToDistrib φ fR‖ ≤ (1 / 2 : ℝ) * ((2 * Real.pi) * ∫ r : ℝ, bump1D r) := by
    rw [schwartzToDistrib_apply]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hint_lhs hint_rhs hpt_bound).trans_eq ?_)
    rw [Measure.volume_eq_prod (Torus 1) (Euclid 1), integral_const_mul,
      MeasureTheory.integral_prod_mul (fun _ : Torus 1 ↦ (1 : ℝ))
        (fun x : Euclid 1 ↦ bump1D (x 0 - R)),
      integral_const, volume_real_torus_univ, pow_one, smul_eq_mul, mul_one,
      integral_euclid1_bump1D_sub_real R]
  rw [heval, hnorm_rhs] at hnorm_lhs
  have hpos : 0 < (2 * Real.pi) * ∫ r : ℝ, bump1D r :=
    mul_pos Real.two_pi_pos integral_bump1D_pos
  linarith

/-- Definition 3.1 counterexample (`arXiv:2306.15578`, Section 3, lines 398–401):
the constant-coefficient transport operator $L = \partial_t + \partial_x$ on
$\mathbb{T}^1 \times \mathbb{R}$ is not Schwartz globally hypoelliptic, as witnessed by the
constant distribution $v(t, x) \equiv 1 \in \mathcal{S}'(\mathbb{T}^1 \times \mathbb{R}) \setminus
\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$, which satisfies $(\partial_t + \partial_x) v = 0$.
-/
theorem not_isSchwartzGloballyHypoelliptic_pderivT_add_pderivX :
    ¬ IsSchwartzGloballyHypoelliptic
      (fun u : TorusEuclidDistrib 1 1 ↦
        distribPderivTCLM 1 1 0 u + distribPderivXCLM 1 1 0 u) := by
  rw [isSchwartzGloballyHypoelliptic_iff]
  intro hSGH
  apply not_isRegularSchwartzDistrib_planeWave 0 0
  refine hSGH (planeWaveDistrib 0 0) ⟨0, ?_⟩
  ext f
  have h0t : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := rfl
  have h0x : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
  simp only [schwartzToDistrib_apply, TorusEuclidSchwartz.zero_apply, zero_mul, integral_zero,
    add_apply, distribPderivTCLM_apply, distribPderivXCLM_apply, planeWaveDistrib_apply, h0t, h0x,
    torusChar_zero_left, euclidChar_zero_left, one_mul]
  have ht : ∫ p : Torus 1 × Euclid 1, pderivTCLM 1 1 0 f p = 0 := by
    simpa [pderivTCLM_apply] using integral_pderivT_eq_zero (0 : Fin 1) f
  have hx : ∫ p : Torus 1 × Euclid 1, pderivXCLM 1 1 0 f p = 0 := by
    simpa [pderivXCLM_apply] using integral_pderivX_eq_zero (0 : Fin 1) f
  rw [ht, hx, neg_zero, add_zero]

/-! ### Section 2: Constant-Coefficient Polynomial Differential Operators (Theorem 3.1) -/

/-- Polynomial differential operator $p(\partial_x) = \sum_{j=0}^{\deg p} p_j \partial_x^j$
acting on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$. -/
@[expose] def polyPderivX (P : ℂ[X]) :
    TorusEuclidDistrib 1 1 →L[ℂ] TorusEuclidDistrib 1 1 :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((distribPderivXCLM 1 1 0) ^ j)

/-- Unfolding lemma for `polyPderivX`. -/
theorem polyPderivX_def (P : ℂ[X]) :
    polyPderivX P =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((distribPderivXCLM 1 1 0) ^ j) := rfl

/-- Polynomial differential operator $q(\partial_t) = \sum_{j=0}^{\deg q} q_j \partial_t^j$
acting on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$. -/
@[expose] def polyPderivT (Q : ℂ[X]) :
    TorusEuclidDistrib 1 1 →L[ℂ] TorusEuclidDistrib 1 1 :=
  ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j • ((distribPderivTCLM 1 1 0) ^ j)

/-- Unfolding lemma for `polyPderivT`. -/
theorem polyPderivT_def (Q : ℂ[X]) :
    polyPderivT Q =
      ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j • ((distribPderivTCLM 1 1 0) ^ j) := rfl

/-- Constant-coefficient separable polynomial differential operator
$L = p(\partial_x) + q(\partial_t)$ on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$. -/
@[expose] def constCoeffPolyOp (P Q : ℂ[X]) :
    TorusEuclidDistrib 1 1 →L[ℂ] TorusEuclidDistrib 1 1 :=
  polyPderivX P + polyPderivT Q

/-- Unfolding lemma for `constCoeffPolyOp`. -/
theorem constCoeffPolyOp_def (P Q : ℂ[X]) :
    constCoeffPolyOp P Q = polyPderivX P + polyPderivT Q := rfl

private lemma hasTemperateGrowth_euclid1_I_mul :
    Function.HasTemperateGrowth (fun x : Euclid 1 ↦ Complex.I * (x 0 : ℂ)) :=
  (Function.HasTemperateGrowth.const Complex.I).mul
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)).hasTemperateGrowth

private lemma hasTemperateGrowth_euclid1_pow_I_mul (j : ℕ) :
    Function.HasTemperateGrowth (fun x : Euclid 1 ↦ (Complex.I * (x 0 : ℂ)) ^ j) :=
  Function.HasTemperateGrowth.pow hasTemperateGrowth_euclid1_I_mul j

private lemma hasTemperateGrowth_euclid1_coeff_mul_pow (c : ℂ) (j : ℕ) :
    Function.HasTemperateGrowth (fun x : Euclid 1 ↦ c * (Complex.I * (x 0 : ℂ)) ^ j) :=
  (Function.HasTemperateGrowth.const c).mul (hasTemperateGrowth_euclid1_pow_I_mul j)

private lemma hasTemperateGrowth_euclid1_fourierSymbolPoly (P : ℂ[X]) :
    Function.HasTemperateGrowth (fun x : Euclid 1 ↦ (fourierSymbolPoly P).eval (x 0 : ℂ)) := by
  have hfn : (fun x : Euclid 1 ↦ (fourierSymbolPoly P).eval (x 0 : ℂ)) =
      fun x : Euclid 1 ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (Complex.I * (x 0 : ℂ)) ^ j := by
    ext x
    rw [eval_fourierSymbolPoly, Polynomial.eval_eq_sum_range]
  rw [hfn]
  induction (Finset.range (P.natDegree + 1)) using Finset.induction_on with
  | empty => simp [Function.HasTemperateGrowth.const]
  | @insert a s ha ih =>
    have hsum : (fun x : Euclid 1 ↦ ∑ j ∈ insert a s, P.coeff j * (Complex.I * (x 0 : ℂ)) ^ j) =
        fun x : Euclid 1 ↦
          P.coeff a * (Complex.I * (x 0 : ℂ)) ^ a +
            ∑ j ∈ s, P.coeff j * (Complex.I * (x 0 : ℂ)) ^ j := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact Function.HasTemperateGrowth.add
      (hasTemperateGrowth_euclid1_coeff_mul_pow (P.coeff a) a) ih

private lemma clm_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → TorusEuclidDistrib 1 1 →L[ℂ] TorusEuclidDistrib 1 1)
    (u : TorusEuclidDistrib 1 1) :
    (∑ j ∈ s, f j) u = ∑ j ∈ s, f j u := by
  ext φ
  simp

private lemma distribMixedPartialFourier_pderivX_pow (j : ℕ) (u : TorusEuclidDistrib 1 1)
    (k : ℤ) (ψ : 𝓢(Euclid 1, ℂ)) :
    distribMixedPartialFourier ((distribPderivXCLM 1 1 0 ^ j) u) (fun _ : Fin 1 ↦ k) ψ =
      distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
        (SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclid 1 ↦ (Complex.I * (ξ 0 : ℂ)) ^ j) ψ) := by
  induction j generalizing ψ with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    congr 1
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_euclid1_pow_I_mul 0)]
    simp
  | succ j ih =>
    rw [pow_succ' (distribPderivXCLM 1 1 0) j]
    change distribMixedPartialFourier
      ((distribPderivXCLM 1 1 0) ((distribPderivXCLM 1 1 0 ^ j) u)) (fun _ : Fin 1 ↦ k) ψ = _
    rw [distribMixedPartialFourier_eq, distribPartialFourierTorus_apply,
      distribPartialFourierRn_distribPderivXCLM, distribMulTempGrowth_apply]
    have hshift :
        mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
          ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I)
          (charTensorSchwartz (-(fun _ : Fin 1 ↦ k)) ψ) =
        charTensorSchwartz (-(fun _ : Fin 1 ↦ k))
          (SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclid 1 ↦ Complex.I * (ξ 0 : ℂ)) ψ) := by
      ext ⟨t, x⟩
      simp only [mulTempGrowthCLM_apply, charTensorSchwartz_apply,
        SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_euclid1_I_mul, smul_eq_mul]
      ring
    rw [hshift, ← distribPartialFourierTorus_apply, ← distribMixedPartialFourier_eq, ih]
    congr 1
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_euclid1_pow_I_mul (j + 1)),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_euclid1_pow_I_mul j),
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_euclid1_I_mul]
    simp only [smul_eq_mul, pow_succ']
    ring

private lemma distribMixedPartialFourier_distribPderivTCLM (u : TorusEuclidDistrib 1 1)
    (k : ℤ) (ψ : 𝓢(Euclid 1, ℂ)) :
    distribMixedPartialFourier ((distribPderivTCLM 1 1 0) u) (fun _ : Fin 1 ↦ k) ψ =
      (Complex.I * (k : ℂ)) * distribMixedPartialFourier u (fun _ : Fin 1 ↦ k) ψ := by
  rw [distribMixedPartialFourier_apply, ← distribPartialFourierTorus_apply,
    distribPartialFourierTorus_distribPderivTCLM, smul_apply, smul_eq_mul,
    distribPartialFourierTorus_apply, ← distribMixedPartialFourier_apply]

private lemma distribMixedPartialFourier_pderivT_pow (j : ℕ) (u : TorusEuclidDistrib 1 1)
    (k : ℤ) (ψ : 𝓢(Euclid 1, ℂ)) :
    distribMixedPartialFourier ((distribPderivTCLM 1 1 0 ^ j) u) (fun _ : Fin 1 ↦ k) ψ =
      ((Complex.I * (k : ℂ)) ^ j) * distribMixedPartialFourier u (fun _ : Fin 1 ↦ k) ψ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change distribMixedPartialFourier
      ((distribPderivTCLM 1 1 0) ((distribPderivTCLM 1 1 0 ^ j) u)) (fun _ : Fin 1 ↦ k) ψ = _
    rw [distribMixedPartialFourier_distribPderivTCLM, ih, ← mul_assoc, pow_succ']

/-- Mixed distributional Fourier multiplier identity for $p(\partial_x)$ on
$\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$:
$\widehat{\widehat{p(\partial_x) u}}(k)(\psi) =
\widehat{\widehat{u}}(k)(\xi \mapsto p(i\xi)\,\psi(\xi))$. -/
theorem distribMixedPartialFourier_polyPderivX (P : ℂ[X]) (u : TorusEuclidDistrib 1 1)
    (k : ℤ) (ψ : 𝓢(Euclid 1, ℂ)) :
    distribMixedPartialFourier (polyPderivX P u) (fun _ : Fin 1 ↦ k) ψ =
      distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
        (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Euclid 1 ↦ (fourierSymbolPoly P).eval (ξ 0 : ℂ)) ψ) := by
  rw [polyPderivX_def, clm_sum_apply, distribMixedPartialFourier_eq,
    distribPartialFourierTorus_apply, map_sum, sum_apply, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      ((2 * Real.pi : ℂ) ^ 1)⁻¹ *
        distribPartialFourierRn ((P.coeff j • (distribPderivXCLM 1 1 0 ^ j)) u)
          (charTensorSchwartz (-(fun _ : Fin 1 ↦ k)) ψ) =
      distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
        (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Euclid 1 ↦ P.coeff j * (Complex.I * (ξ 0 : ℂ)) ^ j) ψ) := by
    intro j _
    rw [← distribPartialFourierTorus_apply, smul_apply, map_smul, distribPartialFourierTorus_smul,
      smul_apply, ← distribMixedPartialFourier_eq,
      distribMixedPartialFourier_pderivX_pow, smul_eq_mul]
    have hsmul : SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Euclid 1 ↦ P.coeff j * (Complex.I * (ξ 0 : ℂ)) ^ j) ψ =
        P.coeff j • SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Euclid 1 ↦ (Complex.I * (ξ 0 : ℂ)) ^ j) ψ := by
      ext x
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_euclid1_coeff_mul_pow _ j),
        smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_euclid1_pow_I_mul j),
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [hsmul, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  have hsum_eval :
      (∑ j ∈ Finset.range (P.natDegree + 1),
        distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
          (SchwartzMap.smulLeftCLM ℂ
            (fun ξ : Euclid 1 ↦ P.coeff j * (Complex.I * (ξ 0 : ℂ)) ^ j) ψ)) =
      distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
        (∑ j ∈ Finset.range (P.natDegree + 1),
          SchwartzMap.smulLeftCLM ℂ
            (fun ξ : Euclid 1 ↦ P.coeff j * (Complex.I * (ξ 0 : ℂ)) ^ j) ψ) :=
    (map_sum (distribMixedPartialFourier u (fun _ : Fin 1 ↦ k))
      (fun j ↦ SchwartzMap.smulLeftCLM ℂ
        (fun ξ : Euclid 1 ↦ P.coeff j * (Complex.I * (ξ 0 : ℂ)) ^ j) ψ)
      (Finset.range (P.natDegree + 1))).symm
  rw [hsum_eval]
  congr 1
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_euclid1_fourierSymbolPoly P),
    eval_fourierSymbolPoly, Polynomial.eval_eq_sum_range, smul_eq_mul, Finset.sum_mul]
  induction (Finset.range (P.natDegree + 1)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_euclid1_coeff_mul_pow _ a),
      smul_eq_mul]

/-- Mixed distributional Fourier multiplier identity for $q(\partial_t)$ on
$\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$:
$\widehat{\widehat{q(\partial_t) u}}(k)(\psi) =
\widehat{\widehat{u}}(k)(\xi \mapsto q(ik)\,\psi(\xi))$. -/
theorem distribMixedPartialFourier_polyPderivT (Q : ℂ[X]) (u : TorusEuclidDistrib 1 1)
    (k : ℤ) (ψ : 𝓢(Euclid 1, ℂ)) :
    distribMixedPartialFourier (polyPderivT Q u) (fun _ : Fin 1 ↦ k) ψ =
      distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
        (SchwartzMap.smulLeftCLM ℂ
          (fun _ : Euclid 1 ↦ (fourierSymbolPoly Q).eval (k : ℂ)) ψ) := by
  rw [polyPderivT_def, clm_sum_apply, distribMixedPartialFourier_eq,
    distribPartialFourierTorus_apply, map_sum, sum_apply, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (Q.natDegree + 1),
      ((2 * Real.pi : ℂ) ^ 1)⁻¹ *
        distribPartialFourierRn ((Q.coeff j • (distribPderivTCLM 1 1 0 ^ j)) u)
          (charTensorSchwartz (-(fun _ : Fin 1 ↦ k)) ψ) =
      (Q.coeff j * (Complex.I * (k : ℂ)) ^ j) *
        distribMixedPartialFourier u (fun _ : Fin 1 ↦ k) ψ := by
    intro j _
    rw [← distribPartialFourierTorus_apply, smul_apply, map_smul, distribPartialFourierTorus_smul,
      smul_apply, smul_eq_mul, ← distribMixedPartialFourier_eq,
      distribMixedPartialFourier_pderivT_pow, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Polynomial.eval_eq_sum_range]
  conv_rhs => rw [eval_fourierSymbolPoly]
  have hconst : SchwartzMap.smulLeftCLM ℂ
        (fun _ : Euclid 1 ↦ Q.eval (Complex.I * (k : ℂ))) ψ =
      (Q.eval (Complex.I * (k : ℂ))) • ψ := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (Function.HasTemperateGrowth.const (Q.eval (Complex.I * (k : ℂ)))),
      smul_apply, smul_eq_mul]
  rw [hconst, map_smul, smul_eq_mul]

/-- Mixed distributional Fourier multiplier identity for $L = p(\partial_x) + q(\partial_t)$ on
$\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$:
$\widehat{\widehat{(p(\partial_x) + q(\partial_t)) u}}(k)(\psi) =
\widehat{\widehat{u}}(k)(\xi \mapsto (p(i\xi) + q(ik))\,\psi(\xi))$. -/
theorem distribMixedPartialFourier_constCoeffPolyOp (P Q : ℂ[X])
    (u : TorusEuclidDistrib 1 1) (k : ℤ) (ψ : 𝓢(Euclid 1, ℂ)) :
    distribMixedPartialFourier (constCoeffPolyOp P Q u) (fun _ : Fin 1 ↦ k) ψ =
      distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
        (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Euclid 1 ↦
            (fourierSymbolPoly P).eval (ξ 0 : ℂ) + (fourierSymbolPoly Q).eval (k : ℂ)) ψ) := by
  rw [constCoeffPolyOp_def, add_apply, distribMixedPartialFourier_add, add_apply,
    distribMixedPartialFourier_polyPderivX, distribMixedPartialFourier_polyPderivT, ← map_add]
  congr 1
  ext x
  have hP := hasTemperateGrowth_euclid1_fourierSymbolPoly P
  have hQ : Function.HasTemperateGrowth (fun _ : Euclid 1 ↦ (fourierSymbolPoly Q).eval (k : ℂ)) :=
    Function.HasTemperateGrowth.const _
  have hPQ : Function.HasTemperateGrowth
      (fun ξ : Euclid 1 ↦
        (fourierSymbolPoly P).eval (ξ 0 : ℂ) + (fourierSymbolPoly Q).eval (k : ℂ)) :=
    Function.HasTemperateGrowth.add hP hQ
  rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply hP,
    SchwartzMap.smulLeftCLM_apply_apply hQ,
    SchwartzMap.smulLeftCLM_apply_apply hPQ, smul_eq_mul, smul_eq_mul, smul_eq_mul, add_mul]

private lemma distribMixedPartialFourier_planeWaveDistrib (k₀ : ℤ) (ξ₀ : ℝ) (k : ℤ)
    (φ : 𝓢(Euclid 1, ℂ)) :
    distribMixedPartialFourier (planeWaveDistrib k₀ ξ₀) (fun _ : Fin 1 ↦ k) φ =
      if k = k₀ then (2 * Real.pi : ℂ) * φ (EuclideanSpace.single (0 : Fin 1) ξ₀) else 0 := by
  rw [distribMixedPartialFourier_apply, planeWaveDistrib_apply]
  have hpt : (fun p : Torus 1 × Euclid 1 ↦
      (torusChar (fun _ : Fin 1 ↦ k₀) p.1 *
        euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) p.2) *
      charTensorSchwartz (-(fun _ : Fin 1 ↦ k)) (partialFourierEuclidCLM 1 φ) p) =
      fun p : Torus 1 × Euclid 1 ↦
        torusChar ((fun _ : Fin 1 ↦ k₀) + (fun _ : Fin 1 ↦ -k)) p.1 *
          (partialFourierEuclidCLM 1 φ p.2 *
            euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) p.2) := by
    ext ⟨t, x⟩
    have hneg : -(fun _ : Fin 1 ↦ k) = fun _ : Fin 1 ↦ -k := rfl
    rw [charTensorSchwartz_apply, hneg, torusChar_add_freq]
    ring
  rw [hpt, Measure.volume_eq_prod (Torus 1) (Euclid 1),
    MeasureTheory.integral_prod_mul
      (fun t : Torus 1 ↦ torusChar ((fun _ : Fin 1 ↦ k₀) + (fun _ : Fin 1 ↦ -k)) t)
      (fun x : Euclid 1 ↦
        partialFourierEuclidCLM 1 φ x * euclidChar (EuclideanSpace.single (0 : Fin 1) ξ₀) x),
    integral_torusChar]
  have hfreq : ((fun _ : Fin 1 ↦ k₀) + (fun _ : Fin 1 ↦ -k) = (0 : Fin 1 → ℤ)) ↔ k = k₀ := by
    constructor
    · intro h
      have h0 := congr_fun h (0 : Fin 1)
      simp only [Pi.add_apply, Pi.zero_apply] at h0
      omega
    · rintro rfl
      ext i
      simp
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  by_cases hk : k = k₀
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hfreq.mpr hk)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hk).elim, pow_one, ← mul_assoc,
      inv_mul_cancel₀ h2pi, one_mul]
    have hinv := invPartialFourierEuclidCLM_apply 1 (partialFourierEuclidCLM 1 φ)
      (EuclideanSpace.single (0 : Fin 1) ξ₀)
    rw [invPartialFourierEuclidCLM_partialFourierEuclidCLM, pow_one] at hinv
    exact (inv_mul_eq_iff_eq_mul₀ h2pi).mp hinv.symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk (hfreq.mp h)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    simp

/-- Necessity direction of Theorem 3.1 (`arXiv:2306.15578`, Section 3.1, lines 477–479):
if the differential-operator Fourier symbol $p(i\xi_0) + q(ik_0)$ vanishes at some
$(k_0, \xi_0) \in \mathbb{Z} \times \mathbb{R}$, then $v(t, x) = (2\pi)^{-1} e^{i(k_0 t + \xi_0 x)}$
lies in $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R}) \setminus \mathcal{S}(\mathbb{T}^1 \times
\mathbb{R})$ and satisfies $(p(\partial_x) + q(\partial_t)) v = 0$, so $L$ is not SGH. -/
theorem not_isSchwartzGloballyHypoelliptic_constCoeffPolyOp_of_symbol_eq_zero
    (P Q : ℂ[X]) (k₀ : ℤ) (ξ₀ : ℝ)
    (h0 : (fourierSymbolPoly P).eval (ξ₀ : ℂ) + (fourierSymbolPoly Q).eval (k₀ : ℂ) = 0) :
    ¬ IsSchwartzGloballyHypoelliptic (constCoeffPolyOp P Q) := by
  rw [isSchwartzGloballyHypoelliptic_iff]
  intro hSGH
  let c : ℂ := ((2 * Real.pi : ℂ))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  let v : TorusEuclidDistrib 1 1 := c • planeWaveDistrib k₀ ξ₀
  have hLv : constCoeffPolyOp P Q v = 0 := by
    refine eq_zero_of_distribMixedPartialFourier_eq_zero fun k ↦ ?_
    have hk_eq : k = fun _ : Fin 1 ↦ k 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hk_eq]
    ext ψ
    dsimp only [v]
    rw [map_smul, distribMixedPartialFourier_smul, smul_apply,
      distribMixedPartialFourier_constCoeffPolyOp, distribMixedPartialFourier_planeWaveDistrib]
    by_cases hk0 : k 0 = k₀
    · rw [hk0, smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      change c * ((2 * Real.pi : ℂ) * ((SchwartzMap.smulLeftCLM ℂ
        (fun ξ : Euclid 1 ↦
          (fourierSymbolPoly P).eval (ξ 0 : ℂ) + (fourierSymbolPoly Q).eval (k₀ : ℂ)) ψ)
        (EuclideanSpace.single (0 : Fin 1) ξ₀))) = 0
      have htg : Function.HasTemperateGrowth
          (fun ξ : Euclid 1 ↦
            (fourierSymbolPoly P).eval (ξ 0 : ℂ) + (fourierSymbolPoly Q).eval (k₀ : ℂ)) :=
        Function.HasTemperateGrowth.add (hasTemperateGrowth_euclid1_fourierSymbolPoly P)
          (Function.HasTemperateGrowth.const _)
      have hpt : (EuclideanSpace.single (0 : Fin 1) ξ₀) 0 = ξ₀ := by simp
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, hpt, h0, zero_mul, mul_zero,
        mul_zero]
    · rw [smul_eq_mul, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]
      simp
  have hreg : IsRegularSchwartzDistrib v :=
    hSGH v ⟨0, by rw [hLv]; ext f; simp⟩
  rcases hreg with ⟨φ, hφ⟩
  apply not_isRegularSchwartzDistrib_planeWave k₀ ξ₀
  refine ⟨c⁻¹ • φ, ?_⟩
  rw [map_smul, hφ]
  dsimp only [v]
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma iteratedDeriv_const_one_eq_zero :
    ∀ {j : ℕ}, j ≠ 0 → ∀ r : ℝ, iteratedDeriv j (fun _ : ℝ ↦ (1 : ℂ)) r = 0
  | 0, hj, _ => (hj rfl).elim
  | 1, _, r => by simp [iteratedDeriv_one]
  | j + 2, _, r => by
    rw [iteratedDeriv_succ]
    have hzero : iteratedDeriv (j + 1) (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 :=
      funext fun y ↦ iteratedDeriv_const_one_eq_zero (Nat.succ_ne_zero j) y
    rw [hzero, deriv_const]

/-- Corrected Theorem 3.1 (`arXiv:2306.15578`, Section 3.1, lines 466–519):
for constant-coefficient polynomials $p, q \in \mathbb{C}[X]$ such that $p(i\cdot)$ or $q(i\cdot)$
takes values along the real or imaginary axis, $L = p(\partial_x) + q(\partial_t)$ is
Schwartz globally hypoelliptic on $\mathbb{T}^1 \times \mathbb{R}$ if and only if its mixed
Fourier symbol $p(i\xi) + q(ik)$ never vanishes on $\mathbb{Z} \times \mathbb{R}$. -/
theorem isSchwartzGloballyHypoelliptic_constCoeffPolyOp_iff (p q : ℂ[X])
    (h_line :
      HasRealCoeffs (fourierSymbolPoly p) ∨
      HasRealCoeffs (fourierSymbolPoly q) ∨
      HasRealCoeffs (Polynomial.C Complex.I * fourierSymbolPoly p) ∨
      HasRealCoeffs (Polynomial.C Complex.I * fourierSymbolPoly q)) :
    IsSchwartzGloballyHypoelliptic (constCoeffPolyOp p q) ↔
      ∀ (k : ℤ) (ξ : ℝ),
        (fourierSymbolPoly p).eval (ξ : ℂ) + (fourierSymbolPoly q).eval (k : ℂ) ≠ 0 := by
  constructor
  · intro hSGH k ξ h0
    exact not_isSchwartzGloballyHypoelliptic_constCoeffPolyOp_of_symbol_eq_zero p q k ξ h0 hSGH
  · intro h_ne
    rw [isSchwartzGloballyHypoelliptic_iff]
    rintro u ⟨f, hf⟩
    have h_ne' : ∀ (k : ℤ) (ξ : ℝ),
        p.eval (Complex.I * (ξ : ℂ)) + q.eval (Complex.I * (k : ℂ)) ≠ 0 := fun k ξ ↦ by
      simpa only [eval_fourierSymbolPoly] using h_ne k ξ
    obtain ⟨ε, hε, hlb⟩ := exists_pos_lower_bound_fourierSymbol_add p q h_line h_ne'
    let S : ℤ → ℝ → ℂ := fun k r ↦
      (fourierSymbolPoly p).eval (r : ℂ) + (fourierSymbolPoly q).eval (k : ℂ)
    have hS_growth : ∀ k : ℤ, Function.HasTemperateGrowth (fun ξ : Euclid 1 ↦ S k (ξ 0)) :=
      fun k ↦ Function.HasTemperateGrowth.add (hasTemperateGrowth_euclid1_fourierSymbolPoly p)
        (Function.HasTemperateGrowth.const ((fourierSymbolPoly q).eval (k : ℂ)))
    have hS_smooth : ∀ k : ℤ, ContDiff ℝ ∞ (S k) := fun k ↦ by
      have hsingle : ContDiff ℝ ∞
          (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : Euclid 1)) := by
        have heq : (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : Euclid 1)) =
            (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ (fun _ : Fin 1 ↦ r) := by
          ext r i; fin_cases i; simp
        rw [heq]
        exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun _ ↦ contDiff_id)
      exact (hS_growth k).1.comp hsingle
    have hS_ne : ∀ (k : ℤ) (r : ℝ), S k r ≠ 0 := h_ne
    have hInv_deriv : ∀ β : ℕ, ∃ (K : ℝ) (D : ℕ), 0 ≤ K ∧
        ∀ (k : ℤ) (r : ℝ),
          ‖iteratedDeriv β (fun η ↦ (S k η)⁻¹) r‖ ≤ K * (1 + r ^ 2) ^ (D : ℝ) := by
      intro β
      obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedDeriv_div_fourierSymbol_add_le p hε β
      refine ⟨C * (2 : ℝ) ^ (β * (p.natDegree - 1)), β * (p.natDegree - 1), by positivity,
        fun k r ↦ ?_⟩
      let w : ℂ := q.eval (Complex.I * (k : ℂ))
      have hw : ∀ ξ : ℝ, ε ≤ ‖p.eval (Complex.I * (ξ : ℂ)) + w‖ := fun ξ ↦ hlb k ξ
      have h1 := hbound w hw (fun _ : ℝ ↦ (1 : ℂ)) contDiff_const r
      have hfun : (fun η : ℝ ↦ (S k η)⁻¹) =
          fun η : ℝ ↦ (1 : ℂ) / (p.eval (Complex.I * (η : ℂ)) + w) := by
        ext η
        simp only [S, w, eval_fourierSymbolPoly, one_div]
      have hsum_le :
          (∑ j ∈ Finset.range (β + 1), ‖iteratedDeriv j (fun _ : ℝ ↦ (1 : ℂ)) r‖) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0
          rw [iteratedDeriv_const_one_eq_zero hj0, norm_zero]
        · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ β))).elim
      have hpow : (1 + |r|) ^ (β * (p.natDegree - 1)) ≤
          (2 : ℝ) ^ (β * (p.natDegree - 1)) * (1 + r ^ 2) ^ ((β * (p.natDegree - 1) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        nlinarith [sq_nonneg (|r| - 1), sq_abs r]
      rw [hsum_le, mul_one] at h1
      rw [hfun]
      calc ‖iteratedDeriv β (fun η : ℝ ↦ (1 : ℂ) / (p.eval (Complex.I * (η : ℂ)) + w)) r‖
          ≤ C * (1 + |r|) ^ (β * (p.natDegree - 1)) := h1
        _ ≤ C * ((2 : ℝ) ^ (β * (p.natDegree - 1)) *
              (1 + r ^ 2) ^ ((β * (p.natDegree - 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hC.le
        _ = (C * (2 : ℝ) ^ (β * (p.natDegree - 1))) *
              (1 + r ^ 2) ^ ((β * (p.natDegree - 1) : ℕ) : ℝ) := by ring
    refine isRegularSchwartzDistrib_of_polySymbol_dvd u f S hS_smooth hS_growth hS_ne hInv_deriv ?_
    intro k ψ
    rw [← distribMixedPartialFourier_constCoeffPolyOp p q u k ψ, hf]

/-- Erratum 3 counterexample to the literal statement of Theorem 3.1 (`arXiv:2306.15578v1`,
Section 3.1, lines 468–474):
for $p(X) = X^2 + 1$ and $q(X) = X^2 + 1$, both polynomials are non-constant with real
coefficients and $\{ (k, \xi) \in \mathbb{Z} \times \mathbb{R} \mid p(\xi) + q(k) = 0 \} =
\emptyset$, yet $p(i \cdot 1) + q(i \cdot 1) = 0$, so $L = (\partial_x^2 + 1) +
(\partial_t^2 + 1)$ is not Schwartz globally hypoelliptic. -/
theorem theorem3_1_literal_counterexample :
    ∃ p q : ℂ[X],
      1 ≤ p.natDegree ∧ 1 ≤ q.natDegree ∧ HasRealCoeffs p ∧ HasRealCoeffs q ∧
      {z : ℤ × ℝ | p.eval (z.2 : ℂ) + q.eval (z.1 : ℂ) = 0} = ∅ ∧
      ¬ IsSchwartzGloballyHypoelliptic (constCoeffPolyOp p q) := by
  let p : ℂ[X] := Polynomial.X ^ 2 + 1
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hp_real : HasRealCoeffs p := fun n ↦ by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Complex.add_im]
    split_ifs <;> simp
  refine ⟨p, p, by omega, by omega, hp_real, hp_real, ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨k, ξ⟩ h0
    simp only [Set.mem_ofPred_eq] at h0
    have hre := congr_arg Complex.re h0
    simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_intCast, Complex.add_re, Complex.ofReal_re,
      Complex.one_re, Complex.zero_re] at hre
    nlinarith [sq_nonneg ξ, sq_nonneg (k : ℝ)]
  · apply not_isSchwartzGloballyHypoelliptic_constCoeffPolyOp_of_symbol_eq_zero p p 1 1
    simp [p, eval_fourierSymbolPoly, Complex.I_sq]

/-! ### Section 3: First-Order Constant-Coefficient Operators (Corollary 3.1) -/

/-- First-order constant-coefficient linear differential operator
$L = c_1 \partial_t + c_2 \partial_x + c_3$ on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$. -/
@[expose] def firstOrderConstOp (c₁ c₂ c₃ : ℂ) :
    TorusEuclidDistrib 1 1 →L[ℂ] TorusEuclidDistrib 1 1 :=
  c₁ • distribPderivTCLM 1 1 0 + c₂ • distribPderivXCLM 1 1 0 +
    c₃ • ContinuousLinearMap.id ℂ (TorusEuclidDistrib 1 1)

/-- Unfolding lemma for `firstOrderConstOp`. -/
theorem firstOrderConstOp_def (c₁ c₂ c₃ : ℂ) :
    firstOrderConstOp c₁ c₂ c₃ =
      c₁ • distribPderivTCLM 1 1 0 + c₂ • distribPderivXCLM 1 1 0 +
        c₃ • ContinuousLinearMap.id ℂ (TorusEuclidDistrib 1 1) := rfl

/-- Realization of `firstOrderConstOp c₁ c₂ c₃` as a separable polynomial differential operator
$p(\partial_x) + q(\partial_t)$ with $p(X) = c_2 X + c_3$ and $q(X) = c_1 X$. -/
theorem firstOrderConstOp_eq_constCoeffPolyOp (c₁ c₂ c₃ : ℂ) :
    firstOrderConstOp c₁ c₂ c₃ =
      constCoeffPolyOp
        (Polynomial.C c₂ * Polynomial.X + Polynomial.C c₃)
        (Polynomial.C c₁ * Polynomial.X) := by
  let p : ℂ[X] := Polynomial.C c₂ * Polynomial.X + Polynomial.C c₃
  let q : ℂ[X] := Polynomial.C c₁ * Polynomial.X
  have hp_deg1 : p.natDegree ≤ 1 := by dsimp [p]; compute_degree!
  have hq_deg1 : q.natDegree ≤ 1 := by dsimp [q]; compute_degree!
  have hp_deg : p.natDegree + 1 ≤ 2 := Nat.succ_le_succ hp_deg1
  have hq_deg : q.natDegree + 1 ≤ 2 := Nat.succ_le_succ hq_deg1
  have hp_eq : polyPderivX p =
      c₂ • distribPderivXCLM 1 1 0 +
        c₃ • ContinuousLinearMap.id ℂ (TorusEuclidDistrib 1 1) := by
    rw [polyPderivX_def,
      Finset.sum_subset (Finset.range_mono hp_deg) (fun j _ hj ↦ by
        simp only [Finset.mem_range, not_lt] at hj
        have hc0 : p.coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hj)
        rw [hc0, zero_smul]),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc0 : p.coeff 0 = c₃ := by simp [p]
    have hc1 : p.coeff 1 = c₂ := by simp [p]
    rw [hc0, hc1, pow_zero, pow_one, add_comm]
    rfl
  have hq_eq : polyPderivT q = c₁ • distribPderivTCLM 1 1 0 := by
    rw [polyPderivT_def,
      Finset.sum_subset (Finset.range_mono hq_deg) (fun j _ hj ↦ by
        simp only [Finset.mem_range, not_lt] at hj
        have hc0 : q.coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hj)
        rw [hc0, zero_smul]),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc0 : q.coeff 0 = 0 := by simp [q]
    have hc1 : q.coeff 1 = c₁ := by simp [q]
    rw [hc0, hc1, zero_smul, zero_add, pow_one]
  rw [firstOrderConstOp_def, constCoeffPolyOp_def, hp_eq, hq_eq]
  abel

/-- Corollary 3.1 (`arXiv:2306.15578`, Section 3.1, `\label{coro_cte_cases}`, lines 527–536):
a first-order constant-coefficient linear differential operator
$L = c_1 \partial_t + c_2 \partial_x + c_3$ on $\mathbb{T}^1 \times \mathbb{R}$ is Schwartz
globally hypoelliptic if and only if
$$Z := \{ (k, \xi) \in \mathbb{Z} \times \mathbb{R} \mid
c_1 k + c_2 \xi - i c_3 = 0 \} = \emptyset.$$
-/
theorem isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff (c₁ c₂ c₃ : ℂ) :
    IsSchwartzGloballyHypoelliptic (firstOrderConstOp c₁ c₂ c₃) ↔
      {(k, ξ) : ℤ × ℝ | firstOrderReducedSymbol c₁ c₂ c₃ k ξ = 0} = ∅ := by
  let p : ℂ[X] := Polynomial.C c₂ * Polynomial.X + Polynomial.C c₃
  let q : ℂ[X] := Polynomial.C c₁ * Polynomial.X
  have hsym : ∀ (k : ℤ) (ξ : ℝ),
      (fourierSymbolPoly p).eval (ξ : ℂ) + (fourierSymbolPoly q).eval (k : ℂ) =
        firstOrderFullSymbol c₁ c₂ c₃ k ξ := fun k ξ ↦ by
    simp only [p, q, eval_fourierSymbolPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, firstOrderFullSymbol_apply]
    ring
  rw [firstOrderConstOp_eq_constCoeffPolyOp, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, Prod.forall, ← firstOrderFullSymbol_eq_zero_iff]
  constructor
  · intro hSGH k ξ h0
    apply not_isSchwartzGloballyHypoelliptic_constCoeffPolyOp_of_symbol_eq_zero p q k ξ
      ((hsym k ξ).trans h0)
    exact hSGH
  · intro h_ne
    rw [isSchwartzGloballyHypoelliptic_iff]
    rintro u ⟨f, hf⟩
    obtain ⟨ε, hε, hlb⟩ := exists_pos_lower_bound_firstOrderFullSymbol c₁ c₂ c₃ h_ne
    let S : ℤ → ℝ → ℂ := fun k r ↦ firstOrderFullSymbol c₁ c₂ c₃ k r
    have hS_growth : ∀ k : ℤ, Function.HasTemperateGrowth (fun ξ : Euclid 1 ↦ S k (ξ 0)) :=
      fun k ↦ by
        have hfn : (fun ξ : Euclid 1 ↦ S k (ξ 0)) =
            fun ξ : Euclid 1 ↦
              (fourierSymbolPoly p).eval (ξ 0 : ℂ) + (fourierSymbolPoly q).eval (k : ℂ) :=
          funext fun ξ ↦ (hsym k (ξ 0)).symm
        rw [hfn]
        exact Function.HasTemperateGrowth.add (hasTemperateGrowth_euclid1_fourierSymbolPoly p)
          (Function.HasTemperateGrowth.const ((fourierSymbolPoly q).eval (k : ℂ)))
    have hS_smooth : ∀ k : ℤ, ContDiff ℝ ∞ (S k) := fun k ↦ by
      have hsingle : ContDiff ℝ ∞
          (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : Euclid 1)) := by
        have heq : (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : Euclid 1)) =
            (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ (fun _ : Fin 1 ↦ r) := by
          ext r i; fin_cases i; simp
        rw [heq]
        exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun _ ↦ contDiff_id)
      exact (hS_growth k).1.comp hsingle
    have hInv_deriv : ∀ β : ℕ, ∃ (K : ℝ) (D : ℕ), 0 ≤ K ∧
        ∀ (k : ℤ) (r : ℝ),
          ‖iteratedDeriv β (fun η ↦ (S k η)⁻¹) r‖ ≤ K * (1 + r ^ 2) ^ (D : ℝ) := by
      intro β
      obtain ⟨C, hC, hbound⟩ :=
        exists_norm_iteratedDeriv_div_firstOrderFullSymbol_le c₁ c₂ c₃ h_ne β
      refine ⟨C, 0, hC.le, fun k r ↦ ?_⟩
      have h1 := hbound k (fun _ : ℝ ↦ (1 : ℂ)) contDiff_const r
      have hfun : (fun η : ℝ ↦ (S k η)⁻¹) =
          fun η : ℝ ↦ (1 : ℂ) / firstOrderFullSymbol c₁ c₂ c₃ k η := by
        ext η; simp [S, one_div]
      have hsum_le :
          (∑ j ∈ Finset.range (β + 1), ‖iteratedDeriv j (fun _ : ℝ ↦ (1 : ℂ)) r‖) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0
          rw [iteratedDeriv_const_one_eq_zero hj0, norm_zero]
        · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ β))).elim
      rw [hsum_le, mul_one] at h1
      rw [hfun]
      simpa using h1
    refine isRegularSchwartzDistrib_of_polySymbol_dvd u f S hS_smooth hS_growth h_ne hInv_deriv ?_
    intro k ψ
    have hmul_eq : SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclid 1 ↦ S k (ξ 0)) ψ =
        SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Euclid 1 ↦
            (fourierSymbolPoly p).eval (ξ 0 : ℂ) + (fourierSymbolPoly q).eval (k : ℂ)) ψ := by
      congr 2; exact funext fun (ξ : Euclid 1) ↦ (hsym k (ξ 0)).symm
    rw [hmul_eq, ← distribMixedPartialFourier_constCoeffPolyOp p q u k ψ, hf]

/-! ### Section 4: Normal Forms of First-Order Operators (Corollary 3.2) -/

/-- Corollary 3.2, part 1 (`arXiv:2306.15578`, Section 3.1, `\label{coro1}`, lines 586–594):
for $a, b \in \mathbb{R}$ and $q \in \mathbb{C}$, $L = \partial_t + (a + ib)\partial_x + q$ on
$\mathbb{T}^1 \times \mathbb{R}$ is Schwartz globally hypoelliptic if and only if:
* $b \neq 0$ and $a \frac{\mathrm{Re}(q)}{b} + \mathrm{Im}(q) \notin \mathbb{Z}$, or
* $b = 0$ and $\mathrm{Re}(q) \neq 0$, or
* $b = \mathrm{Re}(q) = a = 0$ and $\mathrm{Im}(q) \notin \mathbb{Z}$. -/
theorem isSchwartzGloballyHypoelliptic_firstOrderT_iff (a b : ℝ) (q : ℂ) :
    IsSchwartzGloballyHypoelliptic
        (firstOrderConstOp 1 ((a : ℂ) + Complex.I * (b : ℂ)) q) ↔
      (b ≠ 0 ∧ a * (q.re / b) + q.im ∉ Set.range (Int.cast : ℤ → ℝ)) ∨
      (b = 0 ∧ q.re ≠ 0) ∨
      (b = 0 ∧ q.re = 0 ∧ a = 0 ∧ q.im ∉ Set.range (Int.cast : ℤ → ℝ)) := by
  rw [isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff, firstOrderT_zeroSet_eq_empty_iff]

/-- Real-coefficient specialization ($b = 0$) of Corollary 3.2, part 1:
for $a \in \mathbb{R}$ and $q \in \mathbb{C}$, $L_0 = \partial_t + a\partial_x + q$ is Schwartz
globally hypoelliptic if and only if $\mathrm{Re}(q) \neq 0$, or $\mathrm{Re}(q) = a = 0$ and
$\mathrm{Im}(q) \notin \mathbb{Z}$. -/
theorem isSchwartzGloballyHypoelliptic_firstOrderT_real_iff (a : ℝ) (q : ℂ) :
    IsSchwartzGloballyHypoelliptic (firstOrderConstOp 1 (a : ℂ) q) ↔
      q.re ≠ 0 ∨ (q.re = 0 ∧ a = 0 ∧ q.im ∉ Set.range (Int.cast : ℤ → ℝ)) := by
  simpa using isSchwartzGloballyHypoelliptic_firstOrderT_iff a 0 q

/-- Corollary 3.2, part 2 (`arXiv:2306.15578`, Section 3.1, `\label{coro1}`, lines 595–601):
for $a, b \in \mathbb{R}$ and $q \in \mathbb{C}$, $\tilde{L} = (a + ib)\partial_t + \partial_x + q$
on $\mathbb{T}^1 \times \mathbb{R}$ is Schwartz globally hypoelliptic if and only if:
* $b \neq 0$ and $\frac{\mathrm{Re}(q)}{b} \notin \mathbb{Z}$, or
* $b = 0$ and $\mathrm{Re}(q) \neq 0$. -/
theorem isSchwartzGloballyHypoelliptic_firstOrderX_iff (a b : ℝ) (q : ℂ) :
    IsSchwartzGloballyHypoelliptic
        (firstOrderConstOp ((a : ℂ) + Complex.I * (b : ℂ)) 1 q) ↔
      (b ≠ 0 ∧ q.re / b ∉ Set.range (Int.cast : ℤ → ℝ)) ∨
      (b = 0 ∧ q.re ≠ 0) := by
  rw [isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff, firstOrderX_zeroSet_eq_empty_iff]

/-! ### Section 5: Integer-Coefficient Operators and Erratum 4 (Example 3.1) -/

/-- Example 3.1, second operator (`arXiv:2306.15578`, Section 3.1, `\label{exe1}`, lines 618–628):
for integers $a, b, \mathrm{Re}(q), \mathrm{Im}(q) \in \mathbb{Z}$ with $b \neq 0$, the operator
$L_2 = (a + bi)\partial_t + \partial_x + (\mathrm{Re}(q) + i\,\mathrm{Im}(q))$ is Schwartz
globally hypoelliptic on $\mathbb{T}^1 \times \mathbb{R}$ if and only if $b \nmid \mathrm{Re}(q)$.
-/
theorem example3_1_operator2_iff (a b qRe qIm : ℤ) (hb : b ≠ 0) :
    IsSchwartzGloballyHypoelliptic
        (firstOrderConstOp ((a : ℂ) + Complex.I * (b : ℂ)) 1
          ((qRe : ℂ) + Complex.I * (qIm : ℂ))) ↔
      ¬ (b ∣ qRe) := by
  rw [isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, Prod.forall]
  exact forall_firstOrderX_int_symbol_ne_zero_iff a b qRe qIm hb

/-- Example 3.1, first operator (`arXiv:2306.15578`, Section 3.1, `\label{exe1}`, lines 618–628,
corrected per Erratum 4): for integers $a, b, \mathrm{Re}(q), \mathrm{Im}(q) \in \mathbb{Z}$ with
$b \neq 0$, $L_1 = \partial_t + (a + bi)\partial_x + (\mathrm{Re}(q) + i\,\mathrm{Im}(q))$ is
Schwartz globally hypoelliptic on $\mathbb{T}^1 \times \mathbb{R}$ if and only if
$b \nmid a\,\mathrm{Re}(q)$. -/
theorem example3_1_operator1_iff (a b qRe qIm : ℤ) (hb : b ≠ 0) :
    IsSchwartzGloballyHypoelliptic
        (firstOrderConstOp 1 ((a : ℂ) + Complex.I * (b : ℂ))
          ((qRe : ℂ) + Complex.I * (qIm : ℂ))) ↔
      ¬ (b ∣ a * qRe) := by
  rw [isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, Prod.forall]
  exact forall_firstOrderT_int_symbol_ne_zero_iff a b qRe qIm hb

/-- Under the coprimality hypothesis $\gcd(a, b) = 1$, the SGH criterion for $L_1$ in Example 3.1
reduces to $b \nmid \mathrm{Re}(q)$. -/
theorem example3_1_operator1_iff_of_isCoprime {a b : ℤ} (hcop : IsCoprime a b)
    (qRe qIm : ℤ) (hb : b ≠ 0) :
    IsSchwartzGloballyHypoelliptic
        (firstOrderConstOp 1 ((a : ℂ) + Complex.I * (b : ℂ))
          ((qRe : ℂ) + Complex.I * (qIm : ℂ))) ↔
      ¬ (b ∣ qRe) := by
  rw [isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, Prod.forall]
  exact forall_firstOrderT_int_symbol_ne_zero_iff_of_isCoprime hcop qRe qIm hb

/-- Erratum 4 counterexample to Example 3.1 (`arXiv:2306.15578v1`, Section 3.1, lines 618–628):
for $a = 2, b = 2, q = 1$, one has $b \neq 0$ and $2 \nmid 1$, yet
$L_1 = \partial_t + (2 + 2i)\partial_x + 1$ is not Schwartz globally hypoelliptic on
$\mathbb{T}^1 \times \mathbb{R}$. -/
theorem example3_1_operator1_counterexample :
    (2 : ℤ) ≠ 0 ∧ ¬ ((2 : ℤ) ∣ (1 : ℤ)) ∧
      ¬ IsSchwartzGloballyHypoelliptic
        (firstOrderConstOp 1 ((2 : ℂ) + Complex.I * (2 : ℂ)) 1) := by
  obtain ⟨hb, hndvd, hred, _⟩ := firstOrderT_int_symbol_counterexample
  refine ⟨hb, hndvd, ?_⟩
  rw [isSchwartzGloballyHypoelliptic_firstOrderConstOp_iff, Set.eq_empty_iff_forall_notMem]
  intro hemp
  exact hemp (-1, (1 / 2 : ℝ)) hred

end

end Papers.arxiv_2306_15578
