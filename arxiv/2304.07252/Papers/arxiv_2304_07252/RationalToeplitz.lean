module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, André Guimarães,
   Jonathan R. Partington, "Paired operators and paired kernels", arXiv:2304.07252v2,
   https://arxiv.org/abs/2304.07252v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Papers.arxiv_2304_07252.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Rational Toeplitz-Like Operators vs. Bounded Paired Kernels

Formalizes the Groenewald–ter Horst–Jaftha–Ran class of unbounded Toeplitz-like operators $T_\omega$
with complex rational symbols on $H^2(\mathbb{T})$, their dense domains and kernels, the paired
operator reformulation $S_{\phi, -p}$ for symbols $\omega = \phi / p$ with polynomial denominator
having all zeros on $\mathbb{T}$, and the comparison at $\omega(z) = 1 / (z - 1)$ showing that the
rational Toeplitz-like kernel equals $\mathbb{C} \cdot 1$ whereas $\ker S_{1, 1 - z} = \{0\}$, in
Lean with standard axioms, following Section 7 of M. C. Câmara, A. Guimarães, and J. R. Partington,
*Paired operators and paired kernels* (`arXiv:2304.07252`).

## Main declarations

- `Papers.«arxiv-2304.07252».IsStrictlyProperCircleRational`,
  `Papers.«arxiv-2304.07252».rationalToeplitzDomain`,
  `Papers.«arxiv-2304.07252».rationalToeplitz_l2_part_unique`,
  `Papers.«arxiv-2304.07252».rationalToeplitzOp`,
  `Papers.«arxiv-2304.07252».coe_rationalToeplitzOp_apply`
- `Papers.«arxiv-2304.07252».hardyBasis_mem_rationalToeplitzDomain`,
  `Papers.«arxiv-2304.07252».dense_rationalToeplitzDomain`
- `Papers.«arxiv-2304.07252».rationalToeplitzKernel`,
  `Papers.«arxiv-2304.07252».rationalToeplitzKernel_eq_map_ker`
- `Papers.«arxiv-2304.07252».polyToCircleLinf`,
  `Papers.«arxiv-2304.07252».mem_pairedKernel_neg_polyToCircleLinf_iff`,
  `Papers.«arxiv-2304.07252».mem_pairedKernel_neg_polyToCircleLinf_ae_div_iff`
- `Papers.«arxiv-2304.07252».rationalToeplitzKernelAtOne`,
  `Papers.«arxiv-2304.07252».pairedKernel_one_one_sub_circleZ_eq_bot`,
  `Papers.«arxiv-2304.07252».rationalToeplitzKernelAtOne_eq_span`,
  `Papers.«arxiv-2304.07252».finrank_rationalToeplitzKernelAtOne_and_pairedKernel`

## Source correspondence

- Section 7, Groenewald–ter Horst–Jaftha–Ran rational Toeplitz-like operator $T_\omega$, dense
  polynomial domain, and kernel (`main.tex` lines 901–910): `IsStrictlyProperCircleRational`,
  `rationalToeplitzDomain`, `rationalToeplitz_l2_part_unique`, `rationalToeplitzOp`,
  `coe_rationalToeplitzOp_apply`, `hardyBasis_mem_rationalToeplitzDomain`,
  `dense_rationalToeplitzDomain`, `rationalToeplitzKernel`, `rationalToeplitzKernel_eq_map_ker`.
- Section 7, paired-operator formulation $S_{\phi, -p}$ for $\omega = \phi / p$ with all zeros of
  $p$ on $\mathbb{T}$ (`main.tex` lines 913–919): `polyToCircleLinf`,
  `mem_pairedKernel_neg_polyToCircleLinf_iff`, `mem_pairedKernel_neg_polyToCircleLinf_ae_div_iff`.
- Section 7, explicit comparison at $\omega(z) = 1 / (z - 1)$ (`main.tex` lines 920–928):
  `rationalToeplitzKernelAtOne`, `pairedKernel_one_one_sub_circleZ_eq_bot`,
  `rationalToeplitzKernelAtOne_eq_span`, `finrank_rationalToeplitzKernelAtOne_and_pairedKernel`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Polynomial Submodule
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2304_07252

/-! ### Private circle, Haar measure, and $L^2(\mathbb{T})$ pole-cancellation helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma volume_eq_muT : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma continuous_toC : Continuous toC :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private lemma muT_singleton (t₀ : UnitAddCircle) : μT {t₀} = 0 := by
  rw [← Metric.closedBall_zero, ← volume_eq_muT, AddCircle.volume_closedBall]
  simp

private lemma ae_toC_ne (ζ : ℂ) : ∀ᵐ t ∂μT, toC t ≠ ζ := by
  rw [ae_iff]
  by_cases h : ∃ t₀ : UnitAddCircle, toC t₀ = ζ
  · obtain ⟨t₀, ht₀⟩ := h
    refine measure_mono_null (fun t ht ↦ ?_) (muT_singleton t₀)
    simp only [Set.mem_ofPred_eq, not_not] at ht
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (ht.trans ht₀.symm))
  · push Not at h
    have hemp : {a : UnitAddCircle | ¬toC a ≠ ζ} = ∅ := by
      ext t
      simp [h t]
    rw [hemp, measure_empty]

private lemma ae_eval_toC_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᵐ t ∂μT, p.eval (toC t) ≠ 0 := by
  have hae : ∀ᵐ t ∂μT, ∀ ζ ∈ p.roots.toFinset, toC t ≠ ζ :=
    (ae_ball_iff p.roots.toFinset.countable_toSet).mpr fun ζ _ ↦ ae_toC_ne ζ
  filter_upwards [hae] with t ht h0
  exact ht (toC t) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0)) rfl

private lemma norm_circleExp_sub_one_le (y : ℝ) : ‖(Circle.exp y : ℂ) - 1‖ ≤ |y| := by
  have hderiv : ∀ x : ℝ, x ∈ Set.univ →
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := fun x _ ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp
  have hbound : ∀ x : ℝ, x ∈ Set.univ → ‖Complex.exp ((x : ℂ) * Complex.I) * Complex.I‖ ≤ 1 :=
    fun x _ ↦ by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hbound convex_univ (Set.mem_univ (0 : ℝ))
    (Set.mem_univ y)
  simpa [Circle.coe_exp, Real.dist_eq] using hlip

private lemma norm_toC_sub_le_of_mem_ball {t t₀ : UnitAddCircle} {r : ℝ}
    (ht : t ∈ Metric.ball t₀ r) : ‖toC t - toC t₀‖ ≤ 2 * Real.pi * r := by
  rw [Metric.mem_ball, dist_eq_norm] at ht
  obtain ⟨x, hx_eq, hx_norm⟩ := QuotientAddGroup.norm_lt_iff.mp ht
  have hsub : toC t - toC t₀ = toC t₀ * ((Circle.exp (2 * Real.pi * x) : ℂ) - 1) := by
    dsimp only [toC]
    rw [show t = t₀ + (x : UnitAddCircle) by rw [hx_eq, add_sub_cancel],
      AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_apply_mk, div_one]
    ring
  calc ‖toC t - toC t₀‖ = ‖toC t₀‖ * ‖(Circle.exp (2 * Real.pi * x) : ℂ) - 1‖ := by
        rw [hsub, norm_mul]
    _ = ‖(Circle.exp (2 * Real.pi * x) : ℂ) - 1‖ := by rw [Circle.norm_coe, one_mul]
    _ ≤ |2 * Real.pi * x| := norm_circleExp_sub_one_le _
    _ = 2 * Real.pi * |x| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
    _ ≤ 2 * Real.pi * r := by
        rw [Real.norm_eq_abs] at hx_norm
        exact mul_le_mul_of_nonneg_left hx_norm.le Real.two_pi_pos.le

/-- No $L^2(\mathbb{T})$ function can agree almost everywhere on $\mathbb{T}$ with a rational
quotient $P / R$ when $R \ne 0$ vanishes at a unimodular point $\zeta_0 \in \mathbb{T}$ at which
$P(\zeta_0) \ne 0$. -/
private lemma not_ae_eq_div_of_circle_root {F : CircleL2} {P R : Polynomial ℂ} {ζ₀ : ℂ}
    (hR : R ≠ 0) (hζ₀_norm : ‖ζ₀‖ = 1) (hR_root : R.IsRoot ζ₀) (hP_ne : P.eval ζ₀ ≠ 0)
    (hae : ∀ᵐ t ∂μT, F t = P.eval (toC t) / R.eval (toC t)) : False := by
  obtain ⟨R₁, hR_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
  let z₀ : Circle := ⟨ζ₀, mem_sphere_zero_iff_norm.mpr hζ₀_norm⟩
  obtain ⟨t₀, ht₀_circ⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective z₀
  have ht₀ : toC t₀ = ζ₀ := by
    rw [AddCircle.homeomorphCircle_apply] at ht₀_circ
    exact congrArg (Subtype.val : Circle → ℂ) ht₀_circ
  have hcont_R₁ : Continuous (fun t : UnitAddCircle ↦ ‖R₁.eval (toC t)‖) :=
    continuous_norm.comp (R₁.continuous.comp continuous_toC)
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_R₁.continuousOn
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hR₁_le (t : UnitAddCircle) : ‖R₁.eval (toC t)‖ ≤ M := by
    have h0 := hM₀ t (Set.mem_univ t)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact h0.trans (le_max_right 1 M₀)
  have hR_le (t : UnitAddCircle) : ‖R.eval (toC t)‖ ≤ M * ‖toC t - toC t₀‖ := by
    rw [hR_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      norm_mul, ht₀, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR₁_le t) (norm_nonneg _)
  set c : ℝ := ‖P.eval ζ₀‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hP_ne)
  have hcont_P : ContinuousAt (fun t : UnitAddCircle ↦ ‖P.eval (toC t)‖) t₀ :=
    (continuous_norm.comp (P.continuous.comp continuous_toC)).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_P c hc_pos
  have hP_ge {t : UnitAddCircle} (ht : dist t t₀ < δ₀) : c ≤ ‖P.eval (toC t)‖ := by
    have hd := hδ₀ ht
    rw [Real.dist_eq, ht₀] at hd
    have hlt := (abs_lt.mp hd).1
    dsimp only [c] at hlt ⊢
    linarith
  set A : ℝ := c / (2 * Real.pi * M)
  have hA_pos : 0 < A := div_pos hc_pos (mul_pos Real.two_pi_pos hM_pos)
  set r : ℝ := min (min δ₀ (1 / 4)) ((A / (‖F‖ + 1)) ^ 2)
  have hr_pos : 0 < r :=
    lt_min (lt_min hδ₀_pos (by norm_num)) (sq_pos_of_pos (div_pos hA_pos (by positivity)))
  have hr_δ₀ : r ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_quarter : r ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_sq : r ≤ (A / (‖F‖ + 1)) ^ 2 := min_le_right _ _
  let B : Set UnitAddCircle := Metric.ball t₀ r
  set K : ℝ := A / r
  have hK_pos : 0 < K := div_pos hA_pos hr_pos
  have hind_le : ∀ᵐ t ∂μT, ‖B.indicator (fun _ : UnitAddCircle ↦ K) t‖ ≤ ‖F t‖ := by
    filter_upwards [hae, ae_eval_toC_ne_zero hR] with t hFt hRt
    by_cases htB : t ∈ B
    · rw [Set.indicator_of_mem htB, Real.norm_of_nonneg hK_pos.le, hFt, norm_div]
      have hdist_δ₀ : dist t t₀ < δ₀ := lt_of_lt_of_le (Metric.mem_ball.mp htB) hr_δ₀
      have hR_pos : 0 < ‖R.eval (toC t)‖ := norm_pos_iff.mpr hRt
      have hR_ub : ‖R.eval (toC t)‖ ≤ (2 * Real.pi * M) * r := by
        calc ‖R.eval (toC t)‖ ≤ M * ‖toC t - toC t₀‖ := hR_le t
          _ ≤ M * (2 * Real.pi * r) := mul_le_mul_of_nonneg_left (norm_toC_sub_le_of_mem_ball htB)
              hM_pos.le
          _ = (2 * Real.pi * M) * r := by ring
      have hK_eq : K = c / ((2 * Real.pi * M) * r) := by
        dsimp only [K, A]
        rw [div_div]
      rw [hK_eq]
      exact div_le_div₀ (norm_nonneg _) (hP_ge hdist_δ₀) hR_pos hR_ub
    · rw [Set.indicator_of_notMem htB, norm_zero]
      exact norm_nonneg _
  have hel1 : eLpNorm (B.indicator (fun _ : UnitAddCircle ↦ K)) 2 μT ≤ eLpNorm F 2 μT :=
    eLpNorm_mono_ae (measurable_const.indicator measurableSet_ball).aestronglyMeasurable hind_le
  have hel_ind : eLpNorm (B.indicator (fun _ : UnitAddCircle ↦ K)) 2 μT =
      ENNReal.ofReal K * (μT B) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet two_ne_zero
      ENNReal.ofNat_ne_top, Real.eNorm_eq_ofReal hK_pos.le]
    dsimp only [B]
    norm_num
  have hB_meas : ENNReal.ofReal r ≤ μT B := by
    have hsub : Metric.closedBall t₀ (r / 2) ⊆ B :=
      Metric.closedBall_subset_ball (half_lt_self hr_pos)
    calc ENNReal.ofReal r = ENNReal.ofReal (min 1 (2 * (r / 2))) := by
          congr 1
          rw [mul_div_cancel₀ _ two_ne_zero, eq_comm, min_eq_right_iff]
          linarith
      _ = μT (Metric.closedBall t₀ (r / 2)) := by
          rw [← volume_eq_muT, AddCircle.volume_closedBall]
      _ ≤ μT B := measure_mono hsub
  have hel_lb : ENNReal.ofReal (K * Real.sqrt r) ≤ eLpNorm F 2 μT := by
    have hrpow : (ENNReal.ofReal r) ^ (1 / 2 : ℝ) ≤ (μT B) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hB_meas (by positivity)
    calc ENNReal.ofReal (K * Real.sqrt r)
        = ENNReal.ofReal K * ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ENNReal.ofReal_mul hK_pos.le]
      _ = ENNReal.ofReal K * (ENNReal.ofReal r) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_pos hr_pos]
      _ ≤ ENNReal.ofReal K * (μT B) ^ (1 / 2 : ℝ) :=
          mul_le_mul_right hrpow _
      _ = eLpNorm (B.indicator (fun _ : UnitAddCircle ↦ K)) 2 μT := hel_ind.symm
      _ ≤ eLpNorm F 2 μT := hel1
  have hel_F : eLpNorm F 2 μT = ENNReal.ofReal ‖F‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top F).ne]
  rw [hel_F] at hel_lb
  have hreal_le : K * Real.sqrt r ≤ ‖F‖ :=
    (ENNReal.ofReal_le_ofReal_iff (norm_nonneg F)).mp hel_lb
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsqrt_le : Real.sqrt r ≤ A / (‖F‖ + 1) := by
    calc Real.sqrt r ≤ Real.sqrt ((A / (‖F‖ + 1)) ^ 2) := Real.sqrt_le_sqrt hr_sq
      _ = A / (‖F‖ + 1) := Real.sqrt_sq (div_nonneg hA_pos.le (by positivity))
  have hsq_r : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
  have hK_sqrt : K * Real.sqrt r = A / Real.sqrt r := by
    calc K * Real.sqrt r = (A / (Real.sqrt r * Real.sqrt r)) * Real.sqrt r := by
          dsimp only [K]; rw [hsq_r]
      _ = A / Real.sqrt r := by field_simp [hsqrt_pos.ne']
  have hgt : ‖F‖ + 1 ≤ K * Real.sqrt r := by
    rw [hK_sqrt, le_div_iff₀ hsqrt_pos]
    calc (‖F‖ + 1) * Real.sqrt r ≤ (‖F‖ + 1) * (A / (‖F‖ + 1)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = A := mul_div_cancel₀ A (by positivity)
  linarith

/-- If $F \in L^2(\mathbb{T})$ agrees almost everywhere on $\mathbb{T}$ with $P(z) / R(z)$, where
$R \ne 0$, $\deg P \le \deg R$, and all zeros of $R$ in $\mathbb{C}$ lie on $\mathbb{T}$, then
$P(z) / R(z)$ reduces almost everywhere to a constant $c \in \mathbb{C}$ (and $c = 0$ whenever
$\deg P < \deg R$). -/
private lemma exists_const_ae_eq_of_l2_eq_div_circle_roots :
    ∀ (n : ℕ) {F : CircleL2} {P R : Polynomial ℂ},
      R.natDegree = n → R ≠ 0 → P.degree ≤ R.degree →
      (∀ ζ : ℂ, R.eval ζ = 0 → ‖ζ‖ = 1) →
      (∀ᵐ t ∂μT, F t = P.eval (toC t) / R.eval (toC t)) →
      ∃ c : ℂ, (P.degree < R.degree → c = 0) ∧ (∀ᵐ t ∂μT, F t = c)
  | 0, F, P, R, hdeg, hR, hle, _, hae => by
      have hR_deg0 : R.degree = 0 := by
        rw [Polynomial.degree_eq_natDegree hR, hdeg]
        rfl
      rw [hR_deg0] at hle
      have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hle
      have hR_eq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      refine ⟨P.coeff 0 / R.coeff 0, fun hlt ↦ ?_, ?_⟩
      · rw [hR_deg0] at hlt
        have hP0 : P = 0 := by
          cases hp_deg : P.degree with
          | bot => exact Polynomial.degree_eq_bot.mp hp_deg
          | coe d =>
              exfalso
              rw [hp_deg] at hlt
              exact not_lt_of_ge (Nat.cast_nonneg d) (WithBot.coe_lt_coe.mp hlt)
        simp [hP0]
      · filter_upwards [hae] with t ht
        conv_lhs => rw [ht, hP_eq, hR_eq, Polynomial.eval_C, Polynomial.eval_C]
  | n + 1, F, P, R, hdeg, hR, hle, hroots, hae => by
      have hdeg_ne : R.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hR, hdeg]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      obtain ⟨ζ₀, hζ₀_root⟩ := IsAlgClosed.exists_root R hdeg_ne
      have hζ₀_norm : ‖ζ₀‖ = 1 := hroots ζ₀ hζ₀_root
      by_cases hP_zero : P.eval ζ₀ = 0
      · obtain ⟨P₁, hP_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hP_zero
        obtain ⟨R₁, hR_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hζ₀_root
        have hlin_ne : Polynomial.X - Polynomial.C ζ₀ ≠ 0 := Polynomial.X_sub_C_ne_zero ζ₀
        have hR₁_ne : R₁ ≠ 0 := right_ne_zero_of_mul (hR_fac ▸ hR)
        have hdeg₁ : R₁.natDegree = n := by
          have hd := congrArg Polynomial.natDegree hR_fac
          rw [hdeg, Polynomial.natDegree_mul hlin_ne hR₁_ne, Polynomial.natDegree_X_sub_C] at hd
          omega
        have hle₁ : P₁.degree ≤ R₁.degree := by
          by_cases hP₁ : P₁ = 0
          · simp [hP₁]
          · rw [hP_fac, hR_fac, Polynomial.degree_mul, Polynomial.degree_mul,
              Polynomial.degree_X_sub_C, WithBot.add_le_add_iff_left (by simp)] at hle
            exact hle
        have hlt_imp : P.degree < R.degree → P₁.degree < R₁.degree := fun hlt ↦ by
          by_cases hP₁ : P₁ = 0
          · rw [hP₁, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hR₁_ne]
            exact WithBot.bot_lt_coe _
          · rw [hP_fac, hR_fac, Polynomial.degree_mul, Polynomial.degree_mul,
              Polynomial.degree_X_sub_C] at hlt
            exact (WithBot.add_lt_add_iff_left (by simp)).mp hlt
        have hroots₁ (ζ : ℂ) (hζ : R₁.eval ζ = 0) : ‖ζ‖ = 1 :=
          hroots ζ (by rw [hR_fac, Polynomial.eval_mul, hζ, mul_zero])
        have hae₁ : ∀ᵐ t ∂μT, F t = P₁.eval (toC t) / R₁.eval (toC t) := by
          filter_upwards [hae, ae_toC_ne ζ₀] with t ht hne
          rw [ht, hP_fac, hR_fac, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C,
            mul_div_mul_left _ _ (sub_ne_zero.mpr hne)]
        obtain ⟨c, hc0, hc_ae⟩ :=
          exists_const_ae_eq_of_l2_eq_div_circle_roots n hdeg₁ hR₁_ne hle₁ hroots₁ hae₁
        exact ⟨c, fun hlt ↦ hc0 (hlt_imp hlt), hc_ae⟩
      · exact False.elim (not_ae_eq_div_of_circle_root hR hζ₀_norm hζ₀_root hP_zero hae)

/-! ### Strictly proper rational functions with poles on $\mathbb{T}$ -/

/-- Predicate asserting that the formal rational quotient $q / r$ of complex polynomials is
strictly proper ($\deg q < \deg r$, so $\lim_{z \to \infty} q(z)/r(z) = 0$) with $r \ne 0$ and all
zeros of $r$ in $\mathbb{C}$ lying on the unit circle $\mathbb{T}$. -/
def IsStrictlyProperCircleRational (q r : Polynomial ℂ) : Prop :=
  r ≠ 0 ∧ q.degree < r.degree ∧ ∀ ζ : ℂ, r.eval ζ = 0 → ‖ζ‖ = 1

/-- Explicit definition of `IsStrictlyProperCircleRational`. -/
theorem isStrictlyProperCircleRational_def (q r : Polynomial ℂ) :
    IsStrictlyProperCircleRational q r ↔
      r ≠ 0 ∧ q.degree < r.degree ∧ ∀ ζ : ℂ, r.eval ζ = 0 → ‖ζ‖ = 1 := by
  rfl

@[simp, grind =] theorem isStrictlyProperCircleRational_iff (q r : Polynomial ℂ) :
    IsStrictlyProperCircleRational q r ↔
      r ≠ 0 ∧ q.degree < r.degree ∧ ∀ ζ : ℂ, r.eval ζ = 0 → ‖ζ‖ = 1 := by
  rfl

private lemma isStrictlyProperCircleRational_zero_one :
    IsStrictlyProperCircleRational 0 1 :=
  ⟨one_ne_zero, by simp, fun ζ hζ ↦ absurd (by simp at hζ) (one_ne_zero : (1 : ℂ) ≠ 0)⟩

private lemma isStrictlyProperCircleRational_add {q₁ r₁ q₂ r₂ : Polynomial ℂ}
    (h₁ : IsStrictlyProperCircleRational q₁ r₁) (h₂ : IsStrictlyProperCircleRational q₂ r₂) :
    IsStrictlyProperCircleRational (q₁ * r₂ + q₂ * r₁) (r₁ * r₂) := by
  rcases h₁ with ⟨hr₁, hdeg₁, hroots₁⟩
  rcases h₂ with ⟨hr₂, hdeg₂, hroots₂⟩
  refine ⟨mul_ne_zero hr₁ hr₂, ?_, fun ζ hζ ↦ ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_mul, Polynomial.degree_mul]
      exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hr₂) hdeg₁
    · rw [Polynomial.degree_mul, Polynomial.degree_mul, add_comm (r₁.degree)]
      exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hr₁) hdeg₂
  · rw [Polynomial.eval_mul, mul_eq_zero] at hζ
    exact hζ.elim (hroots₁ ζ) (hroots₂ ζ)

private lemma isStrictlyProperCircleRational_smul (a : ℂ) {q r : Polynomial ℂ}
    (h : IsStrictlyProperCircleRational q r) :
    IsStrictlyProperCircleRational (Polynomial.C a * q) r := by
  rcases h with ⟨hr, hdeg, hroots⟩
  refine ⟨hr, lt_of_le_of_lt ?_ hdeg, hroots⟩
  calc (Polynomial.C a * q).degree
      ≤ (Polynomial.C a).degree + q.degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + q.degree := add_le_add_left Polynomial.degree_C_le _
    _ = q.degree := zero_add _

/-! ### Domain, well-definedness, density, and kernel of rational Toeplitz-like operators -/

/-- The Groenewald–ter Horst–Jaftha–Ran domain $\mathrm{dom}(T_\omega) \subseteq H^2(\mathbb{T})$
associated to the complex rational symbol $\omega = a_{\mathrm{poly}} / b_{\mathrm{poly}}$: those
$g_+ \in H^2(\mathbb{T})$ such that $(a_{\mathrm{poly}} / b_{\mathrm{poly}}) g_+ = f + q / r$
almost everywhere on $\mathbb{T}$ for some $f \in L^2(\mathbb{T})$ and strictly proper rational
$q / r$ with all poles on $\mathbb{T}$. -/
def rationalToeplitzDomain (a_poly b_poly : Polynomial ℂ) : Submodule ℂ TauCeti.HardySpace where
  carrier := {g_pos : TauCeti.HardySpace | ∃ (f : CircleL2) (q r : Polynomial ℂ),
    IsStrictlyProperCircleRational q r ∧
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
          (g_pos : CircleL2) t =
        f t + q.eval (AddCircle.toCircle t : ℂ) / r.eval (AddCircle.toCircle t : ℂ)}
  zero_mem' := ⟨0, 0, 1, isStrictlyProperCircleRational_zero_one, by
    filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t _
    simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, q₁, r₁, h₁, hae₁⟩ ⟨f₂, q₂, r₂, h₂, hae₂⟩
    refine ⟨f₁ + f₂, q₁ * r₂ + q₂ * r₁, r₁ * r₂, isStrictlyProperCircleRational_add h₁ h₂, ?_⟩
    filter_upwards [hae₁, hae₂, Lp.coeFn_add (g₁ : CircleL2) (g₂ : CircleL2), Lp.coeFn_add f₁ f₂,
      ae_eval_toC_ne_zero h₁.1, ae_eval_toC_ne_zero h₂.1]
      with t ht₁ ht₂ hg_add hf_add hr₁_ne hr₂_ne
    dsimp only [toC] at hr₁_ne hr₂_ne
    change (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
        (((g₁ : CircleL2) + (g₂ : CircleL2)) t) =
      (f₁ + f₂) t + (q₁ * r₂ + q₂ * r₁).eval (AddCircle.toCircle t : ℂ) /
        (r₁ * r₂).eval (AddCircle.toCircle t : ℂ)
    rw [hg_add, Pi.add_apply, mul_add, ht₁, ht₂, hf_add, Pi.add_apply, add_add_add_comm,
      div_add_div _ _ hr₁_ne hr₂_ne, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul]
    ring
  smul_mem' := by
    rintro c g ⟨f, q, r, h, hae⟩
    refine ⟨c • f, Polynomial.C c * q, r, isStrictlyProperCircleRational_smul c h, ?_⟩
    filter_upwards [hae, Lp.coeFn_smul c (g : CircleL2), Lp.coeFn_smul c f] with t ht hg_sm hf_sm
    change (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
        ((c • (g : CircleL2)) t) =
      (c • f) t + (Polynomial.C c * q).eval (AddCircle.toCircle t : ℂ) /
        r.eval (AddCircle.toCircle t : ℂ)
    rw [hg_sm, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc, ht, mul_add,
      hf_sm, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]

/-- Explicit membership characterization of `rationalToeplitzDomain`. -/
@[simp, grind =] theorem mem_rationalToeplitzDomain_iff
    (a_poly b_poly : Polynomial ℂ) (g_pos : TauCeti.HardySpace) :
    g_pos ∈ rationalToeplitzDomain a_poly b_poly ↔
      ∃ (f : CircleL2) (q r : Polynomial ℂ),
        IsStrictlyProperCircleRational q r ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
              (g_pos : CircleL2) t =
            f t + q.eval (AddCircle.toCircle t : ℂ) / r.eval (AddCircle.toCircle t : ℂ) := by
  rfl

/-- Uniqueness of the $L^2(\mathbb{T})$ component $f$ in the decomposition
$\omega g_+ = f + \rho$: because no nonzero strictly proper rational function with all poles on
$\mathbb{T}$ belongs to $L^2(\mathbb{T})$, $f$ is uniquely determined in $L^2(\mathbb{T})$. -/
theorem rationalToeplitz_l2_part_unique {a_poly b_poly : Polynomial ℂ}
    {g_pos : TauCeti.HardySpace} {f₁ f₂ : CircleL2} {q₁ r₁ q₂ r₂ : Polynomial ℂ}
    (h₁ : IsStrictlyProperCircleRational q₁ r₁) (h₂ : IsStrictlyProperCircleRational q₂ r₂)
    (hae₁ : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
          (g_pos : CircleL2) t =
        f₁ t + q₁.eval (AddCircle.toCircle t : ℂ) / r₁.eval (AddCircle.toCircle t : ℂ))
    (hae₂ : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
          (g_pos : CircleL2) t =
        f₂ t + q₂.eval (AddCircle.toCircle t : ℂ) / r₂.eval (AddCircle.toCircle t : ℂ)) :
    f₁ = f₂ := by
  have hdiff_rat : IsStrictlyProperCircleRational
      (q₂ * r₁ + (Polynomial.C (-1) * q₁) * r₂) (r₂ * r₁) :=
    isStrictlyProperCircleRational_add h₂ (isStrictlyProperCircleRational_smul (-1) h₁)
  rcases hdiff_rat with ⟨hr_ne, hlt, hroots⟩
  have hae_diff : ∀ᵐ t ∂μT, (f₁ - f₂) t =
      (q₂ * r₁ + (Polynomial.C (-1) * q₁) * r₂).eval (toC t) / (r₂ * r₁).eval (toC t) := by
    filter_upwards [hae₁, hae₂, Lp.coeFn_sub f₁ f₂, ae_eval_toC_ne_zero h₁.1,
      ae_eval_toC_ne_zero h₂.1] with t ht₁ ht₂ hsub hr₁_ne hr₂_ne
    have heq : f₁ t - f₂ t = q₂.eval (toC t) / r₂.eval (toC t) -
        q₁.eval (toC t) / r₁.eval (toC t) := by
      have h12 := ht₁.symm.trans ht₂
      linear_combination h12
    rw [hsub, Pi.sub_apply, heq, div_sub_div _ _ hr₂_ne hr₁_ne, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring
  obtain ⟨c, hc0, hc_ae⟩ := exists_const_ae_eq_of_l2_eq_div_circle_roots
    (r₂ * r₁).natDegree rfl hr_ne hlt.le hroots hae_diff
  rw [hc0 hlt] at hc_ae
  refine sub_eq_zero.mp (Lp.ext ?_)
  filter_upwards [hc_ae, Lp.coeFn_zero ℂ 2 μT] with t ht h0
  rw [ht, h0, Pi.zero_apply]

/-- The Groenewald–ter Horst–Jaftha–Ran rational Toeplitz-like linear operator
$T_\omega : \mathrm{dom}(T_\omega) \to H^2(\mathbb{T})$ defined by $T_\omega g_+ = P^+ f$ whenever
$\omega g_+ = f + \rho$ with $f \in L^2(\mathbb{T})$ and strictly proper $\rho$ having all poles
on $\mathbb{T}$. -/
def rationalToeplitzOp (a_poly b_poly : Polynomial ℂ) :
    rationalToeplitzDomain a_poly b_poly →ₗ[ℂ] TauCeti.HardySpace where
  toFun g := TauCeti.hardySubmodule.orthogonalProjectionOnto g.2.choose
  map_add' g₁ g₂ := by
    obtain ⟨q₁, r₁, h₁, hae₁⟩ := g₁.2.choose_spec
    obtain ⟨q₂, r₂, h₂, hae₂⟩ := g₂.2.choose_spec
    obtain ⟨q₁₂, r₁₂, h₁₂, hae₁₂⟩ := (g₁ + g₂).2.choose_spec
    have hae_sum : ∀ᵐ t ∂μT,
        (a_poly.eval (toC t) / b_poly.eval (toC t)) * (((g₁ + g₂ : _) : TauCeti.HardySpace) :
            CircleL2) t =
          (g₁.2.choose + g₂.2.choose) t +
            (q₁ * r₂ + q₂ * r₁).eval (toC t) / (r₁ * r₂).eval (toC t) := by
      filter_upwards [hae₁, hae₂, Lp.coeFn_add (g₁.1 : CircleL2) (g₂.1 : CircleL2),
        Lp.coeFn_add g₁.2.choose g₂.2.choose, ae_eval_toC_ne_zero h₁.1,
        ae_eval_toC_ne_zero h₂.1] with t ht₁ ht₂ hg_add hf_add hr₁_ne hr₂_ne
      dsimp only [toC] at hr₁_ne hr₂_ne
      change (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
          (((g₁.1 : CircleL2) + (g₂.1 : CircleL2)) t) =
        (g₁.2.choose + g₂.2.choose) t + (q₁ * r₂ + q₂ * r₁).eval (AddCircle.toCircle t : ℂ) /
          (r₁ * r₂).eval (AddCircle.toCircle t : ℂ)
      rw [hg_add, Pi.add_apply, mul_add, ht₁, ht₂, hf_add, Pi.add_apply, add_add_add_comm,
        div_add_div _ _ hr₁_ne hr₂_ne, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_mul]
      ring
    have hf_eq := rationalToeplitz_l2_part_unique h₁₂ (isStrictlyProperCircleRational_add h₁ h₂)
      hae₁₂ hae_sum
    rw [hf_eq, map_add]
  map_smul' c g := by
    obtain ⟨q, r, h, hae⟩ := g.2.choose_spec
    obtain ⟨qc, rc, hc, haec⟩ := (c • g).2.choose_spec
    have hae_sm : ∀ᵐ t ∂μT,
        (a_poly.eval (toC t) / b_poly.eval (toC t)) * (((c • g : _) : TauCeti.HardySpace) :
            CircleL2) t =
          (c • g.2.choose) t + (Polynomial.C c * q).eval (toC t) / r.eval (toC t) := by
      filter_upwards [hae, Lp.coeFn_smul c (g.1 : CircleL2), Lp.coeFn_smul c g.2.choose]
        with t ht hg_sm hf_sm
      change (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
          ((c • (g.1 : CircleL2)) t) =
        (c • g.2.choose) t + (Polynomial.C c * q).eval (AddCircle.toCircle t : ℂ) /
          r.eval (AddCircle.toCircle t : ℂ)
      rw [hg_sm, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc, ht, mul_add,
        hf_sm, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
    have hf_eq := rationalToeplitz_l2_part_unique hc (isStrictlyProperCircleRational_smul c h)
      haec hae_sm
    rw [RingHom.id_apply, hf_eq, map_smul]

/-- Formula $T_\omega g_+ = P^+ f$ for any decomposition $\omega g_+ = f + q / r$. -/
theorem coe_rationalToeplitzOp_apply {a_poly b_poly : Polynomial ℂ}
    (g : rationalToeplitzDomain a_poly b_poly) {f : CircleL2} {q r : Polynomial ℂ}
    (h : IsStrictlyProperCircleRational q r)
    (hae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
          ((g : TauCeti.HardySpace) : CircleL2) t =
        f t + q.eval (AddCircle.toCircle t : ℂ) / r.eval (AddCircle.toCircle t : ℂ)) :
    (rationalToeplitzOp a_poly b_poly g : CircleL2) = hardyProj f := by
  obtain ⟨q₀, r₀, h₀, hae₀⟩ := g.2.choose_spec
  have hf_eq : g.2.choose = f := rationalToeplitz_l2_part_unique h₀ h hae₀ hae
  change (TauCeti.hardySubmodule.orthogonalProjectionOnto g.2.choose : CircleL2) = hardyProj f
  rw [hf_eq, Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def]

/-! #### Splitting poles on $\mathbb{T}$ vs. off $\mathbb{T}$ and density of domain -/

private lemma split_circle_and_offCircle_roots :
    ∀ (n : ℕ) (p : Polynomial ℂ), p.natDegree = n → p ≠ 0 →
      ∃ p_on p_off : Polynomial ℂ,
        p = p_on * p_off ∧ p_on ≠ 0 ∧ p_off ≠ 0 ∧
        (∀ ζ : ℂ, p_on.eval ζ = 0 → ‖ζ‖ = 1) ∧
        (∀ ζ : ℂ, p_off.eval ζ = 0 → ‖ζ‖ ≠ 1)
  | 0, p, hdeg, hp =>
      ⟨1, p, (one_mul p).symm, one_ne_zero, hp,
        fun _ h0 ↦ absurd (by simp at h0) (one_ne_zero : (1 : ℂ) ≠ 0),
        fun ζ h0 ↦ by
          have hp_eq := Polynomial.eq_C_of_natDegree_eq_zero hdeg
          have hc0 : p.coeff 0 = 0 := by rwa [hp_eq, Polynomial.eval_C] at h0
          exact absurd (hp_eq.trans (by rw [hc0, map_zero])) hp⟩
  | n + 1, p, hdeg, hp => by
      have hdeg_ne : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp, hdeg]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      obtain ⟨ζ₀, hζ₀⟩ := IsAlgClosed.exists_root p hdeg_ne
      obtain ⟨p₁, hp_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hζ₀
      have hlin_ne : Polynomial.X - Polynomial.C ζ₀ ≠ 0 := Polynomial.X_sub_C_ne_zero ζ₀
      have hp₁_ne : p₁ ≠ 0 := right_ne_zero_of_mul (hp_fac ▸ hp)
      have hdeg₁ : p₁.natDegree = n := by
        have hd := congrArg Polynomial.natDegree hp_fac
        rw [hdeg, Polynomial.natDegree_mul hlin_ne hp₁_ne, Polynomial.natDegree_X_sub_C] at hd
        omega
      obtain ⟨p_on, p_off, hfac₁, hon_ne, hoff_ne, hon_r, hoff_r⟩ :=
        split_circle_and_offCircle_roots n p₁ hdeg₁ hp₁_ne
      by_cases hnorm : ‖ζ₀‖ = 1
      · refine ⟨(Polynomial.X - Polynomial.C ζ₀) * p_on, p_off,
          by rw [hp_fac, hfac₁, mul_assoc], mul_ne_zero hlin_ne hon_ne, hoff_ne,
          fun ζ h0 ↦ ?_, hoff_r⟩
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          mul_eq_zero, sub_eq_zero] at h0
        exact h0.elim (fun h ↦ h ▸ hnorm) (hon_r ζ)
      · refine ⟨p_on, (Polynomial.X - Polynomial.C ζ₀) * p_off,
          by rw [hp_fac, hfac₁]; ring, hon_ne, mul_ne_zero hlin_ne hoff_ne, hon_r,
          fun ζ h0 ↦ ?_⟩
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          mul_eq_zero, sub_eq_zero] at h0
        exact h0.elim (fun h ↦ h ▸ hnorm) (hoff_r ζ)

private lemma isCoprime_of_disjoint_roots {p q : Polynomial ℂ}
    (hdisj : ∀ ζ : ℂ, p.eval ζ = 0 → q.eval ζ = 0 → False) : IsCoprime p q := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set d := EuclideanDomain.gcd p q
  by_cases hd0 : d = 0
  · have hp0 : p = 0 := zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_left p q)
    have hq0 : q = 0 := zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_right p q)
    exact False.elim (hdisj 0 (by simp [hp0]) (by simp [hq0]))
  · by_cases hdeg : d.degree = 0
    · exact Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg
    · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root d hdeg
      obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left p q
      obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right p q
      have hpζ : p.eval ζ = 0 := by rw [hp', Polynomial.eval_mul, hζ, zero_mul]
      have hqζ : q.eval ζ = 0 := by rw [hq', Polynomial.eval_mul, hζ, zero_mul]
      exact False.elim (hdisj ζ hpζ hqζ)

private lemma memLp_of_continuous_unitAddCircle {F : UnitAddCircle → ℂ} (hF : Continuous F)
    (p : ℝ≥0∞) : MemLp F p μT := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable M
    (Eventually.of_forall fun t ↦ hM t (Set.mem_univ t))

/-- Every Hardy basis monomial $z^n$ ($n \in \mathbb{N}$) belongs to the domain of $T_\omega$ for
any complex rational symbol $\omega = a_{\mathrm{poly}} / b_{\mathrm{poly}}$ with
$b_{\mathrm{poly}} \ne 0$. -/
theorem hardyBasis_mem_rationalToeplitzDomain (a_poly : Polynomial ℂ) {b_poly : Polynomial ℂ}
    (hb : b_poly ≠ 0) (n : ℕ) :
    TauCeti.hardyBasis n ∈ rationalToeplitzDomain a_poly b_poly := by
  obtain ⟨b_on, b_off, hfac, hon_ne, hoff_ne, hon_roots, hoff_roots⟩ :=
    split_circle_and_offCircle_roots b_poly.natDegree b_poly rfl hb
  obtain ⟨u, v, huv⟩ := isCoprime_of_disjoint_roots (p := b_on) (q := b_off)
    (fun ζ h1 h2 ↦ hoff_roots ζ h2 (hon_roots ζ h1))
  let N : Polynomial ℂ := a_poly * Polynomial.X ^ n
  let Q : Polynomial ℂ := (N * v) / b_on
  let R : Polynomial ℂ := (N * v) % b_on
  have hdiv : b_on * Q + R = N * v := EuclideanDomain.div_add_mod (N * v) b_on
  have hR_proper : IsStrictlyProperCircleRational R b_on :=
    ⟨hon_ne, Polynomial.degree_mod_lt (N * v) hon_ne, hon_roots⟩
  have hoff_toC_ne (t : UnitAddCircle) : b_off.eval (toC t) ≠ 0 := fun h0 ↦
    hoff_roots (toC t) h0 (Circle.norm_coe _)
  let F_cont : UnitAddCircle → ℂ := fun t ↦
    (N * u).eval (toC t) / b_off.eval (toC t) + Q.eval (toC t)
  have hF_cont : Continuous F_cont :=
    (((N * u).continuous.comp continuous_toC).div (b_off.continuous.comp continuous_toC)
      hoff_toC_ne).add (Q.continuous.comp continuous_toC)
  have hF_mem : MemLp F_cont 2 μT := memLp_of_continuous_unitAddCircle hF_cont 2
  let f : CircleL2 := hF_mem.toLp F_cont
  rw [mem_rationalToeplitzDomain_iff]
  refine ⟨f, R, b_on, hR_proper, ?_⟩
  have hb_basis_ae : ∀ᵐ t ∂μT, ((TauCeti.hardyBasis n : TauCeti.HardySpace) : CircleL2) t =
      toC t ^ n := by
    rw [TauCeti.coe_hardyBasis, coe_fourierBasis]
    filter_upwards [coeFn_fourierLp (T := 1) 2 (n : ℤ)] with t ht
    rw [ht, fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  filter_upwards [hb_basis_ae, hF_mem.coeFn_toLp, ae_eval_toC_ne_zero hon_ne] with t hbt hft hon_t
  have hb_eval : b_poly.eval (toC t) = b_on.eval (toC t) * b_off.eval (toC t) := by
    rw [hfac, Polynomial.eval_mul]
  have hoff_t : b_off.eval (toC t) ≠ 0 := hoff_toC_ne t
  have huv_t : u.eval (toC t) * b_on.eval (toC t) + v.eval (toC t) * b_off.eval (toC t) = 1 := by
    have h1 := congrArg (Polynomial.eval (toC t)) huv
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using h1
  have hdiv_t : b_on.eval (toC t) * Q.eval (toC t) + R.eval (toC t) =
      N.eval (toC t) * v.eval (toC t) := by
    have h1 := congrArg (Polynomial.eval (toC t)) hdiv
    simpa only [Polynomial.eval_add, Polynomial.eval_mul] using h1
  have hN_t : a_poly.eval (toC t) * toC t ^ n = N.eval (toC t) := by
    simp [N]
  have hNu_t : (N * u).eval (toC t) = N.eval (toC t) * u.eval (toC t) := Polynomial.eval_mul
  change (a_poly.eval (toC t) / b_poly.eval (toC t)) *
      ((TauCeti.hardyBasis n : TauCeti.HardySpace) : CircleL2) t =
    f t + R.eval (toC t) / b_on.eval (toC t)
  rw [hbt, div_mul_eq_mul_div, hN_t, hb_eval, hft]
  dsimp only [F_cont]
  rw [hNu_t]
  field_simp [hon_t, hoff_t]
  linear_combination -N.eval (toC t) * huv_t - b_off.eval (toC t) * hdiv_t

/-- Every rational Toeplitz-like operator $T_\omega$ ($\omega = a_{\mathrm{poly}} /
b_{\mathrm{poly}}$, $b_{\mathrm{poly}} \ne 0$) is densely defined on $H^2(\mathbb{T})$. -/
theorem dense_rationalToeplitzDomain (a_poly : Polynomial ℂ) {b_poly : Polynomial ℂ}
    (hb : b_poly ≠ 0) :
    Dense (rationalToeplitzDomain a_poly b_poly : Set TauCeti.HardySpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← TauCeti.hardyBasis.dense_span]
  refine Submodule.topologicalClosure_mono ?_
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact hardyBasis_mem_rationalToeplitzDomain a_poly hb n

/-- The Groenewald–ter Horst–Jaftha–Ran rational Toeplitz-like kernel
$\ker T_\omega \subseteq H^2(\mathbb{T})$ for $\omega = a_{\mathrm{poly}} / b_{\mathrm{poly}}$:
those $g_+ \in H^2(\mathbb{T})$ satisfying $\omega g_+ = f_- + q / r$ a.e. on $\mathbb{T}$ for
some $f_- \in \overline{H^2_0(\mathbb{T})}$ and strictly proper $q / r$ with all poles on
$\mathbb{T}$. -/
def rationalToeplitzKernel (a_poly b_poly : Polynomial ℂ) : Submodule ℂ TauCeti.HardySpace where
  carrier := {g_pos : TauCeti.HardySpace | ∃ (f_neg : CircleL2) (q r : Polynomial ℂ),
    f_neg ∈ TauCeti.hardySubmoduleᗮ ∧ IsStrictlyProperCircleRational q r ∧
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
          (g_pos : CircleL2) t =
        f_neg t + q.eval (AddCircle.toCircle t : ℂ) / r.eval (AddCircle.toCircle t : ℂ)}
  zero_mem' := ⟨0, 0, 1, zero_mem _, isStrictlyProperCircleRational_zero_one, by
    filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t _
    simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, q₁, r₁, hf₁, h₁, hae₁⟩ ⟨f₂, q₂, r₂, hf₂, h₂, hae₂⟩
    refine ⟨f₁ + f₂, q₁ * r₂ + q₂ * r₁, r₁ * r₂, add_mem hf₁ hf₂,
      isStrictlyProperCircleRational_add h₁ h₂, ?_⟩
    filter_upwards [hae₁, hae₂, Lp.coeFn_add (g₁ : CircleL2) (g₂ : CircleL2), Lp.coeFn_add f₁ f₂,
      ae_eval_toC_ne_zero h₁.1, ae_eval_toC_ne_zero h₂.1]
      with t ht₁ ht₂ hg_add hf_add hr₁_ne hr₂_ne
    dsimp only [toC] at hr₁_ne hr₂_ne
    change (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
        (((g₁ : CircleL2) + (g₂ : CircleL2)) t) =
      (f₁ + f₂) t + (q₁ * r₂ + q₂ * r₁).eval (AddCircle.toCircle t : ℂ) /
        (r₁ * r₂).eval (AddCircle.toCircle t : ℂ)
    rw [hg_add, Pi.add_apply, mul_add, ht₁, ht₂, hf_add, Pi.add_apply, add_add_add_comm,
      div_add_div _ _ hr₁_ne hr₂_ne, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul]
    ring
  smul_mem' := by
    rintro c g ⟨f, q, r, hf, h, hae⟩
    refine ⟨c • f, Polynomial.C c * q, r, Submodule.smul_mem _ c hf,
      isStrictlyProperCircleRational_smul c h, ?_⟩
    filter_upwards [hae, Lp.coeFn_smul c (g : CircleL2), Lp.coeFn_smul c f] with t ht hg_sm hf_sm
    change (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
        ((c • (g : CircleL2)) t) =
      (c • f) t + (Polynomial.C c * q).eval (AddCircle.toCircle t : ℂ) /
        r.eval (AddCircle.toCircle t : ℂ)
    rw [hg_sm, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc, ht, mul_add,
      hf_sm, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]

/-- Explicit membership characterization of `rationalToeplitzKernel`. -/
@[simp, grind =] theorem mem_rationalToeplitzKernel_iff
    (a_poly b_poly : Polynomial ℂ) (g_pos : TauCeti.HardySpace) :
    g_pos ∈ rationalToeplitzKernel a_poly b_poly ↔
      ∃ (f_neg : CircleL2) (q r : Polynomial ℂ),
        f_neg ∈ TauCeti.hardySubmoduleᗮ ∧ IsStrictlyProperCircleRational q r ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          (a_poly.eval (AddCircle.toCircle t : ℂ) / b_poly.eval (AddCircle.toCircle t : ℂ)) *
              (g_pos : CircleL2) t =
            f_neg t + q.eval (AddCircle.toCircle t : ℂ) / r.eval (AddCircle.toCircle t : ℂ) := by
  rfl

/-- `rationalToeplitzKernel a_poly b_poly` coincides with the operator kernel of
`rationalToeplitzOp a_poly b_poly` inside $H^2(\mathbb{T})$. -/
theorem rationalToeplitzKernel_eq_map_ker (a_poly b_poly : Polynomial ℂ) :
    rationalToeplitzKernel a_poly b_poly =
      (LinearMap.ker (rationalToeplitzOp a_poly b_poly)).map
        (rationalToeplitzDomain a_poly b_poly).subtype := by
  ext g_pos
  simp only [mem_rationalToeplitzKernel_iff, Submodule.mem_map, LinearMap.mem_ker,
    Submodule.subtype_apply]
  constructor
  · rintro ⟨f_neg, q, r, hf_neg, h, hae⟩
    have hg_dom : g_pos ∈ rationalToeplitzDomain a_poly b_poly := ⟨f_neg, q, r, h, hae⟩
    refine ⟨⟨g_pos, hg_dom⟩, ?_, rfl⟩
    apply Subtype.ext
    rw [coe_rationalToeplitzOp_apply ⟨g_pos, hg_dom⟩ h hae, Submodule.coe_zero,
      (mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero f_neg).mp hf_neg]
  · rintro ⟨⟨g_pos', hg_dom⟩, hker, h_eq⟩
    dsimp only at h_eq
    rcases hg_dom with ⟨f, q, r, h, hae⟩
    have hP0 : hardyProj f = 0 := by
      have hc := congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) hker
      rw [coe_rationalToeplitzOp_apply ⟨g_pos', ⟨f, q, r, h, hae⟩⟩ h hae,
        Submodule.coe_zero] at hc
      exact hc
    subst h_eq
    exact ⟨f, q, r, (mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero f).mpr hP0, h, hae⟩

/-! ### Bounded paired-operator formulation $S_{\phi, -p}$ for $\omega = \phi / p$ -/

private def polyCircleFun (p : Polynomial ℂ) : UnitAddCircle → ℂ :=
  (fun x ↦ p.eval x) ∘ toC

private lemma continuous_polyCircleFun (p : Polynomial ℂ) : Continuous (polyCircleFun p) :=
  p.continuous.comp continuous_toC

/-- Ring homomorphism embedding $\mathbb{C}[X]$ into $L^\infty(\mathbb{T})$ by evaluating a complex
polynomial along the unit circle $t \mapsto \mathrm{toCircle}(t)$. -/
def polyToCircleLinf : Polynomial ℂ →+* CircleLinf where
  toFun p := (memLp_of_continuous_unitAddCircle (continuous_polyCircleFun p) ∞).toLp
    (polyCircleFun p)
  map_one' := Lp.ext <| by
    filter_upwards [(memLp_of_continuous_unitAddCircle
        (continuous_polyCircleFun 1) ∞).coeFn_toLp,
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht h1
    rw [ht, h1, polyCircleFun, Function.comp_apply, Polynomial.eval_one, Pi.one_apply]
  map_mul' p q := Lp.ext <| by
    filter_upwards [(memLp_of_continuous_unitAddCircle
        (continuous_polyCircleFun (p * q)) ∞).coeFn_toLp,
      Lp.coeFn_mul
        ((memLp_of_continuous_unitAddCircle (continuous_polyCircleFun p) ∞).toLp _)
        ((memLp_of_continuous_unitAddCircle (continuous_polyCircleFun q) ∞).toLp _),
      (memLp_of_continuous_unitAddCircle (continuous_polyCircleFun p) ∞).coeFn_toLp,
      (memLp_of_continuous_unitAddCircle (continuous_polyCircleFun q) ∞).coeFn_toLp]
      with t hmul_pq hmul hp hq
    rw [hmul_pq, hmul, Pi.mul_apply, hp, hq, polyCircleFun, polyCircleFun, polyCircleFun,
      Function.comp_apply, Function.comp_apply, Function.comp_apply, Polynomial.eval_mul]
  map_zero' := Lp.ext <| by
    filter_upwards [(memLp_of_continuous_unitAddCircle
        (continuous_polyCircleFun 0) ∞).coeFn_toLp,
      Lp.coeFn_zero ℂ ∞ μT] with t ht h0
    rw [ht, h0, polyCircleFun, Function.comp_apply, Polynomial.eval_zero, Pi.zero_apply]
  map_add' p q := Lp.ext <| by
    filter_upwards [(memLp_of_continuous_unitAddCircle
        (continuous_polyCircleFun (p + q)) ∞).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_of_continuous_unitAddCircle (continuous_polyCircleFun p) ∞).toLp _)
        ((memLp_of_continuous_unitAddCircle (continuous_polyCircleFun q) ∞).toLp _),
      (memLp_of_continuous_unitAddCircle (continuous_polyCircleFun p) ∞).coeFn_toLp,
      (memLp_of_continuous_unitAddCircle (continuous_polyCircleFun q) ∞).coeFn_toLp]
      with t hadd_pq hadd hp hq
    rw [hadd_pq, hadd, Pi.add_apply, hp, hq, polyCircleFun, polyCircleFun, polyCircleFun,
      Function.comp_apply, Function.comp_apply, Function.comp_apply, Polynomial.eval_add]

/-- Almost-everywhere evaluation formula for `polyToCircleLinf p`. -/
theorem coeFn_polyToCircleLinf (p : Polynomial ℂ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      polyToCircleLinf p t = p.eval (AddCircle.toCircle t : ℂ) :=
  (memLp_of_continuous_unitAddCircle (continuous_polyCircleFun p) ∞).coeFn_toLp

/-- `polyToCircleLinf` maps the indeterminate $X$ to the fundamental harmonic `circleZ`. -/
@[simp] theorem polyToCircleLinf_X : polyToCircleLinf Polynomial.X = circleZ := Lp.ext <| by
  filter_upwards [coeFn_polyToCircleLinf Polynomial.X, coeFn_fourierLp (T := 1) ∞ 1] with t hx hz
  rw [hx, Polynomial.eval_X, circleZ_def, hz, fourier_apply, one_zsmul]

private lemma mulOp_neg_apply (a : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator (-a) f = -Lp.multiplicationOperator a f := by
  rw [← neg_one_smul ℂ a, Lp.multiplicationOperator_smul, smul_apply, neg_one_smul]

/-- For any $\phi \in L^\infty(\mathbb{T})$ and $p \in \mathbb{C}[X]$, a vector $g \in
L^2(\mathbb{T})$ lies in the paired kernel $\ker S_{\phi, -p}$ if and only if
$\phi P^+ g = p P^- g$ in $L^2(\mathbb{T})$. -/
theorem mem_pairedKernel_neg_polyToCircleLinf_iff (φ : CircleLinf) (p : Polynomial ℂ)
    (g : CircleL2) :
    g ∈ pairedKernel φ (-polyToCircleLinf p) ↔
      Lp.multiplicationOperator φ (hardyProj g) =
        Lp.multiplicationOperator (polyToCircleLinf p) (cohardyProj g) := by
  rw [mem_pairedKernel_iff, mulOp_neg_apply, ← sub_eq_add_neg, sub_eq_zero]

/-- When $p \in \mathbb{C}[X]$ is nonzero (in particular when all zeros of $p$ lie on
$\mathbb{T}$), $g \in \ker S_{\phi, -p}$ is equivalent to the almost-everywhere boundary identity
$(\phi / p) P^+ g = P^- g$ on $\mathbb{T}$. -/
theorem mem_pairedKernel_neg_polyToCircleLinf_ae_div_iff (φ : CircleLinf) {p : Polynomial ℂ}
    (hp : p ≠ 0) (g : CircleL2) :
    g ∈ pairedKernel φ (-polyToCircleLinf p) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (φ t / p.eval (AddCircle.toCircle t : ℂ)) * (hardyProj g) t = (cohardyProj g) t := by
  rw [mem_pairedKernel_neg_polyToCircleLinf_iff, Lp.ext_iff]
  constructor
  · intro heq
    filter_upwards [heq, Lp.multiplicationOperator_ae φ (hardyProj g),
      Lp.multiplicationOperator_ae (polyToCircleLinf p) (cohardyProj g),
      coeFn_polyToCircleLinf p, ae_eval_toC_ne_zero hp] with t ht hm1 hm2 hp_coe hp_ne
    rw [hm1, hm2, smul_eq_mul, smul_eq_mul, hp_coe] at ht
    rw [div_mul_eq_mul_div, ht, mul_div_cancel_left₀ _ hp_ne]
  · intro hae
    filter_upwards [hae, Lp.multiplicationOperator_ae φ (hardyProj g),
      Lp.multiplicationOperator_ae (polyToCircleLinf p) (cohardyProj g),
      coeFn_polyToCircleLinf p, ae_eval_toC_ne_zero hp] with t ht hm1 hm2 hp_coe hp_ne
    rw [hm1, hm2, smul_eq_mul, smul_eq_mul, hp_coe, ← ht, div_mul_eq_mul_div,
      mul_div_cancel₀ _ hp_ne]

/-! ### Explicit comparison at $\omega(z) = 1 / (z - 1)$ -/

/-- The Groenewald–ter Horst–Jaftha–Ran rational Toeplitz-like kernel at $\omega(z) = 1 / (z - 1)$:
the subspace of $g_+ \in H^2(\mathbb{T})$ satisfying $g_+ / (z - 1) = f_- + q / r$ a.e. on
$\mathbb{T}$ for some $f_- \in \overline{H^2_0(\mathbb{T})}$ and strictly proper rational $q / r$
with all poles on $\mathbb{T}$. -/
def rationalToeplitzKernelAtOne : Submodule ℂ TauCeti.HardySpace :=
  rationalToeplitzKernel 1 (Polynomial.X - 1)

/-- Explicit definition of `rationalToeplitzKernelAtOne`. -/
theorem rationalToeplitzKernelAtOne_def :
    rationalToeplitzKernelAtOne = rationalToeplitzKernel 1 (Polynomial.X - 1) := by
  rfl

/-- Explicit membership characterization of `rationalToeplitzKernelAtOne` in terms of
$g_+ / (z - 1) = f_- + q / r$ almost everywhere on $\mathbb{T}$. -/
@[simp, grind =] theorem mem_rationalToeplitzKernelAtOne_iff (g_pos : TauCeti.HardySpace) :
    g_pos ∈ rationalToeplitzKernelAtOne ↔
      ∃ (f_neg : CircleL2) (q r : Polynomial ℂ),
        f_neg ∈ TauCeti.hardySubmoduleᗮ ∧ IsStrictlyProperCircleRational q r ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          (g_pos : CircleL2) t / ((AddCircle.toCircle t : ℂ) - 1) =
            f_neg t + q.eval (AddCircle.toCircle t : ℂ) / r.eval (AddCircle.toCircle t : ℂ) := by
  rw [rationalToeplitzKernelAtOne_def, mem_rationalToeplitzKernel_iff]
  simp only [Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, one_div_mul_eq_div]

private lemma fourierCoeff_l2_add (f g : CircleL2) (n : ℤ) :
    fourierCoeff (f + g : CircleL2) n = fourierCoeff f n + fourierCoeff g n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_add_right]

private lemma fourierCoeff_l2_sub (f g : CircleL2) (n : ℤ) :
    fourierCoeff (f - g : CircleL2) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_sub_right]

private lemma mulOp_one_apply (f : CircleL2) :
    Lp.multiplicationOperator (1 : CircleLinf) f = f := by
  rw [← map_one (algebraMap ℂ CircleLinf), Lp.multiplicationOperator_algebraMap, one_smul,
    ContinuousLinearMap.id_apply]

private lemma mulOp_sub_apply (a b : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator (a - b) f =
      Lp.multiplicationOperator a f - Lp.multiplicationOperator b f := by
  rw [sub_eq_add_neg, Lp.multiplicationOperator_add, add_apply, mulOp_neg_apply, ← sub_eq_add_neg]

/-- For $\omega(z) = 1 / (z - 1)$, the paired operator $S_{\phi, -p}$ with $\phi = 1$ and
$p(z) = z - 1$ equals $S_{1, 1 - z}$. -/
theorem neg_polyToCircleLinf_X_sub_one :
    -polyToCircleLinf (Polynomial.X - 1) = 1 - circleZ := by
  rw [map_sub, map_one, polyToCircleLinf_X, neg_sub]

/-- The bounded paired kernel $\ker_{1, 1 - z} = \ker S_{1, 1 - z}$ on $L^2(\mathbb{T})$ is
trivial: $g_+ + (1 - z) g_- = 0 \implies g = 0$. -/
theorem pairedKernel_one_one_sub_circleZ_eq_bot : pairedKernel 1 (1 - circleZ) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  have hker := (mem_pairedKernel_iff 1 (1 - circleZ) g).mp hg
  rw [mulOp_one_apply, mulOp_sub_apply, mulOp_one_apply] at hker
  have hstep : ∀ n : ℤ, n < 0 →
      fourierCoeff (cohardyProj g) (n - 1) = fourierCoeff (cohardyProj g) n := by
    intro n hn
    have hfc := congrArg (fun f : CircleL2 ↦ fourierCoeff f n) hker
    have h0 : fourierCoeff (0 : CircleL2) n = 0 := by simp [fourierCoeff]
    rw [fourierCoeff_l2_add, fourierCoeff_l2_sub, fourierCoeff_hardyProj, ite_eq_right (by omega),
      zero_add, circleZ_def, Lp.multiplicationOperator_apply, TauCeti.fourierCoeff_fourierLp_smul,
      h0, sub_eq_zero] at hfc
    exact hfc.symm
  have hconst : ∀ k : ℕ,
      fourierCoeff (cohardyProj g) (-(k + 1 : ℕ)) = fourierCoeff (cohardyProj g) (-1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        have h1 := hstep (-(m + 1 : ℕ)) (by omega)
        rw [show (-(m + 1 : ℕ) : ℤ) - 1 = -(m + 1 + 1 : ℕ) by push_cast; ring] at h1
        exact h1.trans ih
  have hc0 : fourierCoeff (cohardyProj g) (-1) = 0 := by
    have hlp : Summable (fun m : ℤ ↦ ‖((fourierBasis (T := 1)).repr (cohardyProj g)) m‖ ^ 2) := by
      simpa using (lp.memℓp ((fourierBasis (T := 1)).repr (cohardyProj g))).summable two_pos
    have hinj : Function.Injective (fun k : ℕ ↦ (-(k + 1 : ℕ) : ℤ)) := fun i j hij ↦ by
      have h : (i : ℤ) + 1 = (j : ℤ) + 1 := neg_inj.mp hij
      omega
    have hsub : Summable (fun k : ℕ ↦ ‖fourierCoeff (cohardyProj g) (-1)‖ ^ 2) :=
      (hlp.comp_injective hinj).congr fun k ↦ by
        simp only [Function.comp_apply, fourierBasis_repr, hconst k]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (tendsto_nhds_unique hsub.tendsto_atTop_zero tendsto_const_nhds).symm)
  have hg_neg0 : cohardyProj g = 0 := by
    apply (fourierBasis (T := 1)).repr.injective
    ext m
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, fourierBasis_repr]
    rcases lt_or_ge m 0 with hm | hm
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m - 1)
      rw [show m = -(k + 1 : ℕ) by omega, hconst k, hc0]
    · rw [fourierCoeff_cohardyProj, ite_eq_right (by omega)]
  have hg_pos0 : hardyProj g = 0 := by
    rwa [hg_neg0, map_zero, sub_zero, add_zero] at hker
  rw [← hardyProj_apply_add_cohardyProj_apply g, hg_pos0, hg_neg0, add_zero]

/-- The rational Toeplitz-like kernel at $\omega(z) = 1 / (z - 1)$ equals the 1-dimensional span
$\mathbb{C} \cdot 1 \subseteq H^2(\mathbb{T})$, contrasting with the trivial paired kernel
$\ker S_{1, 1 - z} = \{0\}$. -/
theorem rationalToeplitzKernelAtOne_eq_span :
    rationalToeplitzKernelAtOne = Submodule.span ℂ {TauCeti.hardyBasis 0} := by
  apply le_antisymm
  · intro g_pos hg
    rw [mem_rationalToeplitzKernelAtOne_iff] at hg
    rcases hg with ⟨f_neg, q, r, hf_neg, ⟨hr_ne, hlt, hroots⟩, hae⟩
    let F : CircleL2 := (g_pos : CircleL2) - Lp.multiplicationOperator (circleZ - 1) f_neg
    have hdeg_le : ((Polynomial.X - 1) * q).degree ≤ r.degree := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [Polynomial.degree_mul,
          show (Polynomial.X - (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C 1 by simp,
          Polynomial.degree_X_sub_C]
        have hq_nat : q.degree = (q.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hq0
        have hr_nat : r.degree = (r.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hr_ne
        rw [hq_nat, hr_nat] at hlt ⊢
        have hlt_nat : q.natDegree < r.natDegree := WithBot.coe_lt_coe.mp hlt
        exact_mod_cast (show 1 + q.natDegree ≤ r.natDegree by omega)
    have hae_F : ∀ᵐ t ∂μT, F t = ((Polynomial.X - 1) * q).eval (toC t) / r.eval (toC t) := by
      have hz_sub_coe : ∀ᵐ t ∂μT, (circleZ - 1 : CircleLinf) t = toC t - 1 := by
        filter_upwards [Lp.coeFn_sub circleZ 1, coeFn_fourierLp (T := 1) ∞ 1,
          Lp.coeFn_one (E := ℂ) (μ := μT)] with t hsub hz h1
        rw [hsub, Pi.sub_apply, circleZ_def, hz, h1, Pi.one_apply, fourier_apply, one_zsmul]
      filter_upwards [hae, Lp.coeFn_sub (g_pos : CircleL2)
          (Lp.multiplicationOperator (circleZ - 1) f_neg),
        Lp.multiplicationOperator_ae (circleZ - 1) f_neg, hz_sub_coe, ae_toC_ne 1]
        with t ht hsub hmul hzc hne1
      have hne_sub : toC t - 1 ≠ 0 := sub_ne_zero.mpr hne1
      have hprod : (g_pos : CircleL2) t =
          (toC t - 1) * f_neg t + ((toC t - 1) * q.eval (toC t)) / r.eval (toC t) := by
        have h1 := congrArg (fun z : ℂ ↦ (toC t - 1) * z) ht
        rw [mul_div_cancel₀ _ hne_sub, mul_add] at h1
        rwa [mul_div_assoc]
      dsimp only [F]
      rw [hsub, Pi.sub_apply, hmul, smul_eq_mul, hzc, hprod, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      ring
    obtain ⟨c, -, hc_ae⟩ := exists_const_ae_eq_of_l2_eq_div_circle_roots
      r.natDegree rfl hr_ne hdeg_le hroots hae_F
    have hF_eq : F = c • fourierBasis (T := 1) 0 := Lp.ext <| by
      filter_upwards [hc_ae, Lp.coeFn_smul c (fourierBasis (T := 1) 0),
        coeFn_fourierLp (T := 1) 2 0] with t ht hsm h0
      rw [ht, hsm, Pi.smul_apply, coe_fourierBasis, h0, fourier_zero, smul_eq_mul, mul_one]
    let u : TauCeti.HardySpace := g_pos - c • TauCeti.hardyBasis 0
    have hu_eq : (u : CircleL2) = Lp.multiplicationOperator (circleZ - 1) f_neg := by
      dsimp only [u]
      rw [Submodule.coe_sub, SetLike.val_smul, TauCeti.coe_hardyBasis, Nat.cast_zero, ← hF_eq]
      dsimp only [F]
      abel
    have hh_mem : (u : CircleL2) + f_neg ∈ pairedKernel 1 (1 - circleZ) := by
      rw [mem_pairedKernel_iff, hardyProj_add_eq_left u.2 hf_neg,
        cohardyProj_add_eq_right u.2 hf_neg, mulOp_one_apply, hu_eq,
        mulOp_sub_apply, mulOp_sub_apply, sub_add_sub_cancel', sub_self]
    rw [pairedKernel_one_one_sub_circleZ_eq_bot, Submodule.mem_bot] at hh_mem
    have hu0 : (u : CircleL2) = 0 := by
      have hp := congrArg hardyProj hh_mem
      rwa [hardyProj_add_eq_left u.2 hf_neg, map_zero] at hp
    rw [sub_eq_zero.mp (Subtype.ext hu0)]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_rationalToeplitzKernelAtOne_iff]
    have hrat : IsStrictlyProperCircleRational 1 (Polynomial.X - 1) := by
      have hx1 : (Polynomial.X - (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C 1 := by simp
      refine ⟨hx1 ▸ Polynomial.X_sub_C_ne_zero 1, ?_, fun ζ hζ ↦ ?_⟩
      · rw [hx1, Polynomial.degree_one, Polynomial.degree_X_sub_C]
        exact zero_lt_one
      · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero] at hζ
        rw [hζ, norm_one]
    refine ⟨0, 1, Polynomial.X - 1, zero_mem _, hrat, ?_⟩
    filter_upwards [coeFn_fourierLp (T := 1) 2 0, Lp.coeFn_zero ℂ 2 μT] with t h0 hz
    rw [TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, hz,
      Pi.zero_apply, zero_add, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]

/-- Dimension contrast at $\omega(z) = 1 / (z - 1)$: the rational Toeplitz-like kernel has complex
dimension $1$ whereas the paired kernel $\ker_{1, 1 - z}$ has dimension $0$. -/
theorem finrank_rationalToeplitzKernelAtOne_and_pairedKernel :
    Module.finrank ℂ rationalToeplitzKernelAtOne = 1 ∧
      Module.finrank ℂ (pairedKernel 1 (1 - circleZ)) = 0 :=
  ⟨by
      rw [rationalToeplitzKernelAtOne_eq_span, finrank_span_singleton]
      exact fun h0 ↦ zero_ne_one
        (by have hn := TauCeti.hardyBasis.orthonormal.1 0; rwa [h0, norm_zero] at hn),
   by rw [pairedKernel_one_one_sub_circleZ_eq_bot, finrank_bot]⟩

end Papers.arxiv_2304_07252
