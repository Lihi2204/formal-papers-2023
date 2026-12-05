module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05725.GAStarAlgebras
public import Papers.arxiv_2304_05725.LpBoundedElements

/-!
# Section 6, Example 6.4 (Part IV): `A^ℳ_b = L^∞(K, m)` and Quasi GA\*-Algebras

This module completes Example 6.4 (`ex_ellepi`, `main.tex:956-968`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`), continuing `LpBoundedElements.lean`:
- Sign-changing `C(K)` sharpness witness (`pLowerVal_unitBall_lt_halfNorm_of_signChange_CK`,
  `main.tex:956, 964`): `p_{B₁}` is strictly smaller than `‖·‖_{p/2}` on sign-changing elements.
- Part (d) (`bdds_PA_eq_Linfty`, `mBoundNorm_PA_eq_eLpNorm_top`, `bdds_PA_CK_eq_Linfty`,
  `mBoundNorm_PA_CK_eq_eLpNorm_top`, `main.tex:956, 965`): `A^ℳ_b` coincides with `L^∞(K, m)` and
  `‖·‖^ℳ_b = ‖·‖_∞` for both `(L^p(K, m), L^∞(K, m))` and `(L^p(K, m), C(K))`.
- Conclusion (`isSufficient_PA_Linfty`, `conditionC_PA_Linfty`, `isStronglyWellBehaved_PA_Linfty`,
  `isLocallyConvexQuasiGAStarAlgebra_Lp`, `thm_6_6_c_Linfty_*`, `isSufficient_PA_CK`,
  `conditionC_PA_CK`, `isStronglyWellBehaved_PA_CK`, `isLocallyConvexQuasiGAStarAlgebra_Lp_CK`,
  `thm_6_6_c_CK_*`, `isLocallyConvexQuasiGAStarAlgebra_Lp_nonvacuous`,
  `thm_struct_cstarAlgebra_Lp_nonvacuous`, `main.tex:956, 965, 967`):
  both `(L^p(K, m), L^∞(K, m))` and `(L^p(K, m), C(K))` are nontrivial Banach quasi GA\*-algebras
  whose `A^ℳ_b` C\*-algebra operations (`thm_6_6_c_cstarAlgebra`) coincide with pointwise
  `L^∞(K, m)` operations, and `(L^2([0, 1], m), L^∞([0, 1], m))` is `τ^ℳ_{s*}`-complete and
  unconditionally inhabits `thm_struct_cstarAlgebra` (`1 ≠ 0`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open MeasureTheory
open scoped ComplexOrder Topology Uniformity NNReal ENNReal

/-! ## Sign-Changing `C(K)` Sharpness Witness for `p_{B₁}` (`main.tex:964`) -/

/-- Example 6.4(c) (`main.tex:956, 964`, erratum clarification) for `(L^p(K, m), C(K))`: on
`K = [0, 1]` and `p ≥ 2`, exact equality `p_{B₁}(f) = ‖f‖_{p/2}` fails for sign-changing
`f ∈ L^p(K, m)`; the step function `f = 1_{[0, 1/2]} - 1_{(1/2, 1]}` satisfies `‖f‖_{p/2} = 1`
while `p_{B₁}(f) < ‖f‖_{p/2}`, so `p_{B₁}` is strictly an equivalent norm to `‖·‖_{p/2}` on
`(L^p(K, m), C(K))`. -/
theorem pLowerVal_unitBall_lt_halfNorm_of_signChange_CK {p : ℝ} (hp : 2 ≤ p) :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let hK : IsCompact K := isCompact_Icc
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    ∃ f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K),
      ((f : ℝ → ℂ) =ᵐ[volume.restrict K] fun x ↦
        (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) x -
          (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x) ∧
      lpHalfSeminorm hK hp f = 1 ∧
      pLowerVal (A₀ := CKSubmodule K p) (lpWeightBall hK hp 1) f <
        lpHalfSeminorm hK hp f := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let hK : IsCompact K := isCompact_Icc
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  obtain ⟨f, hf_ae, hf_half, hlt⟩ := pLowerVal_unitBall_lt_halfNorm_of_signChange hp
  exact ⟨f, hf_ae, hf_half, by rwa [pLowerVal_CK_eq_Linfty]⟩

/-! ## Part (d): `A^ℳ_b = L^∞(K, m)` and `‖·‖^ℳ_b = ‖·‖_∞` -/

/-- Weighted Cauchy–Schwarz inequality for non-negative measurable functions via quadratic
discriminant. -/
private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {a b w : ℝ → ℝ}
    (ha_nn : ∀ᵐ x ∂μ, 0 ≤ a x) (hb_nn : ∀ᵐ x ∂μ, 0 ≤ b x) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (h1 : Integrable (fun x ↦ a x ^ 2 * w x) μ)
    (h2 : Integrable (fun x ↦ b x ^ 2 * w x) μ)
    (h12 : Integrable (fun x ↦ a x * b x * w x) μ) :
    ∫ x, a x * b x * w x ∂μ ≤
      Real.sqrt (∫ x, a x ^ 2 * w x ∂μ) * Real.sqrt (∫ x, b x ^ 2 * w x ∂μ) := by
  set A := ∫ x, a x ^ 2 * w x ∂μ
  set B := ∫ x, b x ^ 2 * w x ∂μ
  set C := ∫ x, a x * b x * w x ∂μ
  have hA : 0 ≤ A := integral_nonneg_of_ae (hw_nn.mono fun _ hw ↦ mul_nonneg (sq_nonneg _) hw)
  have hB : 0 ≤ B := integral_nonneg_of_ae (hw_nn.mono fun _ hw ↦ mul_nonneg (sq_nonneg _) hw)
  have hC : 0 ≤ C := integral_nonneg_of_ae (by
    filter_upwards [ha_nn, hb_nn, hw_nn] with x ha hb hw
    exact mul_nonneg (mul_nonneg ha hb) hw)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hfun : (fun x ↦ (t * a x - b x) ^ 2 * w x) =
        fun x ↦ (t ^ 2 * (a x ^ 2 * w x) - 2 * t * (a x * b x * w x)) + b x ^ 2 * w x := by
      ext x; ring
    have hnn : 0 ≤ ∫ x, (t * a x - b x) ^ 2 * w x ∂μ :=
      integral_nonneg_of_ae (hw_nn.mono fun _ hw ↦ mul_nonneg (sq_nonneg _) hw)
    have hsub : Integrable (fun x ↦ t ^ 2 * (a x ^ 2 * w x) - 2 * t * (a x * b x * w x)) μ :=
      (h1.const_mul (t ^ 2)).sub (h12.const_mul (2 * t))
    rw [hfun, integral_add hsub h2,
      integral_sub (h1.const_mul (t ^ 2)) (h12.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * C + B := fun t ↦ by
        have := hquad t; rw [hA0, mul_zero, zero_sub] at this; linarith
      have hC0 : C = 0 := by
        by_contra hne
        have hpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
        have := hlin ((B + 1) / (2 * C))
        have hcalc : -2 * ((B + 1) / (2 * C)) * C + B = -1 := by
          field_simp [hpos.ne']; ring
        linarith
      rw [hC0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (C / A)
      have hcalc : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hA_pos.ne']; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  calc
    C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- Core quantitative bound for Example 6.4(d): `f ∈ L^∞(K, m)` satisfies the `ℳ`-boundedness
inequality with constant `γ = (eLpNorm f ∞).toReal`. -/
private lemma weightedForm_qrmul_bound_of_mem_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ}
    (hp : 2 ≤ p) {f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hf : MemLp (f : ℝ → ℂ) ∞ (volume.restrict K))
    {φ : SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))}
    (hφ :
      let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
      let _ := unitalQuasiStarAlgebra_Linfty hK p
      φ ∈ PA (A₀ := LinftySubmodule K p))
    (x y : LinftySubmodule K p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    ‖φ (qrmul (A₀ := LinftySubmodule K p) f x) y.1‖ ≤
      (eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K)).toReal *
        Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  rcases (mem_PA_Linfty_iff hK hp).mp hφ with ⟨w, _, hw_nn, hw, hform⟩
  have hφeq : φ = weightedForm hp hw := by ext a b; rw [hform a b, weightedForm_apply]
  dsimp only
  rw [hφeq, qrmul_Linfty_eq, weightedForm_apply, weightedForm_self_re, weightedForm_self_re]
  set C := (eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K)).toReal
  have hf_ae : ∀ᵐ t ∂(volume.restrict K), ‖f t‖ ≤ C := by
    have h1 := ae_le_eLpNormEssSup (f := (f : ℝ → ℂ)) (μ := volume.restrict K)
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at h1
    filter_upwards [h1] with t ht
    have h2 := ENNReal.toReal_mono (memLp_iff.mp hf).ne ht
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  have h1_int : Integrable (fun t ↦ ‖x.1 t‖ ^ 2 * w t) (volume.restrict K) := by
    refine (integrable_mul_star_mul_weight hp hw x.1 x.1).norm.congr ?_
    filter_upwards [hw_nn] with t ht
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, sq]
  have h2_int : Integrable (fun t ↦ ‖y.1 t‖ ^ 2 * w t) (volume.restrict K) := by
    refine (integrable_mul_star_mul_weight hp hw y.1 y.1).norm.congr ?_
    filter_upwards [hw_nn] with t ht
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, sq]
  have h12_int : Integrable (fun t ↦ ‖x.1 t‖ * ‖y.1 t‖ * w t) (volume.restrict K) := by
    refine (integrable_mul_star_mul_weight hp hw x.1 y.1).norm.congr ?_
    filter_upwards [hw_nn] with t ht
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hmul_int : Integrable (fun t ↦ ‖(lpMul f (mem_LinftySubmodule_iff.mp x.2)) t *
      star (y.1 t) * (w t : ℂ)‖) (volume.restrict K) :=
    (integrable_mul_star_mul_weight hp hw _ y.1).norm
  have hpt : (fun t ↦ ‖(lpMul f (mem_LinftySubmodule_iff.mp x.2)) t *
      star (y.1 t) * (w t : ℂ)‖) ≤ᵐ[volume.restrict K]
      fun t ↦ C * (‖x.1 t‖ * ‖y.1 t‖ * w t) := by
    filter_upwards [coeFn_lpMul f (mem_LinftySubmodule_iff.mp x.2), hf_ae, hw_nn] with
      t hmul hft hwt
    rw [hmul, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hwt]
    have hnonneg : 0 ≤ ‖x.1 t‖ * ‖y.1 t‖ * w t := by positivity
    calc
      ‖f t‖ * ‖x.1 t‖ * ‖y.1 t‖ * w t = ‖f t‖ * (‖x.1 t‖ * ‖y.1 t‖ * w t) := by ring
      _ ≤ C * (‖x.1 t‖ * ‖y.1 t‖ * w t) := mul_le_mul_of_nonneg_right hft hnonneg
  calc
    ‖∫ t, (lpMul f (mem_LinftySubmodule_iff.mp x.2)) t * star (y.1 t) * (w t : ℂ)
        ∂(volume.restrict K)‖
        ≤ ∫ t, ‖(lpMul f (mem_LinftySubmodule_iff.mp x.2)) t * star (y.1 t) * (w t : ℂ)‖
          ∂(volume.restrict K) := norm_integral_le_integral_norm _
    _ ≤ ∫ t, C * (‖x.1 t‖ * ‖y.1 t‖ * w t) ∂(volume.restrict K) :=
          integral_mono_ae hmul_int (h12_int.const_mul C) hpt
    _ = C * ∫ t, ‖x.1 t‖ * ‖y.1 t‖ * w t ∂(volume.restrict K) := integral_const_mul _ _
    _ ≤ C * (Real.sqrt (∫ t, ‖x.1 t‖ ^ 2 * w t ∂(volume.restrict K)) *
          Real.sqrt (∫ t, ‖y.1 t‖ ^ 2 * w t ∂(volume.restrict K))) :=
          mul_le_mul_of_nonneg_left
            (integral_mul_le_sqrt_mul_sqrt (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hw_nn h1_int h2_int h12_int)
            ENNReal.toReal_nonneg
    _ = C * Real.sqrt (∫ t, ‖x.1 t‖ ^ 2 * w t ∂(volume.restrict K)) *
          Real.sqrt (∫ t, ‖y.1 t‖ ^ 2 * w t ∂(volume.restrict K)) := by ring

/-- Converse quantitative bound for Example 6.4(d): if `f ∈ L^p(K, m)` satisfies the `ℳ`-bound
inequality with constant `γ ≥ 0`, then `eLpNorm f ∞ ≤ ENNReal.ofReal γ`. -/
private lemma eLpNorm_top_le_of_mBound {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hbd :
      let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
      let _ := unitalQuasiStarAlgebra_Linfty hK p
      ∀ φ ∈ PA (A₀ := LinftySubmodule K p), ∀ x y : LinftySubmodule K p,
        ‖φ (qrmul (A₀ := LinftySubmodule K p) f x) y.1‖ ≤
          γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re) :
    eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K) ≤ ENNReal.ofReal γ := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hw1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (lpConjExp p) (volume.restrict K) := memLp_const 1
  have hφ1_mem : weightedForm hp hw1_mem ∈ PA (A₀ := LinftySubmodule K p) :=
    weightedForm_mem_PA_Linfty hK hp (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hw1_mem
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hnull : ∀ n : ℕ,
      (volume.restrict K) {t | γ + 1 / ((n : ℝ) + 1) < ‖f t‖} = 0 := by
    intro n
    set c := γ + 1 / ((n : ℝ) + 1)
    let E := {t | c < ‖f t‖}
    have hE_null : NullMeasurableSet E (volume.restrict K) :=
      aestronglyMeasurable_const.nullMeasurableSet_lt (Lp.aestronglyMeasurable f).norm
    obtain ⟨E₀, hE₀_sub, hE₀_meas, hE_ae⟩ := hE_null.exists_measurable_subset_ae_eq
    have hmeas_eq : (volume.restrict K) E = (volume.restrict K) E₀ := measure_congr hE_ae.symm
    let phase : ℝ → ℂ := fun t ↦ if t ∈ E₀ then star (f t) / (‖f t‖ : ℂ) else 0
    have hphase_aesm : AEStronglyMeasurable phase (volume.restrict K) := by
      have hinv : AEStronglyMeasurable (fun t ↦ ((‖f t‖ : ℂ)⁻¹)) (volume.restrict K) :=
        ((measurable_inv.comp
          (Complex.measurable_ofReal.comp measurable_norm)).comp_aemeasurable
          (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
      have hdiv : AEStronglyMeasurable (fun t ↦ star (f t) / (‖f t‖ : ℂ)) (volume.restrict K) := by
        have hmul := (Lp.aestronglyMeasurable f).star.mul hinv
        have heq : (fun t ↦ star (f t) / (‖f t‖ : ℂ)) =
            (star (f : ℝ → ℂ)) * (fun t ↦ ((‖f t‖ : ℂ)⁻¹)) := by
          ext t; simp [div_eq_mul_inv]
        rwa [heq]
      exact AEStronglyMeasurable.piecewise hE₀_meas.nullMeasurableSet hdiv.restrict
        aestronglyMeasurable_const
    have hphase_bd : ∀ t, ‖phase t‖ ≤ 1 := fun t ↦ by
      dsimp [phase]
      split_ifs with ht
      · by_cases hft : f t = 0
        · simp [hft]
        · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hft)]
      · simp
    have hphase_inf : MemLp phase ∞ (volume.restrict K) :=
      MemLp.of_bound hphase_aesm 1 (Filter.Eventually.of_forall hphase_bd)
    have hphase_p : MemLp phase (ENNReal.ofReal p) (volume.restrict K) :=
      hphase_inf.mono_exponent le_top
    let xLp : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) := hphase_p.toLp phase
    have hx_mem : xLp ∈ LinftySubmodule K p :=
      mem_LinftySubmodule_iff.mpr (hphase_inf.ae_eq hphase_p.coeFn_toLp.symm)
    let yLp : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) :=
      indicatorConstLp (ENNReal.ofReal p) hE₀_meas (measure_ne_top _ _) (1 : ℂ)
    have hy_mem : yLp ∈ LinftySubmodule K p := by
      rw [mem_LinftySubmodule_iff, memLp_iff, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine eLpNormEssSup_lt_top_of_ae_bound (C := 1) ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE₀_meas)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with t ht
      rw [ht]; by_cases h : t ∈ E₀ <;> simp [h]
    have hstep := hbd (weightedForm hp hw1_mem) hφ1_mem ⟨xLp, hx_mem⟩ ⟨yLp, hy_mem⟩
    rw [qrmul_Linfty_eq, weightedForm_apply, weightedForm_self_re, weightedForm_self_re] at hstep
    have hprod_ae : (fun t ↦ (lpMul f (mem_LinftySubmodule_iff.mp hx_mem)) t *
        star (yLp t) * ((1 : ℝ) : ℂ)) =ᵐ[volume.restrict K]
        fun t ↦ ((E₀.indicator (fun t ↦ ‖f t‖) t : ℝ) : ℂ) := by
      filter_upwards [coeFn_lpMul f (mem_LinftySubmodule_iff.mp hx_mem), hphase_p.coeFn_toLp,
        indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE₀_meas)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with t hmul hx hy
      rw [hmul, hx, hy]
      by_cases ht : t ∈ E₀
      · simp only [phase, ht, ↓reduceIte, Set.indicator_of_mem, star_one, mul_one,
          Complex.ofReal_one]
        by_cases hft : f t = 0
        · simp [hft]
        · have hpos : (‖f t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hft)
          rw [mul_div_assoc', Complex.star_def, Complex.mul_conj', sq,
            mul_div_cancel_right₀ _ hpos]
      · simp [phase, ht]
    have hlhs : ‖∫ t, (lpMul f (mem_LinftySubmodule_iff.mp hx_mem)) t *
        star (yLp t) * ((1 : ℝ) : ℂ) ∂(volume.restrict K)‖ =
        ∫ t in E₀, ‖f t‖ ∂(volume.restrict K) := by
      rw [integral_congr_ae hprod_ae,
        show (∫ t, ((E₀.indicator (fun t ↦ ‖f t‖) t : ℝ) : ℂ) ∂(volume.restrict K)) =
          ((∫ t, E₀.indicator (fun t ↦ ‖f t‖) t ∂(volume.restrict K) : ℝ) : ℂ) from integral_ofReal,
        integral_indicator hE₀_meas, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg hE₀_meas fun _ _ ↦ norm_nonneg _)]
    have hx_le : ∫ t, ‖xLp t‖ ^ 2 * 1 ∂(volume.restrict K) ≤
        ((volume.restrict K) E₀).toReal := by
      have hae : (fun t ↦ ‖xLp t‖ ^ 2 * 1) ≤ᵐ[volume.restrict K]
          E₀.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hphase_p.coeFn_toLp] with t hx
        rw [hx, mul_one]
        by_cases ht : t ∈ E₀
        · rw [Set.indicator_of_mem ht]
          have h1 := hphase_bd t
          nlinarith [norm_nonneg (phase t)]
        · simp [phase, ht]
      have h1 : Integrable (fun t ↦ ‖xLp t‖ ^ 2 * 1) (volume.restrict K) := by
        refine (integrable_mul_star_mul_weight hp hw1_mem xLp xLp).norm.congr ?_
        filter_upwards with t; simp [sq]
      have h2 : Integrable (E₀.indicator (fun _ ↦ (1 : ℝ))) (volume.restrict K) :=
        (integrable_const (1 : ℝ)).indicator hE₀_meas
      calc
        ∫ t, ‖xLp t‖ ^ 2 * 1 ∂(volume.restrict K)
            ≤ ∫ t, E₀.indicator (fun _ ↦ (1 : ℝ)) t ∂(volume.restrict K) :=
              integral_mono_ae h1 h2 hae
        _ = ((volume.restrict K) E₀).toReal := by
              rw [integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real]
    have hy_eq : ∫ t, ‖yLp t‖ ^ 2 * 1 ∂(volume.restrict K) =
        ((volume.restrict K) E₀).toReal := by
      have hae : (fun t ↦ ‖yLp t‖ ^ 2 * 1) =ᵐ[volume.restrict K]
          E₀.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE₀_meas)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with t ht
        rw [ht, mul_one]; by_cases h : t ∈ E₀ <;> simp [h]
      rw [integral_congr_ae hae, integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real]
    rw [hlhs, hy_eq] at hstep
    have hupper : ∫ t in E₀, ‖f t‖ ∂(volume.restrict K) ≤ γ * ((volume.restrict K) E₀).toReal := by
      calc
        ∫ t in E₀, ‖f t‖ ∂(volume.restrict K)
            ≤ γ * Real.sqrt (∫ t, ‖xLp t‖ ^ 2 * 1 ∂(volume.restrict K)) *
                Real.sqrt ((volume.restrict K) E₀).toReal := hstep
        _ ≤ γ * Real.sqrt ((volume.restrict K) E₀).toReal *
              Real.sqrt ((volume.restrict K) E₀).toReal := by
              gcongr
        _ = γ * ((volume.restrict K) E₀).toReal := by
              rw [mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hlower : c * ((volume.restrict K) E₀).toReal ≤ ∫ t in E₀, ‖f t‖ ∂(volume.restrict K) := by
      have hf1 : Integrable (fun t ↦ ‖f t‖) (volume.restrict K) :=
        (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (one_le_ofReal_of_two_le hp))).norm
      have hgt : ∀ᵐ t ∂(volume.restrict K).restrict E₀, c ≤ ‖f t‖ := by
        filter_upwards [ae_restrict_mem hE₀_meas] with t ht
        exact le_of_lt (hE₀_sub ht)
      calc
        c * ((volume.restrict K) E₀).toReal
            = ∫ _ in E₀, c ∂(volume.restrict K) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ t in E₀, ‖f t‖ ∂(volume.restrict K) :=
              integral_mono_ae (integrableOn_const (measure_ne_top _ _)) hf1.integrableOn hgt
    have hzero_real : ((volume.restrict K) E₀).toReal = 0 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hnn := ENNReal.toReal_nonneg (a := (volume.restrict K) E₀)
      nlinarith
    rw [hmeas_eq]
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right (measure_ne_top _ _)
  have hall : ∀ᵐ t ∂(volume.restrict K), ∀ n : ℕ, ‖f t‖ ≤ γ + 1 / ((n : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    have := hnull n
    rw [ae_iff]
    simpa only [not_le] using this
  filter_upwards [hall] with t ht
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  linarith [ht n]

/-- Example 6.4(d) (`main.tex:965`): the set `A^ℳ_b` of `ℳ`-bounded elements of `L^p(K, m)`
coincides with `L^∞(K, m)`. -/
theorem bdds_PA_eq_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    bdds (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) =
      (LinftySubmodule K p : Set (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  ext f
  simp only [mem_bdds_iff, SetLike.mem_coe, mem_LinftySubmodule_iff]
  constructor
  · rintro ⟨γ, hγ, hbd⟩
    have hle := eLpNorm_top_le_of_mBound hK hp hγ.le hbd
    exact memLp_iff.mpr (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  · intro hf
    set C := (eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K)).toReal
    refine ⟨C + 1, by linarith [ENNReal.toReal_nonneg (a := eLpNorm (f : ℝ → ℂ) ∞
      (volume.restrict K))], fun φ hφ x y ↦ ?_⟩
    have h1 := weightedForm_qrmul_bound_of_mem_Linfty hK hp hf hφ x y
    have hsq_nn : 0 ≤ Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith

/-- Example 6.4(d) (`main.tex:965`): for every `f ∈ L^∞(K, m)`, the `ℳ`-bound norm `‖f‖^ℳ_b`
equals the essential supremum norm `‖f‖_∞`. -/
theorem mBoundNorm_PA_eq_eLpNorm_top {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hf : MemLp (f : ℝ → ℂ) ∞ (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    mBoundNorm (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) f =
      (eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  rw [mBoundNorm_def]
  set S : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ ∀ φ ∈ PA (A₀ := LinftySubmodule K p),
    ∀ x y : LinftySubmodule K p,
      ‖φ (qrmul (A₀ := LinftySubmodule K p) f x) y.1‖ ≤
        γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re}
  have hmem : (eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K)).toReal ∈ S :=
    ⟨ENNReal.toReal_nonneg, fun φ hφ x y ↦
      weightedForm_qrmul_bound_of_mem_Linfty hK hp hf hφ x y⟩
  have hlb : ∀ γ ∈ S, (eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K)).toReal ≤ γ := by
    rintro γ ⟨hγ, hbd⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNorm_top_le_of_mBound hK hp hγ hbd)).trans_eq (ENNReal.toReal_ofReal hγ)
  exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- For any `f ∈ L^p(K, m)` and `γ : ℝ`, the `ℳ`-boundedness inequality holds on
`(L^p(K, m), C(K))` if and only if it holds on `(L^p(K, m), L^∞(K, m))`, by `L^p`-density of
`C(K)` and joint continuity of every `φ ∈ ℳ`. -/
private lemma forall_PA_CK_bound_iff_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) (γ : ℝ) :
    (let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
     let _ := unitalQuasiStarAlgebra_CK hK p
     ∀ φ ∈ PA (A₀ := CKSubmodule K p), ∀ x y : CKSubmodule K p,
       ‖φ (qrmul (A₀ := CKSubmodule K p) f x) y.1‖ ≤
         γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re) ↔
    (let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
     let _ := unitalQuasiStarAlgebra_Linfty hK p
     ∀ φ ∈ PA (A₀ := LinftySubmodule K p), ∀ x y : LinftySubmodule K p,
       ‖φ (qrmul (A₀ := LinftySubmodule K p) f x) y.1‖ ≤
         γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  constructor
  · intro hbd φ hφ
    have hφCK : φ ∈ PA (A₀ := CKSubmodule K p) := by
      rw [PA_CK_eq_PA_Linfty hK hp]; exact hφ
    obtain ⟨⟨M, hM0, hMbd⟩, hcontL, hcontR⟩ := continuous_form_of_mem_PA hφ.2
    have hcont_sqrt : Continuous (fun a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) ↦
        Real.sqrt (φ a a).re) := by
      rw [Metric.continuous_iff]
      intro a₀ ε hε
      refine ⟨ε / (Real.sqrt M + 1), by positivity, fun a ha ↦ ?_⟩
      let ps := formSeminorm (A₀ := LinftySubmodule K p) φ hφ.1
      have hps_le : ∀ w, ps w ≤ Real.sqrt M * ‖w‖ := fun w ↦ by
        rw [formSeminorm_apply (A₀ := LinftySubmodule K p)]
        have hre : (φ w w).re ≤ M * ‖w‖ ^ 2 :=
          (Complex.re_le_norm _).trans ((hMbd w w).trans_eq (by ring))
        calc
          Real.sqrt (φ w w).re ≤ Real.sqrt (M * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hre
          _ = Real.sqrt M * ‖w‖ := by rw [Real.sqrt_mul hM0, Real.sqrt_sq (norm_nonneg w)]
      have hsub1 : ps a - ps a₀ ≤ ps (a - a₀) := by
        have htri := map_add_le_add ps (a - a₀) a₀
        rw [sub_add_cancel] at htri
        linarith
      have hsub2 : ps a₀ - ps a ≤ ps (a - a₀) := by
        have htri := map_add_le_add ps (a₀ - a) a
        rw [sub_add_cancel, show a₀ - a = -(a - a₀) by abel, map_neg_eq_map] at htri
        linarith
      have hdist : dist (Real.sqrt (φ a a).re) (Real.sqrt (φ a₀ a₀).re) ≤ ps (a - a₀) := by
        rw [Real.dist_eq, abs_le]
        have hpa : ps a = Real.sqrt (φ a a).re :=
          formSeminorm_apply (A₀ := LinftySubmodule K p) φ hφ.1 a
        have hpa₀ : ps a₀ = Real.sqrt (φ a₀ a₀).re :=
          formSeminorm_apply (A₀ := LinftySubmodule K p) φ hφ.1 a₀
        exact ⟨by linarith, by linarith⟩
      calc
        dist (Real.sqrt (φ a a).re) (Real.sqrt (φ a₀ a₀).re) ≤ ps (a - a₀) := hdist
        _ ≤ Real.sqrt M * ‖a - a₀‖ := hps_le (a - a₀)
        _ ≤ (Real.sqrt M + 1) * dist a a₀ := by
              rw [dist_eq_norm]; nlinarith [norm_nonneg (a - a₀)]
        _ < (Real.sqrt M + 1) * (ε / (Real.sqrt M + 1)) :=
              mul_lt_mul_of_pos_left ha (by positivity)
        _ = ε := by field_simp [show Real.sqrt M + 1 ≠ 0 by positivity]
    have hdense := dense_CKSubmodule hK (by linarith : (1 : ℝ) ≤ p)
    have hstepA : ∀ (x : CKSubmodule K p) (b : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)),
        ‖φ (qrmul (A₀ := CKSubmodule K p) f x) b‖ ≤
          γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ b b).re := by
      intro x b
      let u := qrmul (A₀ := CKSubmodule K p) f x
      refine closure_minimal (s := (CKSubmodule K p : Set _))
        (t := {b | ‖φ u b‖ ≤ γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ b b).re})
        (fun c hc ↦ hbd φ hφCK x ⟨c, hc⟩)
        (isClosed_le (hcontR u).norm (continuous_const.mul hcont_sqrt))
        (hdense b)
    intro x y
    let z := qrmul (A₀ := LinftySubmodule K p) (star f) y
    have hstepB : ∀ a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K),
        ‖φ a z‖ ≤ γ * Real.sqrt (φ a a).re * Real.sqrt (φ y.1 y.1).re := by
      intro a
      refine closure_minimal (s := (CKSubmodule K p : Set _))
        (t := {a | ‖φ a z‖ ≤ γ * Real.sqrt (φ a a).re * Real.sqrt (φ y.1 y.1).re})
        (fun c hc ↦ ?_)
        (isClosed_le (hcontL z).norm ((continuous_const.mul hcont_sqrt).mul continuous_const))
        (hdense a)
      change ‖φ c z‖ ≤ γ * Real.sqrt (φ c c).re * Real.sqrt (φ y.1 y.1).re
      have hc_inf : c ∈ LinftySubmodule K p := CKSubmodule_le_LinftySubmodule hK p hc
      have hq : qrmul (A₀ := LinftySubmodule K p) f ⟨c, hc_inf⟩ =
          qrmul (A₀ := CKSubmodule K p) f ⟨c, hc⟩ := by
        rw [qrmul_Linfty_eq hK p f ⟨c, hc_inf⟩, qrmul_CK_eq hK p f ⟨c, hc⟩]
      have hinv : φ c z = φ (qrmul (A₀ := CKSubmodule K p) f ⟨c, hc⟩) y.1 := by
        rw [← hq]
        exact (hφ.1.2 f ⟨c, hc_inf⟩ y).symm
      rw [hinv]
      exact hstepA ⟨c, hc⟩ y.1
    have hinv_x : φ (qrmul (A₀ := LinftySubmodule K p) f x) y.1 = φ x.1 z :=
      hφ.1.2 f x y
    rw [hinv_x]
    exact hstepB x.1
  · intro hbd φ hφ x y
    have hφL : φ ∈ PA (A₀ := LinftySubmodule K p) := by
      rw [← PA_CK_eq_PA_Linfty hK hp]; exact hφ
    have hq : qrmul (A₀ := CKSubmodule K p) f x =
        qrmul (A₀ := LinftySubmodule K p) f ⟨x.1, CKSubmodule_le_LinftySubmodule hK p x.2⟩ := by
      rw [qrmul_CK_eq hK p f x,
        qrmul_Linfty_eq hK p f ⟨x.1, CKSubmodule_le_LinftySubmodule hK p x.2⟩]
    rw [hq]
    exact hbd φ hφL ⟨x.1, CKSubmodule_le_LinftySubmodule hK p x.2⟩
      ⟨y.1, CKSubmodule_le_LinftySubmodule hK p y.2⟩

/-- Example 6.4(d) (`main.tex:956, 965`) for `(L^p(K, m), C(K))`: the set `A^ℳ_b` of
`ℳ`-bounded elements for `ℳ = 𝒫_{C(K)}(L^p(K, m))` coincides with `L^∞(K, m)`. -/
theorem bdds_PA_CK_eq_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    bdds (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) =
      (LinftySubmodule K p : Set (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  have heq :
      bdds (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) =
        bdds (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) := by
    ext f
    simp only [mem_bdds_iff, isMBounded_iff]
    constructor <;> rintro ⟨γ, hγ, hbd⟩ <;> refine ⟨γ, hγ, ?_⟩
    · exact (forall_PA_CK_bound_iff_Linfty hK hp f γ).mp hbd
    · exact (forall_PA_CK_bound_iff_Linfty hK hp f γ).mpr hbd
  exact heq.trans (bdds_PA_eq_Linfty hK hp)

/-- Example 6.4(d) (`main.tex:956, 965`) for `(L^p(K, m), C(K))`: for every `f ∈ L^∞(K, m)`,
the `ℳ`-bound norm `‖f‖^ℳ_b` for `ℳ = 𝒫_{C(K)}(L^p(K, m))` equals `‖f‖_∞`. -/
theorem mBoundNorm_PA_CK_eq_eLpNorm_top {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hf : MemLp (f : ℝ → ℂ) ∞ (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    mBoundNorm (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) f =
      (eLpNorm (f : ℝ → ℂ) ∞ (volume.restrict K)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  have heq :
      mBoundNorm (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) f =
        mBoundNorm (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) f := by
    rw [mBoundNorm_def, mBoundNorm_def]
    congr 1
    ext γ
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ forall_PA_CK_bound_iff_Linfty hK hp f γ
  exact heq.trans (mBoundNorm_PA_eq_eLpNorm_top hK hp hf)

/-! ## Conclusion: `(L^p(K, m), L^∞(K, m))` and `(L^p(K, m), C(K))` are Quasi GA\*-Algebras -/

/-- `(wb1)`: `ℳ = 𝒫_{L^∞(K, m)}(L^p(K, m))` is sufficient. -/
theorem isSufficient_PA_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    IsSufficient (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hlc :=
    (isBanachQuasiStarAlgebra_Linfty hK (by linarith : (1 : ℝ) ≤ p)).toNormed.toLocallyConvex
  refine ⟨isBalanced_PA hlc, fun f hf ↦ ?_⟩
  have hw1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (lpConjExp p) (volume.restrict K) := memLp_const 1
  have hφ1_mem : weightedForm hp hw1_mem ∈ PA (A₀ := LinftySubmodule K p) :=
    weightedForm_mem_PA_Linfty hK hp (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hw1_mem
  refine ⟨weightedForm hp hw1_mem, hφ1_mem, ?_⟩
  rw [weightedForm_self_re]
  simp only [mul_one]
  by_contra hle
  rw [not_lt] at hle
  have hzero : ∫ x, ‖f x‖ ^ 2 ∂(volume.restrict K) = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict K) := by
    simpa [mul_one, sq] using (integrable_mul_star_mul_weight hp hw1_mem f f).norm
  have hae0 : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict K] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
  apply hf
  apply Lp.ext
  filter_upwards [hae0, Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict K)] with x hx hz
  rw [hz, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- `(wb3)`: Condition `(C)` holds for `ℳ = 𝒫_{L^∞(K, m)}(L^p(K, m))`. -/
theorem conditionC_PA_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    ConditionC (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  intro a ha b hb
  rw [bdds_PA_eq_Linfty hK hp] at ha hb
  have hb_inf := mem_LinftySubmodule_iff.mp hb
  let c := lpMul a hb_inf
  have hweak : IsWeakMul (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) a b c := by
    intro φ hφ x y
    rcases (mem_PA_Linfty_iff hK hp).mp hφ with ⟨w, _, _, _, hform⟩
    rw [qrmul_Linfty_eq, qrmul_Linfty_eq, qrmul_Linfty_eq, hform, hform]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpMul b (mem_LinftySubmodule_iff.mp x.2),
      coeFn_lpMul (star a) (mem_LinftySubmodule_iff.mp y.2), coeFn_starLp a,
      coeFn_lpMul c (mem_LinftySubmodule_iff.mp x.2), coeFn_lpMul a hb_inf] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, star_mul, star_star]
    ring
  exact ⟨c, hweak, fun c' hc' ↦ isWeakMul_unique (isSufficient_PA_Linfty hK hp) hc' hweak⟩

/-- Example 6.4 (`main.tex:967`): `ℳ = 𝒫_{L^∞(K, m)}(L^p(K, m))` is strongly well-behaved. -/
theorem isStronglyWellBehaved_PA_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    IsStronglyWellBehaved (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  refine
    { sufficient := isSufficient_PA_Linfty hK hp
      subalgebra_mBounded := fun x ↦ by
        have hx : x.1 ∈ bdds (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)) := by
          rw [bdds_PA_eq_Linfty hK hp]; exact x.2
        exact mem_bdds_iff.mp hx
      conditionC := conditionC_PA_Linfty hK hp
      complete := by
        rw [tauFormStarUniformSpace_eq_normUniformSpace_Lp hK hp]
        infer_instance }

/-- Example 6.4 (`main.tex:967`): `(L^p(K, m), L^∞(K, m))` is a Banach (hence locally convex)
quasi GA\*-algebra with respect to `ℳ = 𝒫_{L^∞(K, m)}(L^p(K, m))`. -/
theorem isLocallyConvexQuasiGAStarAlgebra_Lp {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    IsLocallyConvexQuasiGAStarAlgebra (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
      (LinftySubmodule K p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  exact
    { locallyConvex :=
        (isBanachQuasiStarAlgebra_Linfty hK (by linarith : (1 : ℝ) ≤ p)).toNormed.toLocallyConvex
      exists_wellBehaved := ⟨PA (A₀ := LinftySubmodule K p), isStronglyWellBehaved_PA_Linfty hK hp,
        (tauFormStarTopology_eq_normTopology_Lp hK hp).symm⟩ }

/-- Example 6.4(d) (`main.tex:965`): multiplication in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), L^∞(K, m))` coincides with pointwise `L^∞(K, m)`
multiplication. -/
theorem thm_6_6_c_Linfty_mul_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Linfty hK hp)
    ∀ a b : BoundedElem (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)),
      (a * b).val.1 =
        lpMul a.val.1
          (mem_LinftySubmodule_iff.mp
            ((bdds_PA_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp b.val.2))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let hWB := isStronglyWellBehaved_PA_Linfty hK hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a b
  have ha_mem : a.val.1 ∈ LinftySubmodule K p :=
    (bdds_PA_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp a.val.2)
  have hb_mem : b.val.1 ∈ LinftySubmodule K p :=
    (bdds_PA_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp b.val.2)
  have hb_inf : MemLp (b.val.1 : ℝ → ℂ) ∞ (volume.restrict K) :=
    mem_LinftySubmodule_iff.mp hb_mem
  let a₀ : LinftySubmodule K p := ⟨a.val.1, ha_mem⟩
  let b₀ : LinftySubmodule K p := ⟨b.val.1, hb_mem⟩
  have hweak : IsWeakMul (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p))
      a.val.1 b.val.1 (lpMul a.val.1 hb_inf) := by
    have h1 := isWeakMul_qlmul (A₀ := LinftySubmodule K p)
      (M := PA (A₀ := LinftySubmodule K p)) (fun _ h ↦ h.1) a₀ b.val.1
    have hq : qlmul a₀ b.val.1 = lpMul a.val.1 hb_inf := by
      rw [qlmul_Linfty_eq]
      have hcomm := qlmul_coe_eq_qrmul a₀ b₀
      rwa [qlmul_Linfty_eq, qrmul_Linfty_eq] at hcomm
    rwa [hq] at h1
  have hW := isWeakMul_bddsWeakMul hWB.sufficient.1.1 hWB.conditionC a.val b.val
  rw [congrArg Subtype.val (thm_6_6_c_mul hWB a b)]
  exact isWeakMul_unique hWB.sufficient hW hweak

/-- Example 6.4(d) (`main.tex:965`): involution in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), L^∞(K, m))` is pointwise complex conjugation. -/
theorem thm_6_6_c_Linfty_star_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Linfty hK hp)
    ∀ a : BoundedElem (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)),
      (star a).val.1 = star a.val.1 := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let hWB := isStronglyWellBehaved_PA_Linfty hK hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  exact (congrArg Subtype.val (thm_6_6_c_star hWB a)).trans (coe_bddsStar _ a.val)

/-- Example 6.4(d) (`main.tex:965`): unit in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), L^∞(K, m))` is the constant function `1`. -/
theorem thm_6_6_c_Linfty_one_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Linfty hK hp)
    (1 : BoundedElem (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p))).val.1 =
      lpOne hK p := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let hWB := isStronglyWellBehaved_PA_Linfty hK hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  rw [congrArg Subtype.val (thm_6_6_c_one hWB), coe_bddsOne, qunit_Linfty_eq]

/-- Example 6.4(d) (`main.tex:965`): norm in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), L^∞(K, m))` coincides with `‖·‖_∞`. -/
theorem thm_6_6_c_Linfty_norm_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Linfty hK hp)
    ∀ a : BoundedElem (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p)),
      ‖a‖ = (eLpNorm (a.val.1 : ℝ → ℂ) ∞ (volume.restrict K)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let hWB := isStronglyWellBehaved_PA_Linfty hK hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  rw [thm_6_6_c_norm hWB a, bddsNorm_coe]
  exact mBoundNorm_PA_eq_eLpNorm_top hK hp
    (mem_LinftySubmodule_iff.mp
      ((bdds_PA_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp a.val.2)))

/-- `(wb1)`: `ℳ = 𝒫_{C(K)}(L^p(K, m))` is sufficient. -/
theorem isSufficient_PA_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    IsSufficient (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  refine ⟨isBalanced_PA
      (isBanachQuasiStarAlgebra_CK hK (by linarith : (1 : ℝ) ≤ p)).toNormed.toLocallyConvex,
    fun f hf ↦ ?_⟩
  obtain ⟨φ, hφ, hpos⟩ := (isSufficient_PA_Linfty hK hp).2 f hf
  exact ⟨φ, (PA_CK_eq_PA_Linfty hK hp).symm ▸ hφ, hpos⟩

/-- `(wb3)`: Condition `(C)` holds for `ℳ = 𝒫_{C(K)}(L^p(K, m))`. -/
theorem conditionC_PA_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    ConditionC (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  intro a ha b hb
  rw [bdds_PA_CK_eq_Linfty hK hp] at ha hb
  obtain ⟨c, hc, _⟩ := conditionC_PA_Linfty hK hp a
    ((bdds_PA_eq_Linfty hK hp).symm ▸ ha) b ((bdds_PA_eq_Linfty hK hp).symm ▸ hb)
  have hweak : IsWeakMul (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) a b c := by
    intro φ hφ x y
    have hφL : φ ∈ PA (A₀ := LinftySubmodule K p) := PA_CK_eq_PA_Linfty hK hp ▸ hφ
    have h1 := hc φ hφL ⟨x.1, CKSubmodule_le_LinftySubmodule hK p x.2⟩
      ⟨y.1, CKSubmodule_le_LinftySubmodule hK p y.2⟩
    simpa only [qrmul_CK_eq, qrmul_Linfty_eq] using h1
  exact ⟨c, hweak, fun c' hc' ↦ isWeakMul_unique (isSufficient_PA_CK hK hp) hc' hweak⟩

/-- Example 6.4 (`main.tex:956, 967`): `ℳ = 𝒫_{C(K)}(L^p(K, m))` is strongly well-behaved. -/
theorem isStronglyWellBehaved_PA_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    IsStronglyWellBehaved (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  refine
    { sufficient := isSufficient_PA_CK hK hp
      subalgebra_mBounded := fun x ↦ by
        have hx : x.1 ∈ bdds (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) := by
          rw [bdds_PA_CK_eq_Linfty hK hp]
          exact CKSubmodule_le_LinftySubmodule hK p x.2
        exact mem_bdds_iff.mp hx
      conditionC := conditionC_PA_CK hK hp
      complete := by
        rw [tauFormStarUniformSpace_eq_normUniformSpace_CK hK hp]
        infer_instance }

/-- Example 6.4 (`main.tex:956, 967`): `(L^p(K, m), C(K))` is a Banach (hence locally convex)
quasi GA\*-algebra with respect to `ℳ = 𝒫_{C(K)}(L^p(K, m))`. -/
theorem isLocallyConvexQuasiGAStarAlgebra_Lp_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ}
    (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    IsLocallyConvexQuasiGAStarAlgebra (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
      (CKSubmodule K p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  exact
    { locallyConvex :=
        (isBanachQuasiStarAlgebra_CK hK (by linarith : (1 : ℝ) ≤ p)).toNormed.toLocallyConvex
      exists_wellBehaved := ⟨PA (A₀ := CKSubmodule K p), isStronglyWellBehaved_PA_CK hK hp,
        (tauFormStarTopology_eq_normTopology_CK hK hp).symm⟩ }

/-- Example 6.4(d) (`main.tex:965`): multiplication in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), C(K))` coincides with pointwise `L^∞(K, m)`
multiplication. -/
theorem thm_6_6_c_CK_mul_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_CK hK hp)
    ∀ a b : BoundedElem (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)),
      (a * b).val.1 =
        lpMul a.val.1
          (mem_LinftySubmodule_iff.mp
            ((bdds_PA_CK_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp b.val.2))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let hWBCK := isStronglyWellBehaved_PA_CK hK hp
  let _ := thm_6_6_c_cstarAlgebra hWBCK
  dsimp only
  intro a b
  have ha_mem : a.val.1 ∈ LinftySubmodule K p :=
    (bdds_PA_CK_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp a.val.2)
  have hb_mem : b.val.1 ∈ LinftySubmodule K p :=
    (bdds_PA_CK_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp b.val.2)
  have hb_inf : MemLp (b.val.1 : ℝ → ℂ) ∞ (volume.restrict K) :=
    mem_LinftySubmodule_iff.mp hb_mem
  have hweakL :
      let _ := unitalQuasiStarAlgebra_Linfty hK p
      IsWeakMul (A₀ := LinftySubmodule K p) (PA (A₀ := LinftySubmodule K p))
        a.val.1 b.val.1 (lpMul a.val.1 hb_inf) := by
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let a₀ : LinftySubmodule K p := ⟨a.val.1, ha_mem⟩
    let b₀ : LinftySubmodule K p := ⟨b.val.1, hb_mem⟩
    have h1 := isWeakMul_qlmul (A₀ := LinftySubmodule K p)
      (M := PA (A₀ := LinftySubmodule K p)) (fun _ h ↦ h.1) a₀ b.val.1
    have hq : qlmul a₀ b.val.1 = lpMul a.val.1 hb_inf := by
      rw [qlmul_Linfty_eq]
      have hcomm := qlmul_coe_eq_qrmul a₀ b₀
      rwa [qlmul_Linfty_eq, qrmul_Linfty_eq] at hcomm
    rwa [hq] at h1
  have hweakCK : IsWeakMul (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p))
      a.val.1 b.val.1 (lpMul a.val.1 hb_inf) := by
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    intro φ hφ x y
    have hφL : φ ∈ PA (A₀ := LinftySubmodule K p) := PA_CK_eq_PA_Linfty hK hp ▸ hφ
    have h1 := hweakL φ hφL ⟨x.1, CKSubmodule_le_LinftySubmodule hK p x.2⟩
      ⟨y.1, CKSubmodule_le_LinftySubmodule hK p y.2⟩
    simpa only [qrmul_CK_eq, qrmul_Linfty_eq] using h1
  have hW := isWeakMul_bddsWeakMul hWBCK.sufficient.1.1 hWBCK.conditionC a.val b.val
  rw [congrArg Subtype.val (thm_6_6_c_mul hWBCK a b)]
  exact isWeakMul_unique hWBCK.sufficient hW hweakCK

/-- Example 6.4(d) (`main.tex:965`): involution in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), C(K))` is pointwise complex conjugation. -/
theorem thm_6_6_c_CK_star_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_CK hK hp)
    ∀ a : BoundedElem (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)),
      (star a).val.1 = star a.val.1 := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let hWB := isStronglyWellBehaved_PA_CK hK hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  exact (congrArg Subtype.val (thm_6_6_c_star hWB a)).trans (coe_bddsStar _ a.val)

/-- Example 6.4(d) (`main.tex:965`): unit in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), C(K))` is the constant function `1`. -/
theorem thm_6_6_c_CK_one_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_CK hK hp)
    (1 : BoundedElem (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p))).val.1 =
      lpOne hK p := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let hWB := isStronglyWellBehaved_PA_CK hK hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  rw [congrArg Subtype.val (thm_6_6_c_one hWB), coe_bddsOne, qunit_CK_eq]

/-- Example 6.4(d) (`main.tex:965`): norm in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p(K, m), C(K))` coincides with `‖·‖_∞`. -/
theorem thm_6_6_c_CK_norm_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_CK hK hp)
    ∀ a : BoundedElem (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)),
      ‖a‖ = (eLpNorm (a.val.1 : ℝ → ℂ) ∞ (volume.restrict K)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let hWB := isStronglyWellBehaved_PA_CK hK hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  rw [thm_6_6_c_norm hWB a, bddsNorm_coe]
  exact mBoundNorm_PA_CK_eq_eLpNorm_top hK hp
    (mem_LinftySubmodule_iff.mp
      ((bdds_PA_CK_eq_Linfty hK hp).subset (mem_bddsSubmodule_iff.mp a.val.2)))

/-- Non-vacuity witness for Example 6.4 (`main.tex:956-967`): on `K = [0, 1]` and `p ≥ 2`,
both `L^p(K, m)` and `L^∞(K, m)` are nontrivial (`lpOne hK p ≠ 0`) and `(L^p(K, m), L^∞(K, m))`
is a locally convex quasi GA\*-algebra. -/
theorem isLocallyConvexQuasiGAStarAlgebra_Lp_nonvacuous {p : ℝ} (hp : 2 ≤ p) :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let hK : IsCompact K := isCompact_Icc
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    Nontrivial (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) ∧
      Nontrivial (LinftySubmodule K p) ∧
      IsLocallyConvexQuasiGAStarAlgebra (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
        (LinftySubmodule K p) := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let hK : IsCompact K := isCompact_Icc
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hne : lpOne hK p ≠ 0 := by
    intro hzero
    have hae : ∀ᵐ x ∂(volume.restrict K), (1 : ℂ) = 0 := by
      filter_upwards [coeFn_lpOne hK p,
        Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict K)] with x h1 h2
      rw [← h1, hzero, h2, Pi.zero_apply]
    have hμ0 : (volume.restrict K) Set.univ = 0 := by
      simpa [ae_iff] using hae
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one] at hμ0
    exact one_ne_zero hμ0
  refine ⟨⟨⟨lpOne hK p, 0, hne⟩⟩,
    ⟨⟨⟨lpOne hK p, lpOne_mem_LinftySubmodule hK p⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩,
    isLocallyConvexQuasiGAStarAlgebra_Lp hK hp⟩

/-- For `(L^2([0, 1], m), L^∞([0, 1], m))` and `ℳ = 𝒫_{L^∞([0, 1], m)}(L^2([0, 1], m))`, the
canonical `τ^ℳ_{s*}`-uniformity coincides with the `L^2` norm uniformity (`w ≡ 1 ∈ ℳ` recovers
the `L^2` norm). -/
private lemma tauStrongStarUniformSpace_PA_Linfty_two_eq :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let hK : IsCompact K := isCompact_Icc
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK 2
    let M := PA (A₀ := LinftySubmodule K 2)
    tauStrongStarUniformSpace (A₀ := LinftySubmodule K 2) M (fun _ h ↦ h.1) =
      (inferInstance : UniformSpace (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))) := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let hK : IsCompact K := isCompact_Icc
  let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK 2
  let M := PA (A₀ := LinftySubmodule K 2)
  have hM_QA : M ⊆ QA (A₀ := LinftySubmodule K 2) := fun _ h ↦ h.1
  have hw1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (lpConjExp 2) (volume.restrict K) := memLp_const 1
  let φ₁ := weightedForm (K := K) (p := 2) le_rfl hw1_mem
  have hφ₁_mem : φ₁ ∈ M :=
    weightedForm_mem_PA_Linfty hK le_rfl (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hw1_mem
  have hφ₁_norm : ∀ f : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K),
      Real.sqrt (φ₁ f f).re = ‖f‖ := by
    intro f
    have hval : (φ₁ f f).re = ‖f‖ ^ 2 := by
      rw [weightedForm_self_re]
      simp only [mul_one]
      have hsq : ∫ x, ‖f x‖ ^ 2 ∂(volume.restrict K) =
          (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume.restrict K)).toReal := by
        have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict K) :=
          (integrable_mul_star_mul_weight le_rfl hw1_mem f f).norm.congr
            (Filter.Eventually.of_forall fun x ↦ by simp [sq])
        rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
      rw [hsq, Lp.norm_def,
        eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f),
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (by norm_num),
        ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hval, Real.sqrt_sq (norm_nonneg f)]
  have hnorm : WithSeminorms (fun _ : Unit ↦
      normSeminorm ℂ (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))) :=
    norm_withSeminorms ℂ (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))
  have hle_norm : tauStrongStarTopology (A₀ := LinftySubmodule K 2) M hM_QA ≤
      (inferInstance :
        TopologicalSpace (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))) := by
    refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
      (withSeminorms_tauStrongStar M hM_QA) hnorm (LinearMap.id : _ →ₗ[ℂ] _) fun _ ↦ ?_)
    refine ⟨{⟨φ₁, hφ₁_mem⟩}, 1, fun a ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
      coe_normSeminorm, tauStrongStarSeminorms_apply, formStarSeminorm_apply, formSeminorm_apply]
    rw [hφ₁_norm a, hφ₁_norm (star a), norm_starLp, max_self]
  have htop_eq :
      tauStrongStarTopology (A₀ := LinftySubmodule K 2) M hM_QA =
        (inferInstance :
          TopologicalSpace (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))) :=
    le_antisymm hle_norm ((tauFormStarTopology_eq_normTopology_Lp hK le_rfl).symm.trans_le
      (tauFormStarTopology_le_tauStrongStarTopology M hM_QA))
  dsimp only
  rw [← IsUniformAddGroup.rightUniformSpace_eq
    (G := Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))]
  apply UniformSpace.ext
  rw [uniformity_tauStrongStarUniformSpace (A₀ := LinftySubmodule K 2) M hM_QA, htop_eq]
  simpa [sub_eq_add_neg] using
    (uniformity_eq_comap_nhds_zero'
      (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))).symm

/-- Unconditional non-vacuity witness for Theorem 5.7 (`thm_struct_cstarAlgebra`,
`main.tex:884-906, 956-967`): on `K = [0, 1]` and `p = 2`,
`ℳ = 𝒫_{L^∞([0, 1], m)}(L^2([0, 1], m))` is sufficient, satisfies condition `(C)`, induces a
`τ^ℳ_{s*}`-complete uniformity (equal to the `L^2` norm uniformity), and yields a nontrivial
C\*-algebra `A^ℳ_b` (`1 ≠ 0`) via `thm_struct_cstarAlgebra`. -/
theorem thm_struct_cstarAlgebra_Lp_nonvacuous :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let hK : IsCompact K := isCompact_Icc
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK 2
    let M := PA (A₀ := LinftySubmodule K 2)
    IsSufficient (A₀ := LinftySubmodule K 2) M ∧
      ConditionC (A₀ := LinftySubmodule K 2) M ∧
      @CompleteSpace (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))
        (tauStrongStarUniformSpace (A₀ := LinftySubmodule K 2) M (fun _ h ↦ h.1)) ∧
      ∃ inst : CStarAlgebra (BoundedElem (A₀ := LinftySubmodule K 2) M),
        let _ := inst
        (1 : BoundedElem (A₀ := LinftySubmodule K 2) M) ≠ 0 := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let hK : IsCompact K := isCompact_Icc
  let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK 2
  let M := PA (A₀ := LinftySubmodule K 2)
  have hM : IsSufficient (A₀ := LinftySubmodule K 2) M := isSufficient_PA_Linfty hK le_rfl
  have hC : ConditionC (A₀ := LinftySubmodule K 2) M := conditionC_PA_Linfty hK le_rfl
  have hcomp :
      @CompleteSpace (Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))
        (tauStrongStarUniformSpace (A₀ := LinftySubmodule K 2) M (fun _ h ↦ h.1)) := by
    rw [tauStrongStarUniformSpace_PA_Linfty_two_eq]
    infer_instance
  let inst : CStarAlgebra (BoundedElem (A₀ := LinftySubmodule K 2) M) :=
    thm_struct_cstarAlgebra hM hC hcomp
  let _ := inst
  have h1_ne : (1 : BoundedElem (A₀ := LinftySubmodule K 2) M) ≠ 0 := by
    intro h0
    have hval := congrArg
      (fun x : BoundedElem (A₀ := LinftySubmodule K 2) M ↦
        (x.val : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K))) h0
    rw [congrArg Subtype.val (thm_struct_one hM hC hcomp), coe_bddsOne, qunit_Linfty_eq] at hval
    have h0_val : ((0 : BoundedElem (A₀ := LinftySubmodule K 2) M).val :
        Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K)) = 0 := by
      have hn : ‖(0 : BoundedElem (A₀ := LinftySubmodule K 2) M)‖ =
          bddsNorm (0 : BoundedElem (A₀ := LinftySubmodule K 2) M).val :=
        thm_struct_norm hM hC hcomp 0
      rw [norm_zero, bddsNorm_coe] at hn
      exact (mBoundNorm_eq_zero_iff hM
        (mem_bddsSubmodule_iff.mp (0 : BoundedElem (A₀ := LinftySubmodule K 2) M).val.2)).mp
        hn.symm
    rw [h0_val] at hval
    have hae : ∀ᵐ x ∂(volume.restrict K), (1 : ℂ) = 0 := by
      filter_upwards [coeFn_lpOne hK 2,
        Lp.coeFn_zero ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict K)] with x h1 h2
      rw [← h1, hval, h2, Pi.zero_apply]
    have hμ0 : (volume.restrict K) Set.univ = 0 := by
      simpa [ae_iff] using hae
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one] at hμ0
    exact one_ne_zero hμ0
  exact ⟨hM, hC, hcomp, inst, h1_ne⟩

end Papers.arxiv_2304_05725
