module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.Equibound
public import Papers.arxiv_2304_15007.TestIdentities
public import Papers.arxiv_2304_15007.NewtonCauchy
public import Papers.arxiv_2304_15007.WeakStar

import PaperLib.Analysis.Sobolev.IntervalSmoothApprox

/-!
# Weak-$*$ Convergence of Second Derivatives on `(0, T)`

This module establishes the weak-$*$ convergence of the second derivatives
$\overline{\mathbf{y}}_h'' \rightharpoonup \overline{\mathbf{y}}''$ in
$L^\infty((0, T); \mathbb{R}^N)$ for every $T > 0$ via the distributional test identity and
density of $C_c^\infty((0, T); \mathbb{R}^N)$ in $L^1((0, T); \mathbb{R}^N)$.

## Main declarations

* `Papers.arxiv_2304_15007.physicalMinimizer_secondDeriv_eLpNorm_top_le_inv_mul`:
  uniform $L^\infty(\mathbb{R}^+)$ bound on $\overline{\mathbf{y}}_h''$ in terms of a bound
  on $\mathbf{f}_h$.
* `Papers.arxiv_2304_15007.tendsto_integral_inner_secondDeriv`: weak-$*$ convergence
  $\overline{\mathbf{y}}_h'' \rightharpoonup \overline{\mathbf{y}}''$ in
  $L^\infty((0, T); \mathbb{R}^N)$ for every $T > 0$.

## Source correspondence

* `main.tex` (`\eqref{ultima}`, Section 3, lines 680–695).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### Weak-$*$ convergence of second derivatives on `(0, T)` -/

section SecondDerivWeakStar

private lemma integrable_inner_Ioo_L1_LInf
    {g f : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hg : MemLp g 1 (volume.restrict (Ioo 0 T)))
    (hf : MemLp f ∞ (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ ⟪g t, f t⟫_ℝ) (Ioo 0 T) volume := by
  have hm : AEStronglyMeasurable (fun t ↦ ⟪g t, f t⟫_ℝ) (volume.restrict (Ioo 0 T)) :=
    continuous_inner.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  obtain ⟨M, hM_eq⟩ : ∃ M, M = (eLpNorm f ∞ (volume.restrict (Ioo 0 T))).toReal := ⟨_, rfl⟩
  have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ioo 0 T))
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
    filter_upwards [h1] with t ht
    rw [hM_eq]
    exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ht
  refine ((memLp_one_iff_integrable.mp hg).norm.const_mul M).mono' hm ?_
  filter_upwards [hae] with t ht
  rw [mul_comm]
  exact (abs_real_inner_le_norm (g t) (f t)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

private lemma norm_integral_inner_Ioo_le_of_eLpNorm_top
    {w g : ℝ → EuclideanSpace ℝ (Fin N)} {T C : ℝ} (hC : 0 ≤ C)
    (hw : MemLp w ∞ (volume.restrict (Ioi 0)))
    (hw_bound : eLpNorm w ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal C)
    (hg : MemLp g 1 (volume.restrict (Ioo 0 T))) :
    ‖∫ t in Ioo (0 : ℝ) T, ⟪g t, w t⟫_ℝ‖ ≤ C * ∫ t in Ioo (0 : ℝ) T, ‖g t‖ := by
  have hw_sub : MemLp w ∞ (volume.restrict (Ioo 0 T)) :=
    hw.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hw_sub_le : eLpNorm w ∞ (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal C :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).trans hw_bound
  obtain ⟨M, hM_eq⟩ : ∃ M, M = (eLpNorm w ∞ (volume.restrict (Ioo 0 T))).toReal := ⟨_, rfl⟩
  have hM_le : M ≤ C :=
    hM_eq ▸ (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_sub_le).trans_eq
      (ENNReal.toReal_ofReal hC)
  have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖w t‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := w) (μ := volume.restrict (Ioo 0 T))
    rw [← eLpNorm_exponent_top hw_sub.aestronglyMeasurable] at h1
    filter_upwards [h1] with t ht
    rw [hM_eq]
    exact ENNReal.toReal_mono hw_sub.eLpNorm_lt_top.ne ht
  have h1 : ‖∫ t in Ioo (0 : ℝ) T, ⟪g t, w t⟫_ℝ‖ ≤ M * ∫ t in Ioo (0 : ℝ) T, ‖g t‖ := by
    calc ‖∫ t in Ioo (0 : ℝ) T, ⟪g t, w t⟫_ℝ‖
        ≤ ∫ t in Ioo (0 : ℝ) T, ‖⟪g t, w t⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo (0 : ℝ) T, M * ‖g t‖ := by
          refine integral_mono_ae (integrable_inner_Ioo_L1_LInf hg hw_sub).norm
            ((memLp_one_iff_integrable.mp hg).norm.const_mul M) ?_
          filter_upwards [hae] with t ht
          rw [mul_comm]
          exact (abs_real_inner_le_norm (g t) (w t)).trans
            (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
      _ = M * ∫ t in Ioo (0 : ℝ) T, ‖g t‖ := integral_const_mul _ _
  exact h1.trans (mul_le_mul_of_nonneg_right hM_le (integral_nonneg fun _ ↦ norm_nonneg _))

/-- Uniform `L^∞(0, ∞)` bound on `w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h)` in
terms of an `L^∞(0, ∞)` bound on `f_h`. -/
theorem physicalMinimizer_secondDeriv_eLpNorm_top_le_inv_mul {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+) {M : ℝ}
    (hM_bound : eLpNorm f_h ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal M) :
    eLpNorm (w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h)) ∞
      (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (m⁻¹ * M) := by
  refine (physicalMinimizer_secondDeriv_eLpNorm_top_le hm u₀ v₀ hf_h h).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
  exact mul_le_mul_of_nonneg_left hM_bound zero_le

private lemma tendsto_integral_inner_secondDeriv_of_contDiff {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f)
    {T : ℝ} (hT : 0 < T) {ξ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hξc : ContDiff ℝ 2 ξ) (hξs : tsupport ξ ⊆ Ioo 0 T) :
    Tendsto
      (fun h : ℕ+ ↦
        ∫ t in Ioo (0 : ℝ) T,
          ⟪ξ t, w21SecondDeriv (physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h) t⟫_ℝ)
      atTop
      (nhds (∫ t in Ioo (0 : ℝ) T,
        ⟪ξ t, w21SecondDeriv (newtonCauchySolution m u₀ v₀ f) t⟫_ℝ)) := by
  obtain ⟨M, hM, hM_bound⟩ := exists_uniform_bound_of_tendstoWeakStarLInfIoi hconv
  let y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun h ↦ physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h
  let y_lim : ℝ → EuclideanSpace ℝ (Fin N) := newtonCauchySolution m u₀ v₀ f
  have hy_sec_mem : ∀ h : ℕ+, MemLp (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioi 0)) :=
    fun h ↦ physicalMinimizer_secondDeriv_memLp_top hm u₀ v₀ (hconv.memLp_seq h) h
  have hy_sec_le : ∀ h : ℕ+,
      eLpNorm (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (m⁻¹ * M) :=
    fun h ↦ physicalMinimizer_secondDeriv_eLpNorm_top_le_inv_mul hm u₀ v₀
      (hconv.memLp_seq h) h (hM_bound h)
  have hξ1 : ContDiff ℝ 1 (deriv ξ) := hξc.deriv'
  have hξ2 : ContDiff ℝ 0 (deriv (deriv ξ)) := hξ1.deriv'
  have hc0 : Continuous ξ := hξc.continuous
  have hc1 : Continuous (deriv ξ) := hξ1.continuous
  have hc2 : Continuous (iteratedDeriv 2 ξ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hξ2.continuous
  have hmem1 : ∀ {g : ℝ → EuclideanSpace ℝ (Fin N)}, Continuous g →
      MemLp g 1 (volume.restrict (Ioo 0 T)) := fun hgc ↦
    memLp_one_iff_integrable.2
      ((hgc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hid_eq : ∀ h : ℕ+,
      ∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ =
        m⁻¹ * (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, f_h h t⟫_ℝ) -
          (2 * (h : ℝ)⁻¹) * (∫ t in Ioo (0 : ℝ) T, ⟪deriv ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) -
          ((h : ℝ) ^ 2)⁻¹ *
            (∫ t in Ioo (0 : ℝ) T, ⟪iteratedDeriv 2 ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) := by
    intro h
    have hid :=
      physicalMinimizer_secondDeriv_test_identity hm u₀ v₀ (hconv.memLp_seq h) h hT hξc hξs
    have hw_sub : MemLp (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioo 0 T)) :=
      (hy_sec_mem h).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    have hsplit :
        ∫ t in Ioo (0 : ℝ) T,
            ⟪w21SecondDeriv (y_h h) t,
              ξ t + (2 * (h : ℝ)⁻¹) • deriv ξ t + ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 2 ξ t⟫_ℝ =
          (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) +
            (2 * (h : ℝ)⁻¹) * (∫ t in Ioo (0 : ℝ) T, ⟪deriv ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) +
            ((h : ℝ) ^ 2)⁻¹ *
              (∫ t in Ioo (0 : ℝ) T, ⟪iteratedDeriv 2 ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) := by
      have heq :
          (fun t ↦ ⟪w21SecondDeriv (y_h h) t,
              ξ t + (2 * (h : ℝ)⁻¹) • deriv ξ t + ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 2 ξ t⟫_ℝ) =
            fun t ↦ (⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ +
              (2 * (h : ℝ)⁻¹) * ⟪deriv ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) +
              ((h : ℝ) ^ 2)⁻¹ * ⟪iteratedDeriv 2 ξ t, w21SecondDeriv (y_h h) t⟫_ℝ := by
        ext t
        simp only [inner_add_right, real_inner_smul_right]
        rw [real_inner_comm (w21SecondDeriv (y_h h) t) (ξ t),
          real_inner_comm (w21SecondDeriv (y_h h) t) (deriv ξ t),
          real_inner_comm (w21SecondDeriv (y_h h) t) (iteratedDeriv 2 ξ t)]
      rw [heq,
        integral_add
          (f := fun t ↦ ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ +
            (2 * (h : ℝ)⁻¹) * ⟪deriv ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
          (g := fun t ↦ ((h : ℝ) ^ 2)⁻¹ * ⟪iteratedDeriv 2 ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
          ((integrable_inner_Ioo_L1_LInf (hmem1 hc0) hw_sub).add
            ((integrable_inner_Ioo_L1_LInf (hmem1 hc1) hw_sub).const_mul _))
          ((integrable_inner_Ioo_L1_LInf (hmem1 hc2) hw_sub).const_mul _),
        integral_add
          (f := fun t ↦ ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
          (g := fun t ↦ (2 * (h : ℝ)⁻¹) * ⟪deriv ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
          (integrable_inner_Ioo_L1_LInf (hmem1 hc0) hw_sub)
          ((integrable_inner_Ioo_L1_LInf (hmem1 hc1) hw_sub).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hsplit] at hid
    have hcomm_f : ∫ t in Ioo (0 : ℝ) T, ⟪f_h h t, ξ t⟫_ℝ =
        ∫ t in Ioo (0 : ℝ) T, ⟪ξ t, f_h h t⟫_ℝ :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ real_inner_comm _ _
    rw [hcomm_f] at hid
    have hmul := congrArg (fun z : ℝ ↦ m⁻¹ * z) hid
    rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul] at hmul
    linarith
  have ht1 : Tendsto (fun h : ℕ+ ↦ m⁻¹ * ∫ t in Ioo (0 : ℝ) T, ⟪ξ t, f_h h t⟫_ℝ) atTop
      (nhds (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ)) := by
    let g_ind : ℝ → EuclideanSpace ℝ (Fin N) := (Ioo 0 T).indicator ξ
    have hg_ind : MemLp g_ind 1 (volume.restrict (Ioi 0)) := by
      dsimp only [g_ind]
      rw [memLp_one_iff_integrable, integrable_indicator_iff measurableSet_Ioo]
      change IntegrableOn ξ (Ioo 0 T) (volume.restrict (Ioi 0))
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self]
      exact (hc0.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hconv_ind := (hconv.tendsto_integral hg_ind).const_mul m⁻¹
    have heq_h : ∀ h : ℕ+, ∫ t in Ioi (0 : ℝ), ⟪g_ind t, f_h h t⟫_ℝ =
        ∫ t in Ioo (0 : ℝ) T, ⟪ξ t, f_h h t⟫_ℝ := by
      intro h
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1
      ext t
      by_cases ht : t ∈ Ioo 0 T
      · simp [g_ind, ht, Ioo_subset_Ioi_self ht]
      · simp [g_ind, ht]
    have heq_f : m⁻¹ * ∫ t in Ioi (0 : ℝ), ⟪g_ind t, f t⟫_ℝ =
        ∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ := by
      have h1 : ∫ t in Ioi (0 : ℝ), ⟪g_ind t, f t⟫_ℝ = ∫ t in Ioo (0 : ℝ) T, ⟪ξ t, f t⟫_ℝ := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1
        ext t
        by_cases ht : t ∈ Ioo 0 T
        · simp [g_ind, ht, Ioo_subset_Ioi_self ht]
        · simp [g_ind, ht]
      rw [h1, ← integral_const_mul]
      have hsol :=
        (isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hconv.memLp_lim).secondDeriv_ae_eq
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioi_self (a := T) (b := 0)) hsol
      refine integral_congr_ae ?_
      filter_upwards [hsub] with t ht
      rw [← ht, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
    simpa only [heq_h, heq_f] using hconv_ind
  have hh_atTop : Tendsto (fun h : ℕ+ ↦ (h : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.2 fun n ↦
        ⟨⟨max n 1, by positivity⟩, fun _ hk ↦ le_trans (le_max_left n 1) hk⟩)
  have hh_inv : Tendsto (fun h : ℕ+ ↦ (h : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hh_atTop
  have ht2 : Tendsto
      (fun h : ℕ+ ↦
        (2 * (h : ℝ)⁻¹) * ∫ t in Ioo (0 : ℝ) T, ⟪deriv ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (g := fun h : ℕ+ ↦
        (2 * (h : ℝ)⁻¹) * (m⁻¹ * M * ∫ t in Ioo (0 : ℝ) T, ‖deriv ξ t‖))
        (fun _ ↦ norm_nonneg _) ?_ ?_)
    · intro h
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_inner_Ioo_le_of_eLpNorm_top (mul_nonneg (inv_nonneg.mpr hm.le) hM)
          (hy_sec_mem h) (hy_sec_le h) (hmem1 hc1))
        (by positivity)
    · simpa using (hh_inv.const_mul 2).mul_const
        (m⁻¹ * M * ∫ t in Ioo (0 : ℝ) T, ‖deriv ξ t‖)
  have ht3 : Tendsto
      (fun h : ℕ+ ↦
        ((h : ℝ) ^ 2)⁻¹ *
          ∫ t in Ioo (0 : ℝ) T, ⟪iteratedDeriv 2 ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (g := fun h : ℕ+ ↦
        ((h : ℝ) ^ 2)⁻¹ * (m⁻¹ * M * ∫ t in Ioo (0 : ℝ) T, ‖iteratedDeriv 2 ξ t‖))
        (fun _ ↦ norm_nonneg _) ?_ ?_)
    · intro h
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_inner_Ioo_le_of_eLpNorm_top (mul_nonneg (inv_nonneg.mpr hm.le) hM)
          (hy_sec_mem h) (hy_sec_le h) (hmem1 hc2))
        (by positivity)
    · have hh_sq_inv : Tendsto (fun h : ℕ+ ↦ ((h : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
        simpa [inv_pow] using hh_inv.pow 2
      simpa using hh_sq_inv.mul_const
        (m⁻¹ * M * ∫ t in Ioo (0 : ℝ) T, ‖iteratedDeriv 2 ξ t‖)
  have hcomb := (ht1.sub ht2).sub ht3
  rw [sub_zero, sub_zero] at hcomb
  exact hcomb.congr fun h ↦ (hid_eq h).symm

/-- Weak-$*$ convergence in `L^∞((0, T); ℝ^N)` of the second derivatives
`w21SecondDeriv (physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h)` to
`w21SecondDeriv (newtonCauchySolution m u₀ v₀ f)` for every `T > 0`. -/
theorem tendsto_integral_inner_secondDeriv {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f)
    {T : ℝ} (hT : 0 < T) {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : MemLp g 1 (volume.restrict (Ioo 0 T))) :
    Tendsto
      (fun h : ℕ+ ↦
        ∫ t in Ioo (0 : ℝ) T,
          ⟪g t, w21SecondDeriv (physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h) t⟫_ℝ)
      atTop
      (nhds (∫ t in Ioo (0 : ℝ) T,
        ⟪g t, w21SecondDeriv (newtonCauchySolution m u₀ v₀ f) t⟫_ℝ)) := by
  obtain ⟨M, hM, hM_bound⟩ := exists_uniform_bound_of_tendstoWeakStarLInfIoi hconv
  let y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun h ↦ physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h
  let y_lim : ℝ → EuclideanSpace ℝ (Fin N) := newtonCauchySolution m u₀ v₀ f
  have hy_sec_mem : ∀ h : ℕ+, MemLp (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioi 0)) :=
    fun h ↦ physicalMinimizer_secondDeriv_memLp_top hm u₀ v₀ (hconv.memLp_seq h) h
  have hy_sec_le : ∀ h : ℕ+,
      eLpNorm (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (m⁻¹ * M) :=
    fun h ↦ physicalMinimizer_secondDeriv_eLpNorm_top_le_inv_mul hm u₀ v₀
      (hconv.memLp_seq h) h (hM_bound h)
  have ylim_sec_mem : MemLp (w21SecondDeriv y_lim) ∞ (volume.restrict (Ioi 0)) :=
    newtonCauchySolution_secondDeriv_memLp_top hm u₀ v₀ hconv.memLp_lim
  set C : ℝ :=
    max (m⁻¹ * M) (eLpNorm (w21SecondDeriv y_lim) ∞ (volume.restrict (Ioi 0))).toReal
  have hC_nn : 0 ≤ C := le_trans (mul_nonneg (inv_nonneg.mpr hm.le) hM) (le_max_left _ _)
  have ylim_sec_le :
      eLpNorm (w21SecondDeriv y_lim) ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal ylim_sec_mem.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set δ : ℝ := ε / (3 * (C + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨ξ, hξc_inf, hξs, hξ_dist⟩ :=
    MeasureTheory.exists_contDiff_tsupport_Ioo_eLpNorm_sub_le hT hg hδ
  have hξc : ContDiff ℝ 2 ξ := hξc_inf.of_le (WithTop.coe_le_coe.2 le_top)
  have hξ_mem1 : MemLp ξ 1 (volume.restrict (Ioo 0 T)) :=
    memLp_one_iff_integrable.2
      ((hξc.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self)
  have htend_ξ := tendsto_integral_inner_secondDeriv_of_contDiff hm u₀ v₀ hconv hT hξc hξs
  have hCδ : C * δ < ε / 3 := by
    dsimp only [δ]
    have hlt : C / (3 * (C + 1)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_three]
      linarith
    calc C * (ε / (3 * (C + 1))) = ε * (C / (3 * (C + 1))) := by ring
      _ < ε * (1 / 3) := mul_lt_mul_of_pos_left hlt hε
      _ = ε / 3 := by ring
  filter_upwards [Metric.tendsto_nhds.1 htend_ξ (ε / 3) (by positivity)] with h hh
  have h_err_h :
      ‖(∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv (y_h h) t⟫_ℝ) -
        (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)‖ < ε / 3 := by
    have hsub :
        (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv (y_h h) t⟫_ℝ) -
          (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) =
          ∫ t in Ioo (0 : ℝ) T, ⟪g t - ξ t, w21SecondDeriv (y_h h) t⟫_ℝ := by
      have hw_sub : MemLp (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioo 0 T)) :=
        (hy_sec_mem h).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
      rw [← integral_sub (integrable_inner_Ioo_L1_LInf hg hw_sub)
        (integrable_inner_Ioo_L1_LInf hξ_mem1 hw_sub)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ (inner_sub_left _ _ _).symm)
    rw [hsub]
    have hy_le_C : eLpNorm (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioi 0)) ≤
        ENNReal.ofReal C :=
      (hy_sec_le h).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact ((norm_integral_inner_Ioo_le_of_eLpNorm_top hC_nn (hy_sec_mem h) hy_le_C
      (hg.sub hξ_mem1)).trans (mul_le_mul_of_nonneg_left hξ_dist hC_nn)).trans_lt hCδ
  have h_err_lim :
      ‖(∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ) -
        (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y_lim t⟫_ℝ)‖ < ε / 3 := by
    have hsub :
        (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ) -
          (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y_lim t⟫_ℝ) =
          ∫ t in Ioo (0 : ℝ) T, ⟪ξ t - g t, w21SecondDeriv y_lim t⟫_ℝ := by
      have hw_sub : MemLp (w21SecondDeriv y_lim) ∞ (volume.restrict (Ioo 0 T)) :=
        ylim_sec_mem.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
      rw [← integral_sub (integrable_inner_Ioo_L1_LInf hξ_mem1 hw_sub)
        (integrable_inner_Ioo_L1_LInf hg hw_sub)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ (inner_sub_left _ _ _).symm)
    rw [hsub]
    have hξg_dist : ∫ t in Ioo (0 : ℝ) T, ‖ξ t - g t‖ ≤ δ :=
      (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ norm_sub_rev _ _).trans_le hξ_dist
    exact ((norm_integral_inner_Ioo_le_of_eLpNorm_top hC_nn ylim_sec_mem ylim_sec_le
      (hξ_mem1.sub hg)).trans (mul_le_mul_of_nonneg_left hξg_dist hC_nn)).trans_lt hCδ
  have h_mid :
      ‖(∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) -
        (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ)‖ < ε / 3 := by
    rw [Real.dist_eq] at hh
    exact hh
  have htri :
      ‖(∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv (y_h h) t⟫_ℝ) -
        (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y_lim t⟫_ℝ)‖ ≤
      ‖(∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv (y_h h) t⟫_ℝ) -
          (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)‖ +
        ‖(∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ) -
          (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ)‖ +
        ‖(∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ) -
          (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y_lim t⟫_ℝ)‖ := by
    have htri1 := norm_sub_le_norm_sub_add_norm_sub
      (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv (y_h h) t⟫_ℝ)
      (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
      (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y_lim t⟫_ℝ)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv (y_h h) t⟫_ℝ)
      (∫ t in Ioo (0 : ℝ) T, ⟪ξ t, w21SecondDeriv y_lim t⟫_ℝ)
      (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y_lim t⟫_ℝ)
    linarith
  dsimp only [y_h, y_lim] at htri h_err_h h_mid h_err_lim
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  linarith [htri, h_err_h, h_mid, h_err_lim]

end SecondDerivWeakStar

end Papers.arxiv_2304_15007
