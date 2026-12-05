module

public import Papers.arxiv_2305_06682.DualityAndTikhonov
public import Papers.arxiv_2305_06682.LyapunovAnalysis

/-!
# Convergence Rates, Early Stopping, and Strong-Convexity Bounds for Dual Subgradient Flow

This module formalizes the main implicit regularization theorems of Apidopoulos, Molinari,
Rosasco, and Villa (`arXiv:2305.06682`, Section 3 & Section 4.3):

- **Tail-averaged Jensen inequalities**:
  `Papers.arxiv_2305_06682.bregmanDiv_tailAvg_le`,
  `Papers.arxiv_2305_06682.residual_norm_sq_tailAvg_le`.
- **Main convergence and stability rates (Theorem 3.1)**:
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.rates`.
- **Early stopping optimality (Corollary 3.1)**:
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.earlyStopping`.
- **Strong-convexity primal iterate rates (Section 3.4)**:
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.strongConvex_rates`.
- **Euclidean specialization & non-smooth `\ell_1` compressed-sensing witness**:
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.euclidean_rates`,
  `Papers.arxiv_2305_06682.l1CompressedSensing_witness`.

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Sections 2–4):
- `\label{basiccor}` (`\eqref{rateBregman}`, `\eqref{ratefeasibility}`, `\eqref{estimateDinverse}`,
  lines 233–247 & Section 4.3 lines 649–715):
  `IsDualSubgradientFlowSol.rates`.
- `\label{earlystop}` (lines 250–258):
  `IsDualSubgradientFlowSol.earlyStopping`.
- Section 3.4 (strong convexity transfer, lines 353–364):
  `IsDualSubgradientFlowSol.strongConvex_rates`.
- Section 1 & Section 2 (`\ell_1` sparse recovery in `ℝ^p → ℝ^d`, lines 103–129):
  `IsDualSubgradientFlowSol.euclidean_rates`, `l1CompressedSensing_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_06682

section Helpers

private lemma integral_id_zero_to {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
  have hsq_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s * s) 0 t :=
    (lipschitzOnWith_id_mul ht LipschitzWith.id.lipschitzOnWith fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      simp only [id_eq, abs_of_nonneg hs.1]
      exact hs.2).absolutelyContinuousOnInterval
  have hftc_id := (hsq_ac.const_mul (1 / 2)).integral_deriv_eq_sub
  have hder_eq : ∫ s in (0 : ℝ)..t, deriv (fun s : ℝ ↦ (1 / 2) * (s * s)) s =
      ∫ s in (0 : ℝ)..t, s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hd := ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul (1 / 2)
    simp only [id_eq] at hd
    have hval : (1 / 2 : ℝ) * (1 * s + s * 1) = s := by ring
    rw [hval] at hd
    exact hd.deriv
  rw [hder_eq] at hftc_id
  linarith [show (1 / 2 : ℝ) * (0 * 0) = 0 by ring,
    show (1 / 2 : ℝ) * (t * t) = t ^ 2 / 2 by ring]

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx : IntervalIntegrable x volume a b) :
    IntervalIntegrable (fun s ↦ T (x s)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hx ⊢
  exact T.integrable_comp hx

end Helpers

section JensenHelpers

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Jensen's inequality for a proper, convex, lower semicontinuous functional `J` along the
tail average `x̂(t) = (2 / t) • ∫_{t/2}^t x(s) ds`:
`(J (x̂(t))).toReal ≤ (2 / t) ∫_{t/2}^t J(x(s)) ds`, and in particular `J (x̂(t)) ≠ ⊤`. -/
theorem toReal_le_tailAvg {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {x : ℝ → H₁} {t : ℝ} (ht : 0 < t)
    (hx_int : IntervalIntegrable x volume (t / 2) t)
    (hx_fin : ∀ s ∈ Icc (t / 2) t, J (x s) ≠ ⊤)
    (hJ_int : IntervalIntegrable (fun s ↦ (J (x s)).toReal) volume (t / 2) t) :
    J (tailAvg x t) ≠ ⊤ ∧
      (J (tailAvg x t)).toReal ≤ (2 / t) * ∫ s in (t / 2)..t, (J (x s)).toReal := by
  have hhalf : t / 2 ≤ t := by linarith
  have h2t_pos : 0 < 2 / t := div_pos two_pos ht
  have hlen : (2 / t) * (t - t / 2) = 1 := by
    field_simp
    ring
  set R : ℝ := (2 / t) * ∫ s in (t / 2)..t, (J (x s)).toReal
  obtain ⟨x₀, hx₀⟩ := hJ.exists_ne_top
  have hJ_le_R : J (tailAvg x t) ≤ (R : EReal) := by
    rw [← hJ.biconjugate_eq]
    refine TauCeti.fenchelConjugate_le (innerₗ H₁) fun z ↦ ?_
    by_cases hJz : TauCeti.fenchelConjugate (innerₗ H₁) J z = ⊤
    · rw [hJz, EReal.sub_top]
      exact bot_le
    · have hJz_bot : TauCeti.fenchelConjugate (innerₗ H₁) J z ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ H₁) hx₀ z
      set c : ℝ := (TauCeti.fenchelConjugate (innerₗ H₁) J z).toReal
      have hJz_coe : TauCeti.fenchelConjugate (innerₗ H₁) J z = (c : EReal) :=
        (EReal.coe_toReal hJz hJz_bot).symm
      have hpt : ∀ s ∈ Icc (t / 2) t, ⟪x s, z⟫_ℝ - c ≤ (J (x s)).toReal := by
        intro s hs
        have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H₁) (hx_fin s hs) hJz
        rw [innerₗ_apply_apply] at hfy
        linarith
      have hinner_int : IntervalIntegrable (fun s ↦ ⟪x s, z⟫_ℝ) volume (t / 2) t := by
        simpa [real_inner_comm] using intervalIntegrable_clm_comp (innerSL ℝ z) hhalf hx_int
      have hlin_int : IntervalIntegrable (fun s ↦ ⟪x s, z⟫_ℝ - c) volume (t / 2) t :=
        hinner_int.sub intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on hhalf hlin_int hJ_int hpt
      have hcomm : ∫ s in (t / 2)..t, ⟪x s, z⟫_ℝ = ⟪∫ s in (t / 2)..t, x s, z⟫_ℝ := by
        simpa [real_inner_comm] using (innerSL ℝ z).intervalIntegral_comp_comm hx_int
      rw [intervalIntegral.integral_sub hinner_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, hcomm] at hmono
      have hscaled := mul_le_mul_of_nonneg_left hmono h2t_pos.le
      have hinner_avg : (2 / t) * (⟪∫ s in (t / 2)..t, x s, z⟫_ℝ - (t - t / 2) * c) =
          ⟪tailAvg x t, z⟫_ℝ - c := by
        rw [tailAvg_def, inner_smul_left, RCLike.conj_to_real]
        calc
          (2 / t) * (⟪∫ s in (t / 2)..t, x s, z⟫_ℝ - (t - t / 2) * c)
            = (2 / t) * ⟪∫ s in (t / 2)..t, x s, z⟫_ℝ - ((2 / t) * (t - t / 2)) * c := by ring
          _ = (2 / t) * ⟪∫ s in (t / 2)..t, x s, z⟫_ℝ - c := by rw [hlen, one_mul]
      rw [hinner_avg] at hscaled
      rw [hJz_coe, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        real_inner_comm]
      exact hscaled
  have hne_top : J (tailAvg x t) ≠ ⊤ := fun htop ↦ by
    rw [htop] at hJ_le_R
    simp at hJ_le_R
  refine ⟨hne_top, ?_⟩
  have hcoe : J (tailAvg x t) = ((J (tailAvg x t)).toReal : EReal) :=
    (EReal.coe_toReal hne_top (hJ.ne_bot _)).symm
  rw [hcoe, EReal.coe_le_coe_iff] at hJ_le_R
  exact hJ_le_R

/-- Jensen's inequality for the Bregman divergence `D_J^u(·, xbar)` along the tail average
`x̂(t) = (2 / t) • ∫_{t/2}^t x(s) ds`. -/
theorem bregmanDiv_tailAvg_le {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {u xbar : H₁} {x : ℝ → H₁} {t : ℝ} (ht : 0 < t)
    (hx_int : IntervalIntegrable x volume (t / 2) t)
    (hx_fin : ∀ s ∈ Icc (t / 2) t, J (x s) ≠ ⊤)
    (hJ_int : IntervalIntegrable (fun s ↦ (J (x s)).toReal) volume (t / 2) t) :
    bregmanDiv J u (tailAvg x t) xbar ≤
      (2 / t) * ∫ s in (t / 2)..t, bregmanDiv J u (x s) xbar := by
  have hhalf : t / 2 ≤ t := by linarith
  have hlen : (2 / t) * (t - t / 2) = 1 := by
    field_simp
    ring
  have hJ_avg := (toReal_le_tailAvg hJ ht hx_int hx_fin hJ_int).2
  have hsub_int : IntervalIntegrable (fun s ↦ x s - xbar) volume (t / 2) t :=
    hx_int.sub intervalIntegrable_const
  have hinner_int : IntervalIntegrable (fun s ↦ ⟪u, x s - xbar⟫_ℝ) volume (t / 2) t :=
    intervalIntegrable_clm_comp (innerSL ℝ u) hhalf hsub_int
  have hcomm : ∫ s in (t / 2)..t, ⟪u, x s - xbar⟫_ℝ = ⟪u, ∫ s in (t / 2)..t, (x s - xbar)⟫_ℝ :=
    (innerSL ℝ u).intervalIntegral_comp_comm hsub_int
  have hint_sub_xbar : ∫ s in (t / 2)..t, (x s - xbar) =
      (∫ s in (t / 2)..t, x s) - (t - t / 2) • xbar := by
    rw [intervalIntegral.integral_sub hx_int intervalIntegrable_const,
      intervalIntegral.integral_const]
  have hlin_avg : (2 / t) * ∫ s in (t / 2)..t, ⟪u, x s - xbar⟫_ℝ = ⟪u, tailAvg x t - xbar⟫_ℝ := by
    rw [hcomm, hint_sub_xbar, ← real_inner_smul_right, smul_sub, ← tailAvg_def, smul_smul, hlen,
      one_smul]
  have hconst_avg : (2 / t) * ∫ _ in (t / 2)..t, (J xbar).toReal = (J xbar).toReal := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, hlen, one_mul]
  have hdecomp : (2 / t) * ∫ s in (t / 2)..t, bregmanDiv J u (x s) xbar =
      ((2 / t) * ∫ s in (t / 2)..t, (J (x s)).toReal) - (J xbar).toReal -
        ⟪u, tailAvg x t - xbar⟫_ℝ := by
    have hfun : (fun s ↦ bregmanDiv J u (x s) xbar) =
        fun s ↦ ((J (x s)).toReal - (J xbar).toReal) - ⟪u, x s - xbar⟫_ℝ := by
      ext s
      rfl
    rw [hfun, intervalIntegral.integral_sub (hJ_int.sub intervalIntegrable_const) hinner_int,
      intervalIntegral.integral_sub hJ_int intervalIntegrable_const, mul_sub, mul_sub,
      hconst_avg, hlin_avg]
  rw [bregmanDiv_def, hdecomp]
  linarith only [hJ_avg]

/-- Convexity bound for the squared residual norm along the tail average `x̂(t)`:
`‖A x̂(t) - f‖^2 ≤ (2 / t) ∫_{t/2}^t ‖A x(s) - f‖^2 ds`. -/
theorem residual_norm_sq_tailAvg_le (A : H₁ →L[ℝ] H₂) (f : H₂) {x : ℝ → H₁} {t : ℝ} (ht : 0 < t)
    (hx_int : IntervalIntegrable x volume (t / 2) t)
    (hsq_int : IntervalIntegrable (fun s ↦ ‖A (x s) - f‖ ^ 2) volume (t / 2) t) :
    ‖A (tailAvg x t) - f‖ ^ 2 ≤ (2 / t) * ∫ s in (t / 2)..t, ‖A (x s) - f‖ ^ 2 := by
  have hhalf : t / 2 ≤ t := by linarith
  have h2t_pos : 0 < 2 / t := div_pos two_pos ht
  have hlen : (2 / t) * (t - t / 2) = 1 := by
    field_simp
    ring
  let w : ℝ → H₂ := fun s ↦ A (x s) - f
  have hAx_int : IntervalIntegrable (fun s ↦ A (x s)) volume (t / 2) t :=
    intervalIntegrable_clm_comp A hhalf hx_int
  have hw_int : IntervalIntegrable w volume (t / 2) t :=
    hAx_int.sub intervalIntegrable_const
  have hw_avg : A (tailAvg x t) - f = (2 / t) • ∫ s in (t / 2)..t, w s := by
    rw [tailAvg_def, map_smul, ← A.intervalIntegral_comp_comm hx_int,
      intervalIntegral.integral_sub hAx_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, smul_smul, hlen, one_smul]
  set c : ℝ := (2 / t) * ∫ s in (t / 2)..t, ‖w s‖
  have hc_nonneg : 0 ≤ c := mul_nonneg h2t_pos.le
    (intervalIntegral.integral_nonneg hhalf fun s _ ↦ norm_nonneg _)
  have hnorm_le_c : ‖A (tailAvg x t) - f‖ ≤ c := by
    rw [hw_avg, norm_smul, Real.norm_of_nonneg h2t_pos.le]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hhalf) h2t_pos.le
  have hsq_nonneg : 0 ≤ ∫ s in (t / 2)..t, (‖w s‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hhalf fun s _ ↦ sq_nonneg _
  have hcross_int : IntervalIntegrable (fun s ↦ 2 * c * ‖w s‖) volume (t / 2) t :=
    hw_int.norm.const_mul (2 * c)
  have hexpand : (fun s ↦ (‖w s‖ - c) ^ 2) =
      fun s ↦ (‖w s‖ ^ 2 - 2 * c * ‖w s‖) + c ^ 2 := by
    ext s
    ring
  rw [hexpand, intervalIntegral.integral_add (hsq_int.sub hcross_int) intervalIntegrable_const,
    intervalIntegral.integral_sub hsq_int hcross_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hsq_nonneg
  have hhc : 2 * c * (∫ s in (t / 2)..t, ‖w s‖) = (t - t / 2) * c ^ 2 + (t - t / 2) * c ^ 2 := by
    dsimp [c]
    field_simp
    ring
  rw [hhc] at hsq_nonneg
  have hmul := mul_le_mul_of_nonneg_left hsq_nonneg h2t_pos.le
  have hcancel : (2 / t) * ((t - t / 2) * c ^ 2) = c ^ 2 := by
    rw [← mul_assoc, hlen, one_mul]
  have hc_sq_le : c ^ 2 ≤ (2 / t) * ∫ s in (t / 2)..t, ‖w s‖ ^ 2 := by
    linarith only [hmul, hcancel,
      mul_sub (2 / t) (∫ s in (t / 2)..t, ‖w s‖ ^ 2) ((t - t / 2) * c ^ 2)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_c 2).trans hc_sq_le

omit [InnerProductSpace ℝ H₂] [CompleteSpace H₂] in
/-- Weighted Cauchy–Schwarz inequality on `[0, t]`:
`∫_0^t s ‖w(s)‖ ds ≤ (t / √2) * √(∫_0^t s ‖w(s)‖^2 ds)` for `t ≥ 0`. -/
private lemma integral_mul_norm_le_sqrt {w : ℝ → H₂} {t : ℝ} (ht : 0 ≤ t)
    (hw_int1 : IntervalIntegrable (fun s ↦ s * ‖w s‖) volume 0 t)
    (hw_int2 : IntervalIntegrable (fun s ↦ s * ‖w s‖ ^ 2) volume 0 t) :
    (∫ s in (0 : ℝ)..t, s * ‖w s‖) ≤
      (t / Real.sqrt 2) * Real.sqrt (∫ s in (0 : ℝ)..t, s * ‖w s‖ ^ 2) := by
  set I₁ : ℝ := ∫ s in (0 : ℝ)..t, s * ‖w s‖
  set I₂ : ℝ := ∫ s in (0 : ℝ)..t, s * ‖w s‖ ^ 2
  have hI₁_nonneg : 0 ≤ I₁ :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg hs.1 (norm_nonneg _)
  have hI₂_nonneg : 0 ≤ I₂ :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
  have hint_id : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := integral_id_zero_to ht
  have hquad : ∀ α : ℝ, 0 ≤ (t ^ 2 / 2) * α ^ 2 - 2 * I₁ * α + I₂ := by
    intro α
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, s * (α - ‖w s‖) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
    have hexpand : (fun s : ℝ ↦ s * (α - ‖w s‖) ^ 2) =
        fun s : ℝ ↦ (α ^ 2 * s - 2 * α * (s * ‖w s‖)) + s * ‖w s‖ ^ 2 := by
      ext s
      ring
    have hi_a : IntervalIntegrable (fun s : ℝ ↦ α ^ 2 * s) volume 0 t :=
      (continuous_id.intervalIntegrable 0 t).const_mul (α ^ 2)
    have hi_b : IntervalIntegrable (fun s : ℝ ↦ 2 * α * (s * ‖w s‖)) volume 0 t :=
      hw_int1.const_mul (2 * α)
    rw [hexpand, intervalIntegral.integral_add (hi_a.sub hi_b) hw_int2,
      intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_id] at hnonneg
    dsimp [I₁, I₂] at hnonneg ⊢
    linarith only [hnonneg]
  by_cases hI₂_zero : I₂ = 0
  · by_cases ht_zero : t = 0
    · dsimp [I₁]
      rw [ht_zero, intervalIntegral.integral_same, zero_div, zero_mul]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_zero)
      have ha_pos : 0 < t ^ 2 / 2 := div_pos (sq_pos_of_pos ht_pos) two_pos
      have hα := hquad (I₁ / (t ^ 2 / 2))
      rw [hI₂_zero] at hα
      have hcancel : (t ^ 2 / 2) * (I₁ / (t ^ 2 / 2)) ^ 2 - 2 * I₁ * (I₁ / (t ^ 2 / 2)) + 0 =
          -(I₁ ^ 2 / (t ^ 2 / 2)) := by
        field_simp
        ring
      rw [hcancel] at hα
      have hI₁_sq_le : I₁ ^ 2 ≤ 0 := by
        have hmul_le := mul_le_mul_of_nonneg_left hα ha_pos.le
        have hmul : (t ^ 2 / 2) * -(I₁ ^ 2 / (t ^ 2 / 2)) = -I₁ ^ 2 := by
          field_simp
        linarith only [hmul_le, hmul]
      have hI₁_zero : I₁ = 0 := sq_eq_zero_iff.mp (le_antisymm hI₁_sq_le (sq_nonneg _))
      rw [hI₁_zero]
      exact mul_nonneg (div_nonneg ht (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · have hI₂_pos : 0 < I₂ := lt_of_le_of_ne hI₂_nonneg (Ne.symm hI₂_zero)
    have ht_pos : 0 < t := by
      by_contra hle
      have ht0 : t = 0 := le_antisymm (not_lt.mp hle) ht
      apply hI₂_zero
      dsimp [I₂]
      rw [ht0, intervalIntegral.integral_same]
    have ha_pos : 0 < t ^ 2 / 2 := div_pos (sq_pos_of_pos ht_pos) two_pos
    have hα := hquad (I₁ / (t ^ 2 / 2))
    have hcancel : (t ^ 2 / 2) * (I₁ / (t ^ 2 / 2)) ^ 2 - 2 * I₁ * (I₁ / (t ^ 2 / 2)) + I₂ =
        I₂ - I₁ ^ 2 / (t ^ 2 / 2) := by
      field_simp
      ring
    rw [hcancel] at hα
    have hI₁_sq_le : I₁ ^ 2 ≤ (t ^ 2 / 2) * I₂ := by
      have hmul_le := mul_le_mul_of_nonneg_left hα ha_pos.le
      have hmul : (t ^ 2 / 2) * (I₂ - I₁ ^ 2 / (t ^ 2 / 2)) = (t ^ 2 / 2) * I₂ - I₁ ^ 2 := by
        field_simp
      linarith only [hmul_le, hmul]
    have hsq_eq : ((t / Real.sqrt 2) * Real.sqrt I₂) ^ 2 = (t ^ 2 / 2) * I₂ := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hI₂_nonneg]
    rw [← hsq_eq] at hI₁_sq_le
    nlinarith [mul_nonneg (div_nonneg ht (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg I₂)]

end JensenHelpers

section MainRates

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Theorem 3.1 (Rates of convergence and stability)**: under Assumptions 2.1–2.3, along any
coupled solution `(x(t), y(t))` of `(7)` with tail-averaged primal trajectory
`x̂(t) = (2 / t) • ∫_{t/2}^t x(s) ds` and `C₀ := ‖y(0) - ybar‖`, for every `t > 0`:
1. **Lagrangian gap (`\eqref{rateBregman}`)**:
   `D^{-A* ybar}(x̂(t), xbar) ≤ C₀^2 / t + 2 C₀ δ + δ^2 t`;
2. **Feasibility gap (`\eqref{ratefeasibility}`)**:
   `‖A x̂(t) - f‖^2 ≤ 2 C₀^2 / t^2 + 6 C₀ (δ / t) + 6 δ^2`;
3. **Dual Bregman divergence (`\eqref{estimateDinverse}`)**:
   `D^{-A* y(t)}(xbar, x(t)) ≤ C₀^2 / (2 t) + (3 C₀ / 2) δ + (3 / 2) δ^2 t`. -/
theorem IsDualSubgradientFlowSol.rates
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    {x : ℝ → H₁} {y : ℝ → H₂} (hsol : IsDualSubgradientFlowSol J A fδ x y)
    {t : ℝ} (ht : 0 < t) :
    let C₀ : ℝ := ‖y 0 - ybar‖
    (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar ≤
        C₀ ^ 2 / t + 2 * C₀ * δ + δ ^ 2 * t) ∧
    (‖A (tailAvg x t) - f‖ ^ 2 ≤
        2 * C₀ ^ 2 / t ^ 2 + 6 * C₀ * (δ / t) + 6 * δ ^ 2) ∧
    (bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
        C₀ ^ 2 / (2 * t) + (3 * C₀ / 2) * δ + (3 / 2) * δ ^ 2 * t) := by
  intro C₀
  have ht0 : 0 ≤ t := ht.le
  have hhalf_le : t / 2 ≤ t := by linarith
  have hhalf_nonneg : 0 ≤ t / 2 := by linarith
  have h2t_pos : 0 < 2 / t := div_pos two_pos ht
  obtain ⟨L, hL⟩ := hsol.lipschitz_y
  obtain ⟨M, hM⟩ := hsol.bounded_vel
  obtain ⟨hE_ac, _⟩ := hsol.inexactDual_energy_dissipation ht0
  have hxbar_top : J xbar ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hpd.subgrad
  have hx_sub : ∀ s : ℝ, 0 ≤ s →
      -(ContinuousLinearMap.adjoint A (y s)) ∈ TauCeti.subdifferential (innerₗ H₁) J (x s) :=
    fun s hs ↦ hsol.neg_adjoint_mem_subdifferential hJ hs
  have hx_fin : ∀ s : ℝ, 0 ≤ s → J (x s) ≠ ⊤ :=
    fun s hs ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) (hx_sub s hs)
  have hBprim_nonneg : ∀ s : ℝ, 0 ≤ s →
      0 ≤ bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar :=
    fun s hs ↦ bregmanDiv_nonneg hpd.subgrad (hx_fin s hs)
  have hBdual_nonneg : ∀ s : ℝ, 0 ≤ s →
      0 ≤ bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s) :=
    fun s hs ↦ bregmanDiv_nonneg (hx_sub s hs) hxbar_top
  -- Integrability of `x` and `(J (x s)).toReal` on `[0, t]` and `[t/2, t]`
  have hx_int_0t : IntervalIntegrable x volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (hsol.integrable_x t ht0)
  have hx_int_half : IntervalIntegrable x volume (t / 2) t :=
    hx_int_0t.mono_set (by
      rw [uIcc_of_le hhalf_le, uIcc_of_le ht0]
      exact Icc_subset_Icc_left hhalf_nonneg)
  have hy_icc : ContinuousOn (fun s ↦ y s - ybar) (Icc 0 t) :=
    ((hL.mono Icc_subset_Ici_self).continuousOn).sub continuousOn_const
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_icc
  have hAfd_int : IntegrableOn (fun s ↦ A (x s) - fδ) (Icc 0 t) volume :=
    (A.integrable_comp (hsol.integrable_x t ht0)).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hBprim_int_0t : IntervalIntegrable
      (fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    have hcongr : EqOn
        (fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar)
        (fun s ↦ (inexactDual J A fδ ybar).toReal - (inexactDual J A fδ (y s)).toReal -
          ⟪A (x s) - fδ, y s - ybar⟫_ℝ) (Icc 0 t) :=
      fun s hs ↦ hsol.bregmanDiv_primal_eq_inexactDual_sub hJ hpd hs.1
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Icc
    have hE_cont : ContinuousOn (fun s ↦ (inexactDual J A fδ (y s)).toReal) (Icc 0 t) := by
      have := hE_ac.continuousOn
      rwa [uIcc_of_le ht0] at this
    have hinner_int : IntegrableOn (fun s ↦ ⟪A (x s) - fδ, y s - ybar⟫_ℝ) (Icc 0 t) volume := by
      refine (hAfd_int.norm.mul_const (max Cy 0)).mono'
        (((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
          (hAfd_int.aestronglyMeasurable.prodMk
            (hy_icc.aestronglyMeasurable measurableSet_Icc)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hCy s hs).trans (le_max_left Cy 0)) (norm_nonneg _))
    exact (continuousOn_const.sub hE_cont).integrableOn_Icc.sub hinner_int
  have hJ_int_0t : IntervalIntegrable (fun s ↦ (J (x s)).toReal) volume 0 t := by
    have hfun : (fun s ↦ (J (x s)).toReal) =
        fun s ↦ (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar +
          (J xbar).toReal) + ⟪-(ContinuousLinearMap.adjoint A ybar), x s - xbar⟫_ℝ := by
      ext s
      rw [bregmanDiv_def]
      ring
    rw [hfun]
    exact (hBprim_int_0t.add intervalIntegrable_const).add
      (intervalIntegrable_clm_comp (innerSL ℝ (-(ContinuousLinearMap.adjoint A ybar))) ht0
        (hx_int_0t.sub intervalIntegrable_const))
  have hJ_int_half : IntervalIntegrable (fun s ↦ (J (x s)).toReal) volume (t / 2) t :=
    hJ_int_0t.mono_set (by
      rw [uIcc_of_le hhalf_le, uIcc_of_le ht0]
      exact Icc_subset_Icc_left hhalf_nonneg)
  have hBprim_int_half : IntervalIntegrable
      (fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar) volume (t / 2) t :=
    hBprim_int_0t.mono_set (by
      rw [uIcc_of_le hhalf_le, uIcc_of_le ht0]
      exact Icc_subset_Icc_left hhalf_nonneg)
  have hBdual_int_0t : IntervalIntegrable
      (fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s)) volume 0 t := by
    have hfun : (fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s)) =
        fun s ↦ ⟪ybar - y s, A (x s) - f⟫_ℝ -
          bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar := by
      ext s
      have hsym := bregmanDiv_symmetrized J (-(ContinuousLinearMap.adjoint A (y s)))
        (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar
      rw [neg_sub_neg, ← map_sub, ContinuousLinearMap.adjoint_inner_left, map_sub,
        hpd.feasible] at hsym
      linarith only [hsym]
    rw [hfun]
    have hAf_int : IntervalIntegrable (fun s ↦ A (x s) - f) volume 0 t :=
      (intervalIntegrable_clm_comp A ht0 hx_int_0t).sub intervalIntegrable_const
    have hinner_int : IntervalIntegrable (fun s ↦ ⟪ybar - y s, A (x s) - f⟫_ℝ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0] at hAf_int ⊢
      have hy_icc' : ContinuousOn (fun s ↦ ybar - y s) (Icc 0 t) :=
        continuousOn_const.sub (hL.mono Icc_subset_Ici_self).continuousOn
      obtain ⟨Cy', hCy'⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_icc'
      refine (hAf_int.norm.mul_const (max Cy' 0)).mono'
        (((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
          ((hy_icc'.aestronglyMeasurable measurableSet_Icc).prodMk
            hAf_int.aestronglyMeasurable))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hCy' s hs).trans (le_max_left Cy' 0)) (norm_nonneg _))
    exact hinner_int.sub hBprim_int_0t
  -- Bound (1): Lagrangian gap `\eqref{rateBregman}`
  obtain ⟨_, hDsym_le⟩ := hsol.dual_dist_and_symmetrized_bregman_le hJ hpd hnoise ht0
  have hrate1 : bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar ≤
      C₀ ^ 2 / t + 2 * C₀ * δ + δ ^ 2 * t := by
    have hjen := bregmanDiv_tailAvg_le hJ (u := -(ContinuousLinearMap.adjoint A ybar))
      (xbar := xbar) ht hx_int_half (fun s hs ↦ hx_fin s (hhalf_nonneg.trans hs.1)) hJ_int_half
    have hmono1 : ∫ s in (t / 2)..t,
          bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar ≤
        ∫ s in (0 : ℝ)..t,
          bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hBprim_int_0t.mono_set (by
          rw [uIcc_of_le hhalf_nonneg, uIcc_of_le ht0]
          exact Icc_subset_Icc_right hhalf_le))
        hBprim_int_half
      have hpos0 : 0 ≤ ∫ s in (0 : ℝ)..(t / 2),
          bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar :=
        intervalIntegral.integral_nonneg hhalf_nonneg fun s hs ↦ hBprim_nonneg s hs.1
      linarith only [hsplit, hpos0]
    have hmono2 : ∫ s in (0 : ℝ)..t,
          bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar ≤
        ∫ s in (0 : ℝ)..t,
          (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar +
            bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s)) := by
      rw [intervalIntegral.integral_add hBprim_int_0t hBdual_int_0t]
      have hpos2 : 0 ≤ ∫ s in (0 : ℝ)..t,
          bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s) :=
        intervalIntegral.integral_nonneg ht0 fun s hs ↦ hBdual_nonneg s hs.1
      linarith only [hpos2]
    have hcomb := hjen.trans
      (mul_le_mul_of_nonneg_left (hmono1.trans (hmono2.trans hDsym_le)) h2t_pos.le)
    have halg : (2 / t) * (C₀ ^ 2 / 2 + C₀ * δ * t + (δ * t) ^ 2 / 2) =
        C₀ ^ 2 / t + 2 * C₀ * δ + δ ^ 2 * t := by
      dsimp [C₀]
      field_simp
    linarith only [hcomb, halg]
  -- Lyapunov energy bound `\eqref{eq: gros lyap2}` and `\eqref{teleytaio}`
  obtain ⟨_, hV_anti⟩ := hsol.lyapunovEnergy_absolutelyContinuous_and_antitone hJ hpd hnoise
  have hVt_le_V0 : lyapunovEnergy J A f δ xbar ybar x y t ≤
      lyapunovEnergy J A f δ xbar ybar x y 0 :=
    hV_anti (by simp : (0 : ℝ) ∈ Ici 0) ht0 ht0
  rw [lyapunovEnergy_def, lyapunovEnergy_zero] at hVt_le_V0
  have hy_int_0t : IntervalIntegrable (fun s ↦ ‖y s - ybar‖) volume 0 t :=
    hy_icc.norm.intervalIntegrable_of_Icc ht0
  have hpsi_int_le : δ * (∫ s in (0 : ℝ)..t, ‖y s - ybar‖) ≤
      C₀ * δ * t + (δ * t) ^ 2 / 2 := by
    have hmono_y : ∫ s in (0 : ℝ)..t, ‖y s - ybar‖ ≤ ∫ s in (0 : ℝ)..t, (C₀ + δ * s) := by
      refine intervalIntegral.integral_mono_on ht0 hy_int_0t
        ((by fun_prop : Continuous fun s ↦ C₀ + δ * s).intervalIntegrable 0 t) fun s hs ↦ ?_
      exact (hsol.dual_dist_and_symmetrized_bregman_le hJ hpd hnoise hs.1).1
    have hint_id := integral_id_zero_to ht0
    have hint_ds : IntervalIntegrable (fun s : ℝ ↦ δ * s) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ ↦ δ * s).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_ds,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_id,
      smul_eq_mul, sub_zero] at hmono_y
    have hmul := mul_le_mul_of_nonneg_left hmono_y hnoise.nonneg
    linarith only [hmul,
      show δ * (C₀ * t + δ * (t ^ 2 / 2)) = C₀ * δ * t + (δ * t) ^ 2 / 2 by ring]
  have hAf_int_0t : IntegrableOn (fun s ↦ A (x s) - f) (Icc 0 t) volume :=
    (A.integrable_comp (hsol.integrable_x t ht0)).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hAf_bdd : ∀ s ∈ Icc 0 t, ‖A (x s) - f‖ ≤ (M : ℝ) + δ := by
    intro s hs
    have hsplit : A (x s) - f = (A (x s) - fδ) + (fδ - f) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hM s hs.1) hnoise.bound)
  have hw_int1 : IntervalIntegrable (fun s ↦ s * ‖A (x s) - f‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    refine (integrableOn_const (C := t * ((M : ℝ) + δ))
      (hs := measure_Icc_lt_top.ne)).mono'
      ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).mul
        hAf_int_0t.norm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 (norm_nonneg _))]
    exact mul_le_mul hs.2 (hAf_bdd s hs) (norm_nonneg _) ht0
  have hw_int2 : IntervalIntegrable (fun s ↦ s * ‖A (x s) - f‖ ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    refine (integrableOn_const (C := t * ((M : ℝ) + δ) ^ 2)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).mul
        (hAf_int_0t.norm.aestronglyMeasurable.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 (sq_nonneg _))]
    exact mul_le_mul hs.2 (pow_le_pow_left₀ (norm_nonneg _) (hAf_bdd s hs) 2) (sq_nonneg _) ht0
  set I₂ : ℝ := ∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖ ^ 2
  have hI₂_nonneg : 0 ≤ I₂ :=
    intervalIntegral.integral_nonneg ht0 fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
  set S : ℝ := Real.sqrt I₂
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg I₂
  have hS_sq : S ^ 2 = I₂ := Real.sq_sqrt hI₂_nonneg
  have hcs_w : δ * (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖) ≤ (δ * t / Real.sqrt 2) * S := by
    have h1 := mul_le_mul_of_nonneg_left (integral_mul_norm_le_sqrt ht0 hw_int1 hw_int2)
      hnoise.nonneg
    linarith only [h1, show δ * ((t / Real.sqrt 2) * S) = (δ * t / Real.sqrt 2) * S by ring]
  have hpos_Bprim : 0 ≤ ∫ s in (0 : ℝ)..t,
      bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar :=
    intervalIntegral.integral_nonneg ht0 fun s hs ↦ hBprim_nonneg s hs.1
  have hpos_y : 0 ≤ (1 / 2 : ℝ) * ‖y t - ybar‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hpos_Bdual : 0 ≤ t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) :=
    mul_nonneg ht0 (hBdual_nonneg t ht0)
  have hlyap_main : t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) + S ^ 2 ≤
      (C₀ + δ * t) ^ 2 / 2 + (δ * t / Real.sqrt 2) * S := by
    have hsq_id : C₀ ^ 2 / 2 + C₀ * δ * t + (δ * t) ^ 2 / 2 = (C₀ + δ * t) ^ 2 / 2 := by ring
    have hhalf_c : (1 / 2 : ℝ) * ‖y 0 - ybar‖ ^ 2 = C₀ ^ 2 / 2 := by
      dsimp [C₀]
      ring
    change (((1 / 2) * ‖y t - ybar‖ ^ 2 + I₂ - δ * (∫ s in (0 : ℝ)..t, ‖y s - ybar‖)) -
        δ * (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖)) +
      (∫ s in (0 : ℝ)..t, bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar) +
      t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
      (1 / 2) * ‖y 0 - ybar‖ ^ 2 at hVt_le_V0
    linarith only [hVt_le_V0, hpsi_int_le, hcs_w, hpos_Bprim, hpos_y, hsq_id, hhalf_c, hS_sq]
  have hS_quad : S ^ 2 ≤ (C₀ + δ * t) ^ 2 / 2 + (δ * t / Real.sqrt 2) * S := by
    linarith only [hlyap_main, hpos_Bdual]
  have hS_le : S ≤ (C₀ + 2 * δ * t) / Real.sqrt 2 := by
    have hC₀_nonneg : 0 ≤ C₀ := norm_nonneg _
    have hdt_nonneg : 0 ≤ δ * t := mul_nonneg hnoise.nonneg ht0
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    by_cases hsum_zero : C₀ + δ * t = 0
    · have hS2 : S ^ 2 ≤ 0 := by
        rw [hsum_zero] at hS_quad
        have hC0 : C₀ = 0 := by linarith only [hsum_zero, hC₀_nonneg, hdt_nonneg]
        have hdt0 : δ * t = 0 := by linarith only [hsum_zero, hC₀_nonneg, hdt_nonneg]
        rw [hdt0] at hS_quad
        linarith only [hS_quad, show (0 : ℝ) ^ 2 / 2 + 0 / Real.sqrt 2 * S = 0 by ring]
      have hS0 : S = 0 := sq_eq_zero_iff.mp (le_antisymm hS2 (sq_nonneg _))
      rw [hS0]
      exact div_nonneg (by linarith only [hC₀_nonneg, hdt_nonneg]) hsqrt2_pos.le
    · have hsum_pos : 0 < C₀ + δ * t :=
        lt_of_le_of_ne (add_nonneg hC₀_nonneg hdt_nonneg) (Ne.symm hsum_zero)
      have hfac_pos : 0 < S + (C₀ + δ * t) / Real.sqrt 2 :=
        add_pos_of_nonneg_of_pos hS_nonneg (div_pos hsum_pos hsqrt2_pos)
      have hprod_le : (S - (C₀ + 2 * δ * t) / Real.sqrt 2) *
          (S + (C₀ + δ * t) / Real.sqrt 2) ≤ 0 := by
        have hid : (S - (C₀ + 2 * δ * t) / Real.sqrt 2) * (S + (C₀ + δ * t) / Real.sqrt 2) =
            (S ^ 2 - (C₀ + δ * t) ^ 2 / 2 - (δ * t / Real.sqrt 2) * S) -
              (δ * t * (C₀ + δ * t)) / 2 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hprod_sqrt : ((C₀ + 2 * δ * t) / Real.sqrt 2) * ((C₀ + δ * t) / Real.sqrt 2) =
              ((C₀ + 2 * δ * t) * (C₀ + δ * t)) / 2 := by
            rw [div_mul_div_comm, ← sq, h2]
          calc
            (S - (C₀ + 2 * δ * t) / Real.sqrt 2) * (S + (C₀ + δ * t) / Real.sqrt 2)
              = S ^ 2 + ((C₀ + δ * t) / Real.sqrt 2 - (C₀ + 2 * δ * t) / Real.sqrt 2) * S -
                  ((C₀ + 2 * δ * t) / Real.sqrt 2) * ((C₀ + δ * t) / Real.sqrt 2) := by ring
            _ = S ^ 2 - (δ * t / Real.sqrt 2) * S -
                  ((C₀ + 2 * δ * t) * (C₀ + δ * t)) / 2 := by
                rw [hprod_sqrt]
                ring
            _ = (S ^ 2 - (C₀ + δ * t) ^ 2 / 2 - (δ * t / Real.sqrt 2) * S) -
                  (δ * t * (C₀ + δ * t)) / 2 := by ring
        have hrem_nonneg : 0 ≤ (δ * t * (C₀ + δ * t)) / 2 :=
          div_nonneg (mul_nonneg hdt_nonneg hsum_pos.le) (by norm_num)
        linarith only [hS_quad, hid, hrem_nonneg]
      have hdiff_le : S - (C₀ + 2 * δ * t) / Real.sqrt 2 ≤ 0 :=
        nonpos_of_mul_nonpos_left hprod_le hfac_pos
      linarith only [hdiff_le]
  have hteleytaio : t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) + S ^ 2 ≤
      C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2 := by
    have hlin_S : (δ * t / Real.sqrt 2) * S ≤
        (δ * t / Real.sqrt 2) * ((C₀ + 2 * δ * t) / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hS_le
        (div_nonneg (mul_nonneg hnoise.nonneg ht0) (Real.sqrt_nonneg 2))
    have halg : (C₀ + δ * t) ^ 2 / 2 +
        (δ * t / Real.sqrt 2) * ((C₀ + 2 * δ * t) / Real.sqrt 2) =
        C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_mul_div_comm, ← sq, h2]
      ring
    linarith only [hlyap_main, hlin_S, halg]
  -- Bound (3): dual Bregman divergence `\eqref{estimateDinverse}`
  have hrate3 : bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
      C₀ ^ 2 / (2 * t) + (3 * C₀ / 2) * δ + (3 / 2) * δ ^ 2 * t := by
    have hS2_nonneg : 0 ≤ S ^ 2 := sq_nonneg S
    have htB_le : t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
        C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2 := by
      linarith only [hteleytaio, hS2_nonneg]
    have hdiv := mul_le_mul_of_nonneg_left htB_le (inv_nonneg.mpr ht0)
    have hleft : t⁻¹ * (t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t)) =
        bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) := by
      field_simp
    have hright : t⁻¹ * (C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2) =
        C₀ ^ 2 / (2 * t) + (3 * C₀ / 2) * δ + (3 / 2) * δ ^ 2 * t := by
      field_simp
    linarith only [hdiv, hleft, hright]
  -- Bound (2): feasibility gap `\eqref{ratefeasibility}`
  have hrate2 : ‖A (tailAvg x t) - f‖ ^ 2 ≤
      2 * C₀ ^ 2 / t ^ 2 + 6 * C₀ * (δ / t) + 6 * δ ^ 2 := by
    have hAf_half_int : IntervalIntegrable (fun s ↦ ‖A (x s) - f‖ ^ 2) volume (t / 2) t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hhalf_le]
      have hAf_half : IntegrableOn (fun s ↦ A (x s) - f) (Icc (t / 2) t) volume :=
        (A.integrable_comp
          ((hsol.integrable_x t ht0).mono_set (Icc_subset_Icc_left hhalf_nonneg))).sub
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
      refine (integrableOn_const (C := ((M : ℝ) + δ) ^ 2)
        (hs := measure_Icc_lt_top.ne)).mono'
        (hAf_half.norm.aestronglyMeasurable.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAf_bdd s ⟨hhalf_nonneg.trans hs.1, hs.2⟩) 2
    have hjen_res := residual_norm_sq_tailAvg_le A f ht hx_int_half hAf_half_int
    have hw_half_int : IntervalIntegrable (fun s ↦ s * ‖A (x s) - f‖ ^ 2) volume (t / 2) t :=
      hw_int2.mono_set (by
        rw [uIcc_of_le hhalf_le, uIcc_of_le ht0]
        exact Icc_subset_Icc_left hhalf_nonneg)
    have hweight : (t / 2) * (∫ s in (t / 2)..t, ‖A (x s) - f‖ ^ 2) ≤
        ∫ s in (t / 2)..t, s * ‖A (x s) - f‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hhalf_le (hAf_half_int.const_mul (t / 2))
        hw_half_int fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right hs.1 (sq_nonneg _)
    have hmono_I2 : ∫ s in (t / 2)..t, s * ‖A (x s) - f‖ ^ 2 ≤ S ^ 2 := by
      rw [hS_sq]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hw_int2.mono_set (by
          rw [uIcc_of_le hhalf_nonneg, uIcc_of_le ht0]
          exact Icc_subset_Icc_right hhalf_le))
        hw_half_int
      have hpos0 : 0 ≤ ∫ s in (0 : ℝ)..(t / 2), s * ‖A (x s) - f‖ ^ 2 :=
        intervalIntegral.integral_nonneg hhalf_nonneg fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _)
      dsimp [I₂]
      linarith only [hsplit, hpos0]
    have hS2_le : S ^ 2 ≤ C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2 := by
      linarith only [hteleytaio, hpos_Bdual]
    have h4t2_nonneg : 0 ≤ 4 / t ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have hstep1 : (2 / t) * (∫ s in (t / 2)..t, ‖A (x s) - f‖ ^ 2) =
        (4 / t ^ 2) * ((t / 2) * ∫ s in (t / 2)..t, ‖A (x s) - f‖ ^ 2) := by
      field_simp
      ring
    have halg2 : (4 / t ^ 2) * (C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2) =
        2 * C₀ ^ 2 / t ^ 2 + 6 * C₀ * (δ / t) + 6 * δ ^ 2 := by
      field_simp
      ring
    have hcomb2 : ‖A (tailAvg x t) - f‖ ^ 2 ≤
        (4 / t ^ 2) * (C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2) := by
      calc
        ‖A (tailAvg x t) - f‖ ^ 2 ≤ (2 / t) * ∫ s in (t / 2)..t, ‖A (x s) - f‖ ^ 2 := hjen_res
        _ = (4 / t ^ 2) * ((t / 2) * ∫ s in (t / 2)..t, ‖A (x s) - f‖ ^ 2) := hstep1
        _ ≤ (4 / t ^ 2) * ∫ s in (t / 2)..t, s * ‖A (x s) - f‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hweight h4t2_nonneg
        _ ≤ (4 / t ^ 2) * S ^ 2 := mul_le_mul_of_nonneg_left hmono_I2 h4t2_nonneg
        _ ≤ (4 / t ^ 2) * (C₀ ^ 2 / 2 + (3 * C₀ / 2) * δ * t + (3 / 2) * (δ * t) ^ 2) :=
            mul_le_mul_of_nonneg_left hS2_le h4t2_nonneg
    linarith only [hcomb2, halg2]
  exact ⟨hrate1, hrate2, hrate3⟩

/-- **Corollary 3.1 (Early stopping)**: under Assumptions 2.1–2.3, for `δ > 0` and `y(0) ≠ ybar`,
at the early-stopping time `t* := ‖y(0) - ybar‖ / δ`:
1. `D^{-A* ybar}(x̂(t*), xbar) ≤ 4 ‖y(0) - ybar‖ δ`;
2. `‖A x̂(t*) - f‖ ≤ √14 δ`. -/
theorem IsDualSubgradientFlowSol.earlyStopping
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    {x : ℝ → H₁} {y : ℝ → H₂} (hsol : IsDualSubgradientFlowSol J A fδ x y)
    (hδ : 0 < δ) (hy0 : y 0 ≠ ybar) :
    let t_star : ℝ := ‖y 0 - ybar‖ / δ
    (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t_star) xbar ≤
        4 * ‖y 0 - ybar‖ * δ) ∧
    (‖A (tailAvg x t_star) - f‖ ≤ Real.sqrt 14 * δ) := by
  intro t_star
  set C₀ : ℝ := ‖y 0 - ybar‖
  have hy0_ne : ‖y 0 - ybar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy0)
  have hC₀_pos : 0 < C₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
  have ht_pos : 0 < t_star := div_pos hC₀_pos hδ
  obtain ⟨hr1, hr2, _⟩ := hsol.rates hJ hpd hnoise ht_pos
  have h1 : bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t_star) xbar ≤
      4 * C₀ * δ := by
    have halg : ‖y 0 - ybar‖ ^ 2 / (‖y 0 - ybar‖ / δ) + 2 * ‖y 0 - ybar‖ * δ +
        δ ^ 2 * (‖y 0 - ybar‖ / δ) = 4 * ‖y 0 - ybar‖ * δ := by
      field_simp [hy0_ne, hδ.ne']
      ring
    exact hr1.trans_eq halg
  have h2_sq : ‖A (tailAvg x t_star) - f‖ ^ 2 ≤ (Real.sqrt 14 * δ) ^ 2 := by
    have halg : 2 * ‖y 0 - ybar‖ ^ 2 / (‖y 0 - ybar‖ / δ) ^ 2 +
        6 * ‖y 0 - ybar‖ * (δ / (‖y 0 - ybar‖ / δ)) + 6 * δ ^ 2 = 14 * δ ^ 2 := by
      field_simp [hy0_ne, hδ.ne']
      ring
    have h14 : (Real.sqrt 14 * δ) ^ 2 = 14 * δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
    exact (hr2.trans_eq halg).trans_eq h14.symm
  refine ⟨h1, ?_⟩
  nlinarith [norm_nonneg (A (tailAvg x t_star) - f),
    mul_nonneg (Real.sqrt_nonneg 14) hδ.le]

/-- **Section 3.4 (Strong convexity transfer)**: when `J` is finite-valued and
`z ↦ (J z).toReal` is `μ`-strongly convex (`μ > 0`), the Lagrangian gap bound of Theorem 3.1
and Corollary 3.1 directly controls the squared primal distance `(μ / 2) ‖x̂(t) - xbar‖^2`. -/
theorem IsDualSubgradientFlowSol.strongConvex_rates
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {μ : ℝ} (hsc : StrongConvexOn univ μ (fun z ↦ (J z).toReal))
    (hJ_top : ∀ z : H₁, J z ≠ ⊤)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    {x : ℝ → H₁} {y : ℝ → H₂} (hsol : IsDualSubgradientFlowSol J A fδ x y) :
    (∀ t : ℝ, 0 < t →
      (μ / 2) * ‖tailAvg x t - xbar‖ ^ 2 ≤
        ‖y 0 - ybar‖ ^ 2 / t + 2 * ‖y 0 - ybar‖ * δ + δ ^ 2 * t) ∧
    (0 < δ → y 0 ≠ ybar →
      (μ / 2) * ‖tailAvg x (‖y 0 - ybar‖ / δ) - xbar‖ ^ 2 ≤ 4 * ‖y 0 - ybar‖ * δ) := by
  have hdist_le : ∀ t : ℝ,
      (μ / 2) * ‖tailAvg x t - xbar‖ ^ 2 ≤
        bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar :=
    fun _ ↦ bregmanDiv_ge_of_strongConvexOn hsc hJ_top hpd.subgrad
  refine ⟨fun t ht ↦ (hdist_le t).trans (hsol.rates hJ hpd hnoise ht).1, ?_⟩
  intro hδ hy0
  exact (hdist_le _).trans (hsol.earlyStopping hJ hpd hnoise hδ hy0).1

end MainRates

section EuclideanAndWitness

/-- **Euclidean specialization (Theorem 3.1 & Corollary 3.1 on `ℝ^p → ℝ^d`)**:
specialization of the dual subgradient flow convergence and early-stopping bounds to finite
dimensional Euclidean spaces `EuclideanSpace ℝ (Fin p)` and `EuclideanSpace ℝ (Fin d)`. -/
theorem IsDualSubgradientFlowSol.euclidean_rates
    {p d : ℕ} {J : EuclideanSpace ℝ (Fin p) → EReal} (hJ : IsProperConvexLsc J)
    {A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f fδ : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    {xbar : EuclideanSpace ℝ (Fin p)} {ybar : EuclideanSpace ℝ (Fin d)}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    {x : ℝ → EuclideanSpace ℝ (Fin p)} {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDualSubgradientFlowSol J A fδ x y) :
    (∀ t : ℝ, 0 < t →
      bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar ≤
        ‖y 0 - ybar‖ ^ 2 / t + 2 * ‖y 0 - ybar‖ * δ + δ ^ 2 * t) ∧
    (0 < δ → y 0 ≠ ybar →
      ‖A (tailAvg x (‖y 0 - ybar‖ / δ)) - f‖ ≤ Real.sqrt 14 * δ) :=
  ⟨fun _ ht ↦ (hsol.rates hJ hpd hnoise ht).1,
   fun hδ hy0 ↦ (hsol.earlyStopping hJ hpd hnoise hδ hy0).2⟩

/-- **Non-smooth `\ell_1` compressed-sensing witness**: on `ℝ² → ℝ¹` with the non-differentiable
`\ell_1` regularizer `J(x) = |x₀| + |x₁|`, measurement operator `A(x) = x₀ + x₁`, exact datum
`f = 1`, sparse primal solution `xbar = (1, 0)`, and dual certificate `ybar = -1`, the standing
convexity, KKT saddle-point, and dual chain-rule assumptions hold jointly. -/
theorem l1CompressedSensing_witness :
    let J : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toLinearMap :=
          { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + x 1)
            map_add' := fun x y ↦ by
              ext i
              simp [add_add_add_comm]
            map_smul' := fun c x ↦ by
              ext i
              simp [mul_add] }
        cont := by fun_prop }
    let f : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ybar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -1)
    IsProperConvexLsc J ∧ IsPrimalDualSol J A f xbar ybar ∧ HasDualChainRule J A := by
  intro J A f xbar ybar
  have habs_conv : ConvexOn ℝ univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        norm_add_le (a • x) (b • y)⟩
  have hJ_conv : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + |x 1|) := by
    have h0 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) :=
      habs_conv.comp_linearMap
        { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have h1 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) :=
      habs_conv.comp_linearMap
        { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact h0.add h1
  have hJ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + |x 1|) := by fun_prop
  have hJ : IsProperConvexLsc J :=
    { proper := (TauCeti.isProper_def J).2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
      convex_epigraph := by
        have hepi := hJ_conv.convex_epigraph
        simp only [mem_univ, true_and] at hepi
        have hset : {p : EuclideanSpace ℝ (Fin 2) × ℝ | J p.1 ≤ (p.2 : EReal)} =
            {p : EuclideanSpace ℝ (Fin 2) × ℝ | |p.1 0| + |p.1 1| ≤ p.2} := by
          ext ⟨x, r⟩
          simp only [J, mem_ofPred_eq, EReal.coe_le_coe_iff]
        rwa [hset]
      lowerSemicontinuous :=
        (EReal.continuous_coe_iff.mpr hJ_cont).lowerSemicontinuous }
  have hadj : ∀ (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 2),
      ContinuousLinearMap.adjoint A y i = y 0 := by
    intro y i
    have hinner := ContinuousLinearMap.adjoint_inner_left A
      (WithLp.toLp 2 (Pi.single i (1 : ℝ))) y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two, Pi.single_apply, A, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk] at hinner
    fin_cases i <;> simp at hinner ⊢ <;> linarith
  have hpd : IsPrimalDualSol J A f xbar ybar :=
    { subgrad := by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
        simp only [J, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_two, xbar, Matrix.cons_val_zero, Matrix.cons_val_one,
          abs_one, abs_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hneg0 : (-(ContinuousLinearMap.adjoint A ybar)) 0 = 1 := by
          change -((ContinuousLinearMap.adjoint A ybar) 0) = 1
          rw [hadj]
          simp [ybar]
        have hneg1 : (-(ContinuousLinearMap.adjoint A ybar)) 1 = 1 := by
          change -((ContinuousLinearMap.adjoint A ybar) 1) = 1
          rw [hadj]
          simp [ybar]
        have hsub0 : (z - xbar) 0 = z 0 - 1 := rfl
        have hsub1 : (z - xbar) 1 = z 1 := sub_zero (z 1)
        change |z 0| + |z 1| ≥ 1 +
          ((-(ContinuousLinearMap.adjoint A ybar)) 0 * (z - xbar) 0 +
            (-(ContinuousLinearMap.adjoint A ybar)) 1 * (z - xbar) 1)
        rw [hneg0, hneg1, hsub0, hsub1]
        have h0 : z 0 ≤ |z 0| := le_abs_self _
        have h1 : z 1 ≤ |z 1| := le_abs_self _
        linarith only [h0, h1]
      feasible := by
        ext i
        fin_cases i
        simp [A, f, xbar] }
  set φ : EuclideanSpace ℝ (Fin 2) → Prop := fun u ↦ |u 0| ≤ 1 ∧ |u 1| ≤ 1
  set ψ : EuclideanSpace ℝ (Fin 1) → Prop := fun z ↦ |z 0| ≤ 1
  have hJstar_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u =
        if φ u then 0 else ⊤ := by
    intro u
    split_ifs with hu
    · refine le_antisymm ?_ ?_
      · refine TauCeti.fenchelConjugate_le (innerₗ _) fun z ↦ ?_
        simp only [J, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_two, ← EReal.coe_sub]
        have hb0 : z 0 * u 0 ≤ |z 0| := by
          calc
            z 0 * u 0 ≤ |z 0 * u 0| := le_abs_self _
            _ = |z 0| * |u 0| := abs_mul _ _
            _ ≤ |z 0| * 1 := mul_le_mul_of_nonneg_left hu.1 (abs_nonneg _)
            _ = |z 0| := mul_one _
        have hb1 : z 1 * u 1 ≤ |z 1| := by
          calc
            z 1 * u 1 ≤ |z 1 * u 1| := le_abs_self _
            _ = |z 1| * |u 1| := abs_mul _ _
            _ ≤ |z 1| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
            _ = |z 1| := mul_one _
        exact EReal.coe_le_coe_iff.mpr (by linarith only [hb0, hb1])
      · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J 0 u
        simpa [J] using h0
    · rw [eq_top_iff]
      have hJ0 : J 0 ≠ ⊤ := by simp [J]
      by_cases hu0 : 1 < |u 0|
      · have hlim : ∀ n : ℕ, (((n : ℝ) * (|u 0| - 1) : ℝ) : EReal) ≤
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u := by
          intro n
          let z : EuclideanSpace ℝ (Fin 2) :=
            WithLp.toLp 2 ![if 0 ≤ u 0 then (n : ℝ) else -(n : ℝ), 0]
          have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J z u
          have hval : ((innerₗ (EuclideanSpace ℝ (Fin 2)) z u : ℝ) : EReal) - J z =
              (((n : ℝ) * (|u 0| - 1) : ℝ) : EReal) := by
            simp only [J, z, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, abs_zero, add_zero, ← EReal.coe_sub]
            congr 1
            split_ifs with hsign
            · rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hsign]
              ring
            · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_of_neg (not_le.mp hsign)]
              ring
          rwa [hval] at hsub
        by_contra hlt
        have htop_ne : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u ≠ ⊤ :=
          ne_of_lt (not_le.mp hlt)
        have hbot_ne : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u ≠ ⊥ :=
          TauCeti.fenchelConjugate_ne_bot (innerₗ _) hJ0 u
        set r : ℝ := (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u).toReal
        have hcoe_r : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u =
            (r : EReal) := (EReal.coe_toReal htop_ne hbot_ne).symm
        obtain ⟨n, hn⟩ := exists_nat_gt (r / (|u 0| - 1))
        have hstep := hlim n
        rw [hcoe_r, EReal.coe_le_coe_iff] at hstep
        have hpos : 0 < |u 0| - 1 := sub_pos.mpr hu0
        have hmul := (div_lt_iff₀ hpos).mp hn
        linarith only [hstep, hmul]
      · have hu1 : 1 < |u 1| := by
          by_contra hle
          exact hu ⟨not_lt.mp hu0, not_lt.mp hle⟩
        have hlim : ∀ n : ℕ, (((n : ℝ) * (|u 1| - 1) : ℝ) : EReal) ≤
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u := by
          intro n
          let z : EuclideanSpace ℝ (Fin 2) :=
            WithLp.toLp 2 ![0, if 0 ≤ u 1 then (n : ℝ) else -(n : ℝ)]
          have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J z u
          have hval : ((innerₗ (EuclideanSpace ℝ (Fin 2)) z u : ℝ) : EReal) - J z =
              (((n : ℝ) * (|u 1| - 1) : ℝ) : EReal) := by
            simp only [J, z, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, abs_zero, zero_add, ← EReal.coe_sub]
            congr 1
            split_ifs with hsign
            · rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hsign]
              ring
            · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_of_neg (not_le.mp hsign)]
              ring
          rwa [hval] at hsub
        by_contra hlt
        have htop_ne : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u ≠ ⊤ :=
          ne_of_lt (not_le.mp hlt)
        have hbot_ne : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u ≠ ⊥ :=
          TauCeti.fenchelConjugate_ne_bot (innerₗ _) hJ0 u
        set r : ℝ := (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u).toReal
        have hcoe_r : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J u =
            (r : EReal) := (EReal.coe_toReal htop_ne hbot_ne).symm
        obtain ⟨n, hn⟩ := exists_nat_gt (r / (|u 1| - 1))
        have hstep := hlim n
        rw [hcoe_r, EReal.coe_le_coe_iff] at hstep
        have hpos : 0 < |u 1| - 1 := sub_pos.mpr hu1
        have hmul := (div_lt_iff₀ hpos).mp hn
        linarith only [hstep, hmul]
  have hcond_y : ∀ y : EuclideanSpace ℝ (Fin 1),
      φ (-(ContinuousLinearMap.adjoint A y)) ↔ ψ y := by
    intro y
    dsimp [φ, ψ]
    rw [hadj, hadj, abs_neg, and_self]
  have hcomp_eq :
      (fun z ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) J
        (-(ContinuousLinearMap.adjoint A z))) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ if ψ z then (0 : EReal) else ⊤ := by
    ext z
    rw [hJstar_eq]
    by_cases hz : ψ z
    · have hz' : φ (-(ContinuousLinearMap.adjoint A z)) := (hcond_y z).mpr hz
      simp [hz, hz']
    · have hz' : ¬φ (-(ContinuousLinearMap.adjoint A z)) := mt (hcond_y z).mp hz
      simp [hz, hz']
  have hchain : HasDualChainRule J A := by
    intro y
    rw [hcomp_eq]
    ext v
    simp only [mem_image]
    by_cases hy1 : ψ y
    · have hy_cond : φ (-(ContinuousLinearMap.adjoint A y)) := (hcond_y y).mpr hy1
      constructor
      · intro hv
        rw [TauCeti.mem_subdifferential_iff] at hv
        obtain ⟨_, _, hall⟩ := hv
        refine ⟨WithLp.toLp 2 ![-(v 0), 0], ?_, ?_⟩
        · rw [TauCeti.mem_subdifferential_iff, hJstar_eq]
          simp only [hy_cond, ↓reduceIte]
          refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun u ↦ ?_⟩
          rw [hJstar_eq]
          by_cases hu : φ u
          · simp only [hu, ↓reduceIte]
            have hz := hall (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(u 0)))
            have hz1 : ψ (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(u 0))) := by
              dsimp [ψ]
              simpa using hu.1
            simp only [hz1, hy1, ↓reduceIte] at hz
            simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
              dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, ← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
              PiLp.sub_apply] at hz ⊢
            have hneg0 : (-(ContinuousLinearMap.adjoint A y)) 0 = -y 0 := by
              change -((ContinuousLinearMap.adjoint A y) 0) = -y 0
              rw [hadj]
            rw [hneg0]
            linarith only [hz]
          · simp only [hu, ↓reduceIte]
            exact le_top
        · ext i
          fin_cases i
          simp [A]
      · rintro ⟨x, hx, rfl⟩
        rw [TauCeti.mem_subdifferential_iff, hJstar_eq] at hx
        obtain ⟨_, _, hxall⟩ := hx
        rw [TauCeti.mem_subdifferential_iff]
        simp only [hy1, ↓reduceIte]
        refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun z ↦ ?_⟩
        by_cases hz : ψ z
        · have hu_cond : φ (-(ContinuousLinearMap.adjoint A z)) := (hcond_y z).mpr hz
          have hstep := hxall (-(ContinuousLinearMap.adjoint A z))
          rw [hJstar_eq] at hstep
          simp only [hu_cond, hy_cond, ↓reduceIte] at hstep
          simp only [hz, ↓reduceIte]
          have hlin_eq : innerₗ (EuclideanSpace ℝ (Fin 1)) (z - y) (-(A x)) =
              innerₗ (EuclideanSpace ℝ (Fin 2))
                (-(ContinuousLinearMap.adjoint A z) - -(ContinuousLinearMap.adjoint A y)) x := by
            simp only [innerₗ_apply_apply]
            rw [inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left, map_sub,
              ← inner_neg_left, neg_sub, ← neg_sub_neg]
          rwa [hlin_eq]
        · simp only [hz, ↓reduceIte]
          exact le_top
    · constructor
      · intro hv
        have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hv
        simp only [hy1, ↓reduceIte] at htop
        exact False.elim (htop rfl)
      · rintro ⟨x, hx, _⟩
        have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hx
        have hy_not : ¬φ (-(ContinuousLinearMap.adjoint A y)) := mt (hcond_y y).mp hy1
        rw [hJstar_eq] at htop
        simp only [hy_not, ↓reduceIte] at htop
        exact False.elim (htop rfl)
  exact ⟨hJ, hpd, hchain⟩

end EuclideanAndWitness

end Papers.arxiv_2305_06682
