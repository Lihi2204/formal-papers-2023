/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16068.PhiInterpolation

/-!
# Boundary Power Vanishing for Even Hardy Exponents

This module establishes the boundary orthogonality identity
`integral_star_circleChar_mul_pow_eq_zero`: for $p = 2 m$ ($m \ge 2$), $0 \le s \le m - 1$,
$f \in H^{2m}(\mathbb{D})$, and any polynomial $Q \in \mathbb{C}[X]$,
$\int_{\mathbb{T}} \overline{z f} (\overline{Q f})^s \,dm = 0$.
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

section EvenBoundaryVanishingSection

private lemma mul_circleChar_mem_ball_ebv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hr1

/-- Uniform polynomial bound `‖Q.eval z‖ ≤ ∑ k ∈ Q.support, ‖Q.coeff k‖` for `‖z‖ ≤ 1`. -/
theorem norm_poly_eval_le_sum_coeffs (Q : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Q.eval z‖ ≤ ∑ k ∈ Q.support, ‖Q.coeff k‖ := by
  rw [Polynomial.eval_eq_sum]
  calc ‖Q.sum fun e a ↦ a * z ^ e‖
      ≤ ∑ e ∈ Q.support, ‖Q.coeff e * z ^ e‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ Q.support, ‖Q.coeff e‖ := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- Pointwise exponent monotonicity `t ^ a ≤ t ^ b + 1` for `0 ≤ t`, `0 ≤ a ≤ b`. -/
theorem rpow_le_rpow_add_one {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    t ^ a ≤ t ^ b + 1 := by
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [Real.rpow_le_one ht ht1 ha, Real.rpow_nonneg ht b]
  · linarith [Real.rpow_le_rpow_of_exponent_le ht1.le hab]

private lemma norm_pow_sub_pow_le (a b : ℂ) (s : ℕ) :
    ‖a ^ (s + 1) - b ^ (s + 1)‖ ≤ ((s + 1 : ℕ) : ℝ) * ‖a - b‖ * max ‖a‖ ‖b‖ ^ s := by
  have hgeom : a ^ (s + 1) - b ^ (s + 1) =
      (a - b) * ∑ i ∈ Finset.range (s + 1), a ^ i * b ^ (s - i) := by
    simpa [mul_comm] using (geom_sum₂_mul a b (s + 1)).symm
  rw [hgeom, norm_mul]
  have hsum : ‖∑ i ∈ Finset.range (s + 1), a ^ i * b ^ (s - i)‖ ≤
      ((s + 1 : ℕ) : ℝ) * max ‖a‖ ‖b‖ ^ s := by
    calc ‖∑ i ∈ Finset.range (s + 1), a ^ i * b ^ (s - i)‖
        ≤ ∑ i ∈ Finset.range (s + 1), ‖a ^ i * b ^ (s - i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (s + 1), max ‖a‖ ‖b‖ ^ s := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖a‖ ^ i * ‖b‖ ^ (s - i)
              ≤ max ‖a‖ ‖b‖ ^ i * max ‖a‖ ‖b‖ ^ (s - i) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
                  (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
                  (pow_nonneg (norm_nonneg _) _) (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
            _ = max ‖a‖ ‖b‖ ^ s := by rw [← pow_add, Nat.add_sub_of_le his]
      _ = ((s + 1 : ℕ) : ℝ) * max ‖a‖ ‖b‖ ^ s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖a - b‖ * ‖∑ i ∈ Finset.range (s + 1), a ^ i * b ^ (s - i)‖
      ≤ ‖a - b‖ * (((s + 1 : ℕ) : ℝ) * max ‖a‖ ‖b‖ ^ s) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ((s + 1 : ℕ) : ℝ) * ‖a - b‖ * max ‖a‖ ‖b‖ ^ s := by ring

private lemma lintegral_enorm_radialSliceLp_rpow_le {p : ℝ} [Fact (1 ≤ p)]
    (f : DiskHardySpace p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ θ, ‖(radialSliceLp p r hr0 hr1 f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure ≤ ENNReal.ofReal (‖f‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ p :=
    (f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      (fun θ ↦ mul_circleChar_mem_ball_ebv hr0 hr1 θ)).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ p)
      PolydiscHardyCore.unitCircleMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫⁻ θ, ‖(radialSliceLp p r hr0 hr1 f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p
      ∂PolydiscHardyCore.unitCircleMeasure =
      ∫⁻ θ, ENNReal.ofReal (‖f ((r : ℂ) * circleChar θ)‖ ^ p)
        ∂PolydiscHardyCore.unitCircleMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [radialSliceLp_ae_eq r hr0 hr1 f] with θ hθ
    rw [hθ, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ← radialMean_def]
  exact ENNReal.ofReal_le_ofReal (radialMean_le_norm_rpow f ⟨hr0, hr1⟩)

/-- Boundary power vanishing: for `p = 2 * m` (`m ≥ 2`), `0 ≤ s ≤ m - 1`, and any polynomial `Q`,
$\int_{\mathbb{T}} \overline{z f}\, \overline{Q f}^s\,dm = 0$. -/
theorem integral_star_circleChar_mul_pow_eq_zero {m : ℕ} (hm : 2 ≤ m)
    [Fact (1 ≤ (2 * m : ℝ))] (f : DiskHardySpace (2 * m : ℝ)) (Q : ℂ[X]) {s : ℕ}
    (hs : s ≤ m - 1) :
    ∫ θ, star (circleChar θ * (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ) *
        star (Q.eval (circleChar θ) * (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ) ^ s
        ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  set v : AddCircle (1 : ℝ) → ℂ := (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ)
  set M_Q : ℝ := ∑ k ∈ Q.support, ‖Q.coeff k‖
  have hMQ_nn : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2sp : (2 * (s + 1) : ℝ) ≤ (2 * m : ℝ) := by
    have : 2 * (s + 1) ≤ 2 * m := by omega
    exact_mod_cast this
  have hp_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  let F : ℂ → ℂ := fun z ↦ z * Q.eval z ^ s * f z ^ (s + 1)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_id.mul (Q.differentiable.differentiableOn.pow s)).mul
      (f.differentiableOn.pow (s + 1))
  have hF_bound : SatisfiesHardyBound 2 F := by
    rw [satisfiesHardyBound_iff]
    refine ⟨M_Q ^ (2 * s) * (‖f‖ ^ (2 * m : ℝ) + 1), fun r hr ↦ ?_⟩
    rw [radialMean_def]
    have hcont_f : Continuous fun θ : AddCircle (1 : ℝ) ↦
        ‖f ((r : ℂ) * circleChar θ)‖ ^ (2 * m : ℝ) :=
      (f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        (fun θ ↦ mul_circleChar_mem_ball_ebv hr.1 hr.2 θ)).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
    have hcont_F : Continuous fun θ : AddCircle (1 : ℝ) ↦
        ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
      (hF_diff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        (fun θ ↦ mul_circleChar_mem_ball_ebv hr.1 hr.2 θ)).norm.rpow_const
        fun _ ↦ Or.inr zero_le_two
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ≤
          M_Q ^ (2 * s) * (‖f ((r : ℂ) * circleChar θ)‖ ^ (2 * m : ℝ) + 1) := fun θ ↦ by
      set z : ℂ := (r : ℂ) * circleChar θ
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp (mul_circleChar_mem_ball_ebv hr.1 hr.2 θ)).le
      have hQz : ‖Q.eval z‖ ≤ M_Q := norm_poly_eval_le_sum_coeffs Q hz1
      rw [Real.rpow_two]
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hQ2 : ‖Q.eval z‖ ^ (s * 2) ≤ M_Q ^ (2 * s) := by
        rw [mul_comm s 2]; exact pow_le_pow_left₀ (norm_nonneg _) hQz _
      have hf2 : ‖f z‖ ^ ((s + 1) * 2) ≤ ‖f z‖ ^ (2 * m : ℝ) + 1 := by
        rw [← Real.rpow_natCast]
        exact rpow_le_rpow_add_one (norm_nonneg _) (Nat.cast_nonneg _)
          (by simpa [Nat.cast_mul, mul_comm] using h2sp)
      calc ‖z‖ ^ 2 * ‖Q.eval z‖ ^ (s * 2) * ‖f z‖ ^ ((s + 1) * 2)
          ≤ 1 * M_Q ^ (2 * s) * (‖f z‖ ^ (2 * m : ℝ) + 1) :=
            mul_le_mul (mul_le_mul hz2 hQ2 (pow_nonneg (norm_nonneg _) _) zero_le_one)
              hf2 (pow_nonneg (norm_nonneg _) _) (mul_nonneg zero_le_one (pow_nonneg hMQ_nn _))
        _ = M_Q ^ (2 * s) * (‖f z‖ ^ (2 * m : ℝ) + 1) := by ring
    have hint_f : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ‖f ((r : ℂ) * circleChar θ)‖ ^ (2 * m : ℝ)) μ :=
      hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_F : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ)) μ :=
      hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun θ ↦
        M_Q ^ (2 * s) * (‖f ((r : ℂ) * circleChar θ)‖ ^ (2 * m : ℝ) + 1)) μ :=
      (hint_f.add (integrable_const 1)).const_mul _
    calc ∫ θ, ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂μ
        ≤ ∫ θ, M_Q ^ (2 * s) * (‖f ((r : ℂ) * circleChar θ)‖ ^ (2 * m : ℝ) + 1) ∂μ :=
          integral_mono hint_F hint_rhs hpt
      _ = M_Q ^ (2 * s) * (radialMean (2 * m : ℝ) f r + 1) := by
          rw [integral_const_mul, integral_add hint_f (integrable_const 1), radialMean_def,
            integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
      _ ≤ M_Q ^ (2 * s) * (‖f‖ ^ (2 * m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [radialMean_le_norm_rpow f hr])
            (pow_nonneg hMQ_nn _)
  let g : DiskHardySpace 2 := mkOfDifferentiableOn F hF_diff hF_bound
  have hg0 : g 0 = 0 := by
    rw [mkOfDifferentiableOn_apply_of_mem hF_diff hF_bound (mem_ball_self zero_lt_one)]
    simp [F]
  let h_fn : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    circleChar θ * Q.eval (circleChar θ) ^ s * v θ ^ (s + 1)
  have hq1_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦ circleChar θ * Q.eval (circleChar θ) ^ s :=
    continuous_circleChar.mul ((Q.continuous.comp continuous_circleChar).pow s)
  have hh_meas : AEStronglyMeasurable h_fn μ :=
    hq1_cont.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (boundaryLp (2 * m : ℝ) f)).pow (s + 1))
  have hh_memLp : MemLp h_fn (ENNReal.ofReal 2) μ := by
    have hdom : Integrable (fun θ ↦ M_Q ^ (2 * s) * (‖v θ‖ ^ (2 * m : ℝ) + 1)) μ :=
      ((integrable_norm_boundaryLp_rpow hp_pos le_rfl f).add (integrable_const 1)).const_mul _
    have hlt_top : ∫⁻ θ, ‖h_fn θ‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun θ ↦ ?_)
        (lt_of_eq_of_lt (ofReal_integral_eq_lintegral_ofReal hdom (Eventually.of_forall fun _ ↦
          mul_nonneg (pow_nonneg hMQ_nn _) (by positivity))).symm ENNReal.ofReal_lt_top)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      dsimp only [h_fn]
      rw [norm_mul, norm_mul, norm_circleChar, one_mul, norm_pow, norm_pow, mul_pow,
        ← pow_mul, ← pow_mul]
      have hQ : ‖Q.eval (circleChar θ)‖ ^ (s * 2) ≤ M_Q ^ (2 * s) := by
        rw [mul_comm s 2]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_poly_eval_le_sum_coeffs Q (norm_circleChar θ).le) _
      have hf : ‖v θ‖ ^ ((s + 1) * 2) ≤ ‖v θ‖ ^ (2 * m : ℝ) + 1 := by
        rw [← Real.rpow_natCast]
        exact rpow_le_rpow_add_one (norm_nonneg _) (Nat.cast_nonneg _)
          (by simpa [Nat.cast_mul, mul_comm] using h2sp)
      exact mul_le_mul hQ hf (pow_nonneg (norm_nonneg _) _) (pow_nonneg hMQ_nn _)
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two)
      ENNReal.ofReal_ne_top hh_meas, ENNReal.toReal_ofReal zero_le_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt_top.ne
  let hLp : Lp ℂ (ENNReal.ofReal 2) μ := hh_memLp.toLp h_fn
  have hlim_g : Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
      radialSliceLp 2 r hr.1 hr.2 g else 0) (𝓝[<] (1 : ℝ)) (𝓝 hLp) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm_gt1
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr hm_gt1
    have hconj : ((m : ℝ)).HolderConjugate ((m : ℝ) / ((m : ℝ) - 1)) := by
      rw [Real.holderConjugate_iff]
      exact ⟨hm_gt1, by field_simp [hm1_pos.ne']; ring⟩
    let qPol : ℂ → ℂ := fun z ↦ z * Q.eval z ^ s
    have hqPol_uc : UniformContinuousOn qPol (Metric.closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
        (continuous_id.mul (Q.continuous.pow s)).continuousOn
    set A₁ : ℝ := ‖f‖ ^ (2 * m : ℝ) + 1
    have hA₁_pos : 0 < A₁ := by positivity
    set η₁ : ℝ := (ε / 2) / Real.sqrt A₁
    have hη₁_pos : 0 < η₁ := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hqPol_uc η₁ hη₁_pos
    set A₂ : ℝ := (2 * ‖f‖ ^ (2 * m : ℝ) + 1) ^ (((m : ℝ) - 1) / (m : ℝ))
    have hA₂_pos : 0 < A₂ := by positivity
    set K₂ : ℝ := M_Q ^ s * ((s + 1 : ℕ) : ℝ) * Real.sqrt A₂ + 1
    have hK₂_pos : 0 < K₂ := by positivity
    have hf_lim := Metric.tendsto_nhds.mp (tendsto_radialSliceLp_boundaryLp (2 * m : ℝ) f)
      ((ε / 2) / K₂) (by positivity)
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ)),
      Ioo_mem_nhdsLT (sub_lt_self (1 : ℝ) hδ₁_pos), hf_lim] with r hr hδr hfr
    rw [dite_eq_left hr] at hfr ⊢
    rw [dist_eq_norm] at hfr ⊢
    set vr : AddCircle (1 : ℝ) → ℂ :=
      (radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f : AddCircle (1 : ℝ) → ℂ)
    set t₁ : AddCircle (1 : ℝ) → ℂ := fun θ ↦
      (qPol ((r : ℂ) * circleChar θ) - qPol (circleChar θ)) * vr θ ^ (s + 1)
    set t₂ : AddCircle (1 : ℝ) → ℂ := fun θ ↦
      qPol (circleChar θ) * (vr θ ^ (s + 1) - v θ ^ (s + 1))
    have hdiff_ae : ((radialSliceLp 2 r hr.1 hr.2 g - hLp : Lp ℂ (ENNReal.ofReal 2) μ) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] t₁ + t₂ := by
      filter_upwards [Lp.coeFn_sub (radialSliceLp 2 r hr.1 hr.2 g) hLp,
        radialSliceLp_ae_eq r hr.1 hr.2 g, hh_memLp.coeFn_toLp,
        radialSliceLp_ae_eq r hr.1 hr.2 f] with θ hsub hgθ hhθ hfθ
      rw [hsub, Pi.sub_apply, hgθ, hhθ,
        mkOfDifferentiableOn_apply_of_mem hF_diff hF_bound
          (mul_circleChar_mem_ball_ebv hr.1 hr.2 θ)]
      dsimp only [F, h_fn, qPol, Pi.add_apply, t₁, t₂, vr]; rw [hfθ]; ring
    have ht₁_meas : AEStronglyMeasurable t₁ μ :=
      (((continuous_id.mul (Q.continuous.pow s)).comp (continuous_const.mul continuous_circleChar)
        |>.sub hq1_cont).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable (radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f)).pow (s + 1))
    have ht₂_meas : AEStronglyMeasurable t₂ μ :=
      hq1_cont.aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable (radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f)).pow (s + 1)).sub
          ((Lp.aestronglyMeasurable (boundaryLp (2 * m : ℝ) f)).pow (s + 1)))
    have hvr_int : ∫⁻ θ, ‖vr θ‖ₑ ^ (2 * m : ℝ) ∂μ ≤ ENNReal.ofReal (‖f‖ ^ (2 * m : ℝ)) :=
      lintegral_enorm_radialSliceLp_rpow_le f hr.1 hr.2
    have hv_int : ∫⁻ θ, ‖v θ‖ₑ ^ (2 * m : ℝ) ∂μ = ENNReal.ofReal (‖f‖ ^ (2 * m : ℝ)) :=
      lintegral_enorm_boundaryLp_rpow_eq_ofReal f
    have ht₁_bd : eLpNorm t₁ (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal (ε / 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two)
        ENNReal.ofReal_ne_top ht₁_meas, ENNReal.toReal_ofReal zero_le_two]
      have hlint : ∫⁻ θ, ‖t₁ θ‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
        have hpt : ∀ θ : AddCircle (1 : ℝ),
            ‖t₁ θ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (η₁ ^ 2) * (‖vr θ‖ₑ ^ (2 * m : ℝ) + 1) :=
          fun θ ↦ by
            have hz_mem : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 :=
              ball_subset_closedBall (mul_circleChar_mem_ball_ebv hr.1 hr.2 θ)
            have h1_mem : circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
              rw [mem_closedBall_zero_iff, norm_circleChar]
            have hdist : dist ((r : ℂ) * circleChar θ) (circleChar θ) < δ₁ := by
              rw [dist_eq_norm, show (r : ℂ) * circleChar θ - circleChar θ =
                ((r - 1 : ℝ) : ℂ) * circleChar θ by push_cast; ring, norm_mul, Complex.norm_real,
                norm_circleChar, mul_one, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2)]
              linarith [hδr.1]
            have hq_lt : ‖qPol ((r : ℂ) * circleChar θ) - qPol (circleChar θ)‖ ≤ η₁ := by
              simpa [dist_eq_norm] using (hδ₁ _ hz_mem _ h1_mem hdist).le
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
                zero_le_one,
              ← ENNReal.ofReal_mul (sq_nonneg η₁)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_two]
            dsimp only [t₁]
            rw [norm_mul, norm_pow, mul_pow, ← pow_mul]
            have hv2 : ‖vr θ‖ ^ ((s + 1) * 2) ≤ ‖vr θ‖ ^ (2 * m : ℝ) + 1 := by
              rw [← Real.rpow_natCast]
              exact rpow_le_rpow_add_one (norm_nonneg _) (Nat.cast_nonneg _)
                (by simpa [Nat.cast_mul, mul_comm] using h2sp)
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq_lt 2) hv2
              (pow_nonneg (norm_nonneg _) _) (sq_nonneg η₁)
        calc ∫⁻ θ, ‖t₁ θ‖ₑ ^ (2 : ℝ) ∂μ
            ≤ ∫⁻ θ, ENNReal.ofReal (η₁ ^ 2) * (‖vr θ‖ₑ ^ (2 * m : ℝ) + 1) ∂μ := lintegral_mono hpt
          _ = ENNReal.ofReal (η₁ ^ 2) *
                (∫⁻ θ, ‖vr θ‖ₑ ^ (2 * m : ℝ) ∂μ + ∫⁻ _θ, (1 : ℝ≥0∞) ∂μ) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_right _ measurable_const]
          _ ≤ ENNReal.ofReal (η₁ ^ 2) * (ENNReal.ofReal (‖f‖ ^ (2 * m : ℝ)) + 1) := by
              rw [lintegral_const, one_mul, measure_univ]
              exact mul_le_mul_of_nonneg_left (add_le_add_left hvr_int 1) zero_le
          _ = ENNReal.ofReal ((ε / 2) ^ 2) := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
                zero_le_one, ← ENNReal.ofReal_mul (sq_nonneg η₁)]
              congr 1; dsimp only [η₁]
              rw [div_pow, Real.sq_sqrt hA₁_pos.le, div_mul_cancel₀ _ hA₁_pos.ne']
      calc (∫⁻ θ, ‖t₁ θ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
          ≤ (ENNReal.ofReal ((ε / 2) ^ 2)) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow hlint (by positivity)
        _ = ENNReal.ofReal (ε / 2) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
              ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel two_ne_zero, Real.rpow_one]
    have ht₂_bd : eLpNorm t₂ (ENNReal.ofReal 2) μ < ENNReal.ofReal (ε / 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two)
        ENNReal.ofReal_ne_top ht₂_meas, ENNReal.toReal_ofReal zero_le_two]
      set C₂ : ℝ := M_Q ^ s * ((s + 1 : ℕ) : ℝ)
      have hC₂_nn : 0 ≤ C₂ := by positivity
      set d : ℝ := ‖radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f - boundaryLp (2 * m : ℝ) f‖
      have hlint : ∫⁻ θ, ‖t₂ θ‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((C₂ * Real.sqrt A₂ * d) ^ 2) := by
        have hpt : ∀ θ : AddCircle (1 : ℝ),
            ‖t₂ θ‖ₑ ^ (2 : ℝ) ≤
              ENNReal.ofReal (C₂ ^ 2) *
                (‖vr θ - v θ‖ₑ ^ (2 : ℝ) * (max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) := fun θ ↦ by
          have hq : ‖qPol (circleChar θ)‖ ≤ M_Q ^ s := by
            dsimp only [qPol]
            rw [norm_mul, norm_circleChar, one_mul, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_poly_eval_le_sum_coeffs Q (norm_circleChar θ).le) s
          have hsub_bd := norm_pow_sub_pow_le (vr θ) (v θ) s
          have hreal : ‖t₂ θ‖ ^ (2 : ℝ) ≤
              C₂ ^ 2 * (‖vr θ - v θ‖ ^ (2 : ℝ) * max ‖vr θ‖ ‖v θ‖ ^ (2 * s : ℝ)) := by
            rw [Real.rpow_two, Real.rpow_two,
              show (2 * s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
            have h1 : ‖t₂ θ‖ ≤ C₂ * (‖vr θ - v θ‖ * max ‖vr θ‖ ‖v θ‖ ^ s) := by
              dsimp only [t₂, C₂]
              rw [norm_mul]
              calc ‖qPol (circleChar θ)‖ * ‖vr θ ^ (s + 1) - v θ ^ (s + 1)‖
                  ≤ M_Q ^ s * (((s + 1 : ℕ) : ℝ) * ‖vr θ - v θ‖ * max ‖vr θ‖ ‖v θ‖ ^ s) :=
                    mul_le_mul hq hsub_bd (norm_nonneg _) (pow_nonneg hMQ_nn s)
                _ = M_Q ^ s * ((s + 1 : ℕ) : ℝ) * (‖vr θ - v θ‖ * max ‖vr θ‖ ‖v θ‖ ^ s) := by ring
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            calc ‖t₂ θ‖ ^ 2 ≤ (C₂ * (‖vr θ - v θ‖ * max ‖vr θ‖ ‖v θ‖ ^ s)) ^ 2 := h2
              _ = C₂ ^ 2 * (‖vr θ - v θ‖ ^ 2 * max ‖vr θ‖ ‖v θ‖ ^ (2 * s)) := by
                  rw [mul_pow, mul_pow (‖vr θ - v θ‖), ← pow_mul, mul_comm s 2]
          have hmax : ENNReal.ofReal (max ‖vr θ‖ ‖v θ‖) = max ‖vr θ‖ₑ ‖v θ‖ₑ := by
            rw [ENNReal.ofReal_max, ofReal_norm, ofReal_norm]
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            ← hmax, ENNReal.ofReal_rpow_of_nonneg (le_max_of_le_left (norm_nonneg _))
              (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_mul (sq_nonneg C₂)]
          exact ENNReal.ofReal_le_ofReal hreal
        have hm1 : AEMeasurable (fun θ ↦ ‖vr θ - v θ‖ₑ ^ (2 : ℝ)) μ :=
          ((Lp.aestronglyMeasurable (radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f)).sub
            (Lp.aestronglyMeasurable (boundaryLp (2 * m : ℝ) f))).eNorm.pow_const 2
        have hm2 : AEMeasurable (fun θ ↦ (max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) μ :=
          ((Lp.aestronglyMeasurable (radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f)).eNorm.max
            (Lp.aestronglyMeasurable (boundaryLp (2 * m : ℝ) f)).eNorm).pow_const (2 * s : ℝ)
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hm1 hm2
        simp only [Pi.mul_apply] at hhold
        have hf1 : (∫⁻ θ, (‖vr θ - v θ‖ₑ ^ (2 : ℝ)) ^ (m : ℝ) ∂μ) ^ (1 / (m : ℝ)) =
            ENNReal.ofReal (d ^ 2) := by
          have hsub_ae : ((radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f -
              boundaryLp (2 * m : ℝ) f :
              Lp ℂ (ENNReal.ofReal (2 * m : ℝ)) μ) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] vr - v :=
            Lp.coeFn_sub (radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f) (boundaryLp (2 * m : ℝ) f)
          have hnorm_d : eLpNorm (vr - v) (ENNReal.ofReal (2 * m : ℝ)) μ =
              ENNReal.ofReal d := by
            rw [← eLpNorm_congr_ae hsub_ae]
            dsimp only [d]
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
          have heLp_d := eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top
            ((Lp.aestronglyMeasurable (radialSliceLp (2 * m : ℝ) r hr.1 hr.2 f)).sub
              (Lp.aestronglyMeasurable (boundaryLp (2 * m : ℝ) f)))
          rw [ENNReal.toReal_ofReal hp_pos.le, hnorm_d] at heLp_d
          have hpow2 : (∫⁻ θ, ‖vr θ - v θ‖ₑ ^ (2 * m : ℝ) ∂μ) ^ (1 / (m : ℝ)) =
              ENNReal.ofReal (d ^ 2) := by
            have := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) heLp_d.symm
            rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two] at this
            simpa only [Pi.sub_apply,
              show 1 / (2 * m : ℝ) * 2 = 1 / (m : ℝ) by field_simp [hm_pos.ne']] using this
          rw [← hpow2]
          congr 1
          exact lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul]
        have hf2 : (∫⁻ θ, ((max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) ^ ((m : ℝ) / ((m : ℝ) - 1)) ∂μ) ^
            (1 / ((m : ℝ) / ((m : ℝ) - 1))) ≤ ENNReal.ofReal A₂ := by
          set q_exp : ℝ := (2 * s : ℝ) * ((m : ℝ) / ((m : ℝ) - 1))
          have hq_nn : 0 ≤ q_exp := by positivity
          have hq_le : q_exp ≤ (2 * m : ℝ) := by
            have hs_le : (s : ℝ) ≤ (m : ℝ) - 1 := by
              have : s + 1 ≤ m := by omega
              have hcast : (s : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
              linarith
            dsimp [q_exp]
            rw [mul_div_assoc', div_le_iff₀ hm1_pos]
            nlinarith [hm_pos]
          have hpt2 : ∀ θ : AddCircle (1 : ℝ),
              ((max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) ^ ((m : ℝ) / ((m : ℝ) - 1)) ≤
                ‖vr θ‖ₑ ^ (2 * m : ℝ) + ‖v θ‖ₑ ^ (2 * m : ℝ) + 1 := fun θ ↦ by
            rw [← ENNReal.rpow_mul]
            have hmax : max ‖vr θ‖ₑ ‖v θ‖ₑ = ENNReal.ofReal (max ‖vr θ‖ ‖v θ‖) := by
              rw [ENNReal.ofReal_max, ofReal_norm, ofReal_norm]
            rw [hmax, ENNReal.ofReal_rpow_of_nonneg (le_max_of_le_left (norm_nonneg _)) hq_nn,
              ← ofReal_norm, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
              ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_nonneg (norm_nonneg _) _),
              ← ENNReal.ofReal_add (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_nonneg (norm_nonneg _) _)) zero_le_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : max ‖vr θ‖ ‖v θ‖ ^ q_exp ≤ max ‖vr θ‖ ‖v θ‖ ^ (2 * m : ℝ) + 1 :=
              rpow_le_rpow_add_one (le_max_of_le_left (norm_nonneg _)) hq_nn hq_le
            have h2 : max ‖vr θ‖ ‖v θ‖ ^ (2 * m : ℝ) ≤
                ‖vr θ‖ ^ (2 * m : ℝ) + ‖v θ‖ ^ (2 * m : ℝ) := by
              rcases le_total ‖vr θ‖ ‖v θ‖ with hle | hle
              · rw [max_eq_right hle]
                linarith [Real.rpow_nonneg (norm_nonneg (vr θ)) (2 * m : ℝ)]
              · rw [max_eq_left hle]
                linarith [Real.rpow_nonneg (norm_nonneg (v θ)) (2 * m : ℝ)]
            linarith
          have hint2 : ∫⁻ θ, ((max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) ^
              ((m : ℝ) / ((m : ℝ) - 1)) ∂μ ≤
              ENNReal.ofReal (2 * ‖f‖ ^ (2 * m : ℝ) + 1) := by
            calc ∫⁻ θ, ((max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) ^ ((m : ℝ) / ((m : ℝ) - 1)) ∂μ
                ≤ ∫⁻ θ, (‖vr θ‖ₑ ^ (2 * m : ℝ) + ‖v θ‖ₑ ^ (2 * m : ℝ) + 1) ∂μ :=
                  lintegral_mono hpt2
              _ = (∫⁻ θ, ‖vr θ‖ₑ ^ (2 * m : ℝ) ∂μ + ∫⁻ θ, ‖v θ‖ₑ ^ (2 * m : ℝ) ∂μ) +
                    ∫⁻ _θ, (1 : ℝ≥0∞) ∂μ := by
                  rw [lintegral_add_right _ measurable_const,
                    lintegral_add_left' ((Lp.aestronglyMeasurable _).eNorm.pow_const (2 * m : ℝ))]
              _ ≤ (ENNReal.ofReal (‖f‖ ^ (2 * m : ℝ)) +
                    ENNReal.ofReal (‖f‖ ^ (2 * m : ℝ))) + 1 := by
                  rw [hv_int, lintegral_const, one_mul, measure_univ]
                  exact add_le_add_left (add_le_add_left hvr_int _) 1
              _ = ENNReal.ofReal (2 * ‖f‖ ^ (2 * m : ℝ) + 1) := by
                  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
                    (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_one,
                    ← ENNReal.ofReal_add (by positivity) zero_le_one]
                  congr 1; ring
          rw [one_div_div]
          calc (∫⁻ θ, ((max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) ^ ((m : ℝ) / ((m : ℝ) - 1)) ∂μ) ^
                (((m : ℝ) - 1) / (m : ℝ))
              ≤ (ENNReal.ofReal (2 * ‖f‖ ^ (2 * m : ℝ) + 1)) ^ (((m : ℝ) - 1) / (m : ℝ)) :=
                ENNReal.rpow_le_rpow hint2 (by positivity)
            _ = ENNReal.ofReal A₂ := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        calc ∫⁻ θ, ‖t₂ θ‖ₑ ^ (2 : ℝ) ∂μ
            ≤ ∫⁻ θ, ENNReal.ofReal (C₂ ^ 2) *
                (‖vr θ - v θ‖ₑ ^ (2 : ℝ) * (max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ)) ∂μ :=
              lintegral_mono hpt
          _ = ENNReal.ofReal (C₂ ^ 2) *
                ∫⁻ θ, ‖vr θ - v θ‖ₑ ^ (2 : ℝ) * (max ‖vr θ‖ₑ ‖v θ‖ₑ) ^ (2 * s : ℝ) ∂μ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (C₂ ^ 2) * (ENNReal.ofReal (d ^ 2) * ENNReal.ofReal A₂) :=
              mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul' hf1.le hf2)) zero_le
          _ = ENNReal.ofReal ((C₂ * Real.sqrt A₂ * d) ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg d), ← ENNReal.ofReal_mul (sq_nonneg C₂)]
              congr 1
              rw [mul_pow (C₂ * Real.sqrt A₂), mul_pow C₂, Real.sq_sqrt hA₂_pos.le]; ring
      have hC₂_lt : C₂ * Real.sqrt A₂ * d < ε / 2 := by
        have hlt1 : C₂ * Real.sqrt A₂ < K₂ := by dsimp [K₂, C₂]; linarith
        have h1 : C₂ * Real.sqrt A₂ * d ≤ K₂ * d :=
          mul_le_mul_of_nonneg_right hlt1.le (norm_nonneg _)
        have h2 : K₂ * d < ε / 2 := by
          have := mul_lt_mul_of_pos_left hfr hK₂_pos
          rwa [mul_div_cancel₀ _ hK₂_pos.ne'] at this
        exact h1.trans_lt h2
      calc (∫⁻ θ, ‖t₂ θ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
          ≤ (ENNReal.ofReal ((C₂ * Real.sqrt A₂ * d) ^ 2)) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow hlint (by positivity)
        _ = ENNReal.ofReal (C₂ * Real.sqrt A₂ * d) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
              ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel two_ne_zero, Real.rpow_one]
        _ < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hC₂_lt
    have heLp_lt : eLpNorm (radialSliceLp 2 r hr.1 hr.2 g - hLp) (ENNReal.ofReal 2) μ <
        ENNReal.ofReal ε := by
      calc eLpNorm (radialSliceLp 2 r hr.1 hr.2 g - hLp) (ENNReal.ofReal 2) μ
          = eLpNorm (t₁ + t₂) (ENNReal.ofReal 2) μ := eLpNorm_congr_ae hdiff_ae
        _ ≤ eLpNorm t₁ (ENNReal.ofReal 2) μ + eLpNorm t₂ (ENNReal.ofReal 2) μ :=
            eLpNorm_add_le (by norm_num)
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht₁_bd)
              ht₁_bd ht₂_bd
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [Lp.norm_def]
    exact (ENNReal.toReal_lt_of_lt_ofReal heLp_lt)
  have hbd_eq : boundaryLp 2 g = hLp :=
    tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp 2 g) hlim_g
  have hint_hfn : ∫ θ, h_fn θ ∂μ = 0 := by
    have h1 : ∫ θ, h_fn θ ∂μ = ∫ θ, (boundaryLp 2 g : AddCircle (1 : ℝ) → ℂ) θ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hh_memLp.coeFn_toLp] with θ hθ
      rw [hbd_eq, hθ]
    rw [h1, integral_boundaryLp_zero_eq_eval_zero g, hg0]
  have hstar_eq : (fun θ ↦ star (circleChar θ * v θ) * star (Q.eval (circleChar θ) * v θ) ^ s) =
      fun θ ↦ star (h_fn θ) := funext fun θ ↦ by
    dsimp only [h_fn]
    rw [star_mul, star_mul, star_mul, star_mul, star_pow, star_pow, pow_succ]
    ring
  rw [hstar_eq]
  have hconj_int : ∫ θ, star (h_fn θ) ∂μ = star (∫ θ, h_fn θ ∂μ) := by
    simpa [Complex.conjCLE_apply] using
      ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
        (hh_memLp.integrable (by norm_num))
  rw [hconj_int, hint_hfn, star_zero]

end EvenBoundaryVanishingSection

end Papers.arxiv_2305_16068
