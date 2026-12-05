module

public import Papers.arxiv_2305_06682.EnergyDissipation

/-!
# Dual Distance Estimates and Lyapunov Monotonicity for Dual Subgradient Flow

This module formalizes the dual trajectory distance and symmetrized Bregman integral bounds
(Lemma 4.1), the Lyapunov energy functional `(14)`, and its absolute continuity and monotonicity
along dual subgradient flow trajectories (Proposition 4.2) from Apidopoulos, Molinari, Rosasco,
and Villa (`arXiv:2305.06682`, Section 4).

## Main declarations

- **Dual distance & symmetrized Bregman bounds (Lemma 4.1)**:
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.dual_dist_and_symmetrized_bregman_le`.
- **Lyapunov energy functional & monotonicity (Proposition 4.2)**:
  `Papers.arxiv_2305_06682.lyapunovEnergy`,
  `Papers.arxiv_2305_06682.lyapunovEnergy_def`,
  `Papers.arxiv_2305_06682.lyapunovEnergy_zero`,
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.
    lyapunovEnergy_absolutelyContinuous_and_antitone`

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Section 4):
- `\label{lemma bound y}` (`\eqref{boundy}`, `\eqref{boundDsym}`, lines 485–536):
  `IsDualSubgradientFlowSol.dual_dist_and_symmetrized_bregman_le`.
- `\eqref{energy definition}` & `\label{propVdecreasing}` (lines 541–646):
  `lyapunovEnergy`,
  `IsDualSubgradientFlowSol.lyapunovEnergy_absolutelyContinuous_and_antitone`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_06682

section Helpers

private lemma aestronglyMeasurable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure ℝ} {f g : ℝ → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun t ↦ ⟪f t, g t⟫_ℝ) μ :=
  (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable (hf.prodMk hg)

end Helpers

section Lyapunov

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Lemma 4.1 (dual distance & symmetrized Bregman estimates)**: along any coupled solution
`(x, y)` of `(7)` under Assumptions 2.1–2.3, for all `t ≥ 0`:
1. `‖y(t) - ybar‖ ≤ ‖y(0) - ybar‖ + δ t`, and
2. `∫ s in 0..t, (D^{-A* ybar}(x(s), xbar) + D^{-A* y(s)}(xbar, x(s))) ds ≤
   ‖y(0) - ybar‖^2 / 2 + ‖y(0) - ybar‖ δ t + (δ t)^2 / 2`. -/
theorem IsDualSubgradientFlowSol.dual_dist_and_symmetrized_bregman_le
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    {x : ℝ → H₁} {y : ℝ → H₂} (hsol : IsDualSubgradientFlowSol J A fδ x y)
    {t : ℝ} (ht : 0 ≤ t) :
    (‖y t - ybar‖ ≤ ‖y 0 - ybar‖ + δ * t) ∧
    (∫ s in (0 : ℝ)..t,
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar +
          bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s)) ≤
      ‖y 0 - ybar‖ ^ 2 / 2 + ‖y 0 - ybar‖ * δ * t + (δ * t) ^ 2 / 2) := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2) * ‖y s - ybar‖ ^ 2
  let Dsym : ℝ → ℝ := fun s ↦
    bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar +
      bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s)
  have hxbar_top : J xbar ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hpd.subgrad
  have hDsym_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ Dsym s := by
    intro s hs
    have hxs := hsol.neg_adjoint_mem_subdifferential hJ hs
    have hxs_top : J (x s) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hxs
    exact add_nonneg (bregmanDiv_nonneg hpd.subgrad hxs_top) (bregmanDiv_nonneg hxs hxbar_top)
  have hDsym_eq : ∀ s : ℝ, 0 ≤ s →
      Dsym s = ⟪ybar - y s, A (x s) - f⟫_ℝ := by
    intro s hs
    dsimp [Dsym]
    rw [bregmanDiv_symmetrized, neg_sub_neg, ← map_sub,
      ContinuousLinearMap.adjoint_inner_left, map_sub, hpd.feasible]
  have hDsym_int : IntervalIntegrable Dsym volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
    have hcongr : EqOn Dsym (fun s ↦ ⟪ybar - y s, A (x s) - f⟫_ℝ) (Icc 0 t) :=
      fun s hs ↦ hDsym_eq s hs.1
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Icc
    obtain ⟨L, hL⟩ := hsol.lipschitz_y
    have hy_cont : ContinuousOn (fun s ↦ ybar - y s) (Icc 0 t) :=
      continuousOn_const.sub (hL.mono hsub).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
    have hAf_int : IntegrableOn (fun s ↦ A (x s) - f) (Icc 0 t) volume :=
      (A.integrable_comp (hsol.integrable_x t ht)).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine (hAf_int.norm.mul_const (max C 0)).mono'
      (aestronglyMeasurable_inner (hy_cont.aestronglyMeasurable measurableSet_Icc)
        hAf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _))
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := by
    obtain ⟨L, hL⟩ := hsol.lipschitz_y
    have hsub : uIcc 0 t ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have hlip : LipschitzOnWith L (fun s ↦ y s - ybar) (uIcc 0 t) := by
      simpa using (hL.mono hsub).sub (LipschitzWith.const ybar).lipschitzOnWith
    have hcomp_c : IsCompact (uIcc (0 : ℝ) t) := isCompact_uIcc
    obtain ⟨B, hB⟩ := hcomp_c.exists_bound_of_continuousOn hlip.continuousOn
    exact (lipschitzOnWith_half_norm_sq hlip hB).absolutelyContinuousOnInterval
  have hder : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
      HasDerivAt g (-Dsym s + ⟪f - fδ, y s - ybar⟫_ℝ) s := by
    rw [uIoc_of_le ht, ae_restrict_iff' measurableSet_Ioc]
    have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t), HasDerivAt y (A (x s) - fδ) s :=
      ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hsol.ae_hasDerivAt_y
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with s hs_imp hs
    have hs_der := ((hs_imp hs).sub_const ybar).norm_sq.const_mul (1 / 2)
    have hval : (1 / 2 : ℝ) * (2 * ⟪y s - ybar, A (x s) - fδ⟫_ℝ) =
        -Dsym s + ⟪f - fδ, y s - ybar⟫_ℝ := by
      rw [hDsym_eq s hs.1.le, ← neg_sub (y s) ybar, inner_neg_left]
      have hsplit : A (x s) - fδ = (A (x s) - f) + (f - fδ) := by abel
      rw [hsplit, inner_add_right, real_inner_comm (y s - ybar) (f - fδ)]
      ring
    rwa [hval] at hs_der
  have hint_eq : ∀ r ∈ Icc 0 t,
      g r + ∫ s in (0 : ℝ)..r, Dsym s = g 0 + ∫ s in (0 : ℝ)..r, ⟪f - fδ, y s - ybar⟫_ℝ := by
    intro r hr
    have hsub_uIcc : uIcc 0 r ⊆ uIcc 0 t := by
      rw [uIcc_of_le hr.1, uIcc_of_le ht]
      exact Icc_subset_Icc_right hr.2
    have hsub_uIoc : uIoc 0 r ⊆ uIoc 0 t := by
      rw [uIoc_of_le hr.1, uIoc_of_le ht]
      exact Ioc_subset_Ioc_right hr.2
    have h_int_r := hDsym_int.mono_set hsub_uIcc
    have h_inner_cont : ContinuousOn (fun s ↦ ⟪f - fδ, y s - ybar⟫_ℝ) (uIcc 0 t) := by
      obtain ⟨L, hL⟩ := hsol.lipschitz_y
      rw [uIcc_of_le ht]
      exact continuousOn_const.inner
        ((hL.mono Icc_subset_Ici_self).continuousOn.sub continuousOn_const)
    have h_inner_int : IntervalIntegrable (fun s ↦ ⟪f - fδ, y s - ybar⟫_ℝ) volume 0 r :=
      (h_inner_cont.mono hsub_uIcc).intervalIntegrable
    have hftc : ∫ s in (0 : ℝ)..r, ((-Dsym) s + ⟪f - fδ, y s - ybar⟫_ℝ) = g r - g 0 := by
      refine Eq.trans (intervalIntegral.integral_congr_ae ?_)
        (hg_ac.mono hsub_uIcc).integral_deriv_eq_sub
      rw [ae_restrict_iff' (measurableSet_uIoc (a := 0) (b := t))] at hder
      filter_upwards [hder] with s hs hmem
      exact (hs (hsub_uIoc hmem)).deriv.symm
    rw [intervalIntegral.integral_add h_int_r.neg h_inner_int] at hftc
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hftc
    linarith
  have hint_le : ∀ r ∈ Icc 0 t,
      g r + ∫ s in (0 : ℝ)..r, Dsym s ≤ g 0 + ∫ s in (0 : ℝ)..r, δ * ‖y s - ybar‖ := by
    intro r hr
    have heq := hint_eq r hr
    have hmono : ∫ s in (0 : ℝ)..r, ⟪f - fδ, y s - ybar⟫_ℝ ≤
        ∫ s in (0 : ℝ)..r, δ * ‖y s - ybar‖ := by
      refine intervalIntegral.integral_mono_on hr.1 ?_ ?_ fun s hs ↦ ?_
      · obtain ⟨L, hL⟩ := hsol.lipschitz_y
        exact (continuousOn_const.inner
          ((hL.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_right hr.2))).continuousOn.sub
            continuousOn_const)).intervalIntegrable_of_Icc hr.1
      · obtain ⟨L, hL⟩ := hsol.lipschitz_y
        exact (continuousOn_const.mul
          ((hL.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_right hr.2))).continuousOn.sub
            continuousOn_const).norm).intervalIntegrable_of_Icc hr.1
      · have hcs : ⟪f - fδ, y s - ybar⟫_ℝ ≤ ‖f - fδ‖ * ‖y s - ybar‖ := real_inner_le_norm _ _
        have hfn : ‖f - fδ‖ ≤ δ := by rw [norm_sub_rev]; exact hnoise.bound
        exact hcs.trans (mul_le_mul_of_nonneg_right hfn (norm_nonneg _))
    linarith
  have hpsi_le : ∀ r ∈ Icc 0 t, ‖y r - ybar‖ ≤ ‖y 0 - ybar‖ + δ * r := by
    obtain ⟨L, hL⟩ := hsol.lipschitz_y
    have hcont : ContinuousOn (fun s ↦ ‖y s - ybar‖) (Icc 0 t) :=
      ((hL.mono Icc_subset_Ici_self).continuousOn.sub continuousOn_const).norm
    have hbr := TauCeti.brezis_gronwall_le hcont (fun _ _ ↦ norm_nonneg _)
      (norm_nonneg (y 0 - ybar))
      (continuousOn_const.integrableOn_Icc)
      (by filter_upwards with _; exact hnoise.nonneg)
      (fun r hr ↦ by
        have hpos_int : 0 ≤ ∫ s in (0 : ℝ)..r, Dsym s :=
          intervalIntegral.integral_nonneg hr.1 fun s hs ↦ hDsym_nonneg s hs.1
        have hstep := hint_le r hr
        dsimp [g] at hstep
        linarith)
    intro r hr
    have h := hbr r hr
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith
  refine ⟨hpsi_le t ⟨ht, le_rfl⟩, ?_⟩
  have hstep := hint_le t ⟨ht, le_rfl⟩
  have hlin_int : ∫ s in (0 : ℝ)..t, δ * ‖y s - ybar‖ ≤
      ∫ s in (0 : ℝ)..t, δ * (‖y 0 - ybar‖ + δ * s) := by
    obtain ⟨L, hL⟩ := hsol.lipschitz_y
    refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
    · exact (continuousOn_const.mul
        ((hL.mono Icc_subset_Ici_self).continuousOn.sub
          continuousOn_const).norm).intervalIntegrable_of_Icc ht
    · exact (by fun_prop : Continuous fun s ↦ δ * (‖y 0 - ybar‖ + δ * s)).intervalIntegrable
        0 t
    · exact mul_le_mul_of_nonneg_left (hpsi_le s hs) hnoise.nonneg
  have hexact : ∫ s in (0 : ℝ)..t, δ * (‖y 0 - ybar‖ + δ * s) =
      ‖y 0 - ybar‖ * δ * t + (δ * t) ^ 2 / 2 := by
    have hfun : (fun s : ℝ ↦ δ * (‖y 0 - ybar‖ + δ * s)) =
        fun s : ℝ ↦ δ * ‖y 0 - ybar‖ + (δ ^ 2) * s := by
      ext s; ring
    have hint_lin : IntervalIntegrable (fun s : ℝ ↦ δ ^ 2 * s) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ ↦ δ ^ 2 * s).intervalIntegrable 0 t
    have hint_id_t : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
      have hsq_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s * s) 0 t :=
        lipschitzOnWith_id_mul ht LipschitzWith.id.lipschitzOnWith (fun s hs ↦ by
          rw [uIcc_of_le ht] at hs
          simp only [id_eq, abs_of_nonneg hs.1]
          exact hs.2) |>.absolutelyContinuousOnInterval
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
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hint_lin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_id_t]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hgt_nonneg : 0 ≤ g t := mul_nonneg (by norm_num) (sq_nonneg _)
  dsimp [g] at hstep hgt_nonneg
  linarith

/-- The Lyapunov energy functional `(14)` for the dual subgradient flow:
`V(t) := ‖y(t) - ybar‖^2 / 2 + ∫_0^t s ‖A x(s) - f‖^2 ds - δ ∫_0^t ‖y(s) - ybar‖ ds -
δ ∫_0^t s ‖A x(s) - f‖ ds + ∫_0^t D^{-A* ybar}(x(s), xbar) ds + t D^{-A* y(t)}(xbar, x(t))`. -/
@[expose] def lyapunovEnergy (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f : H₂) (δ : ℝ)
    (xbar : H₁) (ybar : H₂) (x : ℝ → H₁) (y : ℝ → H₂) (t : ℝ) : ℝ :=
  (1 / 2) * ‖y t - ybar‖ ^ 2 +
    (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖ ^ 2) -
    δ * (∫ s in (0 : ℝ)..t, ‖y s - ybar‖) -
    δ * (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖) +
    (∫ s in (0 : ℝ)..t, bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar) +
    t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t)

theorem lyapunovEnergy_def (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f : H₂) (δ : ℝ)
    (xbar : H₁) (ybar : H₂) (x : ℝ → H₁) (y : ℝ → H₂) (t : ℝ) :
    lyapunovEnergy J A f δ xbar ybar x y t =
      (1 / 2) * ‖y t - ybar‖ ^ 2 +
        (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖ ^ 2) -
        δ * (∫ s in (0 : ℝ)..t, ‖y s - ybar‖) -
        δ * (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖) +
        (∫ s in (0 : ℝ)..t, bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar) +
        t * bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) := rfl

@[simp]
theorem lyapunovEnergy_zero (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f : H₂) (δ : ℝ)
    (xbar : H₁) (ybar : H₂) (x : ℝ → H₁) (y : ℝ → H₂) :
    lyapunovEnergy J A f δ xbar ybar x y 0 = (1 / 2) * ‖y 0 - ybar‖ ^ 2 := by
  simp [lyapunovEnergy_def]

/-- **Proposition 4.2 (Lyapunov monotonicity)**: along any coupled solution `(x, y)` of `(7)`
under Assumptions 2.1–2.3, `V` is `AbsolutelyContinuousOnInterval` on `[0, T]` for every `T ≥ 0`
and non-increasing (`AntitoneOn V (Ici 0)`). -/
theorem IsDualSubgradientFlowSol.lyapunovEnergy_absolutelyContinuous_and_antitone
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    {x : ℝ → H₁} {y : ℝ → H₂} (hsol : IsDualSubgradientFlowSol J A fδ x y) :
    (∀ T : ℝ, 0 ≤ T →
      AbsolutelyContinuousOnInterval (lyapunovEnergy J A f δ xbar ybar x y) 0 T) ∧
    AntitoneOn (lyapunovEnergy J A f δ xbar ybar x y) (Ici (0 : ℝ)) := by
  have hmain : ∀ T : ℝ, 0 ≤ T →
      AbsolutelyContinuousOnInterval (lyapunovEnergy J A f δ xbar ybar x y) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt (lyapunovEnergy J A f δ xbar ybar x y)
          (⟪f - fδ, y t - ybar⟫_ℝ - δ * ‖y t - ybar‖ +
            t * ⟪f - fδ, f - A (x t)⟫_ℝ - δ * t * ‖A (x t) - f‖) t := by
    intro T hT
    obtain ⟨L, hL⟩ := hsol.lipschitz_y
    obtain ⟨M, hM⟩ := hsol.bounded_vel
    have hy_lip_uIcc : LipschitzOnWith L (fun s ↦ y s - ybar) (uIcc 0 T) := by
      have hsub : uIcc 0 T ⊆ Ici (0 : ℝ) := by
        rw [uIcc_of_le hT]
        exact Icc_subset_Ici_self
      simpa using (hL.mono hsub).sub (LipschitzWith.const ybar).lipschitzOnWith
    have hy_cont : ContinuousOn (fun s ↦ y s - ybar) (uIcc 0 T) :=
      hy_lip_uIcc.continuousOn
    have hAf_meas : AEStronglyMeasurable (fun s ↦ A (x s) - f) (volume.restrict (Icc 0 T)) :=
      ((A.integrable_comp (hsol.integrable_x T hT)).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).aestronglyMeasurable
    have hAf_bdd : ∀ s ∈ Icc 0 T, ‖A (x s) - f‖ ≤ (M : ℝ) + δ := by
      intro s hs
      have hsplit : A (x s) - f = (A (x s) - fδ) + (fδ - f) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (hM s hs.1) hnoise.bound)
    have hint2 : IntervalIntegrable (fun s ↦ s * ‖A (x s) - f‖ ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      refine (integrableOn_const (C := T * ((M : ℝ) + δ) ^ 2)
        (hs := measure_Icc_lt_top.ne)).mono'
        ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).mul (hAf_meas.norm.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 (sq_nonneg _))]
      exact mul_le_mul hs.2 (pow_le_pow_left₀ (norm_nonneg _) (hAf_bdd s hs) 2) (sq_nonneg _) hT
    have hint3 : IntervalIntegrable (fun s ↦ ‖y s - ybar‖) volume 0 T := by
      rw [uIcc_of_le hT] at hy_cont
      exact hy_cont.norm.intervalIntegrable_of_Icc hT
    have hint4 : IntervalIntegrable (fun s ↦ s * ‖A (x s) - f‖) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      refine (integrableOn_const (C := T * ((M : ℝ) + δ))
        (hs := measure_Icc_lt_top.ne)).mono'
        ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).mul hAf_meas.norm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 (norm_nonneg _))]
      exact mul_le_mul hs.2 (hAf_bdd s hs) (norm_nonneg _) hT
    obtain ⟨hE_ac, hae_E⟩ := hsol.inexactDual_energy_dissipation hT
    have hint5 : IntervalIntegrable
        (fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      have hcongr : EqOn
          (fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar)
          (fun s ↦ (inexactDual J A fδ ybar).toReal - (inexactDual J A fδ (y s)).toReal -
            ⟪A (x s) - fδ, y s - ybar⟫_ℝ) (Icc 0 T) :=
        fun s hs ↦ hsol.bregmanDiv_primal_eq_inexactDual_sub hJ hpd hs.1
      refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Icc
      have hE_cont : ContinuousOn (fun s ↦ (inexactDual J A fδ (y s)).toReal) (Icc 0 T) := by
        have := hE_ac.continuousOn
        rwa [uIcc_of_le hT] at this
      have hdiff_cont : ContinuousOn
          (fun s ↦ (inexactDual J A fδ ybar).toReal - (inexactDual J A fδ (y s)).toReal)
          (Icc 0 T) := continuousOn_const.sub hE_cont
      have hy_icc : ContinuousOn (fun s ↦ y s - ybar) (Icc 0 T) := by
        rwa [uIcc_of_le hT] at hy_cont
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_icc
      have hAfd_int : IntegrableOn (fun s ↦ A (x s) - fδ) (Icc 0 T) volume :=
        (A.integrable_comp (hsol.integrable_x T hT)).sub
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hinner_int : IntegrableOn (fun s ↦ ⟪A (x s) - fδ, y s - ybar⟫_ℝ) (Icc 0 T) volume := by
        refine (hAfd_int.norm.mul_const (max C 0)).mono'
          (aestronglyMeasurable_inner hAfd_int.aestronglyMeasurable
            (hy_icc.aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left C 0))
          (norm_nonneg (A (x s) - fδ))
      exact hdiff_cont.integrableOn_Icc.sub hinner_int
    let Bdual : ℝ → ℝ := fun s ↦ bregmanDiv J (-(ContinuousLinearMap.adjoint A (y s))) xbar (x s)
    have hBdual_eq : ∀ s : ℝ, 0 ≤ s →
        Bdual s = (inexactDual J A fδ (y s)).toReal - (inexactDual J A fδ ybar).toReal +
          ⟪f - fδ, y s - ybar⟫_ℝ :=
      fun s hs ↦ hsol.bregmanDiv_dual_eq_inexactDual_sub hJ hpd hs
    have hE_lip : LipschitzOnWith (M * L)
        (fun s ↦ (inexactDual J A fδ (y s)).toReal) (uIcc 0 T) := by
      rw [uIcc_of_le hT, lipschitzOnWith_iff_dist_le_mul]
      intro s₁ hs₁ s₂ hs₂
      rw [Real.dist_eq, abs_le]
      have hdiff_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
          (inexactDual J A fδ (y b)).toReal - (inexactDual J A fδ (y a)).toReal ≤
            (M : ℝ) * ((L : ℝ) * |a - b|) := by
        intro a b ha hb
        have hsubb := hsol.neg_vel_mem_subdifferential_inexactDual hb
        have hsuba := hsol.neg_vel_mem_subdifferential_inexactDual ha
        have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ H₂) hsubb (y a)
        have hfin_b : inexactDual J A fδ (y b) ≠ ⊥ ∧ inexactDual J A fδ (y b) ≠ ⊤ :=
          ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₂) hsubb,
           TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsubb⟩
        have hfin_a : inexactDual J A fδ (y a) ≠ ⊥ ∧ inexactDual J A fδ (y a) ≠ ⊤ :=
          ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₂) hsuba,
           TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsuba⟩
        lift inexactDual J A fδ (y b) to ℝ using ⟨hfin_b.2, hfin_b.1⟩ with rb
        lift inexactDual J A fδ (y a) to ℝ using ⟨hfin_a.2, hfin_a.1⟩ with ra
        simp only [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply,
          EReal.toReal_coe] at hle ⊢
        rw [real_inner_comm, inner_neg_left] at hle
        have hya : dist (y a) (y b) ≤ L * dist a b := hL.dist_le_mul a ha b hb
        rw [dist_eq_norm, Real.dist_eq] at hya
        have hcs : ⟪A (x b) - fδ, y a - y b⟫_ℝ ≤ ‖A (x b) - fδ‖ * ‖y a - y b‖ :=
          real_inner_le_norm _ _
        have hprod : ‖A (x b) - fδ‖ * ‖y a - y b‖ ≤ (M : ℝ) * ((L : ℝ) * |a - b|) :=
          mul_le_mul (hM b hb) hya (norm_nonneg _) (NNReal.coe_nonneg M)
        rw [← sub_eq_add_neg] at hle
        exact (sub_le_comm.mp hle).trans (hcs.trans hprod)
      have h1 := hdiff_le hs₁.1 hs₂.1
      have h2 := hdiff_le hs₂.1 hs₁.1
      rw [abs_sub_comm s₂ s₁] at h2
      rw [Real.dist_eq, NNReal.coe_mul, mul_assoc]
      exact ⟨by linarith, by linarith⟩
    have hBdual_lip : LipschitzOnWith (M * L + Real.toNNReal ‖f - fδ‖ * L) Bdual (uIcc 0 T) := by
      have hlin_lip :
          LipschitzOnWith (Real.toNNReal ‖f - fδ‖ * L)
            (fun s ↦ ⟪f - fδ, y s - ybar⟫_ℝ) (uIcc 0 T) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro s₁ hs₁ s₂ hs₂
        rw [Real.dist_eq, ← inner_sub_right]
        have hsub_y : (y s₁ - ybar) - (y s₂ - ybar) = y s₁ - y s₂ := by abel
        rw [hsub_y]
        have hlip := hy_lip_uIcc.dist_le_mul s₁ hs₁ s₂ hs₂
        rw [dist_eq_norm, hsub_y] at hlip
        calc
          |⟪f - fδ, y s₁ - y s₂⟫_ℝ| ≤ ‖f - fδ‖ * ‖y s₁ - y s₂‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖f - fδ‖ * ((L : ℝ) * dist s₁ s₂) := by gcongr
          _ = ((Real.toNNReal ‖f - fδ‖ * L : ℝ≥0) : ℝ) * dist s₁ s₂ := by
              rw [NNReal.coe_mul, Real.coe_toNNReal _ (norm_nonneg _)]
              ring
      have hsum_lip :=
        (hE_lip.sub (LipschitzWith.const (inexactDual J A fδ ybar).toReal).lipschitzOnWith).add
          hlin_lip
      intro s₁ hs₁ s₂ hs₂
      have hs₁' : s₁ ∈ Icc 0 T := by rwa [uIcc_of_le hT] at hs₁
      have hs₂' : s₂ ∈ Icc 0 T := by rwa [uIcc_of_le hT] at hs₂
      rw [hBdual_eq s₁ hs₁'.1, hBdual_eq s₂ hs₂'.1]
      simpa only [add_zero] using hsum_lip hs₁ hs₂
    have hterm1_ac : AbsolutelyContinuousOnInterval (fun s ↦ (1 / 2) * ‖y s - ybar‖ ^ 2) 0 T := by
      obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hy_cont
      exact (lipschitzOnWith_half_norm_sq hy_lip_uIcc hB).absolutelyContinuousOnInterval
    have hterm6_ac : AbsolutelyContinuousOnInterval (fun s ↦ s * Bdual s) 0 T := by
      obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hBdual_lip.continuousOn
      exact (lipschitzOnWith_id_mul hT hBdual_lip hB).absolutelyContinuousOnInterval
    have hV_ac : AbsolutelyContinuousOnInterval (lyapunovEnergy J A f δ xbar ybar x y) 0 T := by
      let f₁ : ℝ → ℝ := fun t ↦ (1 / 2) * ‖y t - ybar‖ ^ 2
      let f₂ : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖ ^ 2)
      let f₃ : ℝ → ℝ := fun t ↦ δ * (∫ s in (0 : ℝ)..t, ‖y s - ybar‖)
      let f₄ : ℝ → ℝ := fun t ↦ δ * (∫ s in (0 : ℝ)..t, s * ‖A (x s) - f‖)
      let f₅ : ℝ → ℝ := fun t ↦
        (∫ s in (0 : ℝ)..t, bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x s) xbar)
      let f₆ : ℝ → ℝ := fun t ↦ t * Bdual t
      have hi2 : AbsolutelyContinuousOnInterval f₂ 0 T :=
        hint2.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
      have hi3 : AbsolutelyContinuousOnInterval f₃ 0 T :=
        (hint3.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_smul δ
      have hi4 : AbsolutelyContinuousOnInterval f₄ 0 T :=
        (hint4.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_smul δ
      have hi5 : AbsolutelyContinuousOnInterval f₅ 0 T :=
        hint5.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
      have h12 : AbsolutelyContinuousOnInterval (fun t ↦ f₁ t + f₂ t) 0 T := hterm1_ac.add hi2
      have h123 : AbsolutelyContinuousOnInterval (fun t ↦ f₁ t + f₂ t - f₃ t) 0 T := h12.sub hi3
      have h1234 : AbsolutelyContinuousOnInterval (fun t ↦ f₁ t + f₂ t - f₃ t - f₄ t) 0 T :=
        h123.sub hi4
      have h12345 :
          AbsolutelyContinuousOnInterval (fun t ↦ f₁ t + f₂ t - f₃ t - f₄ t + f₅ t) 0 T :=
        h1234.add hi5
      have h123456 :
          AbsolutelyContinuousOnInterval
            (fun t ↦ f₁ t + f₂ t - f₃ t - f₄ t + f₅ t + f₆ t) 0 T :=
        h12345.add hterm6_ac
      have heq : lyapunovEnergy J A f δ xbar ybar x y =
          fun t ↦ f₁ t + f₂ t - f₃ t - f₄ t + f₅ t + f₆ t := by
        ext t
        rw [lyapunovEnergy_def]
      exact heq ▸ h123456
    refine ⟨hV_ac, ?_⟩
    have hae_y : ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt y (A (x t) - fδ) t :=
      ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hsol.ae_hasDerivAt_y
    have hae_i2 := hint2.ae_hasDerivAt_integral
    have hae_i3 := hint3.ae_hasDerivAt_integral
    have hae_i4 := hint4.ae_hasDerivAt_integral
    have hae_i5 := hint5.ae_hasDerivAt_integral
    rw [uIcc_of_le hT] at hae_i2 hae_i3 hae_i4 hae_i5
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_y hae_E ⊢
    filter_upwards [hae_y, hae_E, hae_i2, hae_i3, hae_i4, hae_i5] with
      t hy_imp hE_imp hi2 hi3 hi4 hi5 ht_mem
    have hy_t := hy_imp ht_mem
    have hE_t := hE_imp ht_mem
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_mem
    have h0_icc : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
    have hd1 : HasDerivAt (fun s ↦ (1 / 2) * ‖y s - ybar‖ ^ 2)
        (-(bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x t) xbar +
            bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t)) +
          ⟪f - fδ, y t - ybar⟫_ℝ) t := by
      have hd := ((hy_t.sub_const ybar).norm_sq.const_mul (1 / 2))
      have hsym := bregmanDiv_symmetrized J (-(ContinuousLinearMap.adjoint A (y t)))
        (-(ContinuousLinearMap.adjoint A ybar)) (x t) xbar
      rw [sub_neg_eq_add, neg_add_eq_sub, ← map_sub,
        ContinuousLinearMap.adjoint_inner_left, map_sub, hpd.feasible, real_inner_comm] at hsym
      have hneg_inner : ⟪A (x t) - f, ybar - y t⟫_ℝ = -⟪y t - ybar, A (x t) - f⟫_ℝ := by
        rw [← neg_sub (y t) ybar, inner_neg_right, real_inner_comm]
      have hsplit : A (x t) - fδ = (A (x t) - f) + (f - fδ) := by abel
      have hval : (1 / 2 : ℝ) * (2 * ⟪y t - ybar, A (x t) - fδ⟫_ℝ) =
          -(bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x t) xbar +
              bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t)) +
            ⟪f - fδ, y t - ybar⟫_ℝ := by
        rw [hsplit, inner_add_right, real_inner_comm (y t - ybar) (f - fδ)]
        linarith [hsym, hneg_inner]
      rwa [hval] at hd
    have hd2 := hi2 ht_icc 0 h0_icc
    have hd3 := (hi3 ht_icc 0 h0_icc).const_mul δ
    have hd4 := (hi4 ht_icc 0 h0_icc).const_mul δ
    have hd5 := hi5 ht_icc 0 h0_icc
    have hdB : HasDerivAt Bdual (-‖A (x t) - fδ‖ ^ 2 + ⟪f - fδ, A (x t) - fδ⟫_ℝ) t := by
      have hlin_der : HasDerivAt (fun s ↦ ⟪f - fδ, y s - ybar⟫_ℝ) ⟪f - fδ, A (x t) - fδ⟫_ℝ t := by
        have hcomp := (hasDerivAt_const t (f - fδ)).inner (𝕜 := ℝ) (hy_t.sub_const ybar)
        simpa using hcomp
      have hd_rhs := (hE_t.sub_const (inexactDual J A fδ ybar).toReal).add hlin_der
      refine hd_rhs.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
      exact hBdual_eq s hs.1.le
    have hd6 : HasDerivAt (fun s ↦ s * Bdual s)
        (1 * Bdual t + t * (-‖A (x t) - fδ‖ ^ 2 + ⟪f - fδ, A (x t) - fδ⟫_ℝ)) t :=
      (hasDerivAt_id t).mul hdB
    have hV_der := ((((hd1.add hd2).sub hd3).sub hd4).add hd5).add hd6
    have hident : ⟪f - fδ, A (x t) - fδ⟫_ℝ =
        -‖A (x t) - f‖ ^ 2 + ‖A (x t) - fδ‖ ^ 2 + ⟪f - fδ, f - A (x t)⟫_ℝ := by
      have hsplit : A (x t) - fδ = (A (x t) - f) + (f - fδ) := by abel
      have hneg : f - A (x t) = -(A (x t) - f) := (neg_sub _ _).symm
      have h1 : ‖A (x t) - fδ‖ ^ 2 =
          ‖A (x t) - f‖ ^ 2 + 2 * ⟪A (x t) - f, f - fδ⟫_ℝ + ‖f - fδ‖ ^ 2 := by
        rw [hsplit, norm_add_sq_real]
      have h2 : ⟪f - fδ, A (x t) - fδ⟫_ℝ = ⟪A (x t) - f, f - fδ⟫_ℝ + ‖f - fδ‖ ^ 2 := by
        rw [hsplit, inner_add_right, real_inner_comm (f - fδ) (A (x t) - f),
          real_inner_self_eq_norm_sq]
      have h3 : ⟪f - fδ, f - A (x t)⟫_ℝ = -⟪A (x t) - f, f - fδ⟫_ℝ := by
        rw [hneg, inner_neg_right, real_inner_comm]
      linarith
    have hsum_eq :
        -(bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x t) xbar +
            bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t)) +
          ⟪f - fδ, y t - ybar⟫_ℝ + t * ‖A (x t) - f‖ ^ 2 -
          δ * ‖y t - ybar‖ - δ * (t * ‖A (x t) - f‖) +
          bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x t) xbar +
          (1 * Bdual t + t * (-‖A (x t) - fδ‖ ^ 2 + ⟪f - fδ, A (x t) - fδ⟫_ℝ)) =
        ⟪f - fδ, y t - ybar⟫_ℝ - δ * ‖y t - ybar‖ +
          t * ⟪f - fδ, f - A (x t)⟫_ℝ - δ * t * ‖A (x t) - f‖ := by
      dsimp [Bdual]
      rw [hident]
      ring
    refine (hV_der.congr_deriv hsum_eq).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    rw [lyapunovEnergy_def]
    dsimp only [Pi.add_apply, Pi.sub_apply, Bdual]
  refine ⟨fun T hT ↦ (hmain T hT).1, ?_⟩
  intro a ha b hb hab
  obtain ⟨hV_ac, hV_der⟩ := hmain b hb
  have hsub_uIcc : uIcc a b ⊆ uIcc 0 b := by
    rw [uIcc_of_le hab, uIcc_of_le hb]
    exact Icc_subset_Icc_left ha
  have hftc : ∫ t in a..b,
      (⟪f - fδ, y t - ybar⟫_ℝ - δ * ‖y t - ybar‖ +
        t * ⟪f - fδ, f - A (x t)⟫_ℝ - δ * t * ‖A (x t) - f‖) =
      lyapunovEnergy J A f δ xbar ybar x y b - lyapunovEnergy J A f δ xbar ybar x y a := by
    refine Eq.trans (intervalIntegral.integral_congr_ae ?_)
      (hV_ac.mono hsub_uIcc).integral_deriv_eq_sub
    rw [uIoc_of_le hab]
    rw [ae_restrict_iff' measurableSet_Ioo] at hV_der
    have hne_b : ∀ᵐ t : ℝ, t ≠ b := ae_iff.2 (by simp)
    filter_upwards [hV_der, hne_b] with t ht_imp htb ht_mem
    exact (ht_imp ⟨lt_of_le_of_lt ha ht_mem.1, lt_of_le_of_ne ht_mem.2 htb⟩).deriv.symm
  have hnonpos : ∫ t in a..b,
      (⟪f - fδ, y t - ybar⟫_ℝ - δ * ‖y t - ybar‖ +
        t * ⟪f - fδ, f - A (x t)⟫_ℝ - δ * t * ‖A (x t) - f‖) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := le_trans ha ht.1.le
    have hfn : ‖f - fδ‖ ≤ δ := by rw [norm_sub_rev]; exact hnoise.bound
    have h1 : ⟪f - fδ, y t - ybar⟫_ℝ ≤ δ * ‖y t - ybar‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hfn (norm_nonneg _))
    have h2 : t * ⟪f - fδ, f - A (x t)⟫_ℝ ≤ δ * t * ‖A (x t) - f‖ := by
      have hcs : ⟪f - fδ, f - A (x t)⟫_ℝ ≤ δ * ‖A (x t) - f‖ := by
        have h' := (real_inner_le_norm (f - fδ) (f - A (x t))).trans
          (mul_le_mul_of_nonneg_right hfn (norm_nonneg _))
        rwa [norm_sub_rev] at h'
      calc
        t * ⟪f - fδ, f - A (x t)⟫_ℝ ≤ t * (δ * ‖A (x t) - f‖) :=
          mul_le_mul_of_nonneg_left hcs ht0
        _ = δ * t * ‖A (x t) - f‖ := by ring
    linarith
  linarith

end Lyapunov

end Papers.arxiv_2305_06682
