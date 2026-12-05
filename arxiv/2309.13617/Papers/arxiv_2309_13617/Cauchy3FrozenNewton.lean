module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3SpectralOps
public import Papers.arxiv_2309_13617.Cauchy3RangeEst
public import Papers.arxiv_2309_13617.Cauchy1Error

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Problem 3a Convergence (`thm:convfrozenNewton`) and Fractional Uniqueness (`arXiv:2309.13617v1`)

Formalizes:
1. The `eqn:deltaCauchy3` data-norm discrepancy (`dataVec3_discrepancy_of_ne`) and exact/noisy
   frozen-Newton convergence theorems (`thm_convfrozenNewton_exact`,
   `thm_convfrozenNewton_noisy_geom`, corresponding to `thm:convfrozenNewton` in
   `fracCauchy.tex:1166–1175`).
2. Homogeneous fractional and first-order Cauchy uniqueness on `HoldAllSobolev`
   (`eqOn_zero_of_caputoDeriv_add_mul_eq_zero_of_terminal`,
   `eqOn_zero_of_deriv_add_mul_eq_zero_of_init`, `holdAllSobolev_eq_zero_of_caputoRev_eq_zero`,
   `holdAllSobolev_eq_zero_of_derivAdd_eq_zero`) using the operators from `Cauchy3SpectralOps`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Section 3b Part (a): `eqn:deltaCauchy3` Erratum and `thm:convfrozenNewton` -/

/-- Discrepancy of the literal noise norm in `eqn:deltaCauchy3` (`fracCauchy.tex:1160`):
replacing `g₁` by `g₂` in the exact data vector gives strictly positive residual `‖g₁ - g₂‖`
even at exact data (`δ = 0`) whenever `g₁ ≠ g₂`. -/
theorem dataVec3_discrepancy_of_ne {L l_lo l_hi : ℝ} {f₁ g₁ f₂ g₂ : IntervalL2 L}
    (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi) (hne : g₁ ≠ g₂) :
    ‖dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ -
        dataVec3 L l_lo l_hi f₁ g₂ f₂ g₂ h_lat₁ h_lat₂‖ = ‖g₁ - g₂‖ ∧
      0 < ‖dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ -
        dataVec3 L l_lo l_hi f₁ g₂ f₂ g₂ h_lat₁ h_lat₂‖ := by
  have hsq : ‖dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ -
      dataVec3 L l_lo l_hi f₁ g₂ f₂ g₂ h_lat₁ h_lat₂‖ ^ 2 = ‖g₁ - g₂‖ ^ 2 := by
    rw [norm_dataVec3_sub_dataVec3]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, add_zero]
  have heq : ‖dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ -
      dataVec3 L l_lo l_hi f₁ g₂ f₂ g₂ h_lat₁ h_lat₂‖ = ‖g₁ - g₂‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact ⟨heq, heq.symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hne)⟩

private lemma isJointRangeInvariantOn_ftilRawOp_of_ftilOp {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {α₀ β₀ α_L β_L : ℝ} {f₁ g₁ f₂ g₂ : IntervalL2 L} {h_lat₁ h_lat₂ : LateralL2 l_lo l_hi}
    {ξ₀ ξ_star : StripState3 L l_lo l_hi s}
    {hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0}
    {ρ : ℝ}
    (hr : Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
      (ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂)
      (ftilLinCLM hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ₀) (stripState3U2 ξ₀)
        (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
      (penaltyOp3 hL l_lo l_hi s) (rangeInvarMap3 hL hs ξ₀ hW_ne)
      (Metric.ball ξ_star ρ) ξ_star (1 / 2)) :
    Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
      (ftilRawOp hL hl hs α₀ β₀ α_L β_L)
      (ftilLinCLM hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ₀) (stripState3U2 ξ₀)
        (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
      (penaltyOp3 hL l_lo l_hi s) (rangeInvarMap3 hL hs ξ₀ hW_ne)
      (Metric.ball ξ_star ρ) ξ_star (1 / 2) := by
  rw [Optimization.RangeInvarianceNewton.isJointRangeInvariantOn_iff] at hr ⊢
  refine ⟨fun ξ hξ ↦ ?_, hr.2.1, hr.2.2⟩
  rw [← ftilOp_sub_eq_ftilRawOp_sub hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ ξ_star]
  exact hr.1 ξ hξ

/-- Noise-free convergence of penalized frozen Newton iteration on `StripState3`
(`thm:convfrozenNewton`, `fracCauchy.tex:1166–1175`). -/
theorem thm_convfrozenNewton_exact {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl_lo : l_lo ≤ 0) (hl_hi : 0 < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (α₀ β₀ α_L β_L : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L)
    (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi) (l0_val : ℝ)
    (ξ_star : StripState3 L l_lo l_hi s)
    (hF : ftilOp hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
      f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ_star = 0)
    (hP : penaltyOp3 hL l_lo l_hi s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hW_star : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ_star) (stripState3U2 ξ_star)
        (stripState3Ell ξ_star) x ≠ 0)
    (hℓ_star : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_star) ⟨x, hx⟩ ∈ Ioo l_lo l_hi)
    (M₁ M₂ : ℝ≥0) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : StripState3 L l_lo l_hi s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)) q e2Plane) p)
        (closure (stripRect L l_lo l_hi)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)) q e2Plane) p)
        (closure (stripRect L l_lo l_hi)) →
      ∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilRawOp hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L)
          (ftilLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
            (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
            (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
          (penaltyOp3 hL l_lo l_hi s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
          ξ₀ (dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂) ε hε n ∈
            Metric.ball ξ_star ρ) ∧
        Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilRawOp hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L)
          (ftilLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
            (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
            (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
          (penaltyOp3 hL l_lo l_hi s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
          ξ₀ (dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂) ε hε) atTop (𝓝 ξ_star) := by
  have hl := hl_lo.trans_lt hl_hi
  obtain ⟨ρ₀, hρ₀, hrange_all⟩ :=
    exists_isJointRangeInvariantOn_ftilOp_around hL hl hs ξ_star hW_star hℓ_star M₁ M₂
  have hF_raw :
      ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ_star =
        dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ :=
    sub_eq_zero.mp (by rwa [← ftilOp_def])
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ ξ₀ hξ₀ hLip₁ hLip₂ ε hε hε_lim
  obtain ⟨hW_ne, hr_op⟩ := hrange_all α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ_star ξ₀
    hρ.1 hρ.2.le
    (by simpa only [sub_self, norm_zero] using div_pos hρ.1 (by norm_num : (0 : ℝ) < 4))
    hξ₀ hLip₁ hLip₂
  have hker := (Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff _ _).mp
    (ker_ftilLinCLM_inf_ker_penaltyOp3_eq_bot hL hl_lo hl_hi hs α₀ β₀ α_L β_L
      (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
      (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne)
  have hr := isJointRangeInvariantOn_ftilRawOp_of_ftilOp hL hl hs hr_op
  exact Optimization.RangeInvarianceNewton.tendsto_frozenNewtonPenaltyIter_exact hr hF_raw hP
    (by norm_num) (by norm_num) (by linarith) hker hε hε_lim

/-- Noisy convergence of penalized frozen Newton iteration under a geometric regularization
schedule `ε n = ε₀ * θ ^ n` and the stopping rule `n_*(δ)` (`thm:convfrozenNewton`,
`fracCauchy.tex:1166–1175`). -/
theorem thm_convfrozenNewton_noisy_geom {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl_lo : l_lo ≤ 0) (hl_hi : 0 < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (α₀ β₀ α_L β_L : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L)
    (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi) (l0_val : ℝ)
    (ξ_star : StripState3 L l_lo l_hi s)
    (hF : ftilOp hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
      f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ_star = 0)
    (hP : penaltyOp3 hL l_lo l_hi s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hW_star : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ_star) (stripState3U2 ξ_star)
        (stripState3Ell ξ_star) x ≠ 0)
    (hℓ_star : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_star) ⟨x, hx⟩ ∈ Ioo l_lo l_hi)
    (M₁ M₂ : ℝ≥0) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : StripState3 L l_lo l_hi s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)) q e2Plane) p)
        (closure (stripRect L l_lo l_hi)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)) q e2Plane) p)
        (closure (stripRect L l_lo l_hi)) →
      ∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
        {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 L},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
          √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 +
            ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) ≤ δ) →
        ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
          Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
            Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilRawOp hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L)
              (ftilLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
                (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
              (penaltyOp3 hL l_lo l_hi s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
              ξ₀ (dataVec3 L l_lo l_hi (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                Metric.ball ξ_star ρ) ∧
          Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilRawOp hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L)
              (ftilLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
                (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
              (penaltyOp3 hL l_lo l_hi s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
              ξ₀ (dataVec3 L l_lo l_hi (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
            (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star) := by
  have hl := hl_lo.trans_lt hl_hi
  obtain ⟨ρ₀, hρ₀, hrange_all⟩ :=
    exists_isJointRangeInvariantOn_ftilOp_around hL hl hs ξ_star hW_star hℓ_star M₁ M₂
  have hF_raw :
      ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ_star =
        dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ :=
    sub_eq_zero.mp (by rwa [← ftilOp_def])
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ ξ₀ hξ₀ hLip₁ hLip₂ ε₀ θ hε₀ hθ₀ hθ₁ f₁δ g₁δ f₂δ g₂δ hnoise n_star hn_top hδ_stop
  obtain ⟨hW_ne, hr_op⟩ := hrange_all α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ_star ξ₀
    hρ.1 hρ.2.le
    (by simpa only [sub_self, norm_zero] using div_pos hρ.1 (by norm_num : (0 : ℝ) < 4))
    hξ₀ hLip₁ hLip₂
  have hker := (Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff _ _).mp
    (ker_ftilLinCLM_inf_ker_penaltyOp3_eq_bot hL hl_lo hl_hi hs α₀ β₀ α_L β_L
      (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
      (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne)
  have hr := isJointRangeInvariantOn_ftilRawOp_of_ftilOp hL hl hs hr_op
  have hnoisy_le : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      ‖dataVec3 L l_lo l_hi (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂ -
        dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂‖ ≤ δ := by
    filter_upwards [hnoise] with δ hδ
    have hnorm : ‖dataVec3 L l_lo l_hi (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂ -
        dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂‖ =
        √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_dataVec3_sub_dataVec3]
    rwa [hnorm]
  exact Optimization.RangeInvarianceNewton.tendsto_frozenNewtonPenaltyIter_noisy_geom hr hF_raw hP
    (by norm_num) (by norm_num) (by linarith) hker hε₀ hθ₀ hθ₁ hnoisy_le hn_top hδ_stop

/-! ### 2. Homogeneous Fractional and First-Order Cauchy Uniqueness on `HoldAllSobolev` -/

/-- Terminal uniqueness for the scalar Caputo ODE `D^α w + μ w = 0` (`0 < α < 1`, `0 < μ`):
if `w(lbar) = 0`, then `w ≡ 0` on `[0, lbar]`. -/
theorem eqOn_zero_of_caputoDeriv_add_mul_eq_zero_of_terminal {α μ lbar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hl : 0 ≤ lbar) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 lbar))
    (hw_diff : ∀ y ∈ Ioc 0 lbar, DifferentiableAt ℝ w y)
    (hw_dcont : ContinuousOn (deriv w) (Icc 0 lbar))
    (hode : ∀ y ∈ Ioc 0 lbar, MeasureTheory.caputoDeriv α 0 w y + μ * w y = 0)
    (hterm : w lbar = 0) :
    ∀ y ∈ Icc 0 lbar, w y = 0 := by
  have hw_volt : ∀ y ∈ Icc 0 lbar,
      w y - w 0 = (-μ) * MeasureTheory.riemannLiouvilleIntegral α 0 w y := fun y hy ↦ by
    have hcap_eq : MeasureTheory.riemannLiouvilleIntegral α 0 (MeasureTheory.caputoDeriv α 0 w) y =
        (-μ) * MeasureTheory.riemannLiouvilleIntegral α 0 w y := by
      have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0 (MeasureTheory.caputoDeriv α 0 w) y =
          MeasureTheory.riemannLiouvilleIntegral α 0 ((-μ) • w) y :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          linarith [hode t ⟨ht.1, ht.2.le.trans hy.2⟩]
      rw [hcongr]
      simpa only [smul_eq_mul] using
        MeasureTheory.riemannLiouvilleIntegral_const_smul α 0 (-μ) w y
    have hsemi : MeasureTheory.riemannLiouvilleIntegral α 0 (MeasureTheory.caputoDeriv α 0 w) y =
        w y - w 0 := by
      change MeasureTheory.riemannLiouvilleIntegral α 0
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv w)) y = w y - w 0
      rw [MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (sub_pos.mpr hα1)
          hw_dcont hy, add_sub_cancel, MeasureTheory.riemannLiouvilleIntegral_one,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
        (hw_cont.mono (Icc_subset_Icc_right hy.2))
        (fun t ht ↦ (hw_diff t ⟨ht.1, ht.2.le.trans hy.2⟩).hasDerivAt)
        ((hw_dcont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
    exact hsemi.symm.trans hcap_eq
  let v : ℝ → ℝ := fun τ ↦ w 0 * Real.mittagLefflerOne α (-μ * τ ^ α)
  have hv_cont : ContinuousOn v (Icc 0 lbar) :=
    continuousOn_const.mul ((Real.contDiff_mittagLeffler hα0 1).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)))
  have hv_volt : ∀ y ∈ Icc 0 lbar,
      v y - w 0 = (-μ) * MeasureTheory.riemannLiouvilleIntegral α 0 v y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp [v, Real.zero_rpow hα0.ne', Real.mittagLefflerOne_zero]
    · have hml_int : MeasureTheory.riemannLiouvilleIntegral α 0
          (fun t ↦ Real.mittagLefflerOne α (-μ * t ^ α)) y =
          y ^ α * Real.mittagLeffler α (α + 1) (-μ * y ^ α) := by
        have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0
            (fun t ↦ Real.mittagLefflerOne α (-μ * t ^ α)) y =
            Real.causalConv (Real.abelKernel α) (Real.mittagLefflerKernel α 1 μ) y := by
          rw [MeasureTheory.riemannLiouvilleIntegral_def, Real.causalConv_def]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [smul_eq_mul, Real.abelKernel_of_pos (sub_pos.mpr ht.2),
            Real.mittagLefflerKernel_of_pos ht.1, sub_self, Real.rpow_zero, one_mul,
            Real.mittagLefflerOne_def]
          ring
        rw [hcongr, Real.causalConv_comm,
          Real.causalConv_mittagLefflerKernel_abelKernel hα0 zero_lt_one hα0 μ y,
          Real.mittagLefflerKernel_of_pos hy0, show (1 : ℝ) + α - 1 = α by ring,
          show (1 : ℝ) + α = α + 1 by ring]
      have hv_rl : MeasureTheory.riemannLiouvilleIntegral α 0 v y =
          w 0 * (y ^ α * Real.mittagLeffler α (α + 1) (-μ * y ^ α)) := by
        change MeasureTheory.riemannLiouvilleIntegral α 0
            (w 0 • fun t ↦ Real.mittagLefflerOne α (-μ * t ^ α)) y = _
        rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul, hml_int]
      have hshift := Real.mul_mittagLeffler_add_left hα0 1 (-μ * y ^ α)
      rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hshift
      rw [hv_rl]
      dsimp only [v]
      linear_combination -w 0 * hshift
  let u : ℝ → ℝ := fun τ ↦ w τ - v τ
  have hu_cont : ContinuousOn u (Icc 0 lbar) := hw_cont.sub hv_cont
  have hu_volt : ∀ y ∈ Icc 0 lbar,
      u y = (-μ) * MeasureTheory.riemannLiouvilleIntegral α 0 u y := fun y hy ↦ by
    have hsub : MeasureTheory.riemannLiouvilleIntegral α 0 u y =
        MeasureTheory.riemannLiouvilleIntegral α 0 w y -
          MeasureTheory.riemannLiouvilleIntegral α 0 v y :=
      MeasureTheory.riemannLiouvilleIntegral_sub
        ((hw_cont.mono (Icc_subset_Icc_right hy.2)).riemannLiouvilleIntegrable hα0)
        ((hv_cont.mono (Icc_subset_Icc_right hy.2)).riemannLiouvilleIntegrable hα0)
    rw [hsub]
    dsimp only [u]
    linear_combination hw_volt y hy - hv_volt y hy
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hu_bound : ∀ n : ℕ, ∀ y ∈ Icc 0 lbar,
      |u y| ≤ M * (μ * y ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa only [Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, div_one, pow_zero, mul_one,
        ← Real.norm_eq_abs] using (hM0 y hy).trans (le_max_left M0 0)
    | succ n ih =>
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · rw [hu_volt 0 hy, MeasureTheory.riemannLiouvilleIntegral_same, mul_zero, abs_zero]
        have hG : 0 < Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) :=
          Real.Gamma_pos_of_pos (by positivity)
        have hpow : 0 ≤ (μ * (0 : ℝ) ^ α) ^ (n + 1) :=
          pow_nonneg (mul_nonneg hμ.le (Real.rpow_nonneg le_rfl α)) _
        exact div_nonneg (mul_nonneg hM_nn hpow) hG.le
      · have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
        have hGn : 0 < Real.Gamma (α * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hGn1 : 0 < Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) :=
          Real.Gamma_pos_of_pos (by positivity)
        let C : ℝ := M * μ ^ n / Real.Gamma (α * (n : ℝ) + 1)
        have hC_nn : 0 ≤ C := by positivity
        have hdom_int : IntegrableOn
            (fun t : ℝ ↦ C * (((y - t) ^ (α - 1) / Real.Gamma α) * (t - 0) ^ (α * (n : ℝ))))
            (Ioo 0 y) := by
          have hcont_pow : ContinuousOn (fun t : ℝ ↦ (t - 0) ^ (α * (n : ℝ))) (Icc 0 y) :=
            ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
              fun _ _ ↦ Or.inr (by positivity)
          have hrl_int : IntegrableOn
              (fun t : ℝ ↦ ((y - t) ^ (α - 1) / Real.Gamma α) * (t - 0) ^ (α * (n : ℝ)))
              (Ioo 0 y) := by
            simpa only [smul_eq_mul] using
              MeasureTheory.riemannLiouvilleIntegrable_iff.mp
                (hcont_pow.riemannLiouvilleIntegrable hα0)
          exact hrl_int.const_mul C
        have hrl_norm : ‖MeasureTheory.riemannLiouvilleIntegral α 0 u y‖ ≤
            C * MeasureTheory.riemannLiouvilleIntegral α 0
              (fun t ↦ (t - 0) ^ (α * (n : ℝ))) y := by
          rw [MeasureTheory.riemannLiouvilleIntegral_def,
            MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
          refine norm_integral_le_of_norm_le hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hyt : 0 < y - t := sub_pos.mpr ht.2
          have hker_pos : 0 < (y - t) ^ (α - 1) / Real.Gamma α :=
            div_pos (Real.rpow_pos_of_pos hyt _) hGα
          have hih := ih t ⟨ht.1.le, ht.2.le.trans hy.2⟩
          have ht_pow : (μ * t ^ α) ^ n = μ ^ n * (t - 0) ^ (α * (n : ℝ)) := by
            rw [sub_zero, mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.1.le]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hker_pos, Real.norm_eq_abs, smul_eq_mul]
          calc (y - t) ^ (α - 1) / Real.Gamma α * |u t|
              ≤ (y - t) ^ (α - 1) / Real.Gamma α *
                  (M * (μ * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hih hker_pos.le
            _ = C * (((y - t) ^ (α - 1) / Real.Gamma α) * (t - 0) ^ (α * (n : ℝ))) := by
                rw [ht_pow]; dsimp only [C]; ring
        have hbeta := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα0
          (by linarith [mul_nonneg hα0.le (Nat.cast_nonneg n)] : (-1 : ℝ) < α * (n : ℝ)) hy0
        have hpow_y : (y - 0) ^ (α + α * (n : ℝ)) = (y ^ α) ^ (n + 1) := by
          rw [sub_zero, ← Real.rpow_natCast (y ^ α), ← Real.rpow_mul hy0.le]
          congr 1; push_cast; ring
        have hgam_eq : α + α * (n : ℝ) + 1 = α * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        calc |u y|
            = μ * ‖MeasureTheory.riemannLiouvilleIntegral α 0 u y‖ := by
              rw [hu_volt y hy, abs_mul, abs_neg, abs_of_pos hμ, Real.norm_eq_abs]
          _ ≤ μ * (C * MeasureTheory.riemannLiouvilleIntegral α 0
                (fun t ↦ (t - 0) ^ (α * (n : ℝ))) y) :=
              mul_le_mul_of_nonneg_left hrl_norm hμ.le
          _ = M * (μ * y ^ α) ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) := by
              rw [hbeta, hpow_y, hgam_eq, mul_pow]
              dsimp only [C]
              field_simp [hGn.ne', hGn1.ne']
              ring
  have hsol : ∀ y ∈ Icc 0 lbar, w y = v y := fun y hy ↦ by
    have htend : Tendsto (fun n : ℕ ↦ M * (μ * y ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1))
        atTop (𝓝 0) := by
      have h0 :=
        ((Real.hasSum_mittagLeffler hα0 1 (μ * y ^ α)).summable.tendsto_atTop_zero).const_mul M
      simpa only [mul_zero, mul_div_assoc] using h0
    have hu_le : |u y| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall fun n ↦ hu_bound n y hy)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hu_le)
  have hl_eq : w 0 * Real.mittagLefflerOne α (-μ * lbar ^ α) = 0 := by
    simpa only [v, hterm] using (hsol lbar (right_mem_Icc.mpr hl)).symm
  have hml_pos := mlOne_neg_pos hα0 hα1 hμ.le hl
  have hw0 : w 0 = 0 := (mul_eq_zero.mp hl_eq).resolve_right hml_pos.ne'
  intro y hy
  rw [hsol y hy]
  simp only [v, hw0, zero_mul]

/-- Initial-value uniqueness for the scalar first-order ODE `w' + μ w = 0`:
if `w(0) = 0`, then `w ≡ 0` on `[0, lbar]`. -/
theorem eqOn_zero_of_deriv_add_mul_eq_zero_of_init {μ lbar : ℝ} {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 lbar))
    (hw_diff : ∀ y ∈ Ioc 0 lbar, DifferentiableAt ℝ w y)
    (hode : ∀ y ∈ Ioc 0 lbar, deriv w y + μ * w y = 0) (hinit : w 0 = 0) :
    ∀ y ∈ Icc 0 lbar, w y = 0 := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · exact hinit
  · let g : ℝ → ℝ := fun τ ↦ Real.exp (μ * τ) * w τ
    have hg_cont : ContinuousOn g (Icc 0 y) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hw_cont.mono (Icc_subset_Icc_right hy.2))
    have hg_deriv : ∀ τ ∈ Ioo 0 y, HasDerivAt g 0 τ := fun τ hτ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (Real.exp (μ * τ) * μ) τ :=
        (((hasDerivAt_id τ).const_mul μ).congr_deriv (mul_one _)).exp
      have h2 : HasDerivAt w (deriv w τ) τ :=
        (hw_diff τ ⟨hτ.1, hτ.2.le.trans hy.2⟩).hasDerivAt
      refine (h1.mul h2).congr_deriv ?_
      have hode_τ := hode τ ⟨hτ.1, hτ.2.le.trans hy.2⟩
      linear_combination Real.exp (μ * τ) * hode_τ
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hy0 hg_cont hg_deriv
    have hgy : g y = g 0 := sub_eq_zero.mp
      ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hy0.ne'))
    have hgy0 : Real.exp (μ * y) * w y = 0 := by
      simpa only [g, hinit, mul_zero] using hgy
    exact (mul_eq_zero.mp hgy0).resolve_left (Real.exp_pos _).ne'

private lemma eqOn_Icc_zero_of_ae_eq_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hae : f =ᵐ[volume.restrict (Ioo a b)] 0) :
    ∀ t ∈ Icc a b, f t = 0 := fun t ht ↦ by
  have hIoo : EqOn f 0 (Ioo a b) := MeasureTheory.Measure.eqOn_of_ae_eq
    (μ := (volume : Measure ℝ)) hae (hf.mono Ioo_subset_Icc_self) continuousOn_const
    (by rw [(isOpen_Ioo (a := a) (b := b)).interior_eq]; exact subset_closure)
  have hmem : t ∈ closure (Ioo a b) := (closure_Ioo hab.ne).symm ▸ ht
  have : (nhdsWithin t (Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique ((hf t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hIoo hr).symm))

private lemma c2Ext_lateral_and_init_zero {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    {u : HoldAllSobolev L lbar s}
    (hlat : lateralRobinCLM hl hs α₀ 0 α_L 0 u = 0)
    (hinit : horizTraceValCLM hL hs 0 u = 0) :
    (∀ y ∈ Icc 0 lbar,
      FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 0 y) = 0 ∧
        FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 L y) = 0) ∧
    (∀ x ∈ Icc 0 L, FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x 0) = 0) := by
  have ⟨hlat0, hlatL⟩ := lateralRobinCLM_ae_eq hl hs α₀ 0 α_L 0 u
  have hfst0 : ((lateralRobinCLM hl hs α₀ 0 α_L 0 u).fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lbar)]
      0 := by
    have : (lateralRobinCLM hl hs α₀ 0 α_L 0 u).fst = 0 := by
      rw [← WithLp.ofLp_fst, hlat, WithLp.ofLp_zero, Prod.fst_zero]
    rw [this]; exact Lp.coeFn_zero ℝ 2 _
  have hsnd0 : ((lateralRobinCLM hl hs α₀ 0 α_L 0 u).snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lbar)]
      0 := by
    have : (lateralRobinCLM hl hs α₀ 0 α_L 0 u).snd = 0 := by
      rw [← WithLp.ofLp_snd, hlat, WithLp.ofLp_zero, Prod.snd_zero]
    rw [this]; exact Lp.coeFn_zero ℝ 2 _
  have h0_all := eqOn_Icc_zero_of_ae_eq_Ioo hl
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_right 0)).continuousOn
    (by
      filter_upwards [hlat0, hfst0] with y hy1 hy2
      have : α₀ * FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 0 y) = 0 := by
        simpa only [zero_mul, sub_zero, Pi.zero_apply] using hy1.symm.trans hy2
      exact (mul_eq_zero.mp this).resolve_left hα₀)
  have hL_all := eqOn_Icc_zero_of_ae_eq_Ioo hl
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_right L)).continuousOn
    (by
      filter_upwards [hlatL, hsnd0] with y hy1 hy2
      have : α_L * FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 L y) = 0 := by
        simpa only [zero_mul, add_zero, Pi.zero_apply] using hy1.symm.trans hy2
      exact (mul_eq_zero.mp this).resolve_left hαL)
  have hinit_all := eqOn_Icc_zero_of_ae_eq_Ioo hL
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_left 0)).continuousOn
    (by
      have h0 : (horizTraceValCLM hL hs 0 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
        rw [hinit]; exact Lp.coeFn_zero ℝ 2 _
      exact (horizTraceValCLM_ae_eq hL hs 0 u).symm.trans h0)
  exact ⟨fun y hy ↦ ⟨h0_all y hy, hL_all y hy⟩, hinit_all⟩

private lemma holdAllSobolev_eq_zero_of_modal_zero {L lbar s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {u : HoldAllSobolev L lbar s}
    (hmodes : ∀ y ∈ Ioo 0 lbar, ∀ k : ℕ,
      ∫ x in (0 : ℝ)..L, FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x y) *
        dirSineL L k x = 0) : u = 0 := by
  ext ⟨p, hp⟩
  have hp' : p 0 ∈ Ioo 0 L ∧ p 1 ∈ Ioo 0 lbar := mem_stripRect_iff.mp hp
  have hslice := eqOn_zero_of_forall_integral_mul_dirSineL_eq_zero hL
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_left (p 1))).continuousOn
    (hmodes (p 1) hp'.2) (Ioo_subset_Icc_self hp'.1)
  have hval : FractionalSobolev.c2Ext (stripRect L 0 lbar) u p = 0 := by
    have hpt : FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 (p 0) (p 1)) = 0 := hslice
    rwa [pt2_self] at hpt
  rw [← FractionalSobolev.c2Ext_eq_on (stripRect L 0 lbar) u ⟨p, hp⟩]
  dsimp only
  rw [hval, ← FractionalSobolev.c2Ext_eq_on (stripRect L 0 lbar) 0 ⟨p, hp⟩,
    FractionalSobolev.c2Ext_zero, Pi.zero_apply]

private lemma hasDerivAt_modalSine {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : HoldAllSobolev L lbar s) (k : ℕ)
    (y : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L,
        FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x τ) * dirSineL L k x)
      (∫ x in (0 : ℝ)..L,
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x y) e2Plane *
          dirSineL L k x) y := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L 0 lbar) u
  have hM : Integrable (fun _ : ℝ ↦ c2ExtSobolevConst hs * ‖u‖ * √(2 / L))
      (volume.restrict (Ioo 0 L)) := integrable_const _
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 L))
    (s := univ) univ_mem
    (F := fun τ x ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x τ) * dirSineL L k x)
    (F' := fun τ x ↦
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x τ) e2Plane * dirSineL L k x)
    (bound := fun _ ↦ c2ExtSobolevConst hs * ‖u‖ * √(2 / L))
    (Eventually.of_forall fun τ ↦ (((FractionalSobolev.continuous_c2Ext _ u).comp
      (continuous_pt2_left τ)).mul (continuous_dirSineL L k)).aestronglyMeasurable)
    ((((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_left y)).mul
      (continuous_dirSineL L k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (((c2Ext_fderiv_continuous hs _ u e2Plane).comp (continuous_pt2_left y)).mul
      (continuous_dirSineL L k)).aestronglyMeasurable
    (Eventually.of_forall fun x τ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, dirSineL_eq_sin hL, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 x τ) e2Plane e2Plane).2.1
      simp only [norm_e2Plane, mul_one] at h1
      have h2 : √(2 / L) * |Real.sin (((k : ℝ) + 1) * Real.pi / L * x)| ≤ √(2 / L) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      exact mul_le_mul h1 h2 (by positivity) (mul_nonneg (c2ExtSobolevConst_pos hs).le
        (norm_nonneg _)))
    hM
    (Eventually.of_forall fun x τ _ ↦ by
      have hpt : HasDerivAt (fun r ↦ pt2 x r) e2Plane τ :=
        (((hasDerivAt_id τ).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ pt2_eq_add_smul x r) |>.congr_deriv (one_smul ℝ e2Plane)
      exact ((hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt τ
        hpt).mul_const (dirSineL L k x))
  simpa only [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] using hhd.2

/-- Homogeneous Caputo reversed Cauchy uniqueness on `HoldAllSobolev`: if `u` satisfies
homogeneous Dirichlet lateral boundary, `u(·, 0) = 0`, and `∂_y^α ū + √(-Δ_x) ū = 0`, then
`u = 0`. -/
theorem holdAllSobolev_eq_zero_of_caputoRev_eq_zero {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    (u : HoldAllSobolev L lbar s)
    (hlat : lateralRobinCLM hl hs α₀ 0 α_L 0 u = 0)
    (hinit : horizTraceValCLM hL hs 0 u = 0)
    (hpde : caputoRevYCLM hL hl hs hα0 hα1 u + sqrtNegLapXRevYCLM hL hl hs u = 0) :
    u = 0 := by
  have ⟨hlat_pt, hinit_pt⟩ := c2Ext_lateral_and_init_zero hL hl hs hα₀ hαL hlat hinit
  have hpde_ae : ∀ᵐ p ∂volume.restrict (stripRect L 0 lbar),
      MeasureTheory.caputoDeriv α 0
          (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 (p 0) (lbar - t))) (p 1) +
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 (p 0) (lbar - p 1)) = 0 := by
    have h0 : ((caputoRevYCLM hL hl hs hα0 hα1 u + sqrtNegLapXRevYCLM hL hl hs u :
        HoldAllL2 L lbar) : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L 0 lbar)] 0 := by
      rw [hpde]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [h0, Lp.coeFn_add (caputoRevYCLM hL hl hs hα0 hα1 u)
        (sqrtNegLapXRevYCLM hL hl hs u), caputoRevYCLM_ae_eq hL hl hs hα0 hα1 u,
      sqrtNegLapXRevYCLM_ae_eq hL hl hs u] with p hzero hadd hcap hrev
    have : ((caputoRevYCLM hL hl hs hα0 hα1 u : Plane2 → ℝ) p +
        (sqrtNegLapXRevYCLM hL hl hs u : Plane2 → ℝ) p) = 0 := by
      simpa only [Pi.add_apply, Pi.zero_apply] using hadd.symm.trans hzero
    rw [hcap, hrev] at this; exact this
  have hmp_prod := measurePreserving_plane2ToProd_stripRect L 0 lbar
  have hpde_slice : ∀ᵐ y ∂volume.restrict (Ioo 0 lbar), ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      MeasureTheory.caputoDeriv α 0
          (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y +
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x (lbar - y)) = 0 := by
    have hprod_ae := hmp_prod.symm.quasiMeasurePreserving.ae_eq_comp hpde_ae
    have hprod_ae' : ∀ᵐ z ∂(volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 lbar)),
        MeasureTheory.caputoDeriv α 0
            (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 z.1 (lbar - t))) z.2 +
          (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 z.1 (lbar - z.2)) = 0 := by
      filter_upwards [hprod_ae] with z hz
      simpa only [Function.comp_def, plane2ToProd_symm_apply, pt2_zero, pt2_one,
        Pi.zero_apply] using hz
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo 0 lbar))
        (ν := volume.restrict (Ioo 0 L))).quasiMeasurePreserving.ae hprod_ae')
  have hmode_zero : ∀ k : ℕ, ∀ y ∈ Icc 0 lbar,
      ∫ x in (0 : ℝ)..L, FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - y)) *
        dirSineL L k x = 0 := by
    intro k
    let w : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..L,
      FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - y)) * dirSineL L k x
    have hw_hd : ∀ y : ℝ, HasDerivAt w (∫ x in (0 : ℝ)..L,
        (-fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x (lbar - y)) e2Plane) *
          dirSineL L k x) y := fun y ↦ by
      have h1 := (hasDerivAt_modalSine hL hs u k (lbar - y)).comp y
        ((hasDerivAt_id y).const_sub lbar)
      refine h1.congr_deriv ?_
      rw [mul_neg_one, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun y ↦ (hw_hd y).continuousAt
    have hw_dcont : Continuous (deriv w) := by
      have heq : deriv w = fun y ↦ ∫ x in (0 : ℝ)..L,
          (-fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x (lbar - y)) e2Plane) *
            dirSineL L k x := funext fun y ↦ (hw_hd y).deriv
      rw [heq]
      have hc : Continuous (fun p : ℝ × ℝ ↦
          (-fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
              (pt2 p.2 (lbar - p.1)) e2Plane) * dirSineL L k p.2) :=
        (((c2Ext_fderiv_continuous hs _ u e2Plane).comp
          (((continuous_snd.smul continuous_const).add
            ((continuous_const.sub continuous_fst).smul continuous_const)).congr
              fun p ↦ (pt2_eq_add_smul p.2 (lbar - p.1)).symm)).neg).mul
          ((continuous_dirSineL L k).comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L
    have hcap_fub : ∀ y ∈ Ioo 0 lbar, MeasureTheory.caputoDeriv α 0 w y =
        ∫ x in (0 : ℝ)..L, MeasureTheory.caputoDeriv α 0
          (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y *
            dirSineL L k x := fun y hy ↦ by
      rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      let K : ℝ × ℝ → ℝ := fun z ↦
        ((y - z.1) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
          ((-fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
            (pt2 z.2 (lbar - z.1)) e2Plane) * dirSineL L k z.2)
      have hK_int :
          Integrable K ((volume.restrict (Ioo 0 y)).prod (volume.restrict (Ioo 0 L))) := by
        have hk_int : Integrable (fun t : ℝ ↦ (y - t) ^ (1 - α - 1) / Real.Gamma (1 - α))
            (volume.restrict (Ioo 0 y)) := by
          simpa only [IntegrableOn, smul_eq_mul, mul_one] using
            (riemannLiouvilleIntegrable_iff.mp
              ((continuousOn_const (c := (1 : ℝ))).riemannLiouvilleIntegrable (a := 0) (x := y)
                h1α))
        have hdom : Integrable (fun z : ℝ × ℝ ↦
            ((y - z.1) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
              (c2ExtSobolevConst hs * ‖u‖ * √(2 / L)))
            ((volume.restrict (Ioo 0 y)).prod (volume.restrict (Ioo 0 L))) :=
          hk_int.mul_prod
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        have hK_meas : AEStronglyMeasurable K
            ((volume.restrict (Ioo 0 y)).prod (volume.restrict (Ioo 0 L))) := by
          have h1 : Measurable (fun z : ℝ × ℝ ↦ (y - z.1) ^ (1 - α - 1) / Real.Gamma (1 - α)) :=
            (measurable_const.sub continuous_fst.measurable).pow_const _ |>.div_const _
          have h2 : Continuous (fun z : ℝ × ℝ ↦
              (-fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
                (pt2 z.2 (lbar - z.1)) e2Plane) * dirSineL L k z.2) :=
            (((c2Ext_fderiv_continuous hs _ u e2Plane).comp
              (((continuous_snd.smul continuous_const).add
                ((continuous_const.sub continuous_fst).smul continuous_const)).congr
                  fun z ↦ (pt2_eq_add_smul z.2 (lbar - z.1)).symm)).neg).mul
              ((continuous_dirSineL L k).comp continuous_snd)
          exact (h1.mul h2.measurable).aestronglyMeasurable
        refine hdom.mono' hK_meas ?_
        rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
        refine Eventually.of_forall fun z hz ↦ ?_
        have hker_nn : 0 ≤ (y - z.1) ^ (1 - α - 1) / Real.Gamma (1 - α) :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr hz.1.2).le _)
            (Real.Gamma_pos_of_pos h1α).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn, abs_mul, dirSineL_eq_sin hL,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 := (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 z.2 (lbar - z.1))
          e2Plane e2Plane).2.1
        simp only [norm_e2Plane, mul_one] at h1
        have h2 : √(2 / L) * |Real.sin (((k : ℝ) + 1) * Real.pi / L * z.2)| ≤ √(2 / L) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa only [abs_neg] using h1) h2 (by positivity)
            (mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg _))) hker_nn
      have hswap := MeasureTheory.integral_integral_swap (f := fun t x ↦ K (t, x)) hK_int
      calc ∫ t in Ioo 0 y, ((y - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv w t
          = ∫ t in Ioo 0 y, ∫ x in Ioo 0 L, K (t, x) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [(hw_hd t).deriv, smul_eq_mul, intervalIntegral.integral_of_le hL.le,
              integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        _ = ∫ x in Ioo 0 L, ∫ t in Ioo 0 y, K (t, x) := hswap
        _ = ∫ x in (0 : ℝ)..L, MeasureTheory.caputoDeriv α 0
              (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y *
                dirSineL L k x := by
            rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
            rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_mul_const]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            simp only [K, smul_eq_mul, deriv_c2Ext_revY hs]; ring
    have hsqrt_rev : ∀ᵐ y ∂volume.restrict (Ioo 0 lbar),
        ∫ x in (0 : ℝ)..L,
            (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x (lbar - y)) * dirSineL L k x =
          √(dirEigVal L k) * w y := by
      have hsub_mp : MeasurePreserving (fun y : ℝ ↦ lbar - y)
          (volume.restrict (Ioo 0 lbar)) (volume.restrict (Ioo 0 lbar)) := by
        have hpre : (fun y : ℝ ↦ lbar - y) ⁻¹' Ioo 0 lbar = Ioo 0 lbar := by
          ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;>
            exact ⟨by linarith, by linarith⟩
        have hmp := (Measure.measurePreserving_sub_left volume lbar).restrict_preimage
          (s := Ioo 0 lbar) measurableSet_Ioo
        rwa [hpre] at hmp
      have hbase := integral_slice_sqrtNegLapXCLM_mul_dirSineL hL hl hs u k
        (fun y hy ↦ hlat_pt y (Ioo_subset_Icc_self hy))
      exact hsub_mp.quasiMeasurePreserving.ae hbase
    have hode_ae : (fun y ↦ MeasureTheory.caputoDeriv α 0 w y + √(dirEigVal L k) * w y) =ᵐ[
        volume.restrict (Ioo 0 lbar)] 0 := by
      filter_upwards [hpde_slice, hsqrt_rev, ae_restrict_mem measurableSet_Ioo] with y hy_x hsq hy
      rw [Pi.zero_apply, hcap_fub y hy, ← hsq]
      have h1 : IntegrableOn (fun x ↦ MeasureTheory.caputoDeriv α 0
            (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y *
              dirSineL L k x) (Ioo 0 L) := by
        have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        have h1α : 0 < 1 - α := sub_pos.mpr hα1
        have hG : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
        have hmeas : AEStronglyMeasurable (fun x ↦ MeasureTheory.caputoDeriv α 0
            (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y *
              dirSineL L k x) (volume.restrict (Ioo 0 L)) := by
          let G : ℝ × ℝ → ℝ := fun z ↦
            ((y - z.2) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
              (-fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
                (pt2 z.1 (lbar - z.2)) e2Plane)
          have hG_m : Measurable G :=
            ((measurable_const.sub continuous_snd.measurable).pow_const _ |>.div_const _).mul
              (((c2Ext_fderiv_continuous hs _ u e2Plane).comp
                (((continuous_fst.smul continuous_const).add
                  ((continuous_const.sub continuous_snd).smul continuous_const)).congr
                    fun z ↦ (pt2_eq_add_smul z.1 (lbar - z.2)).symm)).neg).measurable
          have hsm : AEStronglyMeasurable
              (fun x ↦ (∫ t in Ioo 0 y, G (x, t)) * dirSineL L k x)
              (volume.restrict (Ioo 0 L)) :=
            (hG_m.stronglyMeasurable.integral_prod_right (f := fun x t ↦ G (x, t))
              (ν := volume.restrict (Ioo 0 y))).aestronglyMeasurable.mul
                (continuous_dirSineL L k).aestronglyMeasurable
          refine hsm.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          congr 1
          rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          simp only [G, smul_eq_mul, deriv_c2Ext_revY hs]
        refine (integrable_const (c2ExtSobolevConst hs * ‖u‖ * y ^ (1 - α) /
            Real.Gamma (1 - α + 1) * √(2 / L))).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, dirSineL_eq_sin hL, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), caputoDeriv_def]
        have hbd := norm_riemannLiouvilleIntegral_le (E := ℝ) (a := 0) (x := y)
          (f := deriv fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t)))
          (M := c2ExtSobolevConst hs * ‖u‖) h1α hy.1.le (fun t _ ↦ by
            rw [deriv_c2Ext_revY hs, norm_neg, Real.norm_eq_abs]
            simpa only [norm_e2Plane, mul_one] using
              (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 x (lbar - t)) e2Plane e2Plane).2.1)
        rw [sub_zero, Real.norm_eq_abs] at hbd
        have h2 : √(2 / L) * |Real.sin (((k : ℝ) + 1) * Real.pi / L * x)| ≤ √(2 / L) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
        have hbd_nn : 0 ≤ c2ExtSobolevConst hs * ‖u‖ * y ^ (1 - α) /
            Real.Gamma (1 - α + 1) := by
          have := c2ExtSobolevConst_pos hs
          have := hy.1.le
          positivity
        exact mul_le_mul hbd h2 (by positivity) hbd_nn
      have h2 : IntegrableOn (fun x ↦
          (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x (lbar - y)) * dirSineL L k x)
          (Ioo 0 L) := by
        refine h1.neg.congr ?_
        filter_upwards [hy_x] with x hx
        rw [Pi.neg_apply, ← neg_mul, eq_neg_of_add_eq_zero_right hx]
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_add h1 h2]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hy_x] with x hx
      rw [Pi.zero_apply, ← add_mul, hx, zero_mul]
    have hode_cont : ContinuousOn
        (fun y ↦ MeasureTheory.caputoDeriv α 0 w y + √(dirEigVal L k) * w y) (Icc 0 lbar) := by
      have hcap_c : ContinuousOn (MeasureTheory.caputoDeriv α 0 w) (Icc 0 lbar) := by
        have : MeasureTheory.caputoDeriv α 0 w =
            riemannLiouvilleIntegral (1 - α) 0 (deriv w) := funext fun y ↦ caputoDeriv_def _ _ _ _
        rw [this]
        exact continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1) hl.le hw_dcont.continuousOn
      exact hcap_c.add (continuousOn_const.mul hw_cont.continuousOn)
    have hode_Icc := eqOn_Icc_zero_of_ae_eq_Ioo hl hode_cont hode_ae
    have hterm : w lbar = 0 := by
      dsimp only [w]
      rw [sub_self, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hinit_pt x (Ioo_subset_Icc_self hx), zero_mul]
    exact eqOn_zero_of_caputoDeriv_add_mul_eq_zero_of_terminal hα0 hα1
      (Real.sqrt_pos.mpr (dirEigVal_pos hL k)) hl.le hw_cont.continuousOn
      (fun y _ ↦ (hw_hd y).differentiableAt) hw_dcont.continuousOn
      (fun y hy ↦ hode_Icc y (Ioc_subset_Icc_self hy)) hterm
  refine holdAllSobolev_eq_zero_of_modal_zero hL fun y hy k ↦ ?_
  have hly : lbar - y ∈ Icc 0 lbar := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [sub_sub_cancel] using hmode_zero k (lbar - y) hly

/-- Homogeneous first-order Cauchy uniqueness on `HoldAllSobolev`: if `u` satisfies
homogeneous Dirichlet lateral boundary, `u(·, 0) = 0`, and `∂_y u + √(-Δ_x) u = 0`, then
`u = 0`. -/
theorem holdAllSobolev_eq_zero_of_derivAdd_eq_zero {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0)
    (hαL : α_L ≠ 0) (u : HoldAllSobolev L lbar s)
    (hlat : lateralRobinCLM hl hs α₀ 0 α_L 0 u = 0)
    (hinit : horizTraceValCLM hL hs 0 u = 0)
    (hpde : derivYCLM hL hl hs u + sqrtNegLapXCLM hL hl hs u = 0) :
    u = 0 := by
  have ⟨hlat_pt, hinit_pt⟩ := c2Ext_lateral_and_init_zero hL hl hs hα₀ hαL hlat hinit
  have hpde_ae : ∀ᵐ p ∂volume.restrict (stripRect L 0 lbar),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) p e2Plane +
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) p = 0 := by
    have h0 : ((derivYCLM hL hl hs u + sqrtNegLapXCLM hL hl hs u :
        HoldAllL2 L lbar) : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L 0 lbar)] 0 := by
      rw [hpde]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [h0, Lp.coeFn_add (derivYCLM hL hl hs u) (sqrtNegLapXCLM hL hl hs u),
      derivYCLM_ae_eq hL hl hs u] with p hzero hadd hdy
    have : ((derivYCLM hL hl hs u : Plane2 → ℝ) p +
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) p) = 0 := by
      simpa only [Pi.add_apply, Pi.zero_apply] using hadd.symm.trans hzero
    rw [hdy] at this; exact this
  have hmp_prod := measurePreserving_plane2ToProd_stripRect L 0 lbar
  have hpde_slice : ∀ᵐ y ∂volume.restrict (Ioo 0 lbar), ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x y) e2Plane +
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x y) = 0 := by
    have hprod_ae := hmp_prod.symm.quasiMeasurePreserving.ae_eq_comp hpde_ae
    have hprod_ae' : ∀ᵐ z ∂(volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 lbar)),
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 z.1 z.2) e2Plane +
          (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 z.1 z.2) = 0 := by
      filter_upwards [hprod_ae] with z hz
      simpa only [Function.comp_def, plane2ToProd_symm_apply, Pi.zero_apply] using hz
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo 0 lbar))
        (ν := volume.restrict (Ioo 0 L))).quasiMeasurePreserving.ae hprod_ae')
  refine holdAllSobolev_eq_zero_of_modal_zero hL fun y hy k ↦ ?_
  let v : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..L,
    FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x τ) * dirSineL L k x
  have hv_hd := hasDerivAt_modalSine hL hs u k
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun τ ↦ (hv_hd τ).continuousAt
  have hv_dcont : Continuous (deriv v) := by
    have heq : deriv v = fun τ ↦ ∫ x in (0 : ℝ)..L,
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x τ) e2Plane *
          dirSineL L k x := funext fun τ ↦ (hv_hd τ).deriv
    rw [heq]
    have hc : Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 p.2 p.1) e2Plane *
          dirSineL L k p.2) :=
      ((c2Ext_fderiv_continuous hs _ u e2Plane).comp
        (((continuous_snd.smul continuous_const).add
          (continuous_fst.smul continuous_const)).congr
            fun p ↦ (pt2_eq_add_smul p.2 p.1).symm)).mul
        ((continuous_dirSineL L k).comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L
  have hode_ae :
      (fun τ ↦ deriv v τ + √(dirEigVal L k) * v τ) =ᵐ[volume.restrict (Ioo 0 lbar)] 0 := by
    filter_upwards [hpde_slice, integral_slice_sqrtNegLapXCLM_mul_dirSineL hL hl hs u k
      (fun τ hτ ↦ hlat_pt τ (Ioo_subset_Icc_self hτ))] with τ hτ_x hsq
    rw [Pi.zero_apply, (hv_hd τ).deriv, ← hsq]
    have h1 : IntegrableOn (fun x ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x τ) e2Plane *
          dirSineL L k x) (Ioo 0 L) :=
      (((c2Ext_fderiv_continuous hs _ u e2Plane).comp (continuous_pt2_left τ)).mul
        (continuous_dirSineL L k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun x ↦
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x τ) * dirSineL L k x) (Ioo 0 L) :=
      h1.neg.congr (by
        filter_upwards [hτ_x] with x hx
        rw [Pi.neg_apply, ← neg_mul, eq_neg_of_add_eq_zero_right hx])
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_add h1 h2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hτ_x] with x hx
    rw [Pi.zero_apply, ← add_mul, hx, zero_mul]
  have hode_cont : Continuous (fun τ ↦ deriv v τ + √(dirEigVal L k) * v τ) :=
    hv_dcont.add (continuous_const.mul hv_cont)
  have hode_Icc := eqOn_Icc_zero_of_ae_eq_Ioo hl hode_cont.continuousOn hode_ae
  have hv0 : v 0 = 0 := by
    dsimp only [v]
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hinit_pt x (Ioo_subset_Icc_self hx), zero_mul]
  exact eqOn_zero_of_deriv_add_mul_eq_zero_of_init hv_cont.continuousOn
    (fun τ _ ↦ (hv_hd τ).differentiableAt) (fun τ hτ ↦ hode_Icc τ (Ioc_subset_Icc_self hτ))
    hv0 y (Ioo_subset_Icc_self hy)

end Papers.arxiv_2309_13617
