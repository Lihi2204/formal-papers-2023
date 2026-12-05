module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09719.StepDecoupling

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# FedLALR Stochastic Expectations and Conditional Second-Moment Bound (Lemma 2)

Formalizes trajectory Bochner integrability, stochastic drift and variation expectations, the
sharpened cumulative squared-norm bound on step-size-increment stochastic gradients, and Lemma 2
(`6-Appendix.tex:528-586`) of Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong
Sun, and Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup
for Non-IID Data"* (`arXiv:2309.09719v1`), under standard Lean axioms.

## Main declarations

- **Integrability and stochastic drift/variation expectations**:
  `integrable_globalObj_flatZ`, `integrable_globalObj_roundState_x`,
  `integrable_norm_sq_globalGrad_flatXBar`, `integrable_norm_sq_flatZ_sub_flatXBar`,
  `expected_norm_sq_flatZ_sub_flatXBar_le`, `integrable_avg_norm_sq_flatXBar_sub_flatX`,
  `expected_avg_norm_sq_flatXBar_sub_flatX_le`,
  `expected_avg_norm_sq_flatXBar_sub_flatX_le_of_mono`,
  `expected_avg_norm_sq_flatXBar_sub_flatX_restartZero_le`,
  `expected_sum_Icc_pred_norm_l1_flatVHat_sub_bar_le`,
  `expected_sum_Icc_norm_l1_flatVHat_diff_le`,
  `expected_sum_Icc_pred_norm_sq_flatVHat_sub_bar_le`,
  `expected_sum_sum_norm_sq_flatVHat_diff_le`,
  `expected_sum_norm_l1_flatMomentumDiff_le`, `expected_sum_norm_sq_flatMomentumDiff_le`.
- **Sharpened step-size-increment gradient variation**:
  `expected_sum_norm_sq_avg_hadamard_flatG_flatTheta_sub_le`.
- **Lemma 2 (`6-Appendix.tex:528-586`)**:
  `expected_norm_sq_avg_hadamard_flatG_flatTheta_prev_le`,
  `expected_norm_sq_avg_hadamard_flatG_flatTheta_le_with_diff`,
  `expected_norm_sq_avg_hadamard_flatG_flatTheta_le`.

## Source correspondence

- `6-Appendix.tex:305-374`, `6-Appendix-3.tex:83-125`: Stochastic expectation wrappers for
  Lemmas 19–20, 24–27, 29–31, and Appendix 3 Lemmas 33–38.
- `6-Appendix.tex:528-586`: Lemma 2 (`expected_norm_sq_avg_hadamard_flatG_flatTheta_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_09719

open MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Trajectory Integrability and Stochastic Drift/Variation Expectations -/

section StochasticExpectations
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf σ : ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem bdRealized
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf) (ω : Ω) :
    IsBoundedTrajectoryGrad
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) G_inf :=
  isBoundedTrajectoryGrad_realizedGrad (mom := mom) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound (ξ ω)

private theorem integrable_of_meas_bound {H : Ω → ℝ} (hH : Measurable H) (B : ℝ)
    (hB : ∀ ω, |H ω| ≤ B) : Integrable H P :=
  Integrable.of_bound hH.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hB ω)

private theorem abs_globalObj_le_of_norm_sub_le (hN : 0 < N)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    {x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hxR : ‖x - x0‖ ≤ R) :
    |globalObj f x| ≤ |globalObj f x0| + ‖∇ (globalObj f) x0‖ * R + L / 2 * R ^ 2 := by
  have hglob := hasLipschitzGrad_globalObj hN hsmooth
  have hsand := hglob.abs_sub_sub_inner_le x0 x
  have h1 : |globalObj f x| ≤ |globalObj f x0| + |globalObj f x - globalObj f x0| := by
    simpa [sub_add_cancel] using abs_add_le (globalObj f x0) (globalObj f x - globalObj f x0)
  have h2 : |globalObj f x - globalObj f x0| ≤
      |⟪∇ (globalObj f) x0, x - x0⟫| + L / 2 * ‖x - x0‖ ^ 2 := by
    have htri := abs_sub_abs_le_abs_sub
      (globalObj f x - globalObj f x0) (⟪∇ (globalObj f) x0, x - x0⟫)
    linarith
  have h3 : |⟪∇ (globalObj f) x0, x - x0⟫| ≤ ‖∇ (globalObj f) x0‖ * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg _))
  have h4 : L / 2 * ‖x - x0‖ ^ 2 ≤ L / 2 * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxR 2) (by linarith [hglob.nonneg])
  linarith

private theorem measurable_toLp_one_sub {E_dom : Type*} [MeasurableSpace E_dom]
    {u v : E_dom → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω ↦ ‖WithLp.toLp 1 (u ω - v ω).ofLp‖ := by
  rw [show (fun ω ↦ ‖WithLp.toLp 1 (u ω - v ω).ofLp‖) = fun ω ↦ ∑ j : Fin d, |u ω j - v ω j|
    from funext fun ω ↦ by rw [norm_toLp_one_eq_sum]; rfl]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (((EuclideanSpace.proj j).continuous.measurable.comp hu).sub
      ((EuclideanSpace.proj j).continuous.measurable.comp hv)).norm

/-- Bochner integrability of `globalObj f (flatZ ... r)` on `P`. -/
theorem integrable_globalObj_flatZ
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ globalObj f (flatZ mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)) P :=
  integrable_of_meas_bound ((hasLipschitzGrad_globalObj hN hsmooth).continuous.measurable.comp
    (measurable_flatZ_all hN hK hg_meas hξ_meas r)) _ fun ω ↦
    abs_globalObj_le_of_norm_sub_le hN hsmooth
      (norm_flatZ_sub_x0_le hN hK hβ₁0 hβ₁1 hε hG (bdRealized (mom := mom) (sync := sync)
        (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r)

/-- Bochner integrability of `globalObj f ((roundState ... t).x)` on `P`. -/
theorem integrable_globalObj_roundState_x
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (t : ℕ) :
    Integrable (fun ω ↦ globalObj f ((roundState mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t).x)) P :=
  integrable_of_meas_bound ((hasLipschitzGrad_globalObj hN hsmooth).continuous.measurable.comp
    ((factorsThroughSamples_roundState_x hg_meas ξ t).measurable hξ_meas)) _ fun ω ↦
    abs_globalObj_le_of_norm_sub_le hN hsmooth
      (norm_roundState_x_sub_x0_le hN hK hβ₁0 hβ₁1 hε hG (bdRealized (mom := mom) (sync := sync)
        (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) t)

/-- Bochner integrability of `‖∇ (globalObj f) (flatXBar ... r)‖ ^ 2` on `P`. -/
theorem integrable_norm_sq_globalGrad_flatXBar
    (hN : 0 < N) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2) P :=
  integrable_of_meas_bound (((hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable.comp
    (measurable_flatXBar_all hg_meas hξ_meas r)).norm.pow_const 2) ((d : ℝ) * G_inf ^ 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp
      (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))

/-- Bochner integrability of `‖flatZ ... r - flatXBar ... r‖ ^ 2` on `P`. -/
theorem integrable_norm_sq_flatZ_sub_flatXBar
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖flatZ mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
      flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) P :=
  integrable_of_meas_bound (((measurable_flatZ_all hN hK hg_meas hξ_meas r).sub
    (measurable_flatXBar_all hg_meas hξ_meas r)).norm.pow_const 2)
    ((α * β₁ / (1 - β₁)) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_flatZ_sub_flatXBar_le hN hK hβ₁0 hβ₁1 hε hG (bdRealized (mom := mom)
      (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r

/-- Stochastic expectation of extrapolation lag `‖Z_r - X̄_r‖ ^ 2`. -/
theorem expected_norm_sq_flatZ_sub_flatXBar_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    (∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
      flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) ≤
      (α * β₁ / (1 - β₁)) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 :=
  (integral_mono
    (integrable_norm_sq_flatZ_sub_flatXBar hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r)
    (integrable_const _) fun ω ↦ norm_sq_flatZ_sub_flatXBar_le hN hK hβ₁0 hβ₁1 hε hG
      (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (K := K) hbound ω) r).trans_eq (by simp)

/-- Bochner integrability of `(1 / N) * ∑ i, ‖flatXBar ... r - flatX ... r i‖ ^ 2` on `P`. -/
theorem integrable_avg_norm_sq_flatXBar_sub_flatX
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine integrable_of_meas_bound ((Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_flatXBar_all hg_meas hξ_meas r).sub
      (measurable_flatX_all hg_meas hξ_meas r i)).norm.pow_const 2).const_mul (1 / (N : ℝ)))
    ((2 * (r : ℝ) * |α| * Real.sqrt d * G_inf / ε) ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hcl : ∀ i : Fin N,
      ‖flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2 ≤
      (2 * (r : ℝ) * |α| * Real.sqrt d * G_inf / ε) ^ 2 := fun i ↦ by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (flatXBar mom sync x0 α β₁ β₂ ε K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)
      x0 (flatX mom sync x0 α β₁ β₂ ε K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
    rw [norm_sub_rev x0 (flatX mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)] at htri
    have h1 := norm_flatXBar_sub_x0_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hN hK hβ₁0 hβ₁1 hε hG (bdRealized (mom := mom)
        (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
        hbound ω) r
    have h2 := norm_flatX_sub_x0_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hN hK hβ₁0 hβ₁1 hε hG (bdRealized (mom := mom)
        (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
        hbound ω) r i
    have hsum : ‖flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ≤
        2 * (r : ℝ) * |α| * Real.sqrt d * G_inf / ε := by
      linarith [show 2 * (r : ℝ) * |α| * Real.sqrt d * G_inf / ε =
        (r : ℝ) * |α| * Real.sqrt d * G_inf / ε + (r : ℝ) * |α| * Real.sqrt d * G_inf / ε by ring]
    exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans_eq (by
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg d)])
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hcl i).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    (by positivity)).trans_eq (by field_simp [hNpos.ne'])

/-- Stochastic expectation of client drift for general momentum. -/
theorem expected_avg_norm_sq_flatXBar_sub_flatX_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2 ∂P) ≤
      2 * α ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        8 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 :=
  (integral_mono
    (integrable_avg_norm_sq_flatXBar_sub_flatX hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r)
    (integrable_const _) fun ω ↦ avg_norm_sq_flatXBar_sub_flatX_le hN hK hβ₁0 hβ₁1 hε hG
      (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (K := K) hbound ω) hK_max hr1 hr2).trans_eq (by simp)

/-- Stochastic expectation of client drift under `Monotone K` with `K (T - 1)`. -/
theorem expected_avg_norm_sq_flatXBar_sub_flatX_le_of_mono
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hmono : Monotone K) {T r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2 ∂P) ≤
      2 * α ^ 2 * (K (T - 1) : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        8 * α ^ 2 * (K (T - 1) : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 :=
  expected_avg_norm_sq_flatXBar_sub_flatX_le hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas
    (fun t ht ↦ hmono (by omega)) hr1 hr2

/-- Stochastic expectation of client drift for momentum restart (`mom = .restartZero`). -/
theorem expected_avg_norm_sq_flatXBar_sub_flatX_restartZero_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar .restartZero sync x0 α β₁ β₂ ε K
          (realizedGrad .restartZero sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatX .restartZero sync x0 α β₁ β₂ ε K
          (realizedGrad .restartZero sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2 ∂P) ≤
      8 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 :=
  (integral_mono
    (integrable_avg_norm_sq_flatXBar_sub_flatX hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r)
    (integrable_const _) fun ω ↦ avg_norm_sq_flatXBar_sub_flatX_restartZero_le hN hK hβ₁0 hβ₁1
      hε hG (bdRealized (mom := .restartZero) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (ε := ε) (K := K) hbound ω) hK_max hr1 hr2).trans_eq (by simp)

private theorem integrable_sum_of_meas_bound {H : Fin N → Ω → ℝ}
    (hH : ∀ i, Measurable (H i)) (B : ℝ) (hB : ∀ ω i, |H i ω| ≤ B) :
    Integrable (fun ω ↦ ∑ i : Fin N, H i ω) P :=
  integrable_of_meas_bound (Finset.measurable_sum Finset.univ fun i _ ↦ hH i) ((N : ℝ) * B)
    fun ω ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hB ω i).trans_eq (by simp))

private theorem integrable_Icc_sum {M : ℕ} {H : ℕ → Ω → ℝ} (hH : ∀ r, Integrable (H r) P) :
    Integrable (fun ω ↦ ∑ r ∈ Finset.Icc 1 M, H r ω) P := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp [Finset.mem_Icc]; omega
    simp_rw [hset, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
    exact (hH (m + 1)).add ih

private theorem abs_inner_le_inf_mul_l1 (u v : EuclideanSpace ℝ (Fin d))
    {U : ℝ} (hu : ∀ j, |u j| ≤ U) :
    |⟪u, v⟫| ≤ U * ‖WithLp.toLp 1 v.ofLp‖ := by
  rw [PiLp.inner_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq
    (by rw [← Finset.mul_sum, norm_toLp_one_eq_sum])
  exact (by simp only [RCLike.inner_apply, conj_trivial, abs_mul]; ring :
    |⟪u.ofLp j, v.ofLp j⟫| = |u.ofLp j| * |v.ofLp j|).trans_le
    (mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _))

private theorem abs_inner_hadamard_le_inf_mul_l1 (u v w : EuclideanSpace ℝ (Fin d))
    {U V : ℝ} (hU : 0 ≤ U) (hu : ∀ j, |u j| ≤ U) (hv : ∀ j, |v j| ≤ V) :
    |⟪u, hadamard v w⟫| ≤ U * V * ‖WithLp.toLp 1 w.ofLp‖ := by
  rw [PiLp.inner_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq
    (by rw [← Finset.mul_sum, norm_toLp_one_eq_sum])
  exact (by simp only [RCLike.inner_apply, conj_trivial, hadamard_apply, abs_mul]; ring :
    |⟪u.ofLp j, (hadamard v w).ofLp j⟫| = (|u.ofLp j| * |v.ofLp j|) * |w.ofLp j|).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul (hu j) (hv j) (abs_nonneg _) hU) (abs_nonneg _))

private theorem norm_l1_flatMomentumDiff_le_bound
    (hN : 0 < N) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hg : IsBoundedTrajectoryGrad g G_inf)
    (r : ℕ) :
    ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K g r).ofLp‖ ≤
      |α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_toLp_one_eq_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ |α * β₁ / (1 - β₁)| * (2 * G_inf / ε))
    fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  simp only [flatMomentumDiff_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, PiLp.sub_apply,
    hadamard_apply, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦ 2 * G_inf / ε)
      fun i _ ↦ ?_)) (by positivity)) (abs_nonneg _)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne'])
  change |flatM mom sync x0 α β₁ β₂ ε K g (r - 1) i j *
      flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i j -
    localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i j *
      flatTheta mom sync x0 α β₁ β₂ ε K g r i j| ≤ 2 * G_inf / ε
  have h1 := abs_flatM_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
    (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg (r - 1) i j
  have h2 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := g) hN hε (r - 1) i j
  have h3 := abs_localM_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
    (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg (adapRound K r) (adapLocalStep K r - 1) i j
  have h4 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := g) hN hε r i j
  have ha := abs_sub
    (flatM mom sync x0 α β₁ β₂ ε K g (r - 1) i j * flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i j)
    (localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i j *
      flatTheta mom sync x0 α β₁ β₂ ε K g r i j)
  rw [abs_mul, abs_mul, abs_of_nonneg h2.1, abs_of_nonneg h4.1] at ha
  linarith [mul_le_mul h1 h2.2 h2.1 hG, mul_le_mul h3 h4.2 h4.1 hG,
    show G_inf * (1 / ε) + G_inf * (1 / ε) = 2 * G_inf / ε by ring]

private theorem integrable_sum_client_l1_vHat_range
    {u v : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, Measurable fun ω ↦ u ω i) (hv : ∀ i, Measurable fun ω ↦ v ω i)
    (hu_bd : ∀ ω i j, ε ^ 2 ≤ u ω i j ∧ u ω i j ≤ G_inf ^ 2)
    (hv_bd : ∀ ω i j, ε ^ 2 ≤ v ω i j ∧ v ω i j ≤ G_inf ^ 2) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖WithLp.toLp 1 (u ω i - v ω i).ofLp‖) P :=
  integrable_sum_of_meas_bound (fun i ↦ measurable_toLp_one_sub (hu i) (hv i))
    ((d : ℝ) * (G_inf ^ 2 - ε ^ 2)) fun ω i ↦ by
      rw [abs_of_nonneg (norm_nonneg _), norm_toLp_one_eq_sum]
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hb1 := hu_bd ω i j; have hb2 := hv_bd ω i j
      rw [PiLp.sub_apply, abs_le]; constructor <;> linarith

private theorem integrable_sum_client_sq_vHat_range
    {u v : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, Measurable fun ω ↦ u ω i) (hv : ∀ i, Measurable fun ω ↦ v ω i)
    (hu_bd : ∀ ω i j, ε ^ 2 ≤ u ω i j ∧ u ω i j ≤ G_inf ^ 2)
    (hv_bd : ∀ ω i j, ε ^ 2 ≤ v ω i j ∧ v ω i j ≤ G_inf ^ 2) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖u ω i - v ω i‖ ^ 2) P :=
  integrable_sum_of_meas_bound (fun i ↦ ((hu i).sub (hv i)).norm.pow_const 2)
    ((d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2) fun ω i ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; refine norm_sq_le_card_mul_sq fun j ↦ ?_
      have hb1 := hu_bd ω i j; have hb2 := hv_bd ω i j
      rw [PiLp.sub_apply, abs_le]; constructor <;> linarith

private theorem integrable_sum_client_l1_flatVHat_diff
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r₁ r₂ : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i -
        flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i).ofLp‖) P :=
  integrable_sum_client_l1_vHat_range (measurable_flatVHat_all hK hg_meas hξ_meas r₁)
    (measurable_flatVHat_all hK hg_meas hξ_meas r₂)
    (fun ω i j ↦ flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r₁ i j)
    (fun ω i j ↦ flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r₂ i j)

private theorem integrable_sum_client_l1_flatVHat_sub_bar
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r₁ r₂ : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂).ofLp‖) P :=
  integrable_sum_client_l1_vHat_range (measurable_flatVHat_all hK hg_meas hξ_meas r₁)
    (fun _ ↦ measurable_flatVHatBar_all hK hg_meas hξ_meas r₂)
    (fun ω i j ↦ flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r₁ i j)
    (fun ω _ j ↦ flatVHatBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r₂ j)

private theorem integrable_sum_client_sq_flatVHat_diff
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r₁ r₂ : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i -
        flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i‖ ^ 2) P :=
  integrable_sum_client_sq_vHat_range (measurable_flatVHat_all hK hg_meas hξ_meas r₁)
    (measurable_flatVHat_all hK hg_meas hξ_meas r₂)
    (fun ω i j ↦ flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r₁ i j)
    (fun ω i j ↦ flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r₂ i j)

private theorem integrable_sum_client_sq_flatVHat_sub_bar
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) P :=
  integrable_sum_client_sq_vHat_range (measurable_flatVHat_all hK hg_meas hξ_meas r)
    (fun _ ↦ measurable_flatVHatBar_all hK hg_meas hξ_meas r)
    (fun ω i j ↦ flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r i j)
    (fun ω _ j ↦ flatVHatBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r j)

private theorem integrable_norm_l1_flatMomentumDiff
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖) P := by
  have hzero : Measurable (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))) := measurable_const
  have hm : Measurable (fun ω ↦ ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖) := by
    have h1 := measurable_toLp_one_sub (E_dom := Ω)
      (measurable_flatMomentumDiff_all (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) hK hg_meas hξ_meas r) hzero
    simpa only [sub_zero] using h1
  exact integrable_of_meas_bound hm (|α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε)) fun ω ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact norm_l1_flatMomentumDiff_le_bound hN hβ₁0 hβ₁1 hε hG (bdRealized (mom := mom)
      (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r

private theorem integrable_norm_sq_flatMomentumDiff
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) P :=
  integrable_of_meas_bound ((measurable_flatMomentumDiff_all (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) hK hg_meas hξ_meas r).norm.pow_const 2)
    ((|α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε)) ^ 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (norm_sq_le_norm_toLp_one_sq _).trans (pow_le_pow_left₀ (norm_nonneg _)
      (norm_l1_flatMomentumDiff_le_bound hN hβ₁0 hβ₁1 hε hG (bdRealized (mom := mom) (sync := sync)
        (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r) 2)

private theorem integrable_norm_sq_avg_hadamard_flatG_flatTheta_sub
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm : Measurable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2) :=
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_hadamard.comp ((measurable_flatG_all hg_meas hξ_meas r i).prodMk
        ((measurable_flatTheta_all hK hg_meas hξ_meas r i).sub
          (measurable_flatTheta_all hK hg_meas hξ_meas (r - 1) i)))).const_smul
      (1 / (N : ℝ))).norm.pow_const 2)
  refine integrable_of_meas_bound hm ((d : ℝ) * (2 * G_inf / ε) ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ ↦ (d : ℝ) * (2 * G_inf / ε) ^ 2) fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_)
    (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']))
  rw [hadamard_apply, PiLp.sub_apply, abs_mul]
  have hg1 : |flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i j| ≤ G_inf :=
    (abs_apply_le_norm_ofLp _ j).trans (norm_ofLp_flatG_le hG (bdRealized (mom := mom)
      (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r i)
  have ht1 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) hN hε r i j
  have ht2 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
    hN hε (r - 1) i j
  have hdt : |flatTheta mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i j -
    flatTheta mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i j| ≤ 2 / ε := by
    have h2e : 1 / ε + 1 / ε = 2 / ε := by ring
    rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2, h2e]
  exact (mul_le_mul hg1 hdt (abs_nonneg _) hG).trans_eq (by ring)

/-- Stochastic expectation of shifted cumulative `L¹` dispersion of `flatVHat - flatVHatBar`. -/
theorem expected_sum_Icc_pred_norm_l1_flatVHat_sub_bar_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max) :
    (∫ ω, (∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)).ofLp‖) ∂P) ≤
      2 * ((N : ℝ) - 1) * (K_max : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) :=
  (integral_mono
    (integrable_Icc_sum fun _ ↦
      integrable_sum_client_l1_flatVHat_sub_bar hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas _ _)
    (integrable_const _) fun ω ↦ sum_Icc_pred_norm_l1_flatVHat_sub_bar_le hN hK hβ₂0 hβ₂1
      hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (K := K) hbound ω) hK_max).trans_eq (by simp)

/-- Stochastic expectation of cumulative `L¹` step-to-step variation of `flatVHat`. -/
theorem expected_sum_Icc_norm_l1_flatVHat_diff_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (T : ℕ) :
    (∫ ω, (∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
        flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i).ofLp‖) ∂P) ≤
      (3 * (N : ℝ) - 2) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) :=
  (integral_mono
    (integrable_Icc_sum fun _ ↦
      integrable_sum_client_l1_flatVHat_diff hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas _ _)
    (integrable_const _) fun ω ↦ sum_Icc_norm_l1_flatVHat_diff_le hN hK hβ₂0 hβ₂1 hε hεG
      (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (K := K) hbound ω) T).trans_eq (by simp)

/-- Stochastic expectation of shifted cumulative squared `L²` dispersion of `flatVHat`. -/
theorem expected_sum_Icc_pred_norm_sq_flatVHat_sub_bar_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max) :
    (∫ ω, (∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) ∂P) ≤
      4 * (K_max : ℝ) * ((N : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 :=
  (integral_mono
    (integrable_Icc_sum fun _ ↦
      integrable_sum_client_sq_flatVHat_sub_bar hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas _)
    (integrable_const _) fun ω ↦ sum_Icc_pred_norm_sq_flatVHat_sub_bar_le hN hK hβ₂0 hβ₂1
      hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (K := K) hbound ω) hK_max).trans_eq (by simp)

/-- Stochastic expectation of cumulative squared `L²` variation of `flatVHat`. -/
theorem expected_sum_sum_norm_sq_flatVHat_diff_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (T : ℕ) :
    (∫ ω, (∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
        flatVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i‖ ^ 2) ∂P) ≤
      2 * (N : ℝ) * (2 * (N : ℝ) - 1) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 :=
  (integral_mono
    (integrable_Icc_sum fun _ ↦
      integrable_sum_client_sq_flatVHat_diff hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas _ _)
    (integrable_const _) fun ω ↦ sum_sum_norm_sq_flatVHat_diff_le hN hK hβ₂0 hβ₂1 hε hεG
      (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (K := K) hbound ω) T).trans_eq (by simp)

/-- Stochastic expectation of cumulative `L¹` momentum-difference norm for `mom = .syncAverage`. -/
theorem expected_sum_norm_l1_flatMomentumDiff_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (T : ℕ) :
    (∫ ω, (∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖WithLp.toLp 1 (flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K
        (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖) ∂P) ≤
      |α * β₁ / (1 - β₁)| * (G_inf / (2 * ε ^ 3)) *
        (((3 * (N : ℝ) - 2) / (N : ℝ)) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2)) :=
  (integral_mono
    (integrable_Icc_sum fun r ↦ integrable_norm_l1_flatMomentumDiff
      hN hK hβ₁0 hβ₁1 hε (hε.le.trans hεG) hg_meas hbound hξ_meas r)
    (integrable_const _) fun ω ↦ sum_norm_l1_flatMomentumDiff_le hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hεG (bdRealized (mom := .syncAverage) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (ε := ε) (K := K) hbound ω) T).trans_eq (by simp [mul_assoc])

/-- Stochastic expectation of cumulative squared `L²` momentum-difference norm for
`mom = .syncAverage`. -/
theorem expected_sum_norm_sq_flatMomentumDiff_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (T : ℕ) :
    (∫ ω, (∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K
        (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) ∂P) ≤
      (α * β₁ / (1 - β₁)) ^ 2 * (G_inf ^ 2 / (4 * ε ^ 6)) *
        ((20 / 11 : ℝ) * (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2) :=
  (integral_mono
    (integrable_Icc_sum fun r ↦ integrable_norm_sq_flatMomentumDiff
      hN hK hβ₁0 hβ₁1 hε (hε.le.trans hεG) hg_meas hbound hξ_meas r)
    (integrable_const _) fun ω ↦ sum_norm_sq_flatMomentumDiff_le hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hεG (bdRealized (mom := .syncAverage) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (ε := ε) (K := K) hbound ω) T).trans_eq (by simp [mul_assoc])

/-- Stochastic expectation of the sharpened cumulative squared-norm bound on
`(1 / N) • ∑ i, hadamard (flatG r i) (flatTheta r i - flatTheta (r - 1) i)`. -/
theorem expected_sum_norm_sq_avg_hadamard_flatG_flatTheta_sub_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (T : ℕ) :
    (∫ ω, (∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
            flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2) ∂P) ≤
      (G_inf ^ 2 / (2 * ε ^ 6)) * (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 :=
  (integral_mono
    (integrable_Icc_sum fun r ↦ integrable_norm_sq_avg_hadamard_flatG_flatTheta_sub
      hN hK hε (hε.le.trans hεG) hg_meas hbound hξ_meas r)
    (integrable_const _) fun ω ↦ sum_norm_sq_avg_hadamard_flatG_flatTheta_sub_le
      hN hK hβ₂0 hβ₂1 hε hεG (bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) T).trans_eq (by simp)

/-! ### 2. Lemma 2: Conditional Second Moment of Preconditioned Stochastic Gradients -/

private theorem inner_hadamard_eq (u v w : EuclideanSpace ℝ (Fin d)) :
    ⟪u, hadamard v w⟫ = ⟪hadamard u w, v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamard_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem hadamard_vecSqrt_sq {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ j, 0 ≤ v j)
    (u : EuclideanSpace ℝ (Fin d)) :
    hadamard (hadamard u (vecSqrt v)) (vecSqrt v) = hadamard u v := by
  ext j; simp only [hadamard_apply, vecSqrt_apply, mul_assoc, Real.mul_self_sqrt (hv j)]

private theorem inner_hadamard_vecSqrt_eq {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ j, 0 ≤ v j)
    (u w : EuclideanSpace ℝ (Fin d)) :
    ⟪u, hadamard w v⟫ = ⟪hadamard u (vecSqrt v), hadamard w (vecSqrt v)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamard_apply, vecSqrt_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc w j * v j * u j = w j * (Real.sqrt (v j) * Real.sqrt (v j)) * u j := by
        rw [Real.mul_self_sqrt (hv j)]
    _ = w j * Real.sqrt (v j) * (u j * Real.sqrt (v j)) := by ring

private theorem norm_hadamard_sq_le_of_left_abs_le (x y : EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ j : Fin d, |x j| ≤ B) : ‖hadamard x y‖ ^ 2 ≤ B ^ 2 * ‖y‖ ^ 2 := by
  rw [show hadamard x y = hadamard y x by ext j; simp [hadamard_apply, mul_comm]]
  exact norm_hadamard_sq_le_of_abs_le y x hB hx

private theorem integral_hadamard_sub_eq_zero {G_inf : ℝ} (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (i : Fin N) (x w : EuclideanSpace ℝ (Fin d)) :
    (∫ s, hadamard (gradSample i x s - ∇ (f i) x) w ∂(D i)) = 0 := by
  have hgm : Measurable (gradSample i x) :=
    (hg_meas i).comp (measurable_const.prodMk measurable_id)
  have hint_g : Integrable (gradSample i x) (D i) :=
    integrable_of_measurable_of_norm_ofLp_le hG hgm (hbound i x)
  have hint_h : Integrable (fun s ↦ hadamard (gradSample i x s - ∇ (f i) x) w) (D i) :=
    integrable_of_measurable_of_norm_ofLp_le (G_inf := 2 * G_inf * ‖w.ofLp‖)
      (mul_nonneg (by linarith) (norm_nonneg w.ofLp))
      (measurable_hadamard.comp ((hgm.sub measurable_const).prodMk measurable_const)) fun s ↦
        (norm_ofLp_le_iff (mul_nonneg (by linarith) (norm_nonneg w.ofLp))).mpr fun j ↦ by
          rw [hadamard_apply, PiLp.sub_apply, abs_mul]
          have h1 : |gradSample i x s j| ≤ G_inf :=
            (abs_apply_le_norm_ofLp _ j).trans (hbound i x s)
          have h2 : |∇ (f i) x j| ≤ G_inf := (abs_apply_le_norm_ofLp _ j).trans
            (norm_ofLp_grad_le hG hg_meas hunbiased hbound i x)
          exact mul_le_mul ((abs_sub _ _).trans (by linarith)) (abs_apply_le_norm_ofLp w j)
            (abs_nonneg _) (by linarith)
  ext j; rw [integral_eval_euclidean hint_h j, PiLp.zero_apply]
  have hint_gj : Integrable (fun s ↦ gradSample i x s j) (D i) :=
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp hint_g
  simp_rw [hadamard_apply, PiLp.sub_apply]
  rw [integral_mul_const, integral_sub hint_gj (integrable_const _), integral_const,
    ← integral_eval_euclidean hint_g j, hunbiased i x, probReal_univ, one_smul, sub_self, zero_mul]

private theorem integrable_and_integral_sum_univ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : Fin N → α → ℝ) (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun s ↦ ∑ i : Fin N, g i s) μ ∧
      (∫ s, (∑ i : Fin N, g i s) ∂μ) = ∑ i : Fin N, ∫ s, g i s ∂μ := by
  have aux : ∀ s : Finset (Fin N), (∀ i ∈ s, Integrable (g i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ ∧
        (∫ ω, (∑ i ∈ s, g i ω) ∂μ) = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int : Integrable (g a) μ := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
      exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩
  exact aux Finset.univ fun i _ ↦ hg i

private theorem integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : α → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) :
    Integrable (fun x ↦ g₁ x + g₂ x) μ := h₁.add h₂

private theorem integrable_norm_sq_hadamard_avgGrad_vecSqrt_flatThetaBar
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
        ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
      (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1m : Measurable (fun ω ↦ (1 / (N : ℝ)) • ∑ i : Fin N,
      ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (hsmooth i).continuous_grad.measurable.comp
        (measurable_flatX_all (mom := mom) (sync := sync) (x0 := x0) (α := α)
          (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hg_meas hξ_meas r i)).const_smul (1 / (N : ℝ))
  have h2m : Measurable (fun ω ↦ vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1))) :=
    measurable_vecSqrt.comp (measurable_flatThetaBar_all (mom := mom) (sync := sync)
      (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) hK hg_meas hξ_meas (r - 1))
  have hm := (measurable_hadamard.comp (h1m.prodMk h2m)).norm.pow_const 2
  refine integrable_of_meas_bound hm ((1 / ε) * ((d : ℝ) * G_inf ^ 2)) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_hadamard_sq_le_of_abs_le _ _ (B := 1 / Real.sqrt ε) (by positivity) fun j ↦ ?_).trans
    ?_
  · have h := sqrt_flatThetaBar_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
      hN hε (r - 1) j
    rw [abs_of_nonneg h.1]; exact h.2
  · rw [one_div_pow, Real.sq_sqrt hε.le]
    refine mul_le_mul_of_nonneg_left ((norm_avg_sq_le _).trans ?_) (by positivity)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * G_inf ^ 2)
      fun i _ ↦ norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp
        (norm_ofLp_grad_le hG hg_meas hunbiased hbound i _))) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne']

private theorem integrable_norm_sq_avg_hadamard_flatG_flatTheta_at
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r₁ r₂ : ℕ) :
    Integrable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i)‖ ^ 2) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm : Measurable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i)‖ ^ 2) :=
    (((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_hadamard.comp
      ((measurable_flatG_all hg_meas hξ_meas r₁ i).prodMk
        (measurable_flatTheta_all hK hg_meas hξ_meas r₂ i))).const_smul
      (1 / (N : ℝ))).norm.pow_const 2)
  refine integrable_of_meas_bound hm ((d : ℝ) * (G_inf / ε) ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ ↦ (d : ℝ) * (G_inf / ε) ^ 2) fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_)
    (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']))
  rw [hadamard_apply, abs_mul]
  have hg1 : |flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i j| ≤ G_inf :=
    (abs_apply_le_norm_ofLp _ j).trans (norm_ofLp_flatG_le hG (bdRealized (mom := mom)
      (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound ω) r₁ i)
  have ht1 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) hN hε r₂ i j
  rw [abs_of_nonneg ht1.1]
  exact (mul_le_mul hg1 ht1.2 ht1.1 hG).trans_eq (by ring)

private theorem measurable_psi_norm_sq
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i))) :
    Measurable (Function.uncurry fun (a : (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))) (s : Fin N → Ξ) ↦
      ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (a.1 i) (s i)) (a.2 i)‖ ^ 2) := by
  let PType := ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) ×
    (Fin N → Ξ)
  have h_i : ∀ i : Fin N, Measurable (fun p : PType ↦
      hadamard (gradSample i (p.1.1 i) (p.2 i)) (p.1.2 i)) := fun i ↦ by
    have h1 : Measurable (fun p : PType ↦ p.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable (fun p : PType ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have h3 : Measurable (fun p : PType ↦ p.1.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    exact measurable_hadamard.comp (((hg_meas i).comp (h1.prodMk h2)).prodMk h3)
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦ h_i i).const_smul
    (1 / (N : ℝ))).norm.pow_const 2

/-- Conditional second-moment bound for preconditioned stochastic gradients using the predictable
adaptive step size `flatTheta ... (r - 1) i`. -/
theorem expected_norm_sq_avg_hadamard_flatG_flatTheta_prev_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {r : ℕ} (hr : 1 ≤ r) :
    (∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 ∂P) ≤
      (2 / ε) * (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
          ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) *
        (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) ∂P) +
      (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  let S := pastSampleSet (N := N) K (adapRound K r) (adapLocalStep K r - 1)
  let H : Ω → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦
      (fun i ↦ flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i,
       fun i ↦ flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)
  have hH : FactorsThroughSamples ξ S H :=
    (FactorsThroughSamples.pi (factorsThroughSamples_flatX_of_pos hg_meas ξ hr)).prodMk
      (FactorsThroughSamples.pi (factorsThroughSamples_flatTheta_pred hg_meas ξ hK hr))
  let Ψ : ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →
      (Fin N → Ξ) → ℝ := fun a s ↦
    ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (a.1 i) (s i)) (a.2 i)‖ ^ 2
  have hΨ_meas : Measurable (Function.uncurry Ψ) := measurable_psi_norm_sq hg_meas
  have hΨ_bound : ∀ ω s, |Ψ (H ω) s| ≤ (d : ℝ) * (G_inf / ε) ^ 2 := fun ω s ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (g := fun _ ↦ (d : ℝ) * (G_inf / ε) ^ 2) fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_)
      (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']))
    rw [hadamard_apply, abs_mul]
    have hg1 : |gradSample i ((H ω).1 i) (s i) j| ≤ G_inf :=
      (abs_apply_le_norm_ofLp _ j).trans (hbound i _ _)
    have ht1 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
      hN hε (r - 1) i j
    rw [abs_of_nonneg ht1.1]
    exact (mul_le_mul hg1 ht1.2 ht1.1 hG).trans_eq (by ring)
  obtain ⟨_, hint_pi_H, hdec⟩ := integral_step_decouple_of_range_bound hξ_meas hξ_indep hξ_ident
    hH (fun i ↦ not_mem_pastSampleSet_pred K (adapRound K r) (adapLocalStep_pos K r) i)
    hΨ_meas (by positivity) hΨ_bound
  have hfun_eq : (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2) =
      fun ω ↦ Ψ (H ω) (fun i ↦ ξ ω (adapRound K r) (adapLocalStep K r) i) := funext fun ω ↦ by
    dsimp only [Ψ, H]; congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [flatG_realizedGrad_eq ξ hr i ω]
  rw [hfun_eq, hdec]
  have hinner_le : ∀ ω : Ω, (∫ s, Ψ (H ω) s ∂Measure.pi D) ≤
      (2 / ε) * ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) ((H ω).1 i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 +
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) * (∑ i : Fin N,
        ‖flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) +
      (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) := fun ω ↦ by
    let x := (H ω).1; let th := (H ω).2
    let u : EuclideanSpace ℝ (Fin d) := (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (x i)) (th i)
    let z : Fin N → Ξ → EuclideanSpace ℝ (Fin d) := fun i ξ_i ↦
      hadamard (gradSample i (x i) ξ_i - ∇ (f i) (x i)) (th i)
    have hth_bd : ∀ i j, 0 ≤ th i j ∧ th i j ≤ 1 / ε := fun i j ↦
      flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
        hN hε (r - 1) i j
    have hz_meas : ∀ i, Measurable (z i) := fun i ↦ measurable_hadamard.comp
      ((((hg_meas i).comp (measurable_const.prodMk measurable_id)).sub measurable_const).prodMk
        measurable_const)
    have hz_bd : ∀ i ξ_i, ‖z i ξ_i‖ ≤ Real.sqrt d * (2 * G_inf / ε) := fun i ξ_i ↦ by
      have hsq : ‖z i ξ_i‖ ^ 2 ≤ (Real.sqrt d * (2 * G_inf / ε)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        refine norm_sq_le_card_mul_sq fun j ↦ ?_
        rw [hadamard_apply, PiLp.sub_apply, abs_mul, abs_of_nonneg (hth_bd i j).1]
        have h1 : |gradSample i (x i) ξ_i j| ≤ G_inf :=
          (abs_apply_le_norm_ofLp _ j).trans (hbound i (x i) ξ_i)
        have h2 : |∇ (f i) (x i) j| ≤ G_inf := (abs_apply_le_norm_ofLp _ j).trans
          (norm_ofLp_grad_le hG hg_meas hunbiased hbound i (x i))
        have hdiff_bd : |gradSample i (x i) ξ_i j - ∇ (f i) (x i) j| ≤ 2 * G_inf :=
          ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
        exact (mul_le_mul hdiff_bd (hth_bd i j).2 (hth_bd i j).1 (by linarith)).trans_eq (by ring)
      have hnonneg_rhs : 0 ≤ Real.sqrt d * (2 * G_inf / ε) := by positivity
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnonneg_rhs]
      exact Real.sqrt_le_sqrt hsq
    have hsplit : ∀ s : Fin N → Ξ, Ψ (H ω) s =
        ‖u‖ ^ 2 + 2 * ⟪u, (1 / (N : ℝ)) • ∑ i : Fin N, z i (s i)⟫ +
          (1 / (N : ℝ)) ^ 2 * ‖∑ i : Fin N, z i (s i)‖ ^ 2 := fun s ↦ by
      have heq : (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (x i) (s i)) (th i) =
          u + (1 / (N : ℝ)) • ∑ i : Fin N, z i (s i) := by
        ext j; simp only [u, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
          hadamard_apply, PiLp.sub_apply, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [Ψ]
      rw [heq, norm_add_sq_real, norm_smul (1 / (N : ℝ)) (∑ i : Fin N, z i (s i)), mul_pow,
        Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le)]
    simp_rw [hsplit]
    have hint_cross_i : ∀ i : Fin N,
        Integrable (fun s : Fin N → Ξ ↦ ⟪u, z i (s i)⟫) (Measure.pi D) := fun i ↦
      Integrable.of_bound (continuous_inner.measurable.comp
        (measurable_const.prodMk ((hz_meas i).comp (measurable_pi_apply i)))).aestronglyMeasurable
        (‖u‖ * (Real.sqrt d * (2 * G_inf / ε))) (Filter.Eventually.of_forall fun s ↦
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hz_bd i (s i)) (norm_nonneg _)))
    obtain ⟨hint_cross_sum, hcross_sum_eq⟩ :=
      integrable_and_integral_sum_univ (Measure.pi D) _ hint_cross_i
    have hint_cross : Integrable
        (fun s : Fin N → Ξ ↦ 2 * ⟪u, (1 / (N : ℝ)) • ∑ i : Fin N, z i (s i)⟫) (Measure.pi D) := by
      have heq : (fun s : Fin N → Ξ ↦ 2 * ⟪u, (1 / (N : ℝ)) • ∑ i : Fin N, z i (s i)⟫) =
          fun s ↦ (2 / (N : ℝ)) * ∑ i : Fin N, ⟪u, z i (s i)⟫ := funext fun s ↦ by
        rw [real_inner_smul_right, inner_sum]; ring
      rw [heq]; exact hint_cross_sum.const_mul _
    have hz_sum_meas : Measurable (fun s : Fin N → Ξ ↦
        (1 / (N : ℝ)) ^ 2 * ‖∑ i : Fin N, z i (s i)‖ ^ 2) :=
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        (hz_meas i).comp (measurable_pi_apply i)).norm.pow_const 2).const_mul _
    have hint_zsq : Integrable (fun s : Fin N → Ξ ↦
        (1 / (N : ℝ)) ^ 2 * ‖∑ i : Fin N, z i (s i)‖ ^ 2) (Measure.pi D) :=
      Integrable.of_bound hz_sum_meas.aestronglyMeasurable
        ((1 / (N : ℝ)) ^ 2 * ((N : ℝ) * (Real.sqrt d * (2 * G_inf / ε))) ^ 2)
        (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hz_bd i (s i)).trans_eq
              (by simp))) 2) (sq_nonneg _))
    have hcross_zero : (∫ s : Fin N → Ξ,
        2 * ⟪u, (1 / (N : ℝ)) • ∑ i : Fin N, z i (s i)⟫ ∂Measure.pi D) = 0 := by
      have heq : (fun s : Fin N → Ξ ↦ 2 * ⟪u, (1 / (N : ℝ)) • ∑ i : Fin N, z i (s i)⟫) =
          fun s ↦ (2 / (N : ℝ)) * ∑ i : Fin N, ⟪u, z i (s i)⟫ := funext fun s ↦ by
        rw [real_inner_smul_right, inner_sum]; ring
      rw [heq, integral_const_mul, hcross_sum_eq]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [integral_pi_eval D i (g := fun ξ_i ↦ ⟪u, z i ξ_i⟫)
        (continuous_inner.measurable.comp (measurable_const.prodMk (hz_meas i)))]
      have hint_zi : Integrable (z i) (D i) :=
        Integrable.of_bound (hz_meas i).aestronglyMeasurable _
          (Filter.Eventually.of_forall fun s ↦ hz_bd i s)
      have hcomm : (∫ s, ⟪u, z i s⟫ ∂(D i)) = ⟪u, ∫ s, z i s ∂(D i)⟫ := by
        simpa only [innerSL_apply_apply] using
          (innerSL ℝ u : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm hint_zi
      rw [hcomm, integral_hadamard_sub_eq_zero hG hg_meas hunbiased hbound i (x i) (th i),
        inner_zero_right]
    have hvar_bd : (1 / (N : ℝ)) ^ 2 *
        (∫ s : Fin N → Ξ, ‖∑ i : Fin N, z i (s i)‖ ^ 2 ∂Measure.pi D) ≤
        (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) := by
      rw [integral_pi_norm_sq_sum_eq D z hz_meas hz_bd
        (fun i ↦ integral_hadamard_sub_eq_zero hG hg_meas hunbiased hbound i (x i) (th i))]
      have hterm : ∀ i : Fin N,
          (∫ ξ_i, ‖z i ξ_i‖ ^ 2 ∂(D i)) ≤ (d : ℝ) * σ ^ 2 / ε ^ 2 := fun i ↦ by
        have hint_lhs : Integrable (fun ξ_i ↦ ‖z i ξ_i‖ ^ 2) (D i) :=
          Integrable.of_bound ((hz_meas i).norm.pow_const 2).aestronglyMeasurable
            ((Real.sqrt d * (2 * G_inf / ε)) ^ 2) (Filter.Eventually.of_forall fun ξ_i ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (hz_bd i ξ_i) 2)
        have hgm : Measurable (gradSample i (x i)) :=
          (hg_meas i).comp (measurable_const.prodMk measurable_id)
        have hint_diff : Integrable
            (fun ξ_i ↦ ‖gradSample i (x i) ξ_i - ∇ (f i) (x i)‖ ^ 2) (D i) :=
          Integrable.of_bound ((hgm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
            ((d : ℝ) * (2 * G_inf) ^ 2) (Filter.Eventually.of_forall fun ξ_i ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              refine norm_sq_le_card_mul_sq fun j ↦ ?_
              rw [PiLp.sub_apply]
              have h1 : |gradSample i (x i) ξ_i j| ≤ G_inf :=
                (abs_apply_le_norm_ofLp _ j).trans (hbound i (x i) ξ_i)
              have h2 : |∇ (f i) (x i) j| ≤ G_inf := (abs_apply_le_norm_ofLp _ j).trans
                (norm_ofLp_grad_le hG hg_meas hunbiased hbound i (x i))
              exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring))
        have hth_sq : ‖th i‖ ^ 2 ≤ (d : ℝ) / ε ^ 2 :=
          (norm_sq_le_card_mul_sq (G := 1 / ε) fun j ↦ by
            rw [abs_of_nonneg (hth_bd i j).1]; exact (hth_bd i j).2).trans_eq (by ring)
        have hpt : ∀ ξ_i, ‖z i ξ_i‖ ^ 2 ≤ ((d : ℝ) / ε ^ 2) *
            ‖gradSample i (x i) ξ_i - ∇ (f i) (x i)‖ ^ 2 := fun ξ_i ↦
          (norm_hadamard_sq_le_mul _ _).trans
            ((mul_le_mul_of_nonneg_left hth_sq (sq_nonneg _)).trans_eq (mul_comm _ _))
        refine (integral_mono hint_lhs (hint_diff.const_mul _) hpt).trans ?_
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hvar i (x i)) (by positivity)).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
        (sq_nonneg _)).trans_eq (by field_simp [hNpos.ne', hε.ne'])
    let thBar := flatThetaBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)
    have hu_bd : ‖u‖ ^ 2 ≤
        (2 / ε) * ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (x i)) (vecSqrt thBar)‖ ^ 2 +
        (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) * (∑ i : Fin N,
          ‖flatVHat mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
            flatVHatBar mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) := by
      have hu_eq : u = hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (x i)) thBar +
          (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (x i)) (th i - thBar) := by
        ext j; simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
          hadamard_apply, PiLp.sub_apply]
        rw [mul_assoc, Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1 : 2 * ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (x i)) thBar‖ ^ 2 ≤
          (2 / ε) *
            ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (x i)) (vecSqrt thBar)‖ ^ 2 := by
        rw [← hadamard_vecSqrt_sq (fun j ↦ (flatThetaBar_nonneg_and_le hN hε (r - 1) j).1)]
        have hbd := norm_hadamard_sq_le_of_abs_le
          (hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (x i)) (vecSqrt thBar)) (vecSqrt thBar)
          (B := 1 / Real.sqrt ε) (by positivity) fun j ↦ by
            have h := sqrt_flatThetaBar_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0)
              (α := α) (β₁ := β₁) (β₂ := β₂) (K := K)
              (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) hN hε (r - 1) j
            rw [abs_of_nonneg h.1]; exact h.2
        rw [one_div_pow, Real.sq_sqrt hε.le] at hbd
        exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)
      have h2 : 2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (x i)) (th i - thBar)‖ ^ 2 ≤
          (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) * (∑ i : Fin N,
            ‖flatVHat mom sync x0 α β₁ β₂ ε K
                (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
              flatVHatBar mom sync x0 α β₁ β₂ ε K
                (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) := by
        refine (mul_le_mul_of_nonneg_left ((norm_avg_sq_le _).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ (norm_hadamard_sq_le_of_left_abs_le _ _ hG
            ((norm_ofLp_le_iff hG).mp (norm_ofLp_grad_le hG hg_meas hunbiased hbound i _))).trans
            (mul_le_mul_of_nonneg_left (norm_sq_flatTheta_sub_bar_le hN hε (r - 1) i)
              (sq_nonneg _))) (by positivity))) (by positivity)).trans_eq ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hNpos.ne', hε.ne']; ring
      have htri : ‖u‖ ^ 2 ≤
          2 * ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (x i)) thBar‖ ^ 2 +
            2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (x i)) (th i - thBar)‖ ^ 2 := by
        rw [hu_eq]; exact norm_add_sq_le_two _ _
      linarith
    have hint_c0 : Integrable (fun _ : Fin N → Ξ ↦ ‖u‖ ^ 2) (Measure.pi D) := integrable_const _
    rw [integral_add (integrable_fun_add hint_c0 hint_cross) hint_zsq,
      integral_add hint_c0 hint_cross,
      integral_const, probReal_univ, one_smul, hcross_zero, add_zero, integral_const_mul]
    linarith
  have hint_lhs : Integrable (fun ω ↦ ∫ s, Ψ (H ω) s ∂Measure.pi D) P := by
    refine integrable_of_meas_bound
      ((hΨ_meas.stronglyMeasurable.integral_prod_right.measurable).comp (hH.measurable hξ_meas))
      ((d : ℝ) * (G_inf / ε) ^ 2) fun ω ↦ ?_
    calc |∫ s, Ψ (H ω) s ∂Measure.pi D|
        ≤ ∫ s, |Ψ (H ω) s| ∂Measure.pi D := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s : Fin N → Ξ ↦ Ψ (H ω) s)
      _ ≤ ∫ _s, (d : ℝ) * (G_inf / ε) ^ 2 ∂Measure.pi D :=
          integral_mono (hint_pi_H ω).abs (integrable_const _) fun s ↦ hΨ_bound ω s
      _ = (d : ℝ) * (G_inf / ε) ^ 2 := by simp
  have hint_t1 := integrable_norm_sq_hadamard_avgGrad_vecSqrt_flatThetaBar (P := P) (D := D)
    (f := f) (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (K := K)
    (ξ := ξ) hN hK hε hG hsmooth hg_meas hunbiased hbound hξ_meas r
  have hint_t2 := integrable_sum_client_sq_flatVHat_sub_bar (P := P) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas (r - 1)
  have hint_c : Integrable (fun _ : Ω ↦ (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2)) P :=
    integrable_const _
  have hmono := integral_mono hint_lhs
    (integrable_fun_add (integrable_fun_add (hint_t1.const_mul _) (hint_t2.const_mul _)) hint_c)
    hinner_le
  rw [integral_add (integrable_fun_add (hint_t1.const_mul _) (hint_t2.const_mul _)) hint_c,
    integral_add (hint_t1.const_mul _) (hint_t2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  exact hmono

/-- Sharpened second-moment bound retaining the step-size-increment stochastic gradient norm
`‖(1 / N) • ∑ i, hadamard (flatG r i) (flatTheta r i - flatTheta (r - 1) i)‖ ^ 2`. -/
theorem expected_norm_sq_avg_hadamard_flatG_flatTheta_le_with_diff
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {r : ℕ} (hr : 1 ≤ r) :
    (∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)‖ ^ 2 ∂P) ≤
      (4 / ε) * (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
          ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
      (G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
        (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) ∂P) +
      2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) +
      2 * (∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
            flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 ∂P) := by
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hint_cur := integrable_norm_sq_avg_hadamard_flatG_flatTheta_at (P := P) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hε hG hg_meas hbound hξ_meas r r
  have hint_prev := integrable_norm_sq_avg_hadamard_flatG_flatTheta_at (P := P) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hε hG hg_meas hbound hξ_meas r (r - 1)
  have hint_diff := integrable_norm_sq_avg_hadamard_flatG_flatTheta_sub (P := P) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hε hG hg_meas hbound hξ_meas r
  have hpt : ∀ ω : Ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)‖ ^ 2 ≤
      2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 +
      2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
            flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 := fun ω ↦ by
    have hadd : (1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) =
        ((1 / (N : ℝ)) • ∑ i : Fin N,
          hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
            (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)) +
        ((1 / (N : ℝ)) • ∑ i : Fin N,
          hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
            (flatTheta mom sync x0 α β₁ β₂ ε K
                (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
              flatTheta mom sync x0 α β₁ β₂ ε K
                (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)) := by
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
        hadamard_apply, PiLp.sub_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hadd]; exact norm_add_sq_le_two _ _
  have h1 := integral_mono hint_cur
    (integrable_fun_add (hint_prev.const_mul 2) (hint_diff.const_mul 2)) hpt
  rw [integral_add (hint_prev.const_mul 2) (hint_diff.const_mul 2), integral_const_mul,
    integral_const_mul] at h1
  have hprev := expected_norm_sq_avg_hadamard_flatG_flatTheta_prev_le (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (P := P) (D := D) (f := f)
    (gradSample := gradSample) (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ)
    hN hK hβ₂0 hβ₂1 hε hεG hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hr
  exact h1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hprev (by norm_num)) _).trans_eq
    (by ring))

/-- Second-moment bound for preconditioned stochastic gradients matching the four-term bound
in terms of `flatVHat ... r i - flatVHat ... (r - 1) i`. -/
theorem expected_norm_sq_avg_hadamard_flatG_flatTheta_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {r : ℕ} (hr : 1 ≤ r) :
    (∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)‖ ^ 2 ∂P) ≤
      (4 / ε) * (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
          ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
      (G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
        (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) ∂P) +
      2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) +
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) *
        (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i‖ ^ 2) ∂P) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hbase := expected_norm_sq_avg_hadamard_flatG_flatTheta_le_with_diff (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (P := P) (D := D)
    (f := f) (gradSample := gradSample) (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ)
    hN hK hβ₂0 hβ₂1 hε hεG hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hr
  have hint_diff := integrable_norm_sq_avg_hadamard_flatG_flatTheta_sub (P := P) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hε hG hg_meas hbound hξ_meas r
  have hint_v := integrable_sum_client_sq_flatVHat_diff (P := P) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas r (r - 1)
  have hpt : ∀ ω : Ω, 2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 ≤
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) * (∑ i : Fin N,
        ‖flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i‖ ^ 2) := fun ω ↦ by
    have hbd_r := bdRealized (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ) hbound ω
    refine (mul_le_mul_of_nonneg_left ((norm_avg_sq_le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ (norm_hadamard_sq_le_of_left_abs_le _ _ hG
        ((norm_ofLp_le_iff hG).mp (norm_ofLp_flatG_le hG hbd_r r i))).trans
        (mul_le_mul_of_nonneg_left ((norm_sq_flatTheta_sub_le hN hε r (r - 1) i).trans_eq (by
          rw [norm_sub_rev])) (sq_nonneg _))) (by positivity))) (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hNpos.ne', hε.ne']; ring
  have h2 := integral_mono (hint_diff.const_mul 2) (hint_v.const_mul _) hpt
  rw [integral_const_mul, integral_const_mul] at h2
  linarith

end StochasticExpectations

end Papers.arxiv_2309_09719
