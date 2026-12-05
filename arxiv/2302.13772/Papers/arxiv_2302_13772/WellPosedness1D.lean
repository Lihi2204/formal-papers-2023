module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.WavePropagatorsDerivs1D

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Low-Regularity Well-Posedness for the 1D Semilinear Wave Equation

This module formalizes Section 6 (`\label{sec:1DNLW}`, Theorem `\ref{thm:1DNLW}`) and Main
Theorem (b) of Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to semilinear wave
equations of very low regularity"* (`arXiv:2302.13772`):

* Duhamel integral formulation `IsDuhamelWaveSolution1D` and intrinsic PDE solution predicate
  `IsWaveSolution1D` on `[-T, T]` in
  `C([-T, T], H^s_Γ(ℝ)) ∩ C^1([-T, T], H^{s-1}_Γ(ℝ))` for
  `\partial_t^2 u - \partial_x^2 u = \sigma_{\mathrm{sign}} u^p` (`\eqref{eq:1DNLW}`).
* Equivalence `isWaveSolution1D_iff_isDuhamelWaveSolution1D` between intrinsic PDE solutions
  `IsWaveSolution1D` and Duhamel mild solutions `IsDuhamelWaveSolution1D`
  (`duhamelWaveSolution1D_mem_C1_and_pde` and `isWaveSolution1D_to_isDuhamelWaveSolution1D`).
  Banach contraction existence, Gronwall stability, Theorem `\ref{thm:1DNLW}`, and Main Theorem (b)
  are formalized in `WaveCauchy1D`.

## Main declarations

* `Papers.arxiv_2302_13772.conePowerOp`: canonical `H^{s-1}_Γ(ℝ)` representative of `u^p`
  under `LowRegularityAdmissible p s`.
* `Papers.arxiv_2302_13772.IsDuhamelWaveSolution1D`: Duhamel mild solution predicate on
  `[-T, T]`.
* `Papers.arxiv_2302_13772.IsWaveSolution1D`,
  `Papers.arxiv_2302_13772.duhamelWaveSolution1D_mem_C1_and_pde`,
  `Papers.arxiv_2302_13772.isWaveSolution1D_to_isDuhamelWaveSolution1D`,
  `Papers.arxiv_2302_13772.isWaveSolution1D_iff_isDuhamelWaveSolution1D`:
  intrinsic PDE solution predicate in `C([-T, T], H^s_Γ(ℝ)) ∩ C^1([-T, T], H^{s-1}_Γ(ℝ))` and
  its equivalence with the Duhamel integral equation.

## Source correspondence

`main.tex`:
* Section 6 (`\label{sec:1DNLW}`, Eq. `\eqref{eq:1DNLW}`, Theorem `\ref{thm:1DNLW}`,
  lines 531–585): `conePowerOp`, `IsDuhamelWaveSolution1D`, `IsWaveSolution1D`,
  `duhamelWaveSolution1D_mem_C1_and_pde`, `isWaveSolution1D_to_isDuhamelWaveSolution1D`,
  `isWaveSolution1D_iff_isDuhamelWaveSolution1D`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace BoundedContinuousFunction ContDiff Distributions ENNReal
  FourierTransform LineDeriv NNReal RealInnerProductSpace SchwartzMap

section WellPosedness1D

/-- Canonical `H^{s-1}_Γ(ℝ)` representative of `coneFourierPow p u` under
`LowRegularityAdmissible p s`. -/
def conePowerOp {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    (u : ConeSobolevSpace Space1D Γ s) : ConeSobolevSpace Space1D Γ (s - 1) :=
  Classical.choose ((rem_stosminus1 hΓ hadm).choose_spec.2 u)

theorem conePowerOp_toDistr {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    (u : ConeSobolevSpace Space1D Γ s) :
    ((conePowerOp hadm hΓ u).1 : 𝓢'(Space1D, ℂ)) =
      coneFourierPow p (u.1 : 𝓢'(Space1D, ℂ)) :=
  (Classical.choose_spec ((rem_stosminus1 hΓ hadm).choose_spec.2 u)).1

theorem norm_conePowerOp_le {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ConeSobolevSpace Space1D Γ s), ‖conePowerOp hadm hΓ u‖ ≤ C * ‖u‖ ^ p :=
  ⟨(rem_stosminus1 hΓ hadm).choose, (rem_stosminus1 hΓ hadm).choose_spec.1,
    fun u ↦ (Classical.choose_spec ((rem_stosminus1 hΓ hadm).choose_spec.2 u)).2⟩

private theorem besselPotentialSpace_toDistr_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {f g : H^{s}(E)} (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : f = g := by
  apply (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).injective
  rw [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  apply Lp.ext
  refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq f.toLp
    ((Lp.memLp g.toLp).locallyIntegrable (by norm_num)) fun φ ↦ ?_
  rw [← f.bessel_toDistr_eq_toLp, h, g.bessel_toDistr_eq_toLp,
    MeasureTheory.Lp.toTemperedDistribution_apply]

theorem norm_conePowerOp_sub_le {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u v : ConeSobolevSpace Space1D Γ s),
        ‖conePowerOp hadm hΓ u - conePowerOp hadm hΓ v‖ ≤
          C * (‖u‖ + ‖v‖) ^ (p - 1) * ‖u - v‖ := by
  obtain ⟨C, hC, hdiff⟩ := coneFourierPow_sub_bound hΓ hadm
  refine ⟨C, hC, fun u v ↦ ?_⟩
  obtain ⟨d_sob, hd_eq, hd_norm⟩ := hdiff u v
  have heq : conePowerOp hadm hΓ u - conePowerOp hadm hΓ v = d_sob := by
    apply Subtype.ext
    apply besselPotentialSpace_toDistr_injective
    have hsub :
        (((conePowerOp hadm hΓ u - conePowerOp hadm hΓ v :
          ConeSobolevSpace Space1D Γ (s - 1)) : H^{s - 1}(Space1D)) : 𝓢'(Space1D, ℂ)) =
        ((conePowerOp hadm hΓ u).1 : 𝓢'(Space1D, ℂ)) -
          ((conePowerOp hadm hΓ v).1 : 𝓢'(Space1D, ℂ)) :=
      BesselPotentialSpace.toDistr_sub (conePowerOp hadm hΓ u).1 (conePowerOp hadm hΓ v).1
    rw [hsub, conePowerOp_toDistr, conePowerOp_toDistr, hd_eq]
  rw [heq]
  exact hd_norm

theorem continuous_conePowerOp {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ) :
    Continuous (conePowerOp hadm hΓ) := by
  rw [continuous_iff_seqContinuous]
  intro un u₀ hun
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨C, hC, hsub⟩ := norm_conePowerOp_sub_le hadm hΓ
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ hun)
  let M : ℝ := max 1 (max B ‖u₀‖)
  have hM_pos : 0 < M := by positivity
  have hun_le : ∀ n, ‖un n‖ ≤ M := fun n ↦
    le_trans (hB (un n) (mem_range_self n)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hu0_le : ‖u₀‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdom : Tendsto (fun n ↦ C * (2 * M) ^ (p - 1) * ‖un n - u₀‖) atTop (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hun
    simpa using (tendsto_const_nhds.mul h0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  calc
    ‖conePowerOp hadm hΓ (un n) - conePowerOp hadm hΓ u₀‖
        ≤ C * (‖un n‖ + ‖u₀‖) ^ (p - 1) * ‖un n - u₀‖ := hsub (un n) u₀
    _ ≤ C * (2 * M) ^ (p - 1) * ‖un n - u₀‖ := by
          gcongr
          linarith [hun_le n, hu0_le]

/-- **Duhamel integral equation on `[-T, T]`** for the 1D semilinear wave Cauchy problem
`\partial_t^2 u - \partial_x^2 u = \sigma_{\mathrm{sign}} u^p` (`\eqref{eq:1DNLW}`):
`u ∈ C([-T, T], H^s_Γ(ℝ))` satisfies
`u(t) = \cos(t |D|) u_0 + \frac{\sin(t |D|)}{|D|} u_1 +
  \sigma_{\mathrm{sign}} \int_0^t \frac{\sin((t - \tau)|D|)}{|D|} u(\tau)^p d\tau`. -/
def IsDuhamelWaveSolution1D {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    (σ_sign : ℝ) (u₀ : ConeSobolevSpace Space1D Γ s)
    (u₁ : ConeSobolevSpace Space1D Γ (s - 1))
    (T : ℝ) (u : ℝ → ConeSobolevSpace Space1D Γ s) : Prop :=
  ContinuousOn u (Set.Icc (-T) T) ∧
    ∀ t ∈ Set.Icc (-T) T,
      u t = cosWaveOp s t u₀ + sincWaveOp s t u₁ +
        σ_sign • ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))

private theorem continuous_parametric_intervalIntegral_aux
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℝ × ℝ → F) (hK : Continuous K) :
    Continuous (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, K (r, τ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun r τ ↦ K (r, τ)) hK continuous_id

private theorem intervalIntegrable_comp_prod_aux
    {F G H : Type*} [NormedAddCommGroup F]
    [TopologicalSpace G] [TopologicalSpace H]
    (Φ : G × H → F) (hΦ : Continuous Φ)
    (f₁ : ℝ → G) (f₂ : ℝ → H) {a b : ℝ}
    (hf₁ : ContinuousOn f₁ (uIcc a b)) (hf₂ : ContinuousOn f₂ (uIcc a b)) :
    IntervalIntegrable (fun τ : ℝ ↦ Φ (f₁ τ, f₂ τ)) volume a b :=
  (hΦ.comp_continuousOn (hf₁.prodMk hf₂)).intervalIntegrable

/-- Interval integrability of the Duhamel nonlinear integrand
`τ ↦ sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u τ))` on `[0, r]`. -/
theorem intervalIntegrable_duhamelKernel {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    {I : Set ℝ} {u : ℝ → ConeSobolevSpace Space1D Γ s} (hu : ContinuousOn u I)
    {r : ℝ} (hsub : uIcc 0 r ⊆ I) :
    IntervalIntegrable (fun τ : ℝ ↦
      sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u τ))) volume 0 r :=
  intervalIntegrable_comp_prod_aux (fun q ↦ sincWaveOp s q.1 q.2)
    (continuous_sincWaveOp_uncurry s)
    (fun τ ↦ r - τ) (fun τ ↦ conePowerOp hadm hΓ (u τ))
    (continuousOn_const.sub continuousOn_id)
    ((continuous_conePowerOp hadm hΓ).comp_continuousOn (hu.mono hsub))

/-! ### `C^1([-T, T]; H^{s-1}_Γ(ℝ))` regularity and distributional wave PDE -/

private theorem hasDerivAt_parametric_intervalIntegral_diag
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K K_t : ℝ → ℝ → F)
    (hK_cont : Continuous (Function.uncurry K))
    (hKt_cont : Continuous (Function.uncurry K_t))
    (hK_deriv : ∀ t τ : ℝ, HasDerivAt (fun r : ℝ ↦ K r τ) (K_t t τ) t)
    (t₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, K r τ)
      (K t₀ t₀ + ∫ τ in (0 : ℝ)..t₀, K_t t₀ τ) t₀ := by
  have hpart_t :
      HasDerivAt (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..t₀, K r τ)
        (∫ τ in (0 : ℝ)..t₀, K_t t₀ τ) t₀ := by
    have hcomp : IsCompact (Metric.closedBall t₀ 1 ×ˢ uIcc (0 : ℝ) t₀) :=
      (ProperSpace.isCompact_closedBall t₀ 1).prod isCompact_uIcc
    have hne : (Metric.closedBall t₀ 1 ×ˢ uIcc (0 : ℝ) t₀).Nonempty :=
      ⟨(t₀, 0), ⟨Metric.mem_closedBall_self zero_le_one, left_mem_uIcc⟩⟩
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hKt_cont.continuousOn
    let M : ℝ := max B 0
    have hM : 0 ≤ M := le_max_right _ _
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ M)
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Filter.Eventually.of_forall fun r ↦
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t₀)
      (hKt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ hτ r hr ↦
        (hB (r, τ) ⟨Metric.ball_subset_closedBall hr, Ioc_subset_Icc_self hτ⟩).trans
          (le_max_left B 0))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun τ _ r _ ↦ hK_deriv r τ)).2
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero] at hpart_t ⊢
  have hsplit : ∀ h : ℝ, h ≠ 0 →
      h⁻¹ • ((∫ τ in (0 : ℝ)..(t₀ + h), K (t₀ + h) τ) - ∫ τ in (0 : ℝ)..t₀, K t₀ τ) -
        (K t₀ t₀ + ∫ τ in (0 : ℝ)..t₀, K_t t₀ τ) =
      (h⁻¹ • (∫ τ in t₀..(t₀ + h), K (t₀ + h) τ) - K t₀ t₀) +
        (h⁻¹ • ((∫ τ in (0 : ℝ)..t₀, K (t₀ + h) τ) - ∫ τ in (0 : ℝ)..t₀, K t₀ τ) -
          ∫ τ in (0 : ℝ)..t₀, K_t t₀ τ) := by
    intro h _
    have hint1 : IntervalIntegrable (fun τ : ℝ ↦ K (t₀ + h) τ) volume 0 t₀ :=
      (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t₀
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ K (t₀ + h) τ) volume t₀ (t₀ + h) :=
      (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₀ (t₀ + h)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_right_comm,
      smul_add]
    abel
  have hterm1 :
      Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (∫ τ in t₀..(t₀ + h), K (t₀ + h) τ) - K t₀ t₀‖)
        (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_at : ContinuousAt (Function.uncurry K) (t₀, t₀) := hK_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (ε / 2) (by positivity)
    refine ⟨δ / 2, by positivity, fun {h} hh_ne hh_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh_dist
    have hconst_int : ∫ _ in t₀..(t₀ + h), K t₀ t₀ = h • K t₀ t₀ := by
      simp [intervalIntegral.integral_const]
    have hsub_int :
        h⁻¹ • (∫ τ in t₀..(t₀ + h), K (t₀ + h) τ) - K t₀ t₀ =
          h⁻¹ • ∫ τ in t₀..(t₀ + h), (K (t₀ + h) τ - K t₀ t₀) := by
      have hi1 : IntervalIntegrable (fun τ : ℝ ↦ K (t₀ + h) τ) volume t₀ (t₀ + h) :=
        (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₀ (t₀ + h)
      rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const, hconst_int,
        smul_sub, inv_smul_smul₀ hh_ne]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hsub_int,
      norm_smul, Real.norm_eq_abs, abs_inv]
    have hle_ker : ∀ τ ∈ uIoc t₀ (t₀ + h), ‖K (t₀ + h) τ - K t₀ t₀‖ ≤ ε / 2 := by
      intro τ hτ
      have hτ_mem : τ ∈ uIcc t₀ (t₀ + h) := Ioc_subset_Icc_self hτ
      have hτ_abs : |τ - t₀| ≤ |h| := by
        rcases le_total t₀ (t₀ + h) with hle | hle
        · rw [uIcc_of_le hle] at hτ_mem
          rw [abs_of_nonneg (by linarith [hτ_mem.1]), abs_of_nonneg (by linarith)]
          linarith [hτ_mem.2]
        · rw [uIcc_of_ge hle] at hτ_mem
          rw [abs_of_nonpos (by linarith [hτ_mem.2]), abs_of_nonpos (by linarith)]
          linarith [hτ_mem.1]
      have hdist_pair : dist (t₀ + h, τ) (t₀, t₀) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt (by linarith) (lt_of_le_of_lt hτ_abs (by linarith))
      have hdist_le : dist (Function.uncurry K (t₀ + h, τ)) (Function.uncurry K (t₀, t₀)) ≤ ε / 2 :=
        (hδ hdist_pair).le
      dsimp only [Function.uncurry_apply_pair] at hdist_le
      rwa [dist_eq_norm] at hdist_le
    calc
      |h|⁻¹ * ‖∫ τ in t₀..(t₀ + h), (K (t₀ + h) τ - K t₀ t₀)‖
          ≤ |h|⁻¹ * ((ε / 2) * |(t₀ + h) - t₀|) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.norm_integral_le_of_norm_le_const hle_ker)
              (inv_nonneg.mpr (abs_nonneg _))
      _ = |h|⁻¹ * ((ε / 2) * |h|) := by rw [add_sub_cancel_left]
      _ = (ε / 2) * (|h|⁻¹ * |h|) := by ring
      _ = ε / 2 := by
            rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh_ne), mul_one]
      _ < ε := half_lt_self hε
  have hsum_lim :
      Tendsto (fun h : ℝ ↦
        ‖h⁻¹ • (∫ τ in t₀..(t₀ + h), K (t₀ + h) τ) - K t₀ t₀‖ +
        ‖h⁻¹ • ((∫ τ in (0 : ℝ)..t₀, K (t₀ + h) τ) - ∫ τ in (0 : ℝ)..t₀, K t₀ τ) -
          ∫ τ in (0 : ℝ)..t₀, K_t t₀ τ‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hterm1.add hpart_t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [hsplit h hh]
  exact norm_add_le _ _

/-- **Strong and distributional solution on `[-T, T]`** to the 1D semilinear wave Cauchy problem
`\partial_t^2 u - \partial_x^2 u = \sigma_{\mathrm{sign}} u^p` (`\eqref{eq:1DNLW}`):
`u ∈ C([-T, T], H^s_Γ(ℝ)) ∩ C^1([-T, T], H^{s-1}_Γ(ℝ))` satisfies `u 0 = u₀`, has continuous
velocity `du ∈ C([-T, T], H^{s-1}_Γ(ℝ))` with `du 0 = u₁` and `∂_t u = du` in `H^{s-1}_Γ(ℝ)`,
and satisfies `\partial_t^2 u(t) - \partial_x^2 u(t) = \sigma_{\mathrm{sign}} u(t)^p`
in `H^{s-2}_Γ(ℝ)` (and hence in `𝓢'(Space1D, ℂ)`) for every `t ∈ [-T, T]`. -/
def IsWaveSolution1D {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    (σ_sign : ℝ) (u₀ : ConeSobolevSpace Space1D Γ s)
    (u₁ : ConeSobolevSpace Space1D Γ (s - 1))
    (T : ℝ) (u : ℝ → ConeSobolevSpace Space1D Γ s) : Prop :=
  ContinuousOn u (Set.Icc (-T) T) ∧
    u 0 = u₀ ∧
    ∃ (du : ℝ → ConeSobolevSpace Space1D Γ (s - 1)),
      ContinuousOn du (Set.Icc (-T) T) ∧
      du 0 = u₁ ∧
      (∀ t ∈ Set.Icc (-T) T,
        HasDerivWithinAt (fun τ : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (u τ))
          (du t) (Set.Icc (-T) T) t) ∧
      (∀ t ∈ Set.Icc (-T) T,
        HasDerivWithinAt (fun τ : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du τ))
          (spatialLaplacianConeOp s (u t) +
            σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (conePowerOp hadm hΓ (u t)))
          (Set.Icc (-T) T) t)

/-- In `𝓢'(Space1D, ℂ)`, `spatialLaplacianConeOp s u` agrees with the iterated distributional
spatial derivative `∂_x² u`. -/
theorem spatialLaplacianConeOp_toDistr_eq_lineDerivOp {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    ((spatialLaplacianConeOp s u).1 : 𝓢'(Space1D, ℂ)) =
      ∂_{(EuclideanSpace.single 0 (1 : ℝ) : Space1D)}
        (∂_{(EuclideanSpace.single 0 (1 : ℝ) : Space1D)} (u.1 : 𝓢'(Space1D, ℂ))) := by
  let e : Space1D := EuclideanSpace.single 0 (1 : ℝ)
  apply (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).injective
  rw [fourierEquiv_apply, fourierEquiv_apply]
  have hg_inner : (fun ξ : Space1D ↦ (inner ℝ ξ e : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (by fun_prop)
  have hmul :
      laplacianMultiplier1D =
        (2 * ↑Real.pi * I * (2 * ↑Real.pi * I)) •
          ((fun ξ : Space1D ↦ (inner ℝ ξ e : ℂ)) * fun ξ : Space1D ↦ (inner ℝ ξ e : ℂ)) := by
    funext ξ
    simp only [laplacianMultiplier1D_def, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      e, EuclideanSpace.inner_single_right, conj_trivial]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [spatialLaplacianConeOp_toDistr, TemperedDistribution.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    TemperedDistribution.fourier_lineDerivOp_eq,
    TemperedDistribution.fourier_lineDerivOp_eq,
    map_smul, smul_smul,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg_inner hg_inner,
    ← smul_apply,
    ← TemperedDistribution.smulLeftCLM_smul (hg_inner.mul hg_inner),
    hmul]

private theorem continuous_prod_eval_aux {X A B C : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (Φ : A × B → C) (hΦ : Continuous Φ)
    (f : X → A) (hf : Continuous f) (g : X → B) (hg : Continuous g) :
    Continuous (fun x ↦ Φ (f x, g x)) :=
  hΦ.comp (hf.prodMk hg)

private theorem continuous_cosWaveOp_uncurry {Γ : ProperCone ℝ Space1D} (s : ℝ) :
    Continuous (fun q : ℝ × ConeSobolevSpace Space1D Γ s ↦ cosWaveOp s q.1 q.2) := by
  rw [continuous_iff_seqContinuous]
  intro pn p₀ hpn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let lhs : ℕ → ℝ := fun n ↦ ‖cosWaveOp s (pn n).1 (pn n).2 - cosWaveOp s p₀.1 p₀.2‖
  let rhs : ℕ → ℝ := fun n ↦
    ‖(pn n).2 - p₀.2‖ + ‖cosWaveOp s (pn n).1 p₀.2 - cosWaveOp s p₀.1 p₀.2‖
  change Tendsto lhs atTop (𝓝 0)
  have hdecomp : ∀ n, lhs n ≤ rhs n := fun n ↦ by
    dsimp only [lhs, rhs]
    have htri :
        ‖cosWaveOp s (pn n).1 (pn n).2 - cosWaveOp s p₀.1 p₀.2‖ ≤
          ‖cosWaveOp s (pn n).1 (pn n).2 - cosWaveOp s (pn n).1 p₀.2‖ +
            ‖cosWaveOp s (pn n).1 p₀.2 - cosWaveOp s p₀.1 p₀.2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hab :
        ‖cosWaveOp s (pn n).1 (pn n).2 - cosWaveOp s (pn n).1 p₀.2‖ ≤ ‖(pn n).2 - p₀.2‖ := by
      rw [← map_sub]
      exact norm_cosWaveOp_le s (pn n).1 _
    linarith
  have h1 : Tendsto (fun n ↦ ‖(pn n).2 - p₀.2‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_snd.tendsto p₀).comp hpn)
  have h2 : Tendsto (fun n ↦ ‖cosWaveOp s (pn n).1 p₀.2 - cosWaveOp s p₀.1 p₀.2‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((continuous_cosWaveOp s p₀.2).tendsto p₀.1).comp ((continuous_fst.tendsto p₀).comp hpn))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [rhs] using h1.add h2) (fun _ ↦ norm_nonneg _) hdecomp

private def duhamelVelocity1D {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    (σ_sign : ℝ) (u₀ : ConeSobolevSpace Space1D Γ s)
    (u₁ : ConeSobolevSpace Space1D Γ (s - 1))
    (T : ℝ) (u : ℝ → ConeSobolevSpace Space1D Γ s) (t : ℝ) :
    ConeSobolevSpace Space1D Γ (s - 1) :=
  cosDerivWaveOp s t u₀ + cosWaveOp (s - 1) t u₁ +
    σ_sign • ∫ τ in (0 : ℝ)..t,
      cosWaveOp (s - 1) (t - τ) (conePowerOp hadm hΓ (u (max (-T) (min T τ))))

private theorem continuous_duhamelCosKernel {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    {T : ℝ} {u : ℝ → ConeSobolevSpace Space1D Γ s}
    (hu_cont : ContinuousOn u (Set.Icc (-T) T)) (hT_nonneg : 0 ≤ T) :
    Continuous (fun q : ℝ × ℝ ↦
      cosWaveOp (s - 1) (q.1 - q.2) (conePowerOp hadm hΓ (u (max (-T) (min T q.2))))) := by
  let clamp : ℝ → ℝ := fun τ ↦ max (-T) (min T τ)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hu_ext_cont : Continuous (fun τ ↦ u (clamp τ)) :=
    hu_cont.comp_continuous hclamp_cont fun τ ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hf_ext_cont : Continuous (fun τ ↦ conePowerOp hadm hΓ (u (clamp τ))) :=
    (continuous_conePowerOp hadm hΓ).comp hu_ext_cont
  exact continuous_prod_eval_aux
    (fun q : ℝ × ConeSobolevSpace Space1D Γ (s - 1) ↦ cosWaveOp (s - 1) q.1 q.2)
    (continuous_cosWaveOp_uncurry (s - 1))
    (fun q : ℝ × ℝ ↦ q.1 - q.2) (continuous_fst.sub continuous_snd)
    (fun q : ℝ × ℝ ↦ conePowerOp hadm hΓ (u (clamp q.2))) (hf_ext_cont.comp continuous_snd)

private theorem duhamelVelocity1D_continuousOn {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    {hadm : LowRegularityAdmissible p s} {hΓ : IsAcuteCone Γ}
    (σ_sign : ℝ) (u₀ : ConeSobolevSpace Space1D Γ s)
    (u₁ : ConeSobolevSpace Space1D Γ (s - 1))
    (T : ℝ) (u : ℝ → ConeSobolevSpace Space1D Γ s)
    (hu_cont : ContinuousOn u (Set.Icc (-T) T)) (hT_nonneg : 0 ≤ T) :
    ContinuousOn (duhamelVelocity1D hadm hΓ σ_sign u₀ u₁ T u) (Set.Icc (-T) T) := by
  have hK₁t_cont := continuous_duhamelCosKernel hadm hΓ hu_cont hT_nonneg
  have hJ₁_cont : Continuous (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t,
      cosWaveOp (s - 1) (t - τ) (conePowerOp hadm hΓ (u (max (-T) (min T τ))))) :=
    continuous_parametric_intervalIntegral_aux _ hK₁t_cont
  exact ((continuous_cosDerivWaveOp s u₀).add (continuous_cosWaveOp (s - 1) u₁) |>.add
    (hJ₁_cont.const_smul σ_sign)).continuousOn

private theorem duhamelVelocity1D_firstDeriv {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    {hadm : LowRegularityAdmissible p s} {hΓ : IsAcuteCone Γ}
    {σ_sign : ℝ} {u₀ : ConeSobolevSpace Space1D Γ s}
    {u₁ : ConeSobolevSpace Space1D Γ (s - 1)}
    {T : ℝ} {u : ℝ → ConeSobolevSpace Space1D Γ s}
    (hu : IsDuhamelWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u) (hT_nonneg : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    HasDerivWithinAt (fun τ : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (u τ))
      (duhamelVelocity1D hadm hΓ σ_sign u₀ u₁ T u t) (Set.Icc (-T) T) t := by
  let I_T : Set ℝ := Set.Icc (-T) T
  let clamp : ℝ → ℝ := fun τ ↦ max (-T) (min T τ)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_eq : ∀ τ ∈ I_T, clamp τ = τ := fun τ hτ ↦ by
    dsimp [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let f_ext : ℝ → ConeSobolevSpace Space1D Γ (s - 1) :=
    fun τ ↦ conePowerOp hadm hΓ (u (clamp τ))
  have hf_ext_cont : Continuous f_ext :=
    (continuous_conePowerOp hadm hΓ).comp (hu.1.comp_continuous hclamp_cont fun τ ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hf_ext_eq : ∀ τ ∈ I_T, f_ext τ = conePowerOp hadm hΓ (u τ) := fun τ hτ ↦ by
    dsimp [f_ext]; rw [hclamp_eq τ hτ]
  let emb1 : ConeSobolevSpace Space1D Γ s →L[ℂ] ConeSobolevSpace Space1D Γ (s - 1) :=
    coneSobolevEmbed (by linarith : s - 1 ≤ s)
  let K₁ : ℝ → ℝ → ConeSobolevSpace Space1D Γ (s - 1) :=
    fun r τ ↦ emb1 (sincWaveOp s (r - τ) (f_ext τ))
  let K₁_t : ℝ → ℝ → ConeSobolevSpace Space1D Γ (s - 1) :=
    fun r τ ↦ cosWaveOp (s - 1) (r - τ) (f_ext τ)
  have hK₁_cont : Continuous (Function.uncurry K₁) :=
    emb1.continuous.comp (continuous_prod_eval_aux
      (fun q : ℝ × ConeSobolevSpace Space1D Γ (s - 1) ↦ sincWaveOp s q.1 q.2)
      (continuous_sincWaveOp_uncurry s)
      (fun q : ℝ × ℝ ↦ q.1 - q.2) (continuous_fst.sub continuous_snd)
      (fun q : ℝ × ℝ ↦ f_ext q.2) (hf_ext_cont.comp continuous_snd))
  have hK₁t_cont : Continuous (Function.uncurry K₁_t) :=
    continuous_duhamelCosKernel hadm hΓ hu.1 hT_nonneg
  have hK₁_deriv : ∀ r τ : ℝ, HasDerivAt (fun x : ℝ ↦ K₁ x τ) (K₁_t r τ) r := fun r τ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - τ) 1 r := (hasDerivAt_id r).sub_const τ
    have hd := (hasDerivAt_sincWaveOp s (f_ext τ) (r - τ)).scomp r hsub
    rw [one_smul] at hd
    exact hd
  have hd1 : HasDerivAt (fun r : ℝ ↦ emb1 (cosWaveOp s r u₀)) (cosDerivWaveOp s t u₀) t :=
    hasDerivAt_cosWaveOp s u₀ t
  have hd2 : HasDerivAt (fun r : ℝ ↦ emb1 (sincWaveOp s r u₁)) (cosWaveOp (s - 1) t u₁) t :=
    hasDerivAt_sincWaveOp s u₁ t
  have hd3_raw := hasDerivAt_parametric_intervalIntegral_diag K₁ K₁_t hK₁_cont hK₁t_cont
    hK₁_deriv t
  have hK₁_diag : K₁ t t = 0 := by
    dsimp [K₁]; rw [sub_self, sincWaveOp_zero, map_zero]
  rw [hK₁_diag, zero_add] at hd3_raw
  have hd_all :
      HasDerivAt
        (fun r : ℝ ↦ emb1 (cosWaveOp s r u₀) + emb1 (sincWaveOp s r u₁) +
          σ_sign • ∫ τ in (0 : ℝ)..r, K₁ r τ)
        (duhamelVelocity1D hadm hΓ σ_sign u₀ u₁ T u t) t :=
    (hd1.add hd2).add (hd3_raw.const_smul σ_sign)
  refine hd_all.hasDerivWithinAt.congr ?_ ?_
  · intro r hr
    rw [hu.2 r hr, map_add, map_add]
    have hsm : emb1 (σ_sign • ∫ τ in (0 : ℝ)..r, sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u τ))) =
        σ_sign • emb1 (∫ τ in (0 : ℝ)..r, sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u τ))) :=
      (emb1.restrictScalars ℝ).map_smul σ_sign _
    rw [hsm]
    congr 1; congr 1
    have hint_ker : IntervalIntegrable (fun τ : ℝ ↦
        sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u τ))) volume 0 r :=
      intervalIntegrable_duhamelKernel hadm hΓ hu.1 (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr)
    have hcomm := (emb1.restrictScalars ℝ).intervalIntegral_comp_comm hint_ker
    change ∫ τ in (0 : ℝ)..r, emb1 (sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u τ))) =
      emb1 (∫ τ in (0 : ℝ)..r, sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u τ))) at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ I_T := (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr) hτ
    dsimp [K₁]; rw [hf_ext_eq τ hτ_mem]
  · rw [hu.2 t ht, map_add, map_add]
    have hsm : emb1 (σ_sign • ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) =
        σ_sign • emb1 (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) :=
      (emb1.restrictScalars ℝ).map_smul σ_sign _
    rw [hsm]
    congr 1; congr 1
    have hint_ker : IntervalIntegrable (fun τ : ℝ ↦
        sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) volume 0 t :=
      intervalIntegrable_duhamelKernel hadm hΓ hu.1 (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht)
    have hcomm := (emb1.restrictScalars ℝ).intervalIntegral_comp_comm hint_ker
    change ∫ τ in (0 : ℝ)..t, emb1 (sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) =
      emb1 (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ I_T := (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht) hτ
    dsimp [K₁]; rw [hf_ext_eq τ hτ_mem]

private theorem duhamelVelocity1D_secondDeriv {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    {hadm : LowRegularityAdmissible p s} {hΓ : IsAcuteCone Γ}
    {σ_sign : ℝ} {u₀ : ConeSobolevSpace Space1D Γ s}
    {u₁ : ConeSobolevSpace Space1D Γ (s - 1)}
    {T : ℝ} {u : ℝ → ConeSobolevSpace Space1D Γ s}
    (hu : IsDuhamelWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u) (hT_nonneg : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    HasDerivWithinAt
      (fun τ : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1)
        (duhamelVelocity1D hadm hΓ σ_sign u₀ u₁ T u τ))
      (spatialLaplacianConeOp s (u t) +
        σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (conePowerOp hadm hΓ (u t)))
      (Set.Icc (-T) T) t := by
  let I_T : Set ℝ := Set.Icc (-T) T
  let clamp : ℝ → ℝ := fun τ ↦ max (-T) (min T τ)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_eq : ∀ τ ∈ I_T, clamp τ = τ := fun τ hτ ↦ by
    dsimp [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  have hu_ext_cont : Continuous (fun τ ↦ u (clamp τ)) :=
    hu.1.comp_continuous hclamp_cont fun τ ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let f_ext : ℝ → ConeSobolevSpace Space1D Γ (s - 1) :=
    fun τ ↦ conePowerOp hadm hΓ (u (clamp τ))
  have hf_ext_cont : Continuous f_ext := (continuous_conePowerOp hadm hΓ).comp hu_ext_cont
  have hf_ext_eq : ∀ τ ∈ I_T, f_ext τ = conePowerOp hadm hΓ (u τ) := fun τ hτ ↦ by
    dsimp [f_ext]; rw [hclamp_eq τ hτ]
  let emb2 : ConeSobolevSpace Space1D Γ (s - 1) →L[ℂ] ConeSobolevSpace Space1D Γ (s - 2) :=
    coneSobolevEmbed (by linarith : s - 2 ≤ s - 1)
  let K₁_t : ℝ → ℝ → ConeSobolevSpace Space1D Γ (s - 1) :=
    fun r τ ↦ cosWaveOp (s - 1) (r - τ) (f_ext τ)
  have hK₁t_cont : Continuous (Function.uncurry K₁_t) :=
    continuous_duhamelCosKernel hadm hΓ hu.1 hT_nonneg
  let K₂ : ℝ → ℝ → ConeSobolevSpace Space1D Γ (s - 2) := fun r τ ↦ emb2 (K₁_t r τ)
  let K₂_t : ℝ → ℝ → ConeSobolevSpace Space1D Γ (s - 2) :=
    fun r τ ↦ spatialLaplacianConeOp s (sincWaveOp s (r - τ) (f_ext τ))
  have hK₂_cont : Continuous (Function.uncurry K₂) := emb2.continuous.comp hK₁t_cont
  have hK₂t_cont : Continuous (Function.uncurry K₂_t) :=
    (spatialLaplacianConeOp s).continuous.comp (continuous_prod_eval_aux
      (fun q : ℝ × ConeSobolevSpace Space1D Γ (s - 1) ↦ sincWaveOp s q.1 q.2)
      (continuous_sincWaveOp_uncurry s)
      (fun q : ℝ × ℝ ↦ q.1 - q.2) (continuous_fst.sub continuous_snd)
      (fun q : ℝ × ℝ ↦ f_ext q.2) (hf_ext_cont.comp continuous_snd))
  have hK₂_deriv : ∀ r τ : ℝ, HasDerivAt (fun t' : ℝ ↦ K₂ t' τ) (K₂_t r τ) r := fun r τ ↦ by
    have hsub : HasDerivAt (fun t' : ℝ ↦ t' - τ) 1 r := (hasDerivAt_id r).sub_const τ
    have hd := (hasDerivAt_cosWaveOp_sub_one s (f_ext τ) (r - τ)).scomp r hsub
    rw [one_smul] at hd
    exact hd
  have hd1 :
      HasDerivAt (fun r : ℝ ↦ emb2 (cosDerivWaveOp s r u₀))
        (spatialLaplacianConeOp s (cosWaveOp s t u₀)) t :=
    hasDerivAt_cosDerivWaveOp s u₀ t
  have hd2 :
      HasDerivAt (fun r : ℝ ↦ emb2 (cosWaveOp (s - 1) r u₁))
        (spatialLaplacianConeOp s (sincWaveOp s t u₁)) t :=
    hasDerivAt_cosWaveOp_sub_one s u₁ t
  have hd3_raw := hasDerivAt_parametric_intervalIntegral_diag K₂ K₂_t hK₂_cont hK₂t_cont
    hK₂_deriv t
  have hK₂_diag : K₂ t t = emb2 (conePowerOp hadm hΓ (u t)) := by
    dsimp [K₂, K₁_t]; rw [sub_self, cosWaveOp_zero, hf_ext_eq t ht]
  rw [hK₂_diag] at hd3_raw
  have hd_all :
      HasDerivAt (fun r : ℝ ↦ emb2 (duhamelVelocity1D hadm hΓ σ_sign u₀ u₁ T u r))
        (spatialLaplacianConeOp s (cosWaveOp s t u₀) +
          spatialLaplacianConeOp s (sincWaveOp s t u₁) +
          σ_sign • (emb2 (conePowerOp hadm hΓ (u t)) + ∫ τ in (0 : ℝ)..t, K₂_t t τ)) t := by
    have hfun : (fun r : ℝ ↦ emb2 (duhamelVelocity1D hadm hΓ σ_sign u₀ u₁ T u r)) =
        fun r : ℝ ↦ emb2 (cosDerivWaveOp s r u₀) + emb2 (cosWaveOp (s - 1) r u₁) +
          σ_sign • ∫ τ in (0 : ℝ)..r, K₂ r τ := by
      funext r
      dsimp [duhamelVelocity1D]
      rw [map_add, map_add]
      have hsm : emb2 (σ_sign • ∫ τ in (0 : ℝ)..r, K₁_t r τ) =
          σ_sign • emb2 (∫ τ in (0 : ℝ)..r, K₁_t r τ) :=
        (emb2.restrictScalars ℝ).map_smul σ_sign _
      change emb2 ((cosDerivWaveOp s r) u₀) + emb2 ((cosWaveOp (s - 1) r) u₁) +
          emb2 (σ_sign • ∫ τ in (0 : ℝ)..r, K₁_t r τ) =
        emb2 ((cosDerivWaveOp s r) u₀) + emb2 ((cosWaveOp (s - 1) r) u₁) +
          σ_sign • ∫ τ in (0 : ℝ)..r, K₂ r τ
      rw [hsm]
      congr 1; congr 1
      have hint_k1 : IntervalIntegrable (fun τ : ℝ ↦ K₁_t r τ) volume 0 r :=
        intervalIntegrable_comp_prod_aux (fun q ↦ cosWaveOp (s - 1) q.1 q.2)
          (continuous_cosWaveOp_uncurry (s - 1)) (fun τ ↦ r - τ) f_ext
          (continuousOn_const.sub continuousOn_id) hf_ext_cont.continuousOn
      have hcomm := (emb2.restrictScalars ℝ).intervalIntegral_comp_comm hint_k1
      change ∫ τ in (0 : ℝ)..r, K₂ r τ = emb2 (∫ τ in (0 : ℝ)..r, K₁_t r τ) at hcomm
      exact hcomm.symm
    rw [hfun]
    exact (hd1.add hd2).add (hd3_raw.const_smul σ_sign)
  have hint_s : IntervalIntegrable (fun τ : ℝ ↦ sincWaveOp s (t - τ) (f_ext τ)) volume 0 t :=
    intervalIntegrable_duhamelKernel hadm hΓ hu_ext_cont.continuousOn (subset_univ _)
  have hlap_int :
      ∫ τ in (0 : ℝ)..t, K₂_t t τ =
        spatialLaplacianConeOp s (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (f_ext τ)) := by
    change ∫ τ in (0 : ℝ)..t, spatialLaplacianConeOp s (sincWaveOp s (t - τ) (f_ext τ)) =
      spatialLaplacianConeOp s (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (f_ext τ))
    exact ((spatialLaplacianConeOp s).restrictScalars ℝ).intervalIntegral_comp_comm hint_s
  have hker_eq :
      ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (f_ext τ) =
        ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ I_T := (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht) hτ
    rw [hf_ext_eq τ hτ_mem]
  have hK2_int :
      ∫ τ in (0 : ℝ)..t, K₂_t t τ =
        spatialLaplacianConeOp s
          (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) :=
    hlap_int.trans (congrArg (spatialLaplacianConeOp s) hker_eq)
  have hsm_lap :
      σ_sign • spatialLaplacianConeOp s
          (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) =
        spatialLaplacianConeOp s
          (σ_sign • ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) :=
    ((spatialLaplacianConeOp s).restrictScalars ℝ).map_smul σ_sign _ |>.symm
  have hcoe_smul :
      ∀ (c : ℝ) (x : ConeSobolevSpace Space1D Γ (s - 2)),
        ((c • x : ConeSobolevSpace Space1D Γ (s - 2)) : H^{s - 2}(Space1D)) =
          c • (x : H^{s - 2}(Space1D)) :=
    fun _ _ ↦ rfl
  have hlap_u :
      spatialLaplacianConeOp s (u t) =
        spatialLaplacianConeOp s (cosWaveOp s t u₀) +
          spatialLaplacianConeOp s (sincWaveOp s t u₁) +
          σ_sign • spatialLaplacianConeOp s
            (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) := by
    rw [hu.2 t ht, map_add, map_add, hsm_lap]
  have hrhs_eq :
      spatialLaplacianConeOp s (cosWaveOp s t u₀) +
        spatialLaplacianConeOp s (sincWaveOp s t u₁) +
        σ_sign • (emb2 (conePowerOp hadm hΓ (u t)) + ∫ τ in (0 : ℝ)..t, K₂_t t τ) =
      spatialLaplacianConeOp s (u t) +
        σ_sign • emb2 (conePowerOp hadm hΓ (u t)) := by
    apply Subtype.ext
    have hlap_u_coe :
        ((spatialLaplacianConeOp s (u t) : ConeSobolevSpace Space1D Γ (s - 2)) :
            H^{s - 2}(Space1D)) =
          (spatialLaplacianConeOp s (cosWaveOp s t u₀)).1 +
            (spatialLaplacianConeOp s (sincWaveOp s t u₁)).1 +
            σ_sign • (spatialLaplacianConeOp s
              (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ)))).1 :=
      (congrArg Subtype.val hlap_u).trans (by simp only [Submodule.coe_add, hcoe_smul])
    have hK2_coe :
        ((∫ τ in (0 : ℝ)..t, K₂_t t τ : ConeSobolevSpace Space1D Γ (s - 2)) :
            H^{s - 2}(Space1D)) =
          (spatialLaplacianConeOp s
            (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ)))).1 :=
      congrArg Subtype.val hK2_int
    let t₁ : H^{s - 2}(Space1D) := (emb2 (conePowerOp hadm hΓ (u t))).1
    let t₂ : H^{s - 2}(Space1D) := (spatialLaplacianConeOp s
      (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ)))).1
    have hsm_add_bessel : σ_sign • (t₁ + t₂) = σ_sign • t₁ + σ_sign • t₂ := smul_add σ_sign t₁ t₂
    simp only [Submodule.coe_add, hcoe_smul]
    rw [hlap_u_coe, hK2_coe]
    change (spatialLaplacianConeOp s (cosWaveOp s t u₀)).1 +
        (spatialLaplacianConeOp s (sincWaveOp s t u₁)).1 + σ_sign • (t₁ + t₂) =
      (spatialLaplacianConeOp s (cosWaveOp s t u₀)).1 +
        (spatialLaplacianConeOp s (sincWaveOp s t u₁)).1 + σ_sign • t₂ + σ_sign • t₁
    rw [hsm_add_bessel]
    abel
  exact (hd_all.congr_deriv hrhs_eq).hasDerivWithinAt

/-- Every Duhamel mild solution `u ∈ C([-T, T], H^s_Γ(ℝ))` on `[-T, T]` (`0 ≤ T`) automatically
belongs to `C^1([-T, T], H^{s-1}_Γ(ℝ))` with `u(0) = u₀`, `∂_t u(0) = u₁`, and solves
`\partial_t^2 u - \partial_x^2 u = \sigma_{\mathrm{sign}} u^p` in `H^{s-2}_Γ(ℝ)`
(`\eqref{eq:1DNLW}`). -/
theorem duhamelWaveSolution1D_mem_C1_and_pde
    {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    {hadm : LowRegularityAdmissible p s} {hΓ : IsAcuteCone Γ}
    {σ_sign : ℝ} {u₀ : ConeSobolevSpace Space1D Γ s}
    {u₁ : ConeSobolevSpace Space1D Γ (s - 1)}
    {T : ℝ} (hT_nonneg : 0 ≤ T) {u : ℝ → ConeSobolevSpace Space1D Γ s}
    (hu : IsDuhamelWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u) :
    IsWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u := by
  have hu0 : u 0 = u₀ := by
    rw [hu.2 0 ⟨by linarith, by linarith⟩, cosWaveOp_zero, sincWaveOp_zero, add_zero,
      intervalIntegral.integral_same, smul_zero, add_zero]
  refine ⟨hu.1, hu0, duhamelVelocity1D hadm hΓ σ_sign u₀ u₁ T u,
    duhamelVelocity1D_continuousOn σ_sign u₀ u₁ T u hu.1 hT_nonneg,
    ?_,
    fun _ ht ↦ duhamelVelocity1D_firstDeriv hu hT_nonneg ht,
    fun _ ht ↦ duhamelVelocity1D_secondDeriv hu hT_nonneg ht⟩
  dsimp [duhamelVelocity1D]
  rw [cosDerivWaveOp_zero, cosWaveOp_zero, zero_add, intervalIntegral.integral_same,
    smul_zero, add_zero]

private theorem coneSobolevEmbed_injective {Γ : ProperCone ℝ Space1D} {s' s : ℝ} (h : s' ≤ s) :
    Function.Injective (coneSobolevEmbed (Γ := Γ) h) := by
  intro x y hxy
  apply Subtype.ext
  apply besselPotentialSpace_toDistr_injective
  rw [← coneSobolevEmbed_toDistr h x, ← coneSobolevEmbed_toDistr h y, hxy]

private theorem emb20_cosWaveOp_eq {Γ : ProperCone ℝ Space1D} (s r : ℝ)
    (w : ConeSobolevSpace Space1D Γ s) :
    coneSobolevEmbed (by linarith : s - 2 ≤ s) (cosWaveOp s r w) =
      coneSobolevEmbed (by linarith : s - 2 ≤ s - 1)
        (cosWaveOp (s - 1) r (coneSobolevEmbed (by linarith : s - 1 ≤ s) w)) := by
  apply Subtype.ext; ext
  rw [coneSobolevEmbed_toDistr, cosWaveOp_toDistr, coneSobolevEmbed_toDistr,
    cosWaveOp_toDistr, coneSobolevEmbed_toDistr]

private theorem emb20_sincWaveOp_eq {Γ : ProperCone ℝ Space1D} (s r : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) :
    coneSobolevEmbed (by linarith : s - 2 ≤ s) (sincWaveOp s r v) =
      coneSobolevEmbed (by linarith : s - 2 ≤ s - 1)
        (sincWaveOp (s - 1) r
          (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
            (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) v))) := by
  apply Subtype.ext; ext
  rw [coneSobolevEmbed_toDistr, sincWaveOp_toDistr, coneSobolevEmbed_toDistr,
    sincWaveOp_toDistr, coneSobolevEmbed_toDistr, coneSobolevEmbed_toDistr]

private theorem emb11_cosWaveOp_emb2_eq {Γ : ProperCone ℝ Space1D} (s r : ℝ)
    (z : ConeSobolevSpace Space1D Γ (s - 1)) :
    coneSobolevEmbed (by linarith : s - 2 ≤ (s - 1) - 1)
        (cosWaveOp ((s - 1) - 1) r
          (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
            (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) z))) =
      coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (cosWaveOp (s - 1) r z) := by
  apply Subtype.ext; ext
  rw [coneSobolevEmbed_toDistr, cosWaveOp_toDistr, coneSobolevEmbed_toDistr,
    coneSobolevEmbed_toDistr, coneSobolevEmbed_toDistr, cosWaveOp_toDistr]

private theorem emb2_sincWaveOp_spatialLaplacian_eq {Γ : ProperCone ℝ Space1D} (s r : ℝ)
    (w : ConeSobolevSpace Space1D Γ s) :
    coneSobolevEmbed (by linarith : s - 2 ≤ s - 1)
        (sincWaveOp (s - 1) r
          (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
            (spatialLaplacianConeOp s w))) =
      coneSobolevEmbed (by linarith : s - 2 ≤ (s - 1) - 1)
        (cosDerivWaveOp (s - 1) r (coneSobolevEmbed (by linarith : s - 1 ≤ s) w)) := by
  rw [cosDerivWaveOp_eq_spatialLaplacian_sincWaveOp s r
    (coneSobolevEmbed (by linarith : s - 1 ≤ s) w)]
  apply Subtype.ext; ext
  rw [coneSobolevEmbed_toDistr, sincWaveOp_toDistr, coneSobolevEmbed_toDistr,
    spatialLaplacianConeOp_toDistr, spatialLaplacianConeOp_toDistr, sincWaveOp_toDistr,
    coneSobolevEmbed_toDistr,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      hasTemperateGrowth_laplacianMultiplier1D (hasTemperateGrowth_sincMultiplier r),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_sincMultiplier r) hasTemperateGrowth_laplacianMultiplier1D,
    mul_comm]

private theorem coneSobolevSpace_ext_toDistr {Γ : ProperCone ℝ Space1D} {s : ℝ}
    {x y : ConeSobolevSpace Space1D Γ s}
    (h : (x.1 : 𝓢'(Space1D, ℂ)) = (y.1 : 𝓢'(Space1D, ℂ))) : x = y :=
  Subtype.ext (besselPotentialSpace_toDistr_injective h)

private theorem hasDerivWithinAt_clm_apply
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : ℝ → X →L[ℂ] Y) {C_A : ℝ}
    {y : ℝ → X} {y' : X} {S : Set ℝ} {τ : ℝ}
    (hA_bound : ∀ r : ℝ, |r - τ| ≤ 1 → ∀ x : X, ‖A r x‖ ≤ C_A * ‖x‖)
    (hA_cont : ∀ x : X, Continuous (fun r : ℝ ↦ A r x))
    (hy : HasDerivWithinAt y y' S τ)
    {Ay' : Y} (hA_deriv : HasDerivAt (fun r : ℝ ↦ A r (y τ)) Ay' τ) :
    HasDerivWithinAt (fun r : ℝ ↦ A r (y r)) (Ay' + A τ y') S τ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun r : ℝ ↦ ‖slope (fun r ↦ A r (y τ)) τ r - Ay'‖)
      (𝓝[S \ {τ}] τ) (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope.mp hA_deriv)
    exact h0.mono_left (nhdsWithin_mono τ fun _ h ↦ h.2)
  have h2 : Tendsto (fun r : ℝ ↦ C_A * ‖slope y τ r - y'‖)
      (𝓝[S \ {τ}] τ) (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hy)
    simpa using tendsto_const_nhds.mul h0
  have h3 : Tendsto (fun r : ℝ ↦ ‖A r y' - A τ y'‖) (𝓝[S \ {τ}] τ) (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp ((hA_cont y').tendsto τ)
    exact h0.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun r : ℝ ↦
      ‖slope (fun r ↦ A r (y τ)) τ r - Ay'‖ +
        (C_A * ‖slope y τ r - y'‖ + ‖A r y' - A τ y'‖))
      (𝓝[S \ {τ}] τ) (𝓝 0) := by
    simpa using h1.add (h2.add h3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  have hev_ball : ∀ᶠ r : ℝ in 𝓝[S \ {τ}] τ, |r - τ| ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds τ zero_lt_one)] with r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    exact hr.le
  filter_upwards [hev_ball] with r hr
  have hdecomp :
      slope (fun r ↦ A r (y r)) τ r - (Ay' + A τ y') =
        (slope (fun r ↦ A r (y τ)) τ r - Ay') +
          (A r (slope y τ r - y') + (A r y' - A τ y')) := by
    simp only [slope_def_module]
    have hlin1 : A r (y r) - A τ (y τ) = A r (y r - y τ) + (A r (y τ) - A τ (y τ)) := by
      rw [map_sub]; abel
    have hlin2 : (r - τ)⁻¹ • A r (y r - y τ) = A r ((r - τ)⁻¹ • (y r - y τ)) :=
      ((A r).restrictScalars ℝ).map_smul (r - τ)⁻¹ (y r - y τ) |>.symm
    have hlin3 : A r ((r - τ)⁻¹ • (y r - y τ) - y') =
        A r ((r - τ)⁻¹ • (y r - y τ)) - A r y' := map_sub (A r) _ _
    rw [hlin1, smul_add, hlin2, hlin3]
    abel
  rw [hdecomp]
  have hb := hA_bound r hr (slope y τ r - y')
  have htri1 := norm_add_le (slope (fun r ↦ A r (y τ)) τ r - Ay')
    (A r (slope y τ r - y') + (A r y' - A τ y'))
  have htri2 := norm_add_le (A r (slope y τ r - y')) (A r y' - A τ y')
  linarith

private theorem duhamelBackwardPairing_cancel {Γ : ProperCone ℝ Space1D}
    (s r σ_sign : ℝ)
    (u_val : ConeSobolevSpace Space1D Γ s)
    (du_val f_val : ConeSobolevSpace Space1D Γ (s - 1)) :
    coneSobolevEmbed (by linarith : s - 2 ≤ (s - 1) - 1)
      ((-cosDerivWaveOp (s - 1) r (coneSobolevEmbed (by linarith : s - 1 ≤ s) u_val) +
          coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1) (cosWaveOp (s - 1) r du_val)) +
        (-cosWaveOp ((s - 1) - 1) r
            (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
              (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) du_val)) +
          coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
            (sincWaveOp (s - 1) r
              (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
                (spatialLaplacianConeOp s u_val +
                  σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) f_val))))) =
      σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s) (sincWaveOp s r f_val) := by
  apply coneSobolevSpace_ext_toDistr
  have hsm : ∀ (s' : ℝ) (c : ℝ) (x : ConeSobolevSpace Space1D Γ s'),
      ((c • x : ConeSobolevSpace Space1D Γ s').1 : 𝓢'(Space1D, ℂ)) =
        c • (x.1 : 𝓢'(Space1D, ℂ)) := by
    intro s' c x
    have h1 : c • x = (c : ℂ) • x := (Complex.coe_smul c x).symm
    have h2 : c • (x.1 : 𝓢'(Space1D, ℂ)) = (c : ℂ) • (x.1 : 𝓢'(Space1D, ℂ)) :=
      (Complex.coe_smul c (x.1 : 𝓢'(Space1D, ℂ))).symm
    rw [h1, h2]
    exact BesselPotentialSpace.toDistr_smul (c : ℂ) x.1
  have hlap_distr :
      TemperedDistribution.fourierMultiplierCLM ℂ (sincMultiplier r)
          (TemperedDistribution.fourierMultiplierCLM ℂ laplacianMultiplier1D
            (u_val.1 : 𝓢'(Space1D, ℂ))) =
        TemperedDistribution.fourierMultiplierCLM ℂ (cosDerivMultiplier r)
          (u_val.1 : 𝓢'(Space1D, ℂ)) := by
    have h := congrArg (fun z : ConeSobolevSpace Space1D Γ (s - 2) ↦ (z.1 : 𝓢'(Space1D, ℂ)))
      (emb2_sincWaveOp_spatialLaplacian_eq s r u_val)
    simpa only [coneSobolevEmbed_toDistr, sincWaveOp_toDistr, spatialLaplacianConeOp_toDistr,
      cosDerivWaveOp_toDistr] using h
  have hadd_sm :
      ((spatialLaplacianConeOp s u_val +
          σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) f_val :
          ConeSobolevSpace Space1D Γ (s - 2)).1 : 𝓢'(Space1D, ℂ)) =
        ((spatialLaplacianConeOp s u_val).1 : 𝓢'(Space1D, ℂ)) +
          σ_sign • (f_val.1 : 𝓢'(Space1D, ℂ)) := by
    rw [Submodule.coe_add, BesselPotentialSpace.toDistr_add, hsm, coneSobolevEmbed_toDistr]
  have hsinc_sm :
      TemperedDistribution.fourierMultiplierCLM ℂ (sincMultiplier r)
          (σ_sign • (f_val.1 : 𝓢'(Space1D, ℂ))) =
        σ_sign • TemperedDistribution.fourierMultiplierCLM ℂ (sincMultiplier r)
          (f_val.1 : 𝓢'(Space1D, ℂ)) :=
    ((TemperedDistribution.fourierMultiplierCLM ℂ (sincMultiplier r)).restrictScalars ℝ).map_smul
      σ_sign _
  have ht1 :
      ((-cosDerivWaveOp (s - 1) r
          (coneSobolevEmbed (by linarith : s - 1 ≤ s) u_val)).1 : 𝓢'(Space1D, ℂ)) =
        -TemperedDistribution.fourierMultiplierCLM ℂ (cosDerivMultiplier r)
          (u_val.1 : 𝓢'(Space1D, ℂ)) := by
    rw [Submodule.coe_neg, BesselPotentialSpace.toDistr_neg,
      cosDerivWaveOp_toDistr, coneSobolevEmbed_toDistr]
  have ht2 :
      ((coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
          (cosWaveOp (s - 1) r du_val)).1 : 𝓢'(Space1D, ℂ)) =
        TemperedDistribution.fourierMultiplierCLM ℂ (cosMultiplier r)
          (du_val.1 : 𝓢'(Space1D, ℂ)) := by
    rw [coneSobolevEmbed_toDistr, cosWaveOp_toDistr]
  have ht3 :
      ((-cosWaveOp ((s - 1) - 1) r
          (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
            (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) du_val))).1 : 𝓢'(Space1D, ℂ)) =
        -TemperedDistribution.fourierMultiplierCLM ℂ (cosMultiplier r)
          (du_val.1 : 𝓢'(Space1D, ℂ)) := by
    rw [Submodule.coe_neg, BesselPotentialSpace.toDistr_neg,
      cosWaveOp_toDistr, coneSobolevEmbed_toDistr, coneSobolevEmbed_toDistr]
  have ht4 :
      ((coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
          (sincWaveOp (s - 1) r
            (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
              (spatialLaplacianConeOp s u_val +
                σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) f_val)))).1 :
          𝓢'(Space1D, ℂ)) =
        TemperedDistribution.fourierMultiplierCLM ℂ (cosDerivMultiplier r)
            (u_val.1 : 𝓢'(Space1D, ℂ)) +
          σ_sign • TemperedDistribution.fourierMultiplierCLM ℂ (sincMultiplier r)
            (f_val.1 : 𝓢'(Space1D, ℂ)) := by
    rw [coneSobolevEmbed_toDistr, sincWaveOp_toDistr, coneSobolevEmbed_toDistr,
      hadd_sm, map_add, spatialLaplacianConeOp_toDistr, hsinc_sm, hlap_distr]
  rw [coneSobolevEmbed_toDistr, Submodule.coe_add, BesselPotentialSpace.toDistr_add,
    Submodule.coe_add, BesselPotentialSpace.toDistr_add,
    Submodule.coe_add, BesselPotentialSpace.toDistr_add,
    ht1, ht2, ht3, ht4, hsm, coneSobolevEmbed_toDistr, sincWaveOp_toDistr]
  abel

private theorem hasDerivWithinAt_duhamelBackwardPairing_cos
    {Γ : ProperCone ℝ Space1D} {s t : ℝ} {I_T : Set ℝ}
    {u : ℝ → ConeSobolevSpace Space1D Γ s}
    {du : ℝ → ConeSobolevSpace Space1D Γ (s - 1)}
    {τ : ℝ}
    (hdu_first : HasDerivWithinAt
      (fun r : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (u r)) (du τ) I_T τ) :
    HasDerivWithinAt
      (fun r : ℝ ↦
        coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
          (cosWaveOp (s - 1) (t - r) (coneSobolevEmbed (by linarith : s - 1 ≤ s) (u r))))
      (-cosDerivWaveOp (s - 1) (t - τ) (coneSobolevEmbed (by linarith : s - 1 ≤ s) (u τ)) +
        coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1) (cosWaveOp (s - 1) (t - τ) (du τ)))
      I_T τ := by
  let emb_11_1 : ConeSobolevSpace Space1D Γ (s - 1) →L[ℂ]
      ConeSobolevSpace Space1D Γ ((s - 1) - 1) :=
    coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
  have hA₁_deriv :
      HasDerivAt
        (fun r : ℝ ↦ emb_11_1 (cosWaveOp (s - 1) (t - r)
          (coneSobolevEmbed (by linarith : s - 1 ≤ s) (u τ))))
        (-cosDerivWaveOp (s - 1) (t - τ) (coneSobolevEmbed (by linarith : s - 1 ≤ s) (u τ)))
        τ := by
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t
    have hd := (hasDerivAt_cosWaveOp (s - 1)
      (coneSobolevEmbed (by linarith : s - 1 ≤ s) (u τ)) (t - τ)).scomp τ hsub
    rw [neg_one_smul] at hd
    exact hd
  exact hasDerivWithinAt_clm_apply (C_A := 1)
    (fun r ↦ emb_11_1.comp (cosWaveOp (s - 1) (t - r)))
    (fun r _ x ↦ by
      change ‖emb_11_1 (cosWaveOp (s - 1) (t - r) x)‖ ≤ 1 * ‖x‖
      exact (norm_coneSobolevEmbed_le _ _).trans
        ((norm_cosWaveOp_le (s - 1) (t - r) x).trans (by rw [one_mul])))
    (fun x ↦ emb_11_1.continuous.comp
      ((continuous_cosWaveOp (s - 1) x).comp (continuous_const.sub continuous_id)))
    hdu_first hA₁_deriv

private theorem hasDerivWithinAt_duhamelBackwardPairing_sinc
    {Γ : ProperCone ℝ Space1D} {s t : ℝ} {I_T : Set ℝ}
    {du : ℝ → ConeSobolevSpace Space1D Γ (s - 1)}
    {rhs : ConeSobolevSpace Space1D Γ (s - 2)} {τ : ℝ}
    (hdu_second : HasDerivWithinAt
      (fun r : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du r)) rhs I_T τ) :
    HasDerivWithinAt
      (fun r : ℝ ↦
        coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
          (sincWaveOp (s - 1) (t - r)
            (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
              (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du r)))))
      (-cosWaveOp ((s - 1) - 1) (t - τ)
          (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
            (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du τ))) +
        coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
          (sincWaveOp (s - 1) (t - τ)
            (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2) rhs)))
      I_T τ := by
  let emb_11_1 : ConeSobolevSpace Space1D Γ (s - 1) →L[ℂ]
      ConeSobolevSpace Space1D Γ ((s - 1) - 1) :=
    coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
  let emb_2_11 : ConeSobolevSpace Space1D Γ (s - 2) →L[ℂ]
      ConeSobolevSpace Space1D Γ ((s - 1) - 1) :=
    coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
  have hA₂_deriv :
      HasDerivAt
        (fun r : ℝ ↦ emb_11_1 (sincWaveOp (s - 1) (t - r)
          (emb_2_11 (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du τ)))))
        (-cosWaveOp ((s - 1) - 1) (t - τ)
          (emb_2_11 (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du τ)))) τ := by
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t
    have hd := (hasDerivAt_sincWaveOp (s - 1)
      (emb_2_11 (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du τ))) (t - τ)).scomp τ hsub
    rw [neg_one_smul] at hd
    exact hd
  exact hasDerivWithinAt_clm_apply (C_A := 2 + |t - τ|)
    (fun r ↦ emb_11_1.comp ((sincWaveOp (s - 1) (t - r)).comp emb_2_11))
    (fun r hr z ↦ by
      change ‖emb_11_1 (sincWaveOp (s - 1) (t - r) (emb_2_11 z))‖ ≤ (2 + |t - τ|) * ‖z‖
      have htr : 1 + |t - r| ≤ 2 + |t - τ| := by
        have htri : |t - r| ≤ |t - τ| + |r - τ| := by
          have hsplit : t - r = (t - τ) - (r - τ) := by ring
          rw [hsplit]
          exact abs_sub _ _
        linarith
      calc
        ‖emb_11_1 (sincWaveOp (s - 1) (t - r) (emb_2_11 z))‖
            ≤ ‖sincWaveOp (s - 1) (t - r) (emb_2_11 z)‖ :=
              norm_coneSobolevEmbed_le _ _
        _ ≤ (1 + |t - r|) * ‖emb_2_11 z‖ := norm_sincWaveOp_le _ _ _
        _ ≤ (2 + |t - τ|) * ‖z‖ :=
              mul_le_mul htr (norm_coneSobolevEmbed_le _ z) (norm_nonneg _) (by positivity))
    (fun z ↦ emb_11_1.continuous.comp
      ((continuous_sincWaveOp (s - 1) (emb_2_11 z)).comp (continuous_const.sub continuous_id)))
    hdu_second hA₂_deriv

private theorem hasDerivWithinAt_duhamelBackwardPairing
    {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    {hadm : LowRegularityAdmissible p s} {hΓ : IsAcuteCone Γ}
    {σ_sign T t : ℝ} {u : ℝ → ConeSobolevSpace Space1D Γ s}
    {du : ℝ → ConeSobolevSpace Space1D Γ (s - 1)}
    (hdu_first : ∀ τ ∈ Set.Icc (-T) T,
      HasDerivWithinAt (fun r : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (u r))
        (du τ) (Set.Icc (-T) T) τ)
    (hdu_second : ∀ τ ∈ Set.Icc (-T) T,
      HasDerivWithinAt (fun r : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du r))
        (spatialLaplacianConeOp s (u τ) +
          σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (conePowerOp hadm hΓ (u τ)))
        (Set.Icc (-T) T) τ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-T) T) :
    HasDerivWithinAt
      (fun r : ℝ ↦
        coneSobolevEmbed (by linarith : s - 2 ≤ s) (cosWaveOp s (t - r) (u r)) +
          coneSobolevEmbed (by linarith : s - 2 ≤ s) (sincWaveOp s (t - r) (du r)))
      (σ_sign • coneSobolevEmbed (by linarith : s - 2 ≤ s)
        (sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))))
      (Set.Icc (-T) T) τ := by
  let emb_11_2 : ConeSobolevSpace Space1D Γ ((s - 1) - 1) →L[ℂ]
      ConeSobolevSpace Space1D Γ (s - 2) :=
    coneSobolevEmbed (by linarith : s - 2 ≤ (s - 1) - 1)
  have hd1 := hasDerivWithinAt_duhamelBackwardPairing_cos (t := t) (hdu_first τ hτ)
  have hd2 := hasDerivWithinAt_duhamelBackwardPairing_sinc (t := t) (hdu_second τ hτ)
  have hcomb :=
    ((emb_11_2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hd1.add hd2)).congr_deriv
      (duhamelBackwardPairing_cancel s (t - τ) σ_sign (u τ) (du τ) (conePowerOp hadm hΓ (u τ)))
  have hG_eq :
      (fun r : ℝ ↦
        coneSobolevEmbed (by linarith : s - 2 ≤ s) (cosWaveOp s (t - r) (u r)) +
          coneSobolevEmbed (by linarith : s - 2 ≤ s) (sincWaveOp s (t - r) (du r))) =
        fun r : ℝ ↦
          emb_11_2
            (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
                (cosWaveOp (s - 1) (t - r) (coneSobolevEmbed (by linarith : s - 1 ≤ s) (u r))) +
              coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1)
                (sincWaveOp (s - 1) (t - r)
                  (coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 2)
                    (coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (du r))))) := by
    funext r
    apply coneSobolevSpace_ext_toDistr
    simp only [emb_11_2, Submodule.coe_add, BesselPotentialSpace.toDistr_add,
      coneSobolevEmbed_toDistr, cosWaveOp_toDistr, sincWaveOp_toDistr]
  rw [hG_eq]
  exact hcomb

/-- Every strong/distributional solution `u` to `\partial_t^2 u - \partial_x^2 u =
\sigma_{\mathrm{sign}} u^p` (`IsWaveSolution1D`) on `[-T, T]` (`0 ≤ T`) satisfies the Duhamel
integral equation (`IsDuhamelWaveSolution1D`), proved by differentiating
`τ ↦ \cos((t-\tau)|D|) u(\tau) + \frac{\sin((t-\tau)|D|)}{|D|} \partial_t u(\tau)` in
`H^{s-2}_Γ(ℝ)` and integrating on `[0, t]`. -/
theorem isWaveSolution1D_to_isDuhamelWaveSolution1D
    {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    {hadm : LowRegularityAdmissible p s} {hΓ : IsAcuteCone Γ}
    {σ_sign : ℝ} {u₀ : ConeSobolevSpace Space1D Γ s}
    {u₁ : ConeSobolevSpace Space1D Γ (s - 1)}
    {T : ℝ} (hT_nonneg : 0 ≤ T) {u : ℝ → ConeSobolevSpace Space1D Γ s}
    (hu : IsWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u) :
    IsDuhamelWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u := by
  obtain ⟨hu_cont, hu0, du, _, hdu0, hdu_first, hdu_second⟩ := hu
  refine ⟨hu_cont, fun t ht ↦ ?_⟩
  let I_T : Set ℝ := Set.Icc (-T) T
  let emb20 : ConeSobolevSpace Space1D Γ s →L[ℂ] ConeSobolevSpace Space1D Γ (s - 2) :=
    coneSobolevEmbed (by linarith : s - 2 ≤ s)
  let G : ℝ → ConeSobolevSpace Space1D Γ (s - 2) :=
    fun r ↦ emb20 (cosWaveOp s (t - r) (u r)) + emb20 (sincWaveOp s (t - r) (du r))
  let F_rhs : ℝ → ConeSobolevSpace Space1D Γ (s - 2) :=
    fun τ ↦ σ_sign • emb20 (sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ)))
  have hG_deriv : ∀ τ ∈ I_T, HasDerivWithinAt G (F_rhs τ) I_T τ := fun τ hτ ↦
    hasDerivWithinAt_duhamelBackwardPairing hdu_first hdu_second hτ
  have hsub_uIcc : uIcc 0 t ⊆ I_T := uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht
  have hG_cont : ContinuousOn G (uIcc 0 t) := fun τ hτ ↦
    ((hG_deriv τ (hsub_uIcc hτ)).continuousWithinAt).mono hsub_uIcc
  have hG_hasDerivRight :
      ∀ τ ∈ Ioo (min (0 : ℝ) t) (max (0 : ℝ) t),
        HasDerivWithinAt G (F_rhs τ) (Ioi τ) τ := by
    intro τ hτ
    have hnhds : I_T ∈ 𝓝 τ :=
      Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2) (Ioo_subset_Icc_self.trans hsub_uIcc)
    exact ((hG_deriv τ (hsub_uIcc (Ioo_subset_Icc_self hτ))).hasDerivAt hnhds).hasDerivWithinAt
  have hint_ker : IntervalIntegrable (fun τ : ℝ ↦
      sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) volume 0 t :=
    intervalIntegrable_duhamelKernel hadm hΓ hu_cont hsub_uIcc
  have hint_rhs : IntervalIntegrable F_rhs volume 0 t :=
    (((continuous_const_smul σ_sign).comp emb20.continuous).comp_continuousOn
      ((continuous_sincWaveOp_uncurry s).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk
          ((continuous_conePowerOp hadm hΓ).comp_continuousOn
            (hu_cont.mono hsub_uIcc))))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hG_cont hG_hasDerivRight hint_rhs
  have hcomm_int :
      ∫ τ in (0 : ℝ)..t, emb20 (sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) =
        emb20 (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) :=
    (emb20.restrictScalars ℝ).intervalIntegral_comp_comm hint_ker
  have hcomm_smul :
      emb20 (σ_sign • ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) =
        σ_sign • emb20 (∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) :=
    (emb20.restrictScalars ℝ).map_smul σ_sign _
  have hcomm :
      ∫ τ in (0 : ℝ)..t, F_rhs τ =
        emb20 (σ_sign • ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ))) := by
    dsimp [F_rhs]
    rw [intervalIntegral.integral_smul, hcomm_int, ← hcomm_smul]
  have hGt : G t = emb20 (u t) := by
    dsimp [G]
    rw [sub_self, cosWaveOp_zero, sincWaveOp_zero, map_zero, add_zero]
  have hG0 : G 0 = emb20 (cosWaveOp s t u₀ + sincWaveOp s t u₁) := by
    dsimp [G]
    rw [sub_zero, hu0, hdu0, map_add]
  rw [hcomm, hGt, hG0] at hftc
  apply coneSobolevEmbed_injective (by linarith : s - 2 ≤ s)
  change emb20 (u t) = emb20 (cosWaveOp s t u₀ + sincWaveOp s t u₁ +
    σ_sign • ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u τ)))
  rw [map_add, add_comm]
  exact eq_add_of_sub_eq hftc.symm

/-- On `[-T, T]` (`0 ≤ T`), intrinsic PDE solutions (`IsWaveSolution1D`) and Duhamel mild
solutions (`IsDuhamelWaveSolution1D`) to `\partial_t^2 u - \partial_x^2 u =
\sigma_{\mathrm{sign}} u^p` coincide. -/
theorem isWaveSolution1D_iff_isDuhamelWaveSolution1D
    {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    {hadm : LowRegularityAdmissible p s} {hΓ : IsAcuteCone Γ}
    {σ_sign : ℝ} {u₀ : ConeSobolevSpace Space1D Γ s}
    {u₁ : ConeSobolevSpace Space1D Γ (s - 1)}
    {T : ℝ} (hT_nonneg : 0 ≤ T) {u : ℝ → ConeSobolevSpace Space1D Γ s} :
    IsWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u ↔
      IsDuhamelWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u :=
  ⟨fun h ↦ isWaveSolution1D_to_isDuhamelWaveSolution1D hT_nonneg h,
    fun h ↦ duhamelWaveSolution1D_mem_C1_and_pde hT_nonneg h⟩

end WellPosedness1D

end Papers.arxiv_2302_13772
