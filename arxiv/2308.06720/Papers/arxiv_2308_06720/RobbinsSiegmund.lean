module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v1),
   https://arxiv.org/abs/2308.06720v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Robbins–Siegmund Almost-Sure Convergence and Conditional-Expectation Lemmas

Probabilistic building blocks used in the almost-sure CSSCA convergence proofs
(`arXiv:2308.06720v1`, Section IV-C, line 349): conditional-expectation squared-norm variance bound
(`condExp_norm_sq_add_le`), Robbins–Siegmund almost-sure convergence (`robbins_siegmund_ae_zero`),
and almost-sure summability (`ae_summable_of_nonneg_of_summable_integral`,
`ae_summable_sq_of_condExp_le`, `tail_robbins_siegmund_ae_summable`).
-/

public section
namespace Papers.arxiv_2308_06720
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem ae_summable_of_nonneg_of_summable_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {g : ℕ → Ω → ℝ} (hg_int : ∀ n, Integrable (g n) μ)
    (hg_nonneg : ∀ n, 0 ≤ᵐ[μ] g n) (hsum : Summable (fun n ↦ ∫ ω, g n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ g n ω) := by
  exact MeasureTheory.ae_summable_of_nonneg_of_summable_integral hg_int hg_nonneg hsum

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem condExp_norm_sq_add_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {τ σ : ℝ} (hτ : 0 ≤ τ) {u ξ : Ω → E}
    (hu_m : StronglyMeasurable[m] u) (hu_Lp : MemLp u 2 μ) (hξ_Lp : MemLp ξ 2 μ)
    (hξ_c0 : μ[ξ | m] =ᵐ[μ] 0) (hξ_var : μ[fun ω ↦ ‖ξ ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    μ[fun ω ↦ ‖u ω + τ • ξ ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ ‖u ω‖ ^ 2 + τ ^ 2 * σ ^ 2 := by
  have hcr : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ :=
    Integrable.mono' (hu_Lp.norm.integrable_sq.add hξ_Lp.norm.integrable_sq)
      (hu_Lp.aestronglyMeasurable.inner hξ_Lp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; change |⟪u ω, ξ ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ ω‖ ^ 2
        nlinarith [abs_real_inner_le_norm (u ω) (ξ ω), sq_nonneg (‖u ω‖ - ‖ξ ω‖)])
  have hce0 : μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | m] =ᵐ[μ] 0 := by
    symm; refine ae_eq_condExp_of_forall_setIntegral_eq hm hcr (fun _ _ _ ↦ integrableOn_zero)
      (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
    let u_s := s.indicator u; have hu_s := hu_Lp.indicator (hm s hs).nullMeasurableSet
    simp only [Pi.zero_apply, integral_zero]
    rw [← integral_indicator (hm s hs), integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        show s.indicator (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) ω = ⟪u_s ω, ξ ω⟫_ℝ by
          by_cases h : ω ∈ s <;> simp [u_s, h]),
      show ∫ ω, ⟪u_s ω, ξ ω⟫_ℝ ∂μ = ⟪hu_s.toLp u_s, hξ_Lp.toLp ξ⟫_ℝ by
        rw [L2.inner_def]; exact integral_congr_ae (by
          filter_upwards [hu_s.coeFn_toLp, hξ_Lp.coeFn_toLp] with ω h1 h2; rw [h1, h2]),
      real_inner_comm, ← inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm (hξ_Lp.toLp ξ) (hu_s.toLp u_s)
        ((hu_m.indicator hs).aestronglyMeasurable.congr hu_s.coeFn_toLp.symm), L2.inner_def,
      integral_congr_ae (by
        filter_upwards [hξ_Lp.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm, hξ_c0] with ω h1 h2
        change ⟪(condExpL2 E ℝ hm (hξ_Lp.toLp ξ) : Ω → E) ω, (hu_s.toLp u_s : Ω → E) ω⟫_ℝ = 0
        rw [h1, h2, Pi.zero_apply, inner_zero_left]), integral_zero]
  have hu_sq_m : StronglyMeasurable[m] (fun ω ↦ ‖u ω‖ ^ 2) := hu_m.norm.pow 2
  rw [show (fun ω ↦ ‖u ω + τ • ξ ω‖ ^ 2) = ((fun ω ↦ ‖u ω‖ ^ 2) +
      (2 * τ) • (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ)) + (τ ^ 2) • (fun ω ↦ ‖ξ ω‖ ^ 2) by
    ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ, real_inner_smul_right, mul_pow]; ring]
  filter_upwards [condExp_add (hu_Lp.norm.integrable_sq.add (hcr.smul (2 * τ)))
      (hξ_Lp.norm.integrable_sq.smul (τ ^ 2)) m,
    condExp_add hu_Lp.norm.integrable_sq (hcr.smul (2 * τ)) m,
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hu_sq_m hu_Lp.norm.integrable_sq),
    condExp_smul (2 * τ) (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) m, hce0,
    condExp_smul (τ ^ 2) (fun ω ↦ ‖ξ ω‖ ^ 2) m, hξ_var] with ω h1 h2 h3 h4 h5 h6 hvar
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, Pi.zero_apply, smul_zero,
    add_zero, h6, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hvar (sq_nonneg τ)]

private lemma exists_lt_of_summable_mul {w a : ℕ → ℝ} (hw : ∀ r, 0 < w r) (hw_ns : ¬ Summable w)
    (hsum : Summable (fun r ↦ w r * a r)) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ k ≥ N, a k < δ := by
  by_contra! hge; exact hw_ns <| (summable_nat_add_iff N).mp <| by
    simpa only [inv_mul_cancel_left₀ hδ.ne'] using (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg hδ.le (hw _).le)
      (fun k ↦ by nlinarith [hge (k + N) (Nat.le_add_left N k), hw (k + N)])
      ((summable_nat_add_iff N).mpr hsum)).mul_left δ⁻¹

theorem robbins_siegmund_ae_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {V : ℕ → Ω → ℝ} {τ c : ℕ → ℝ}
    (hτ_p : ∀ r, 0 < τ r) (hτ_ns : ¬ Summable τ) (hc0 : ∀ r, 0 ≤ c r) (hc_sum : Summable c)
    (hV0 : ∀ r ω, 0 ≤ V r ω) (hV_m : ∀ r, StronglyMeasurable[ℱ r] (V r))
    (hV_i : ∀ r, Integrable (V r) μ)
    (hcond : ∀ r, μ[V (r + 1) | ℱ r] ≤ᵐ[μ] fun ω ↦ V r ω - τ r * V r ω + c r) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ τ r * V r ω) ∧ Tendsto (fun r ↦ V r ω) atTop (𝓝 0) := by
  have hRS : IsAlmostSupermartingale V 0 (fun r ω ↦ τ r * V r ω) (fun r _ ↦ c r) ℱ μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hV_m, stronglyAdapted_zero ℝ ℱ, fun r ↦ (hV_m r).const_mul (τ r),
      fun _ ↦ stronglyMeasurable_const, hV_i, fun r ↦ ae_of_all _ (hV0 r),
      fun _ ↦ EventuallyLE.rfl,
      fun r ↦ ae_of_all _ fun ω ↦ mul_nonneg (hτ_p r).le (hV0 r ω),
      fun r ↦ ae_of_all _ fun _ ↦ hc0 r, fun r ↦ ?_⟩
    filter_upwards [hcond r] with ω hω
    simpa only [Pi.zero_apply, add_zero, one_mul] using hω
  have hξ_sum : Summable (fun r ↦ ∫ _ : Ω, c r ∂μ) := by
    simpa only [integral_const, probReal_univ, one_smul] using hc_sum
  obtain ⟨_, _, hD_ae, hV_ae⟩ :=
    hRS.ae_summable_and_exists_tendsto_of_summable_integral
      (fun _ ↦ integrable_zero _ _ _) (fun r ↦ integrable_const (c r))
      (by simp) hξ_sum
  filter_upwards [hD_ae, hV_ae] with ω hsum ⟨v, hv0, hv_lim⟩
  refine ⟨hsum, ?_⟩
  have hv_eq : v = 0 := by
    by_contra hv_ne
    have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_ne)
    obtain ⟨N, hN⟩ := (hv_lim.eventually (lt_mem_nhds (half_lt_self hvp))).exists_forall_of_atTop
    obtain ⟨k, hk, _⟩ := exists_lt_of_summable_mul hτ_p hτ_ns hsum (half_pos hvp) N
    linarith [hN k hk]
  simpa only [hv_eq] using hv_lim

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem ae_summable_sq_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E} {τ : ℕ → ℝ} {σ : ℝ}
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hξ_Lp : ∀ r, MemLp (ξ r) 2 μ)
    (hvar : ∀ r, μ[fun ω ↦ ‖ξ r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ τ r ^ 2 * ‖ξ r ω‖ ^ 2) := by
  have hξ_int : ∀ r, Integrable (fun ω ↦ ‖ξ r ω‖ ^ 2) μ := fun r ↦ (hξ_Lp r).norm.integrable_sq
  have hξ_exp : ∀ r, ∫ ω, ‖ξ r ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun r ↦ by
    rw [← integral_condExp (ℱ.le r)]
    exact (integral_mono_ae integrable_condExp (integrable_const _) (hvar r)).trans
      (by rw [integral_const, probReal_univ, one_smul])
  refine ae_summable_of_nonneg_of_summable_integral
    (g := fun r ω ↦ τ r ^ 2 * ‖ξ r ω‖ ^ 2)
    (fun r ↦ (hξ_int r).const_mul (τ r ^ 2))
    (fun _ ↦ ae_of_all _ fun _ ↦ by positivity)
    (Summable.of_nonneg_of_le (fun r ↦ integral_nonneg fun _ ↦ by positivity) (fun r ↦ ?_)
      (hτ_sq.mul_right (σ ^ 2)))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hξ_exp r) (sq_nonneg _)

end Helpers

/-- Tail Robbins–Siegmund summability lemma: if `W r ≥ 0`, `step r ≥ 0` (`ℱ (r + 1)`-measurable),
`∑ c r < ∞`, and `μ[W (r + 1) + step r | ℱ r] ≤ᵐ[μ] W r + c r` for all `r ≥ N`, then
`∑ r, step r ω < ∞` almost surely. -/
theorem tail_robbins_siegmund_ae_summable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {W step : ℕ → Ω → ℝ} {c : ℕ → ℝ} (N : ℕ)
    (hW0 : ∀ r ω, 0 ≤ W r ω) (hW_m : ∀ r, StronglyMeasurable[ℱ r] (W r))
    (hW_i : ∀ r, Integrable (W r) μ) (hstep0 : ∀ r ω, 0 ≤ step r ω)
    (hstep_m : ∀ r, StronglyMeasurable[ℱ (r + 1)] (step r))
    (hstep_i : ∀ r, Integrable (step r) μ) (hc0 : ∀ r, 0 ≤ c r) (hc_sum : Summable c)
    (hcond : ∀ r ≥ N, μ[fun ω ↦ W (r + 1) ω + step r ω | ℱ r] ≤ᵐ[μ] fun ω ↦ W r ω + c r) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ step r ω) := by
  let ℱN : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (k + N), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij N), fun k ↦ ℱ.le (k + N)⟩
  let cN : ℕ → ℝ := fun k ↦ c (k + N)
  have hcN_sum : Summable cN := (summable_nat_add_iff N).mpr hc_sum
  let tail : ℕ → ℝ := fun k ↦ (∑' j, cN j) - ∑ j ∈ Finset.range k, cN j
  have htail0 : ∀ k, 0 ≤ tail k := fun k ↦
    sub_nonneg.mpr (hcN_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hc0 (j + N))
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, step (j + N) ω
  have hS_mi : ∀ k, StronglyMeasurable[ℱN k] (S k) ∧ Integrable (S k) μ := fun k ↦ Nat.rec
    ⟨by simpa [S] using (stronglyMeasurable_const : StronglyMeasurable[ℱN 0] (fun _ : Ω ↦ (0 : ℝ))),
      by simp [S]⟩ (fun j ih ↦ by
      have hsub : S (j + 1) = fun ω ↦ S j ω + step (j + N) ω := by
        ext ω; simp [S, Finset.sum_range_succ]
      rw [hsub]
      refine ⟨(ih.1.mono (ℱN.mono (Nat.le_succ j))).add ?_, ih.2.add (hstep_i (j + N))⟩
      rw [show ℱN j.succ = ℱ (j + N + 1) from congrArg ℱ (Nat.succ_add j N)]
      exact hstep_m (j + N)) k
  let Z : ℕ → Ω → ℝ := fun k ω ↦ W (k + N) ω + S k ω + tail k
  have hZ0 : ∀ k ω, 0 ≤ Z k ω := fun k ω ↦ add_nonneg (add_nonneg (hW0 (k + N) ω)
    (Finset.sum_nonneg fun j _ ↦ hstep0 (j + N) ω)) (htail0 k)
  have hZ_m : ∀ k, StronglyMeasurable[ℱN k] (Z k) := fun k ↦
    ((hW_m (k + N)).add (hS_mi k).1).add stronglyMeasurable_const
  have hZ_i : ∀ k, Integrable (Z k) μ := fun k ↦
    ((hW_i (k + N)).add (hS_mi k).2).add (integrable_const _)
  have hZ_sup : Supermartingale Z ℱN μ :=
    supermartingale_of_condExp_sub_nonneg_nat hZ_m hZ_i fun k ↦ by
      let R_k : Ω → ℝ := fun ω ↦ S k ω + tail (k + 1)
      have hR_m : StronglyMeasurable[ℱN k] R_k := (hS_mi k).1.add stronglyMeasurable_const
      have hR_i : Integrable R_k μ := (hS_mi k).2.add (integrable_const _)
      have hZ1 : Z (k + 1) = (fun ω ↦ W (k + N + 1) ω + step (k + N) ω) + R_k := by
        ext ω; simp only [Z, S, R_k, Pi.add_apply, Finset.sum_range_succ, Nat.add_right_comm]
        ring
      filter_upwards [condExp_sub (hZ_i k) (hZ_i (k + 1)) (ℱN k),
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱN.le k) (hZ_m k) (hZ_i k)),
        hZ1 ▸ condExp_add ((hW_i (k + N + 1)).add (hstep_i (k + N))) hR_i (ℱN k),
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱN.le k) hR_m hR_i),
        hcond (k + N) (Nat.le_add_left N k)] with ω hsub hZk hadd hRk hce
      simp only [Pi.zero_apply, Pi.sub_apply] at hsub ⊢
      rw [hsub, hZk, hadd, Pi.add_apply, hRk]
      change 0 ≤ (W (k + N) ω + S k ω + tail k) -
        (μ[fun ω ↦ W (k + N + 1) ω + step (k + N) ω | ℱ (k + N)] ω + (S k ω + tail (k + 1)))
      dsimp [tail, cN]; rw [Finset.sum_range_succ]; linarith
  filter_upwards [hZ_sup.exists_nonneg_ae_tendsto (fun k ↦ ae_of_all _ (hZ0 k))] with ω
    ⟨_, _, hZ_lim⟩
  obtain ⟨B, hB⟩ := hZ_lim.bddAbove_range
  refine (summable_nat_add_iff N).mp (summable_of_sum_range_le
    (fun j ↦ hstep0 (j + N) ω) (c := B) fun k ↦ ?_)
  have hZk := hB (Set.mem_range_self k)
  change S k ω ≤ B; linarith [hW0 (k + N) ω, htail0 k]

end
end Papers.arxiv_2308_06720
