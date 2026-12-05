/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.SufficientDecrease

/-!
# Finite-Length Gradient Summability and Subsequential Liminf Vanishing

Telescoping analysis of the expected augmented Lagrangian sufficient-decrease inequality
(`arXiv:2301.02386v1`, `main.tex`, Section 3 and Appendix B):

1. **Step-size divergence weight**: under `0 ≤ δ t < 2 / L`, `∑ δ = ∞`, and `∑ δ² < ∞`,
   the weighted coefficients `(2 * δ t - L * δ t ^ 2) / 2` remain nonnegative and fail to be
   summable (`not_summable_half_two_mul_sub_sq`).
2. **Weighted expected gradient-norm summability (`summable_step_mul_grad_sq`)**:
   telescoping `integral_augLagrangian_succ_sub_le` against `augLagrangian_ge_lowerBound`
   proves `Summable (fun t ↦ δω t * ∫ ‖∇_ω ℒ‖²)` and `Summable (fun t ↦ δz t * ∫ ‖∇_z ℒ‖²)`.
3. **`Proposition \ref{prop:finite_length}` (`finite_length_liminf`)**:
   `Filter.liminf (fun t ↦ ∫ ω₀, ‖gradOmegaAugLagrangian ...‖ ^ 2 ∂μ) atTop = 0` and
   `Filter.liminf (fun t ↦ ∫ ω₀, ‖gradZAugLagrangian ...‖ ^ 2 ∂μ) atTop = 0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- `Proposition \ref{prop:finite_length}` (`lines 563–576`, proof `lines 1093–1181`):
  `summable_step_mul_grad_sq`, `finite_length_liminf`.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology ENNReal NNReal

namespace Papers.arxiv_2301_02386

section FiniteLength

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

private lemma tendsto_zero_of_nonneg_of_summable_sq {δ : ℕ → ℝ}
    (hδ_nn : ∀ t, 0 ≤ δ t) (hδ_sq : Summable (fun t ↦ δ t ^ 2)) :
    Tendsto δ atTop (𝓝 0) := by
  have hsq0 : Tendsto (fun t ↦ δ t ^ 2) atTop (𝓝 0) := hδ_sq.tendsto_atTop_zero
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (δ t ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  simpa only [Real.sqrt_sq (hδ_nn _), Real.sqrt_zero] using hsqrt

/-- Under `0 < L`, `0 ≤ δ t < 2 / L`, `¬ Summable δ`, and `Summable (δ · ^ 2)`, the quadratic
descent weights `(2 * δ t - L * δ t ^ 2) / 2` are nonnegative, dominate `δ t / 2` eventually,
and fail to be summable. -/
theorem not_summable_half_two_mul_sub_sq {L : ℝ} (hL : 0 < L) {δ : ℕ → ℝ}
    (hδ_nn : ∀ t, 0 ≤ δ t) (hδ_lt : ∀ t, δ t < 2 / L)
    (hδ_nsum : ¬ Summable δ) (hδ_sq : Summable (fun t ↦ δ t ^ 2)) :
    (∀ t, 0 ≤ (2 * δ t - L * δ t ^ 2) / 2) ∧
      (∃ T₀ : ℕ, ∀ t ≥ T₀, δ t / 2 ≤ (2 * δ t - L * δ t ^ 2) / 2) ∧
      ¬ Summable (fun t ↦ (2 * δ t - L * δ t ^ 2) / 2) := by
  have hnonneg : ∀ t, 0 ≤ (2 * δ t - L * δ t ^ 2) / 2 := fun t ↦ by
    have hlt2 : L * δ t < 2 := by
      have h1 := (lt_div_iff₀ hL).mp (hδ_lt t)
      linarith
    have hid : 2 * δ t - L * δ t ^ 2 = δ t * (2 - L * δ t) := by ring
    rw [hid]
    exact div_nonneg (mul_nonneg (hδ_nn t) (sub_nonneg.mpr hlt2.le)) zero_le_two
  have hlim0 : Tendsto δ atTop (𝓝 0) := tendsto_zero_of_nonneg_of_summable_sq hδ_nn hδ_sq
  have hev : ∀ᶠ t in atTop, δ t < 1 / L := hlim0.eventually (Iio_mem_nhds (div_pos one_pos hL))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  have hdom : ∀ t ≥ T₀, δ t / 2 ≤ (2 * δ t - L * δ t ^ 2) / 2 := fun t ht ↦ by
    have hlt1 : L * δ t ≤ 1 := by
      have h1 := (hT₀ t ht).le
      exact (mul_le_mul_of_nonneg_left h1 hL.le).trans_eq (mul_div_cancel₀ 1 hL.ne')
    have hdiff : (2 * δ t - L * δ t ^ 2) / 2 - δ t / 2 = δ t * (1 - L * δ t) / 2 := by ring
    linarith [div_nonneg (mul_nonneg (hδ_nn t) (sub_nonneg.mpr hlt1)) zero_le_two]
  refine ⟨hnonneg, ⟨T₀, hdom⟩, fun hsum ↦ ?_⟩
  have hshift : Summable (fun k ↦ (2 * δ (k + T₀) - L * δ (k + T₀) ^ 2) / 2) :=
    (summable_nat_add_iff T₀).mpr hsum
  have hhalf : Summable (fun k ↦ δ (k + T₀) / 2) :=
    Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hδ_nn (k + T₀)) zero_le_two)
      (fun k ↦ hdom (k + T₀) (Nat.le_add_left T₀ k)) hshift
  have hδ_shift : Summable (fun k ↦ δ (k + T₀)) := by
    have h2 := hhalf.const_smul (2 : ℝ)
    have hfun : (fun k ↦ (2 : ℝ) • (δ (k + T₀) / 2)) = fun k ↦ δ (k + T₀) :=
      funext fun k ↦ by rw [smul_eq_mul]; ring
    rwa [hfun] at h2
  exact hδ_nsum ((summable_nat_add_iff T₀).mp hδ_shift)

/-- Step-size weighted expected gradient-norm square summability:
`∑ t, δω t * 𝔼[‖∇_ω ℒ‖²] < ∞` and `∑ t, δz t * 𝔼[‖∇_z ℒ‖²] < ∞`. -/
theorem summable_step_mul_grad_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] [NeZero N]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 < C) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual)
    (hδω_nn : ∀ t, 0 ≤ δω t) (hδω_lt : ∀ t, δω t < 2 / (β₁ * (N : ℝ) * C ^ 2))
    (hδω_sq : Summable (fun t ↦ δω t ^ 2))
    (hδz_nn : ∀ t, 0 ≤ δz t)
    (hδz_lt : ∀ t, δz t < 2 / (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖))
    (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    let Lω : ℝ := β₁ * (N : ℝ) * C ^ 2
    let Lz : ℝ := β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖
    (0 < Lω ∧ 0 < Lz) ∧
      Summable (fun t ↦
        δω t * (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 ∂μ)) ∧
      Summable (fun t ↦
        δz t * (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ∂μ)) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  let Lω : ℝ := β₁ * (N : ℝ) * C ^ 2
  let Lz : ℝ := β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hLω_pos : 0 < Lω := by positivity
  have hLz_pos : 0 < Lz := by
    have h1 : 0 < β₁ * (N : ℝ) * C ^ 2 := by positivity
    have h2 : 0 ≤ β₂ * ‖laplacian2D n‖ := mul_nonneg hβ₂.le (norm_nonneg _)
    linarith
  refine ⟨⟨hLω_pos, hLz_pos⟩, ?_⟩
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  obtain ⟨M, B, _, _, hM_pos, _, _, _, hpt_bdd, _, hBG, _⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  obtain ⟨σ, hσ_pos, hstep⟩ :=
    integral_augLagrangian_succ_sub_le m n N hc₀ metric S hS hd hlam hα0 hα1 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
  let wω : ℕ → ℝ := fun t ↦ (2 * δω t - Lω * δω t ^ 2) / 2
  let wz : ℕ → ℝ := fun t ↦ (2 * δz t - Lz * δz t ^ 2) / 2
  have hwω_nn : ∀ t, 0 ≤ wω t := fun t ↦ by
    have hlt2 : Lω * δω t < 2 := by have := (lt_div_iff₀ hLω_pos).mp (hδω_lt t); linarith
    have hid : 2 * δω t - Lω * δω t ^ 2 = δω t * (2 - Lω * δω t) := by ring
    dsimp only [wω]; rw [hid]
    exact div_nonneg (mul_nonneg (hδω_nn t) (sub_nonneg.mpr hlt2.le)) zero_le_two
  have hwz_nn : ∀ t, 0 ≤ wz t := fun t ↦ by
    have hlt2 : Lz * δz t < 2 := by have := (lt_div_iff₀ hLz_pos).mp (hδz_lt t); linarith
    have hid : 2 * δz t - Lz * δz t ^ 2 = δz t * (2 - Lz * δz t) := by ring
    dsimp only [wz]; rw [hid]
    exact div_nonneg (mul_nonneg (hδz_nn t) (sub_nonneg.mpr hlt2.le)) zero_le_two
  let Eω : ℕ → ℝ := fun t ↦ ∫ ω₀,
    ‖gradOmegaAugLagrangian m n N S β₁ (run (t + 1) ω₀).u (run t ω₀).ω
      (run t ω₀).z (run t ω₀).Λ‖ ^ 2 ∂μ
  let Ez : ℕ → ℝ := fun t ↦ ∫ ω₀,
    ‖gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
      (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 ∂μ
  let EL : ℕ → ℝ := fun t ↦ ∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
    (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y ∂μ
  have hEω_nn : ∀ t, 0 ≤ Eω t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hEz_nn : ∀ t, 0 ≤ Ez t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hrun_m : ∀ k : ℕ, Measurable (run k) := fun k ↦
    (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ k).mono
      ((batchFiltration batch hbatch).le k) le_rfl
  have hEL_int : ∀ t : ℕ, Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y) μ :=
    fun t ↦ Integrable.of_bound
      ((measurable_augLagrangian_admmPoint m n N metric S d lam α β₁ β₂).comp
        (hrun_m t)).aestronglyMeasurable B
      (ae_of_all _ fun ω₀ ↦ by rw [Real.norm_eq_abs]; exact (hBG t ω₀).2.2.1)
  have hguard : ∀ t ω₀, metric = .ipm → ∀ j k, 0 < d j k → (run t ω₀).u j k ≠ 0 :=
    fun t ω₀ hm j k hdk ↦ by
      subst hm
      exact admmRun_u_ne_zero_of_ipm m n N true hc₀ S hd lam α hβ₁ β₂ δω δz gOmega gZ batch pt₀
        (hinit_ipm rfl) t ω₀ hdk
  let Linf : ℝ :=
    (∑ j : Fin N, (fidelityLowerBound metric (d j) - 1 / (2 * β₁) * M ^ 2)) -
      1 / (2 * β₂) * M ^ 2
  have hEL_ge : ∀ t, Linf * μ.real Set.univ ≤ EL t := fun t ↦ by
    have hpt_ge : ∀ ω₀, Linf ≤ augLagrangian m n N metric S d lam α β₁ β₂
        (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y :=
      fun ω₀ ↦ by
        obtain ⟨_, _, _, _, hΛ, hy⟩ := hpt_bdd t ω₀
        have hlow := augLagrangian_ge_lowerBound m n N metric S hd hlam.le hα1 hβ₁ hβ₂
          (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
          (hguard t ω₀)
        have hΛ_sum :
            (∑ j : Fin N, (fidelityLowerBound metric (d j) - 1 / (2 * β₁) * M ^ 2)) ≤
              ∑ j : Fin N,
                (fidelityLowerBound metric (d j) - 1 / (2 * β₁) * ‖(run t ω₀).Λ j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj : ‖(run t ω₀).Λ j‖ ^ 2 ≤ M ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ j).trans hΛ) 2
            have h1 : 1 / (2 * β₁) * ‖(run t ω₀).Λ j‖ ^ 2 ≤ 1 / (2 * β₁) * M ^ 2 :=
              mul_le_mul_of_nonneg_left hj (by positivity)
            linarith
        have hy_sq : 1 / (2 * β₂) * ‖(run t ω₀).y‖ ^ 2 ≤ 1 / (2 * β₂) * M ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by positivity)
        linarith
    have hmono := integral_mono (integrable_const Linf) (hEL_int t) hpt_ge
    rwa [integral_const, smul_eq_mul, mul_comm] at hmono
  have hEL_zero_le : EL 0 ≤ B * μ.real Set.univ := by
    have hpt_le : ∀ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
        (run 0 ω₀).u (run 0 ω₀).ω (run 0 ω₀).v (run 0 ω₀).z (run 0 ω₀).Λ (run 0 ω₀).y ≤ B :=
      fun ω₀ ↦ (le_abs_self _).trans (hBG 0 ω₀).2.2.1
    have hmono := integral_mono (hEL_int 0) (integrable_const B) hpt_le
    rwa [integral_const, smul_eq_mul, mul_comm] at hmono
  have hΛ_int : ∀ s : ℕ, Integrable (fun ω₀ ↦ ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2) μ :=
    fun s ↦ Integrable.of_bound
      ((((measurable_admmPoint_Λ.comp (hrun_m (s + 1))).sub
          (measurable_admmPoint_Λ.comp (hrun_m s))).norm.pow_const 2).aestronglyMeasurable)
      R_dual (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hs := ((hsum_dual ω₀).1.le_tsum s fun k _ ↦
          add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2
        linarith [sq_nonneg ‖(run (s + 1) ω₀).y - (run s ω₀).y‖])
  have hy_int : ∀ s : ℕ, Integrable (fun ω₀ ↦ ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2) μ :=
    fun s ↦ Integrable.of_bound
      ((((measurable_admmPoint_y.comp (hrun_m (s + 1))).sub
          (measurable_admmPoint_y.comp (hrun_m s))).norm.pow_const 2).aestronglyMeasurable)
      R_dual (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hs := ((hsum_dual ω₀).1.le_tsum s fun k _ ↦
          add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2
        linarith [sq_nonneg ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖])
  let K : ℝ := (B - Linf) * μ.real Set.univ +
    (Lω * (∑' t, δω t ^ 2) + Lz * (∑' t, δz t ^ 2)) * σ ^ 2 / 2 * μ.real Set.univ +
    (β₁⁻¹ + β₂⁻¹) * R_dual * μ.real Set.univ
  have hsum_range_le : ∀ T : ℕ, ∑ s ∈ Finset.range T, (wω s * Eω s + wz s * Ez s) ≤ K := by
    intro T
    have hstep_rearr : ∀ s : ℕ,
        wω s * Eω s + wz s * Ez s ≤
          (EL s - EL (s + 1)) +
          (Lω * δω s ^ 2 + Lz * δz s ^ 2) * σ ^ 2 / 2 * μ.real Set.univ +
          (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
            β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ)) := fun s ↦ by
      have hs := hstep s
      dsimp only at hs
      have hnegω : (-2 * δω s + (β₁ * (N : ℝ) * C ^ 2) * δω s ^ 2) / 2 = -wω s := by
        dsimp only [wω, Lω]; ring
      have hnegz : (-2 * δz s + (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖) * δz s ^ 2) / 2 =
          -wz s := by
        dsimp only [wz, Lz]; ring
      rw [hnegω, hnegz] at hs
      dsimp only [EL, Eω, Ez, run]
      linarith
    have htel : ∑ s ∈ Finset.range T, (EL s - EL (s + 1)) = EL 0 - EL T := by
      have h := Finset.sum_range_sub' EL T
      simpa using h
    have hEL_diff : EL 0 - EL T ≤ (B - Linf) * μ.real Set.univ := by
      linarith [hEL_zero_le, hEL_ge T]
    have hnoise :
        ∑ s ∈ Finset.range T, (Lω * δω s ^ 2 + Lz * δz s ^ 2) * σ ^ 2 / 2 * μ.real Set.univ ≤
          (Lω * (∑' t, δω t ^ 2) + Lz * (∑' t, δz t ^ 2)) * σ ^ 2 / 2 * μ.real Set.univ := by
      have hrew : ∀ s : ℕ,
          (Lω * δω s ^ 2 + Lz * δz s ^ 2) * σ ^ 2 / 2 * μ.real Set.univ =
            (Lω * δω s ^ 2 + Lz * δz s ^ 2) * (σ ^ 2 / 2 * μ.real Set.univ) := fun s ↦ by ring
      have h1 : (∑ s ∈ Finset.range T,
            (Lω * δω s ^ 2 + Lz * δz s ^ 2) * σ ^ 2 / 2 * μ.real Set.univ) =
          (Lω * (∑ s ∈ Finset.range T, δω s ^ 2) + Lz * (∑ s ∈ Finset.range T, δz s ^ 2)) *
            σ ^ 2 / 2 * μ.real Set.univ := by
        simp_rw [hrew, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [h1]
      have hω_le : ∑ s ∈ Finset.range T, δω s ^ 2 ≤ ∑' t, δω t ^ 2 :=
        hδω_sq.sum_le_tsum (Finset.range T) fun _ _ ↦ sq_nonneg _
      have hz_le : ∑ s ∈ Finset.range T, δz s ^ 2 ≤ ∑' t, δz t ^ 2 :=
        hδz_sq.sum_le_tsum (Finset.range T) fun _ _ ↦ sq_nonneg _
      have hcoeff : 0 ≤ σ ^ 2 / 2 * μ.real Set.univ :=
        mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) measureReal_nonneg
      have hlin := add_le_add
        (mul_le_mul_of_nonneg_left hω_le hLω_pos.le)
        (mul_le_mul_of_nonneg_left hz_le hLz_pos.le)
      have hmul := mul_le_mul_of_nonneg_right hlin hcoeff
      linarith
    have hdual :
        ∑ s ∈ Finset.range T,
            (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
              β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ)) ≤
          (β₁⁻¹ + β₂⁻¹) * R_dual * μ.real Set.univ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← integral_finsetSum (Finset.range T) (fun s _ ↦ hΛ_int s),
        ← integral_finsetSum (Finset.range T) (fun s _ ↦ hy_int s)]
      have hpt_Λ : ∀ ω₀, ∑ s ∈ Finset.range T, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ≤
          R_dual := fun ω₀ ↦ by
        have h1 : ∑ s ∈ Finset.range T, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ≤
            ∑ s ∈ Finset.range T,
              (‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 +
                ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ by linarith [sq_nonneg ‖(run (s + 1) ω₀).y - (run s ω₀).y‖]
        exact h1.trans (((hsum_dual ω₀).1.sum_le_tsum (Finset.range T) fun _ _ ↦
          add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2)
      have hpt_y : ∀ ω₀, ∑ s ∈ Finset.range T, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ≤
          R_dual := fun ω₀ ↦ by
        have h1 : ∑ s ∈ Finset.range T, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ≤
            ∑ s ∈ Finset.range T,
              (‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 +
                ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ by linarith [sq_nonneg ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖]
        exact h1.trans (((hsum_dual ω₀).1.sum_le_tsum (Finset.range T) fun _ _ ↦
          add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2)
      have hiΛ := integral_mono (integrable_finsetSum (Finset.range T) fun s _ ↦ hΛ_int s)
        (integrable_const R_dual) hpt_Λ
      have hiy := integral_mono (integrable_finsetSum (Finset.range T) fun s _ ↦ hy_int s)
        (integrable_const R_dual) hpt_y
      rw [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ) R_dual] at hiΛ hiy
      have h1 := mul_le_mul_of_nonneg_left hiΛ (inv_nonneg.mpr hβ₁.le)
      have h2 := mul_le_mul_of_nonneg_left hiy (inv_nonneg.mpr hβ₂.le)
      linarith
    calc ∑ s ∈ Finset.range T, (wω s * Eω s + wz s * Ez s)
        ≤ ∑ s ∈ Finset.range T,
            ((EL s - EL (s + 1)) +
              (Lω * δω s ^ 2 + Lz * δz s ^ 2) * σ ^ 2 / 2 * μ.real Set.univ +
              (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
                β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ))) :=
          Finset.sum_le_sum fun s _ ↦ hstep_rearr s
      _ = (∑ s ∈ Finset.range T, (EL s - EL (s + 1))) +
            (∑ s ∈ Finset.range T, (Lω * δω s ^ 2 + Lz * δz s ^ 2) * σ ^ 2 / 2 * μ.real Set.univ) +
            (∑ s ∈ Finset.range T,
              (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
                β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (B - Linf) * μ.real Set.univ +
            (Lω * (∑' t, δω t ^ 2) + Lz * (∑' t, δz t ^ 2)) * σ ^ 2 / 2 * μ.real Set.univ +
            (β₁⁻¹ + β₂⁻¹) * R_dual * μ.real Set.univ := by
          rw [htel]
          exact add_le_add (add_le_add hEL_diff hnoise) hdual
  have hsum_both : Summable (fun t ↦ wω t * Eω t + wz t * Ez t) :=
    summable_of_sum_range_le
      (fun t ↦ add_nonneg (mul_nonneg (hwω_nn t) (hEω_nn t)) (mul_nonneg (hwz_nn t) (hEz_nn t)))
      hsum_range_le
  have hsum_wω : Summable (fun t ↦ wω t * Eω t) :=
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hwω_nn t) (hEω_nn t))
      (fun t ↦ by linarith [mul_nonneg (hwz_nn t) (hEz_nn t)]) hsum_both
  have hsum_wz : Summable (fun t ↦ wz t * Ez t) :=
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hwz_nn t) (hEz_nn t))
      (fun t ↦ by linarith [mul_nonneg (hwω_nn t) (hEω_nn t)]) hsum_both
  have hstep_sum_of_w : ∀ {L : ℝ} {δ E : ℕ → ℝ}, 0 < L →
      (∀ t, 0 ≤ δ t) → (∀ t, δ t < 2 / L) → Summable (fun t ↦ δ t ^ 2) →
      (∀ t, 0 ≤ E t) →
      Summable (fun t ↦ ((2 * δ t - L * δ t ^ 2) / 2) * E t) →
      Summable (fun t ↦ δ t * E t) := by
    intro L δ E hL hδ_nn hδ_lt hδ_sq hE_nn hsum_w
    have hlim0 := tendsto_zero_of_nonneg_of_summable_sq hδ_nn hδ_sq
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim0.eventually (Iio_mem_nhds (div_pos one_pos hL)))
    have htail : Summable (fun k ↦ δ (k + T₀) * E (k + T₀)) := by
      have hshift : Summable (fun k ↦ ((2 * δ (k + T₀) - L * δ (k + T₀) ^ 2) / 2) * E (k + T₀)) :=
        (summable_nat_add_iff T₀).mpr hsum_w
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hδ_nn _) (hE_nn _)) (fun k ↦ ?_)
        (hshift.const_smul (2 : ℝ))
      have hlt1 : L * δ (k + T₀) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hT₀ (k + T₀) (Nat.le_add_left T₀ k)).le hL.le).trans_eq
          (mul_div_cancel₀ 1 hL.ne')
      have hdom : δ (k + T₀) ≤ 2 * ((2 * δ (k + T₀) - L * δ (k + T₀) ^ 2) / 2) := by
        have hid : 2 * ((2 * δ (k + T₀) - L * δ (k + T₀) ^ 2) / 2) - δ (k + T₀) =
            δ (k + T₀) * (1 - L * δ (k + T₀)) := by ring
        linarith [mul_nonneg (hδ_nn (k + T₀)) (sub_nonneg.mpr hlt1)]
      simpa [smul_eq_mul, mul_assoc] using mul_le_mul_of_nonneg_right hdom (hE_nn (k + T₀))
    exact (summable_nat_add_iff T₀).mp htail
  exact ⟨hstep_sum_of_w hLω_pos hδω_nn hδω_lt hδω_sq hEω_nn hsum_wω,
    hstep_sum_of_w hLz_pos hδz_nn hδz_lt hδz_sq hEz_nn hsum_wz⟩

private lemma liminf_eq_zero_of_nonneg_of_bdd_of_frequently_lt {f : ℕ → ℝ} {U : ℝ}
    (h_nn : ∀ t, 0 ≤ f t) (h_ub : ∀ t, f t ≤ U)
    (h_freq : ∀ ε > 0, ∀ T : ℕ, ∃ t ≥ T, f t < ε) :
    Filter.liminf f atTop = 0 := by
  have hle0 : Filter.liminf f atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le ?_
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall h_nn))
    rw [Filter.frequently_atTop]
    intro T
    obtain ⟨t, ht, hlt⟩ := h_freq ε hε T
    exact ⟨t, ht, hlt.le⟩
  have hge0 : 0 ≤ Filter.liminf f atTop :=
    Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop h_ub) (Eventually.of_forall h_nn)
  exact le_antisymm hle0 hge0

/-- Subsequential vanishing of expected squared gradients (`Proposition \ref{prop:finite_length}`,
`main.tex:563–576`): both `𝔼[‖∇_ω ℒ(ω^t)‖²]` and `𝔼[‖∇_z ℒ(z^t)‖²]` have `liminf = 0`
as `t → ∞`, and visit arbitrarily small neighborhoods `(0, ε)` cofinally. -/
theorem finite_length_liminf {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] [NeZero N]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 < C) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual)
    (hδω_nn : ∀ t, 0 ≤ δω t) (hδω_lt : ∀ t, δω t < 2 / (β₁ * (N : ℝ) * C ^ 2))
    (hδω_nsum : ¬ Summable δω) (hδω_sq : Summable (fun t ↦ δω t ^ 2))
    (hδz_nn : ∀ t, 0 ≤ δz t)
    (hδz_lt : ∀ t, δz t < 2 / (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖))
    (hδz_nsum : ¬ Summable δz) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    let Eω : ℕ → ℝ := fun t ↦ ∫ ω₀,
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 ∂μ
    let Ez : ℕ → ℝ := fun t ↦ ∫ ω₀,
      let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ∂μ
    (∀ ε > 0, ∀ T : ℕ, ∃ t ≥ T, Eω t < ε) ∧
      (∀ ε > 0, ∀ T : ℕ, ∃ t ≥ T, Ez t < ε) ∧
      Filter.liminf Eω atTop = 0 ∧
      Filter.liminf Ez atTop = 0 := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  obtain ⟨_, hsum_ω, hsum_z⟩ := summable_step_mul_grad_sq m n N hc₀ metric S hS hd hlam hα0 hα1
    hβ₁ hβ₂ δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    hδω_nn hδω_lt hδω_sq hδz_nn hδz_lt hδz_sq
  obtain ⟨_, _, G, _, _, _, _, _, _, _, hBG, _⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  let Eω : ℕ → ℝ := fun t ↦ ∫ ω₀,
    ‖gradOmegaAugLagrangian m n N S β₁ (run (t + 1) ω₀).u (run t ω₀).ω
      (run t ω₀).z (run t ω₀).Λ‖ ^ 2 ∂μ
  let Ez : ℕ → ℝ := fun t ↦ ∫ ω₀,
    ‖gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
      (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 ∂μ
  have hrun_m : ∀ k : ℕ, Measurable (run k) := fun k ↦
    (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ k).mono
      ((batchFiltration batch hbatch).le k) le_rfl
  have hEω_ub : ∀ t, Eω t ≤ G * μ.real Set.univ := fun t ↦ by
    have hint : Integrable (fun ω₀ ↦
        ‖gradOmegaAugLagrangian m n N S β₁ (run (t + 1) ω₀).u (run t ω₀).ω
          (run t ω₀).z (run t ω₀).Λ‖ ^ 2) μ := by
      have hm : Measurable (fun ω₀ ↦ gradOmegaAugLagrangian m n N S β₁ (run (t + 1) ω₀).u
          (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ) :=
        measurable_gradOmegaAugLagrangian_of_components m n N S β₁
          (measurable_admmPoint_u.comp (hrun_m (t + 1)))
          (measurable_admmPoint_ω.comp (hrun_m t))
          (measurable_admmPoint_z.comp (hrun_m t))
          (measurable_admmPoint_Λ.comp (hrun_m t))
      exact Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable G
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hBG t ω₀).2.2.2.1)
    have hmono := integral_mono hint (integrable_const G) fun ω₀ ↦ (hBG t ω₀).2.2.2.1
    rwa [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ) G] at hmono
  have hEz_ub : ∀ t, Ez t ≤ G * μ.real Set.univ := fun t ↦ by
    have hint : Integrable (fun ω₀ ↦
        ‖gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
          (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2) μ := by
      have hm : Measurable (fun ω₀ ↦ gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u
          (run (t + 1) ω₀).ω (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ
          (run t ω₀).y) :=
        measurable_gradZAugLagrangian_of_components m n N S β₁ β₂
          (measurable_admmPoint_u.comp (hrun_m (t + 1)))
          (measurable_admmPoint_ω.comp (hrun_m (t + 1)))
          (measurable_admmPoint_v.comp (hrun_m (t + 1)))
          (measurable_admmPoint_z.comp (hrun_m t))
          (measurable_admmPoint_Λ.comp (hrun_m t))
          (measurable_admmPoint_y.comp (hrun_m t))
      exact Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable G
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hBG t ω₀).2.2.2.2)
    have hmono := integral_mono hint (integrable_const G) fun ω₀ ↦ (hBG t ω₀).2.2.2.2
    rwa [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ) G] at hmono
  have hfreq_of : ∀ {δ E : ℕ → ℝ}, (∀ t, 0 ≤ δ t) → ¬ Summable δ →
      Summable (fun t ↦ δ t * E t) → ∀ ε > 0, ∀ T : ℕ, ∃ t ≥ T, E t < ε := by
    intro δ E hδ_nn hδ_nsum hsum ε hε T
    by_contra hnot
    push Not at hnot
    have hshift : Summable (fun k ↦ δ (k + T) * E (k + T)) := (summable_nat_add_iff T).mpr hsum
    have hδ_shift : Summable (fun k ↦ δ (k + T)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ hδ_nn _) (fun k ↦ ?_) (hshift.const_smul ε⁻¹)
      have hge := hnot (k + T) (Nat.le_add_left T k)
      have h1 := mul_le_mul_of_nonneg_left hge (hδ_nn (k + T))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
      rw [mul_comm (δ (k + T)) ε, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2
      simpa [smul_eq_mul] using h2
    exact hδ_nsum ((summable_nat_add_iff T).mp hδ_shift)
  have hfreq_ω := hfreq_of hδω_nn hδω_nsum hsum_ω
  have hfreq_z := hfreq_of hδz_nn hδz_nsum hsum_z
  exact ⟨hfreq_ω, hfreq_z,
    liminf_eq_zero_of_nonneg_of_bdd_of_frequently_lt
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hEω_ub hfreq_ω,
    liminf_eq_zero_of_nonneg_of_bdd_of_frequently_lt
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hEz_ub hfreq_z⟩

end FiniteLength

end Papers.arxiv_2301_02386
