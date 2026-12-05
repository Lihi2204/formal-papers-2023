module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.OptimalControlWellPosed

import PaperLib.Optimization.Control.TrajectoryCompactness

/-!
# Optimal Control Coercivity and Existence (`\label{Prop_existence_OCP}`, Appendix A.7)

Quadratic control coercivity and existence of an optimal control pair `(η_star, X_star)`
minimizing `ocpCost` over admissible controls on `[0, T]` (`\label{Prop_existence_OCP}`,
Appendix A.7). Per `\label{Prop_existence_OCP}` (`Template3.tex:907`, initial condition `X_0`)
and `\label{Prop-OCP-2}` (`Template3.tex:919, 1498`, `p(T) = 0`), this formalization solves the
free-terminal problem `IsOCPSolution` (cf. `exists_ocp_terminal_state_unreachable` in
`OptimalControlWellPosed.lean` regarding the fixed terminal condition `X(T) = X_f` in `877`).
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology


/-! ### 2. Coercivity and Optimal Control Existence (`\label{Prop_existence_OCP}`, Appendix A.7) -/

/-- **Quadratic control coercivity of `ocpCost` (Appendix A.7)**: for nonnegative state weights
`c₁..c₅` and any continuous trajectory `X` valued in `ODE.nonnegOrthant (Fin 8)` on `[0, T]`,
`ocpCost` is bounded below by `(min d₁ (min d₂ d₃) / 2) * ∫₀^T ∑ i, (η t i)^2`
(`Template3.tex:1473-1476`). -/
theorem ocpCost_ge_min_half_integral_sum_sq
    {c₁ c₂ c₃ c₄ c₅ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅) (d₁ d₂ d₃ : ℝ)
    {T η₁_max η₂_max η₃_max : ℝ} (hT : 0 ≤ T)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_nn : ∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 8))
    {η : ℝ → Fin 3 → ℝ} (hη : IsAdmissibleControl T η₁_max η₂_max η₃_max η) :
    (min d₁ (min d₂ d₃) / 2) * (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, (η t i) ^ 2) ≤
      ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X η := by
  have hint_L := intervalIntegrable_ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ hT hX_cont hη
  have hint_sq : IntervalIntegrable (fun t ↦ ∑ i : Fin 3, (η t i) ^ 2) volume 0 T :=
    (intervalIntegrable_ocpLagrangian 0 0 0 0 0 2 2 2 hT hX_cont hη).congr fun t _ ↦ by
      simp [ocpLagrangian_def, Fin.sum_univ_three]
  rw [ocpCost_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT (hint_sq.const_mul _) hint_L fun t ht ↦ ?_
  have hnn := ODE.mem_nonnegOrthant_iff.mp (hX_nn t ht)
  have hx1 := hnn 1; have hx2 := hnn 2; have hx3 := hnn 3; have hx4 := hnn 4; have hx7 := hnn 7
  have hm1 : min d₁ (min d₂ d₃) ≤ d₁ := min_le_left _ _
  have hm2 : min d₁ (min d₂ d₃) ≤ d₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min d₁ (min d₂ d₃) ≤ d₃ := (min_le_right _ _).trans (min_le_right _ _)
  simp only [ocpLagrangian_def, Fin.sum_univ_three]
  nlinarith [sq_nonneg (η t 0), sq_nonneg (η t 1), sq_nonneg (η t 2)]

/-- Existential coercivity bound `ocpCost ≥ ω_c₁ * ∫₀^T ∑ i, (η t i)^2 - ω_c₂` with positive
constants `ω_c₁, ω_c₂ > 0` matching the Appendix A.7 display (`Template3.tex:1473-1476`). -/
theorem exists_pos_ocpCost_coercive
    {c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    {T : ℝ} (hT : 0 ≤ T) (η₁_max η₂_max η₃_max : ℝ) :
    ∃ ω_c₁ > 0, ∃ ω_c₂ > 0, ∀ (X : ℝ → EuclideanSpace ℝ (Fin 8)) (η : ℝ → Fin 3 → ℝ),
      ContinuousOn X (Icc 0 T) →
      (∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 8)) →
      IsAdmissibleControl T η₁_max η₂_max η₃_max η →
      ω_c₁ * (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, (η t i) ^ 2) - ω_c₂ ≤
        ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X η := by
  refine ⟨min d₁ (min d₂ d₃) / 2, half_pos (lt_min hd₁ (lt_min hd₂ hd₃)), 1, zero_lt_one,
    fun X η hXc hXnn hη ↦ ?_⟩
  linarith [ocpCost_ge_min_half_integral_sum_sq hc₁ hc₂ hc₃ hc₄ hc₅ d₁ d₂ d₃ hT hXc hXnn hη]

private lemma tendsto_zero_intervalIntegral_of_eventually_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ ε > 0, ∀ᶠ r in atTop, ∀ s ∈ Icc 0 t, ‖f r s‖ ≤ ε) :
    Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, f r s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / (t + 1)) (div_pos hε (by positivity))] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
    hr s (Ioc_subset_Icc_self (uIoc_of_le ht ▸ hs))).trans_lt ?_
  rw [sub_zero, abs_of_nonneg ht]
  calc (ε / (t + 1)) * t < (ε / (t + 1)) * (t + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma eventually_norm_comp_sub_le_of_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] {G : EuclideanSpace ℝ (Fin 8) → E} (hG : Continuous G)
    {Y : ℕ → ℝ → EuclideanSpace ℝ (Fin 8)} {Y_star : ℝ → EuclideanSpace ℝ (Fin 8)} {T R : ℝ}
    (hY_bdd : ∀ r, ∀ s ∈ Icc 0 T, ‖Y r s‖ ≤ R)
    (hY_unif : TendstoUniformlyOn Y Y_star atTop (Icc 0 T)) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ s ∈ Icc 0 T, ‖G (Y r s) - G (Y_star s)‖ ≤ ε := by
  have hball : ∀ r, ∀ s ∈ Icc 0 T, Y r s ∈ closedBall 0 R := fun r s hs ↦ by
    rw [mem_closedBall, dist_zero_right]; exact hY_bdd r s hs
  have hstar_ball : ∀ s ∈ Icc 0 T, Y_star s ∈ closedBall 0 R := fun s hs ↦
    isClosed_closedBall.mem_of_tendsto (hY_unif.tendsto_at hs)
      (Eventually.of_forall fun r ↦ hball r s hs)
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 8)) R).uniformContinuousOn_of_continuous
      hG.continuousOn)
  intro ε hε
  obtain ⟨δ, hδ, hGδ⟩ := huc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hY_unif δ hδ] with r hr s hs
  have hlt := hGδ _ (hstar_ball s hs) _ (hball r s hs) (hr s hs)
  rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le

private lemma intervalIntegrable_smul_of_admissible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t η₁_max η₂_max η₃_max : ℝ} (ht : t ∈ Icc 0 T)
    (h₁ : η₁_max ≤ 1) (h₂ : η₂_max ≤ 1) (h₃ : η₃_max ≤ 1)
    {w : ℝ → Fin 3 → ℝ} (hw : IsAdmissibleControl T η₁_max η₂_max η₃_max w)
    {G : ℝ → E} (hG : ContinuousOn G (Icc 0 T)) (k : Fin 3) :
    IntervalIntegrable (fun s ↦ w s k • G s) volume 0 t := by
  obtain ⟨hw_m, hw_u⟩ := isAdmissibleControl_iff.mp hw
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max M 0)).mono_set hsub).mono'
    ((((continuous_apply k).comp_aestronglyMeasurable hw_m).smul
      (hG.aestronglyMeasurable measurableSet_Icc)).mono_measure (Measure.restrict_mono hsub le_rfl))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  have hwk : |w s k| ≤ 1 := by
    have hu := mem_ocpControlSet_iff.mp (hw_u s (hsub hs))
    fin_cases k <;> dsimp
    · rw [abs_of_nonneg hu.1.1]; exact hu.1.2.trans h₁
    · rw [abs_of_nonneg hu.2.1.1]; exact hu.2.1.2.trans h₂
    · rw [abs_of_nonneg hu.2.2.1]; exact hu.2.2.2.trans h₃
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hwk).trans ((hM s (hsub hs)).trans (le_max_left M 0))

/-- **Existence of an optimal control pair `(η_star, X_star)` (`\label{Prop_existence_OCP}`,
Appendix A.7)**: for `0 ≤ T`, admissible bounds `η_i^max ∈ [0, 1]`, nonnegative state weights
`c₁..c₅`, strictly positive quadratic control weights `d₁, d₂, d₃ > 0`, and initial state
`X₀ ∈ coinfOmega Λ μ Λ_m μ_m`, there exists an admissible control `η_star` and associated
Carathéodory trajectory `X_star` minimizing `ocpCost` over all initial-value admissible pairs
`(η, X)` (matching `Template3.tex:907` without the conflicting `X(T) = X_f` constraint in
`Template3.tex:877`). -/
theorem exists_optimalControl
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T η₁_max η₂_max η₃_max : ℝ}
    (hT : 0 ≤ T)
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ)
    (hμ_z : 0 ≤ μ_z) (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε)
    (hΛ_m : 0 < Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hη₁ : η₁_max ∈ Icc 0 1) (hη₂ : η₂_max ∈ Icc 0 1) (hη₃ : η₃_max ∈ Icc 0 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ coinfOmega Λ μ Λ_m μ_m) :
    ∃ (η_star : ℝ → Fin 3 → ℝ) (X_star : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl T η₁_max η₂_max η₃_max η_star ∧
      IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        T X₀ η_star X_star ∧
      ∀ (η : ℝ → Fin 3 → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl T η₁_max η₂_max η₃_max η →
        IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X →
        ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X_star η_star ≤
          ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X η := by
  have h0_adm : IsAdmissibleControl T η₁_max η₂_max η₃_max 0 :=
    isAdmissibleControl_iff.mpr
      ⟨aestronglyMeasurable_const, fun _ _ ↦ zero_mem_ocpControlSet hη₁.1 hη₂.1 hη₃.1⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · obtain ⟨X_star, hX_star, -, -, -⟩ := existsUnique_isOCPSolution le_rfl hη₁.2 hη₂.2 hη₃.2
      hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z hω₁ hω₂ hε hΛ_m hα_m hμ_m hX₀ h0_adm
    exact ⟨0, X_star, h0_adm, hX_star, fun _ _ _ _ ↦ by simp [ocpCost_def]⟩
  let U := ocpControlSet η₁_max η₂_max η₃_max
  let Adm := {η : ℝ → Fin 3 → ℝ | IsAdmissibleControl T η₁_max η₂_max η₃_max η}
  have hsol_ex : ∀ η : Adm, ∃ X,
      IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η.1 X ∧
      (∀ t ∈ Icc 0 T, X t ∈ coinfOmega Λ μ Λ_m μ_m) ∧
      ∀ Y, IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η.1 Y →
        EqOn Y X (Icc 0 T) := fun η ↦ by
    obtain ⟨X, h1, h2, -, h4⟩ := existsUnique_isOCPSolution hT_pos.le hη₁.2 hη₂.2 hη₃.2
      hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z hω₁ hω₂ hε hΛ_m hα_m hμ_m hX₀ η.2
    exact ⟨X, h1, h2, h4⟩
  choose solOf hsolOf hsolOmega hsolUniq using hsol_ex
  have hsol_0 : ∀ η : Adm, solOf η 0 = X₀ := fun η ↦ (isOCPSolution_iff.mp (hsolOf η)).2.1
  have hsol_int : ∀ η : Adm, ∀ t ∈ Icc 0 T, solOf η t = X₀ + ∫ s in (0 : ℝ)..t,
      ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (solOf η s) (η.1 s) :=
    fun η ↦ (isOCPSolution_iff.mp (hsolOf η)).2.2
  have hsol_cont : ∀ η : Adm, ContinuousOn (solOf η) (Icc 0 T) :=
    fun η ↦ uIcc_of_le hT_pos.le ▸ (isOCPSolution_iff.mp (hsolOf η)).1.continuousOn
  let J_of (η : Adm) : ℝ := ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T (solOf η) η.1
  have hS_ne : (range J_of).Nonempty := ⟨J_of ⟨0, h0_adm⟩, mem_range_self _⟩
  have hS_bdd : BddBelow (range J_of) := ⟨0, by
    rintro _ ⟨η, rfl⟩
    have hge := ocpCost_ge_min_half_integral_sum_sq hc₁ hc₂ hc₃ hc₄ hc₅ d₁ d₂ d₃ hT_pos.le
      (hsol_cont η)
      (fun t ht ↦ ODE.mem_nonnegOrthant_iff.mpr (mem_coinfOmega_iff.mp (hsolOmega η t ht)).1) η.2
    exact (mul_nonneg (half_pos (lt_min hd₁ (lt_min hd₂ hd₃))).le
      (intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hge⟩
  set J_inf : ℝ := sInf (range J_of)
  have hmin_seq : ∀ j : ℕ, ∃ η : Adm, J_of η < J_inf + 1 / ((j : ℝ) + 1) := fun j ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    obtain ⟨_, ⟨η, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right J_inf (div_pos zero_lt_one hj_pos))
    exact ⟨η, hv⟩
  choose η_seq hη_seq_lt using hmin_seq
  have hJ_tend : Tendsto (fun j ↦ J_of (η_seq j)) atTop (𝓝 J_inf) := by
    have hupper : Tendsto (fun j : ℕ ↦ J_inf + 1 / ((j : ℝ) + 1)) atTop (𝓝 J_inf) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := J_inf)).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j ↦ csInf_le hS_bdd (mem_range_self (η_seq j))) (fun j ↦ (hη_seq_lt j).le)
  set R_Ω : ℝ := 3 * max (Λ / μ) (Λ_m / μ_m)
  have hnorm_sol : ∀ (η : Adm), ∀ t ∈ Icc 0 T, ‖solOf η t‖ ≤ R_Ω := fun η t ht ↦
    norm_le_of_mem_coinfOmega (div_nonneg hΛ.le hμ.le) (hsolOmega η t ht)
  let F₀ := coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
  let Fk := ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m
  have heq_aff : ∀ j, ∀ t ∈ Icc 0 T, solOf (η_seq j) t = solOf (η_seq j) 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (solOf (η_seq j) s) + ∑ k : Fin 3, (η_seq j).1 s k •
        Fk k (solOf (η_seq j) s)) := fun j t ht ↦ by
    rw [hsol_0 (η_seq j), hsol_int (η_seq j) t ht]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ ocpField_eq_controlAffine ..
  have hη_seq_meas : ∀ j, AEStronglyMeasurable (η_seq j).1 (volume.restrict (Icc 0 T)) :=
    fun j ↦ (isAdmissibleControl_iff.mp (η_seq j).2).1
  have hη_seq_mem : ∀ j, ∀ t ∈ Icc 0 T, (η_seq j).1 t ∈ U :=
    fun j ↦ (isAdmissibleControl_iff.mp (η_seq j).2).2
  obtain ⟨φ₁, X_star, _, hφ₁_mono, -, -, hX_star_ac, hX_unif₁, -⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT_pos
      (isCompact_ocpControlSet η₁_max η₂_max η₃_max) (convex_ocpControlSet η₁_max η₂_max η₃_max)
      (continuous_coinfField ..) (continuous_ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m)
      hη_seq_meas (fun j ↦ (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hη_seq_mem j t ht)
      ⟨R_Ω, fun j t ht ↦ hnorm_sol (η_seq j) t ht⟩ heq_aff
  obtain ⟨φ₂, u_lim, hφ₂_mono, hu_lim_meas, hu_lim_mem, hweak_raw⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT_pos.le
      (isCompact_ocpControlSet η₁_max η₂_max η₃_max) (convex_ocpControlSet η₁_max η₂_max η₃_max)
      (fun r ↦ hη_seq_meas (φ₁ r))
      (fun r ↦ (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hη_seq_mem (φ₁ r) t ht)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hX_unif : TendstoUniformlyOn (fun r ↦ solOf (η_seq (φ r))) X_star atTop (Icc 0 T) :=
    tendstoUniformlyOn_iff.mpr fun ε' hε' ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendstoUniformlyOn_iff.mp hX_unif₁ ε' hε')
      exact eventually_atTop.mpr ⟨N, fun r hr t ht ↦ hN (φ₂ r) (hr.trans (hφ₂_mono.id_le r)) t ht⟩
  classical
  let η_star : ℝ → Fin 3 → ℝ := fun t ↦ if u_lim t ∈ U then u_lim t else 0
  have hη_star_ae : η_star =ᵐ[volume.restrict (Icc 0 T)] u_lim :=
    hu_lim_mem.mono fun t ht ↦ by dsimp only [η_star, U]; split_ifs; rfl
  have hη_star_mem : ∀ t ∈ Icc 0 T, η_star t ∈ U := fun t _ ↦ by
    dsimp only [η_star]; split_ifs with h
    · exact h
    · exact zero_mem_ocpControlSet hη₁.1 hη₂.1 hη₃.1
  have hη_star_meas : AEStronglyMeasurable η_star (volume.restrict (Icc 0 T)) :=
    hu_lim_meas.congr hη_star_ae.symm
  have hη_star_adm : IsAdmissibleControl T η₁_max η₂_max η₃_max η_star :=
    isAdmissibleControl_iff.mpr ⟨hη_star_meas, hη_star_mem⟩
  have hweak : ∀ (k : Fin 3) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, (η_seq (φ r)).1 t k * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, η_star t k * ψ t)) := fun k ψ hψ ↦ by
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hη_star_ae] with t ht hmem
      rw [ht (Ioc_subset_Icc_self (uIoc_of_le hT_pos.le ▸ hmem))])]
    exact hweak_raw k ψ hψ
  have hX_star_0 : X_star 0 = X₀ :=
    tendsto_nhds_unique (hX_unif.tendsto_at (left_mem_Icc.mpr hT_pos.le))
      (tendsto_const_nhds.congr fun r ↦ (hsol_0 (η_seq (φ r))).symm)
  have hX_star_cont : ContinuousOn X_star (Icc 0 T) :=
    uIcc_of_le hT_pos.le ▸ hX_star_ac.continuousOn
  have hu_bdd1 : ∀ w ∈ U, ∀ k : Fin 3, |w k| ≤ 1 := fun w hw k ↦ by
    rw [mem_ocpControlSet_iff] at hw
    fin_cases k <;> dsimp
    · rw [abs_of_nonneg hw.1.1]; exact hw.1.2.trans hη₁.2
    · rw [abs_of_nonneg hw.2.1.1]; exact hw.2.1.2.trans hη₂.2
    · rw [abs_of_nonneg hw.2.2.1]; exact hw.2.2.2.trans hη₃.2
  have hX_star_sol : IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      T X₀ η_star X_star := by
    refine isOCPSolution_iff.mpr ⟨hX_star_ac, hX_star_0, fun t ht ↦ ?_⟩
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hF₀_cont : Continuous F₀ :=
      continuous_coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
    have hdrift_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, F₀ (solOf (η_seq (φ r)) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, F₀ (X_star s))) := by
      have h0 := tendsto_zero_intervalIntegral_of_eventually_norm_le ht.1 fun ε' hε' ↦
        (eventually_norm_comp_sub_le_of_tendstoUniformlyOn hF₀_cont
          (fun r s hs ↦ hnorm_sol (η_seq (φ r)) s hs) hX_unif ε' hε').mono
          fun r hr s hs ↦ hr s (hsub hs)
      simpa only [zero_add] using (h0.add (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t,
        F₀ (X_star s)))).congr fun r ↦ by
          have hi1 : IntervalIntegrable (fun s ↦ F₀ (solOf (η_seq (φ r)) s)) volume 0 t :=
            (hF₀_cont.comp_continuousOn
              ((hsol_cont (η_seq (φ r))).mono hsub)).intervalIntegrable_of_Icc ht.1
          have hi2 : IntervalIntegrable (fun s ↦ F₀ (X_star s)) volume 0 t :=
            (hF₀_cont.comp_continuousOn
              (hX_star_cont.mono hsub)).intervalIntegrable_of_Icc ht.1
          rw [intervalIntegral.integral_sub hi1 hi2, sub_add_cancel]
    have hctrl_tend : ∀ k : Fin 3,
        Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, (η_seq (φ r)).1 s k • Fk k (solOf (η_seq (φ r)) s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, η_star s k • Fk k (X_star s))) := fun k ↦ by
      have hFk_cont : Continuous (Fk k) := continuous_ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m k
      have hwk : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, (η_seq (φ r)).1 s k • Fk k (X_star s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, η_star s k • Fk k (X_star s))) :=
        Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul (R := 1) hT_pos.le
          (left_mem_Icc.mpr hT_pos.le) ht ht.1
          (fun r ↦ (continuous_apply k).comp_aestronglyMeasurable (hη_seq_meas (φ r)))
          (fun r ↦ (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
            hu_bdd1 _ (hη_seq_mem (φ r) s hs) k)
          ((continuous_apply k).comp_aestronglyMeasurable hη_star_meas)
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hu_bdd1 _ (hη_star_mem s hs) k)
          (hweak k) (hFk_cont.comp_continuousOn hX_star_cont).integrableOn_Icc
      have hrem := tendsto_zero_intervalIntegral_of_eventually_norm_le
        (f := fun r s ↦ (η_seq (φ r)).1 s k • (Fk k (solOf (η_seq (φ r)) s) - Fk k (X_star s)))
        ht.1 fun ε' hε' ↦
          (eventually_norm_comp_sub_le_of_tendstoUniformlyOn hFk_cont
            (fun r s hs ↦ hnorm_sol (η_seq (φ r)) s hs) hX_unif ε' hε').mono fun r hr s hs ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact (mul_le_of_le_one_left (norm_nonneg _)
                (hu_bdd1 _ (hη_seq_mem (φ r) s (hsub hs)) k)).trans (hr s (hsub hs))
      simpa only [zero_add] using (hrem.add hwk).congr fun r ↦ by
        have hi1 : IntervalIntegrable
            (fun s ↦ (η_seq (φ r)).1 s k • Fk k (solOf (η_seq (φ r)) s)) volume 0 t :=
          intervalIntegrable_smul_of_admissible ht hη₁.2 hη₂.2 hη₃.2 (η_seq (φ r)).2
            (hFk_cont.comp_continuousOn (hsol_cont (η_seq (φ r)))) k
        have hi2 : IntervalIntegrable
            (fun s ↦ (η_seq (φ r)).1 s k • Fk k (X_star s)) volume 0 t :=
          intervalIntegrable_smul_of_admissible ht hη₁.2 hη₂.2 hη₃.2 (η_seq (φ r)).2
            (hFk_cont.comp_continuousOn hX_star_cont) k
        rw [show (fun s ↦ (η_seq (φ r)).1 s k • (Fk k (solOf (η_seq (φ r)) s) - Fk k (X_star s))) =
            fun s ↦ (η_seq (φ r)).1 s k • Fk k (solOf (η_seq (φ r)) s) -
              (η_seq (φ r)).1 s k • Fk k (X_star s) by funext s; exact smul_sub ..,
          intervalIntegral.integral_sub hi1 hi2, sub_add_cancel]
    have hsplit_int : ∀ (Z : ℝ → EuclideanSpace ℝ (Fin 8)) (w : ℝ → Fin 3 → ℝ),
        ContinuousOn Z (Icc 0 T) → IsAdmissibleControl T η₁_max η₂_max η₃_max w →
        (∫ s in (0 : ℝ)..t,
          ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (Z s) (w s)) =
        (∫ s in (0 : ℝ)..t, F₀ (Z s)) +
          ∑ k : Fin 3, ∫ s in (0 : ℝ)..t, w s k • Fk k (Z s) := fun Z w hZc hw ↦ by
      simp_rw [ocpField_eq_controlAffine]
      have hi0 : IntervalIntegrable (fun s ↦ F₀ (Z s)) volume 0 t :=
        (hF₀_cont.comp_continuousOn (hZc.mono hsub)).intervalIntegrable_of_Icc ht.1
      have hik : ∀ k : Fin 3, IntervalIntegrable (fun s ↦ w s k • Fk k (Z s)) volume 0 t :=
        fun k ↦ intervalIntegrable_smul_of_admissible ht hη₁.2 hη₂.2 hη₃.2 hw
          ((continuous_ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m k).comp_continuousOn hZc) k
      have hisum : IntervalIntegrable (fun s ↦ ∑ k : Fin 3, w s k • Fk k (Z s)) volume 0 t := by
        rw [show (fun s ↦ ∑ k : Fin 3, w s k • Fk k (Z s)) =
            ∑ k : Fin 3, (fun s ↦ w s k • Fk k (Z s)) by funext s; simp]
        exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hik k
      rw [intervalIntegral.integral_add hi0 hisum,
        intervalIntegral.integral_finsetSum fun k _ ↦ hik k]
    have hrhs_tend : Tendsto (fun r ↦ X₀ + ∫ s in (0 : ℝ)..t,
        ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          (solOf (η_seq (φ r)) s) ((η_seq (φ r)).1 s)) atTop
        (𝓝 (X₀ + ∫ s in (0 : ℝ)..t,
          ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
            (X_star s) (η_star s))) := by
      simp_rw [hsplit_int _ _ (hsol_cont (η_seq (φ _))) (η_seq (φ _)).2,
        hsplit_int X_star η_star hX_star_cont hη_star_adm]
      exact tendsto_const_nhds.add (hdrift_tend.add (tendsto_finsetSum _ fun k _ ↦ hctrl_tend k))
    exact tendsto_nhds_unique (hX_unif.tendsto_at ht)
      (hrhs_tend.congr fun r ↦ (hsol_int (η_seq (φ r)) t ht).symm)
  have hcost_le_inf : ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X_star η_star ≤ J_inf := by
    let stateCost (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
      c₁ * x 1 + c₂ * x 2 + c₃ * x 3 + c₄ * x 7 + c₅ * x 4
    have hstate_cont : Continuous stateCost := by
      have hp : ∀ j : Fin 8, Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ x j) :=
        fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h4 := hp 4; have h7 := hp 7
      dsimp only [stateCost]; fun_prop
    have hstate_tend : Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, stateCost (solOf (η_seq (φ r)) t))
        atTop (𝓝 (∫ t in (0 : ℝ)..T, stateCost (X_star t))) := by
      have h0 := tendsto_zero_intervalIntegral_of_eventually_norm_le hT_pos.le
        (eventually_norm_comp_sub_le_of_tendstoUniformlyOn hstate_cont
          (fun r s hs ↦ hnorm_sol (η_seq (φ r)) s hs) hX_unif)
      simpa only [zero_add] using (h0.add (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T,
        stateCost (X_star t)))).congr fun r ↦ by
          have hi1 : IntervalIntegrable (fun t ↦ stateCost (solOf (η_seq (φ r)) t)) volume 0 T :=
            (hstate_cont.comp_continuousOn
              (hsol_cont (η_seq (φ r)))).intervalIntegrable_of_Icc hT_pos.le
          have hi2 : IntervalIntegrable (fun t ↦ stateCost (X_star t)) volume 0 T :=
            (hstate_cont.comp_continuousOn hX_star_cont).intervalIntegrable_of_Icc hT_pos.le
          rw [intervalIntegral.integral_sub hi1 hi2, sub_add_cancel]
    let d_vec : Fin 3 → ℝ := ![d₁, d₂, d₃]
    have hd_pos : ∀ k : Fin 3, 0 < d_vec k := fun k ↦ by fin_cases k <;> assumption
    have hη_star_int : ∀ k : Fin 3, IntegrableOn (fun t ↦ η_star t k) (Icc 0 T) := fun k ↦
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).mono'
        ((continuous_apply k).comp_aestronglyMeasurable hη_star_meas)
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
          simpa using hu_bdd1 _ (hη_star_mem t ht) k)
    have hmul_int : ∀ (w₁ w₂ : ℝ → Fin 3 → ℝ),
        IsAdmissibleControl T η₁_max η₂_max η₃_max w₁ →
        IsAdmissibleControl T η₁_max η₂_max η₃_max w₂ →
        ∀ k : Fin 3, IntervalIntegrable (fun t ↦ w₁ t k * w₂ t k) volume 0 T :=
      fun w₁ w₂ hw₁ hw₂ k ↦ by
        obtain ⟨hw₁_m, hw₁_u⟩ := isAdmissibleControl_iff.mp hw₁
        obtain ⟨hw₂_m, hw₂_u⟩ := isAdmissibleControl_iff.mp hw₂
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).mono'
          (((continuous_apply k).comp_aestronglyMeasurable hw₁_m).mul
            ((continuous_apply k).comp_aestronglyMeasurable hw₂_m))
          ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            nlinarith [hu_bdd1 _ (hw₁_u t ht) k, hu_bdd1 _ (hw₂_u t ht) k,
              abs_nonneg (w₁ t k), abs_nonneg (w₂ t k)])
    have hdecomp : ∀ (Z : ℝ → EuclideanSpace ℝ (Fin 8)) (w : ℝ → Fin 3 → ℝ),
        ContinuousOn Z (Icc 0 T) → IsAdmissibleControl T η₁_max η₂_max η₃_max w →
        ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T Z w =
          (∫ t in (0 : ℝ)..T, stateCost (Z t)) +
            ∑ k : Fin 3, (d_vec k / 2) * ∫ t in (0 : ℝ)..T, (w t k) ^ 2 := fun Z w hZc hw ↦ by
      have his : IntervalIntegrable (fun t ↦ stateCost (Z t)) volume 0 T :=
        (hstate_cont.comp_continuousOn hZc).intervalIntegrable_of_Icc hT_pos.le
      have hik : ∀ k : Fin 3,
          IntervalIntegrable (fun t ↦ (d_vec k / 2) * (w t k) ^ 2) volume 0 T := fun k ↦
        ((hmul_int w w hw hw k).const_mul (d_vec k / 2)).congr fun _ _ ↦ by rw [sq]
      have hisum : IntervalIntegrable
          (fun t ↦ ∑ k : Fin 3, (d_vec k / 2) * (w t k) ^ 2) volume 0 T := by
        rw [show (fun t ↦ ∑ k : Fin 3, (d_vec k / 2) * (w t k) ^ 2) =
            ∑ k : Fin 3, (fun t ↦ (d_vec k / 2) * (w t k) ^ 2) by ext t; simp]
        exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hik k
      have hfun : ∀ t, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (Z t) (w t) =
          stateCost (Z t) + ∑ k : Fin 3, (d_vec k / 2) * (w t k) ^ 2 := fun t ↦ by
        simp [ocpLagrangian_def, stateCost, d_vec, Fin.sum_univ_three]; ring
      rw [ocpCost_def]
      simp_rw [hfun]
      rw [intervalIntegral.integral_add his hisum,
        intervalIntegral.integral_finsetSum fun k _ ↦ hik k]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    let L_low (r : ℕ) : ℝ :=
      (∫ t in (0 : ℝ)..T, stateCost (solOf (η_seq (φ r)) t)) +
        ∑ k : Fin 3, ((d_vec k / 2) * (∫ t in (0 : ℝ)..T, (η_star t k) ^ 2) +
          d_vec k * ((∫ t in (0 : ℝ)..T, (η_seq (φ r)).1 t k * η_star t k) -
            ∫ t in (0 : ℝ)..T, η_star t k * η_star t k))
    have hL_low_le : ∀ r, L_low r ≤ J_of (η_seq (φ r)) := fun r ↦ by
      rw [show J_of (η_seq (φ r)) = ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T
          (solOf (η_seq (φ r))) (η_seq (φ r)).1 from rfl,
        hdecomp _ _ (hsol_cont (η_seq (φ r))) (η_seq (φ r)).2]
      dsimp only [L_low]
      gcongr with k
      have hi_rr := (hmul_int _ _ (η_seq (φ r)).2 (η_seq (φ r)).2 k).congr fun _ _ ↦ (sq _).symm
      have hi_ss := (hmul_int _ _ hη_star_adm hη_star_adm k).congr fun _ _ ↦ (sq _).symm
      have hi_rs := hmul_int _ _ (η_seq (φ r)).2 hη_star_adm k
      have hi_ss' := hmul_int _ _ hη_star_adm hη_star_adm k
      have hsq_ge : (∫ t in (0 : ℝ)..T, (η_star t k) ^ 2) +
          2 * ((∫ t in (0 : ℝ)..T, (η_seq (φ r)).1 t k * η_star t k) -
            ∫ t in (0 : ℝ)..T, η_star t k * η_star t k) ≤
          ∫ t in (0 : ℝ)..T, ((η_seq (φ r)).1 t k) ^ 2 := by
        rw [← intervalIntegral.integral_sub hi_rs hi_ss', ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hi_ss ((hi_rs.sub hi_ss').const_mul 2)]
        refine intervalIntegral.integral_mono_on hT_pos.le
          (hi_ss.add ((hi_rs.sub hi_ss').const_mul 2)) hi_rr fun t _ ↦ ?_
        nlinarith [sq_nonneg ((η_seq (φ r)).1 t k - η_star t k)]
      have hdk := hd_pos k; nlinarith
    have hL_low_tend : Tendsto L_low atTop
        (𝓝 (ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X_star η_star)) := by
      rw [hdecomp X_star η_star hX_star_cont hη_star_adm]
      refine hstate_tend.add (tendsto_finsetSum _ fun k _ ↦ ?_)
      have hzero_term : Tendsto (fun r ↦ d_vec k *
          ((∫ t in (0 : ℝ)..T, (η_seq (φ r)).1 t k * η_star t k) -
            ∫ t in (0 : ℝ)..T, η_star t k * η_star t k)) atTop (𝓝 0) := by
        simpa only [sub_self, mul_zero] using
          ((hweak k _ (hη_star_int k)).sub
            (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, η_star t k * η_star t k))).const_mul
              (d_vec k)
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (d_vec k / 2) * ∫ t in (0 : ℝ)..T, (η_star t k) ^ 2)).add
          hzero_term
    exact le_of_tendsto_of_tendsto hL_low_tend (hJ_tend.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall hL_low_le)
  refine ⟨η_star, X_star, hη_star_adm, hX_star_sol, fun η X hη hX ↦ ?_⟩
  have heq_X : EqOn X (solOf ⟨η, hη⟩) (Icc 0 T) := hsolUniq ⟨η, hη⟩ X hX
  have hcost_eq : ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X η = J_of ⟨η, hη⟩ := by
    dsimp only [J_of]; rw [ocpCost_def, ocpCost_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT_pos.le] at ht; rw [heq_X ht]
  rw [hcost_eq]
  exact hcost_le_inf.trans (csInf_le hS_bdd (mem_range_self (⟨η, hη⟩ : Adm)))

end Papers.arxiv_2309_12385
