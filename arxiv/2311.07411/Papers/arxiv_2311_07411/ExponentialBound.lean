module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.PrefixSuboptMGF

/-!
# Exponential Suboptimality MGF Induction, Lemma 3, and Quadratic-Growth Ball Tail Bound

This module completes Section 3 of Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on
Policy Gradient Algorithms* (`arXiv:2311.07411v3`, `mainVDec9.tex`, lines 302–433), under
standard Lean axioms:

1. **Exponential Suboptimality MGF Induction (`exp_subopt_mgf_induction_le`)**: inductive
   verification of $\mathbb{E}[\exp(\nu Y_n) \mathbf{1}_{A_n}] \le \exp(\nu K)$ for $0 \le \nu
   \le K^{-1}$ over `plPrefixEvent`.
2. **Lemma 3 (`lem:LDP:up`)**: `exp_subopt_upper_bound_at`, uniform-in-`n` prefix bound
   `exp_subopt_upper_bound_prefix`, finite-horizon `T` bound `exp_subopt_upper_bound_le_T`, and
   unified existential version `exists_pos_softmaxPlConst_exp_subopt_upper_bound` (incorporating
   the repaired $\mu$ factor in $t_0$ and handling both `card A = 1` and `2 ≤ card A`).
3. **Quadratic Growth & Ball Tail Bound (`exists_quadGrowth_rowCentered_of_softmaxPlConst_ge`,
   `exp_rowCentered_ball_tail_bound`)**: global quadratic growth on PL superlevel sets and the
   Gaussian-scale exponential ball tail bound on row-centered parameter deviations
   `‖rowCenterLogits (θ_n ω) - softmaxOptLogits‖`.

## Main declarations

- `Papers.arxiv_2311_07411.exp_subopt_mgf_induction_le`,
  `Papers.arxiv_2311_07411.exp_subopt_upper_bound_at`,
  `Papers.arxiv_2311_07411.exp_subopt_upper_bound_prefix`,
  `Papers.arxiv_2311_07411.exp_subopt_upper_bound_le_T`,
  `Papers.arxiv_2311_07411.exists_pos_softmaxPlConst_exp_subopt_upper_bound`.
- `Papers.arxiv_2311_07411.exists_quadGrowth_rowCentered_of_softmaxPlConst_ge`,
  `Papers.arxiv_2311_07411.exp_rowCentered_ball_tail_bound`.

## Source correspondence

- `mainVDec9.tex`: Section 3, Lemma 3 (`\label{lem:LDP:up}`,
  lines 302–324, proof lines 326–425) and parameter ball tail bound (lines 428–433).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

section Lemma3AndTail

/-- Inductive suboptimality MGF bound on `plPrefixEvent ... μ n`: for `2 ≤ card A` and
`0 ≤ ν ≤ K⁻¹`, `∫ ω in A_n, exp(ν (n + 1 + t₀) (V(θ_n ω) - V(θStar))) ∂prob ≤ exp(ν K)`. -/
theorem exp_subopt_mgf_induction_le
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ σ η t₀ L₁ μ K : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S) (hρ : ∀ s : S, 0 < (ρ s).toReal)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)}
    {θStar : EuclideanSpace ℝ (S × A)} (hθStar : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hη : 0 < η) (hA : 2 ≤ Fintype.card A)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) ≤ K)
    {N : ℕ}
    (hK_rec : ∀ k < N,
      let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      let ηk := spgStepSize η t₀ k
      let ak := (((k : ℝ) + 1 + t₀ + 1) / ((k : ℝ) + 1 + t₀)) * (1 - μ * ηk + μ * ηk ^ 2 * L₁)
      let bk := η / √((k : ℝ) + 1 + t₀)
      let ck := η ^ 2 * L₁ / ((k : ℝ) + 1 + t₀ + 1)
      ak + B₀ * C₀ * bk ^ 2 < 1 ∧ 2 * ck * C_M / (1 - (ak + B₀ * C₀ * bk ^ 2)) ≤ K) :
    ∀ n ≤ N, ∀ ν : ℝ, 0 ≤ ν → ν ≤ K⁻¹ →
      IntegrableOn (fun ω ↦ Real.exp (ν * (((n : ℝ) + 1 + t₀) *
        (mdpRegCostValue P c τ hγ₀ hγ₁
          (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ))))
        (plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n) prob ∧
      ∫ ω in plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n,
        Real.exp (ν * (((n : ℝ) + 1 + t₀) *
          (mdpRegCostValue P c τ hγ₀ hγ₁
            (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)) ρ -
            mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ))) ∂prob ≤
        Real.exp (ν * K) := by
  classical
  have _ := hZM.isMarkovKernel
  let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
  let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
  let C₀ := 2 * L₁ * σ ^ 2
  obtain ⟨hμ_eta, ht₀_1, ht₀_step⟩ := ht₀_pl
  have hσ := hSG.pos_sigma
  have hCM_pos : 0 < C_M := by
    have : 0 < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    dsimp only [C_M]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_B₀
  obtain ⟨hμ_pos, ht₀_gt, _, _, _⟩ :=
    rec_coeff_lt_one_and_ratio_le Fintype.card_pos hσ hL₁ hη hμ_eta ht₀_1 0
  let ηSeq := spgStepSize η t₀
  let θSeq := spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z
  let V := fun θ : EuclideanSpace ℝ (S × A) ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ
  let g := softmaxRegGrad P c τ hγ₀ hγ₁ ρ
  let VStar := V θStar
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) + 1 + t₀) * (V (θSeq n ω) - VStar)
  let A_ev := plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ
  have hV_cont : Continuous V :=
    (contDiff_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ (n := 0)).continuous
  have hV_diff : ∀ θ : EuclideanSpace ℝ (S × A), 0 ≤ V θ - VStar := fun θ ↦ sub_nonneg.mpr
    (mem_optimalParamSet_iff.mp hθStar (softmaxPolicy θ))
  have hsmooth := abs_mdpRegCostValue_sub_inner_le_of_lipschitzWith P c τ hγ₀ hγ₁ ρ hLip
  by_cases hne0 : (A_ev 0).Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne0
    have hμ_le_2L : μ ≤ 2 * L₁ := (mem_plPrefixEvent_iff.mp hω₀ 0 le_rfl).trans
      (softmaxPlConst_le_two_mul_lipschitz P c hγ₀ hγ₁ hτ hρ hA hL₁ hLip _)
    intro n; induction n with
    | zero =>
      intro _ ν hν₀ _
      have hY0_eq : ∀ ω, Y 0 ω = (t₀ + 1) * (V (θ₁ ω) - VStar) := fun ω ↦ by
        dsimp only [Y, θSeq]; rw [spgIterate_zero]; push_cast; ring
      have hf_meas : Measurable (fun ω ↦ Real.exp (ν * Y 0 ω)) := by
        simp_rw [hY0_eq]
        exact Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
          ((hV_cont.measurable.comp hZM.measurable_init).sub_const VStar)))
      have hbd : ∀ ω, ‖Real.exp (ν * Y 0 ω)‖ ≤ Real.exp (ν * K) := fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, hY0_eq]
        exact mul_le_mul_of_nonneg_left (hK_init ω) hν₀
      have hint_all := Integrable.of_bound hf_meas.aestronglyMeasurable
        (Real.exp (ν * K)) (ae_of_all prob hbd)
      refine ⟨hint_all.integrableOn, ?_⟩
      have hle_const := integral_mono (μ := prob.restrict (A_ev 0)) hint_all.integrableOn
        (integrable_const (μ := prob) (Real.exp (ν * K))).integrableOn fun ω ↦ by
          have := hbd ω; rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at this
      rw [setIntegral_const, smul_eq_mul] at hle_const
      have hp1 : prob.real (A_ev 0) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _) (measure_ne_top prob _)).trans_eq probReal_univ
      exact hle_const.trans (by nlinarith [Real.exp_pos (ν * K)])
    | succ k ih =>
      intro hk_succ ν hν₀ hνK
      have hk : k < N := hk_succ
      obtain ⟨hak_lt, hK_ratio⟩ := hK_rec k hk
      let ηk := ηSeq k
      let ak := (((k : ℝ) + 1 + t₀ + 1) / ((k : ℝ) + 1 + t₀)) * (1 - μ * ηk + μ * ηk ^ 2 * L₁)
      let bk := η / √((k : ℝ) + 1 + t₀)
      let ck := η ^ 2 * L₁ / ((k : ℝ) + 1 + t₀ + 1)
      have hk0 : 0 < (k : ℝ) + 1 + t₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk1 : 0 < (k : ℝ) + 1 + t₀ + 1 := by linarith
      have hk1_ge1 : 1 ≤ (k : ℝ) + 1 + t₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hηk_pos : 0 < ηk := by
        dsimp only [ηk, ηSeq]; rw [spgStepSize_apply]; exact div_pos hη hk1
      have hLηk : L₁ * ηk ≤ 1 := by
        dsimp only [ηk, ηSeq]; rw [spgStepSize_apply, ← mul_div_assoc]
        exact (div_le_one hk1).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hak_pos : 0 < ak := mul_pos (div_pos hk1 hk0) (by
        have := mul_le_mul_of_nonneg_right hμ_le_2L (mul_nonneg hηk_pos.le (sub_nonneg.mpr hLηk))
        nlinarith [sq_nonneg (L₁ * ηk - 1 / 2)])
      let ν' := ν * (ak + B₀ * C₀ * bk ^ 2)
      obtain ⟨hint_ih, ih_int⟩ := ih (Nat.le_of_lt hk) ν'
        (mul_nonneg hν₀ (add_nonneg hak_pos.le (by positivity)))
        (((mul_le_mul_of_nonneg_left hak_lt.le hν₀).trans_eq (mul_one _)).trans hνK)
      have hpath : ∀ ω ∈ A_ev k,
          Y (k + 1) ω ≤ ak * Y k ω + η * ⟪g (θSeq k ω), Z k ω⟫_ℝ + ck * ‖Z k ω‖ ^ 2 :=
        fun ω hω ↦ by
          have hpl_k : μ * (V (θSeq k ω) - VStar) ≤ ‖g (θSeq k ω)‖ ^ 2 := by
            simpa only [V, VStar, g, mdpRegCostValue_eq_of_mem_optimalParamSet P c hγ₀ hγ₁ hτ
              hθStar] using mul_sub_le_norm_softmaxRegGrad_sq_of_softmaxPlConst_ge P c hγ₀ hγ₁ hτ
              hρ (mem_plPrefixEvent_iff.mp hω k le_rfl)
          have hsm_k := (abs_le.mp (hsmooth (θSeq k ω) (θSeq (k + 1) ω))).2
          rw [show θSeq (k + 1) ω - θSeq k ω = ηk • (Z k ω - g (θSeq k ω)) from
            by dsimp only [θSeq, ηk]; rw [spgIterate_succ, smul_sub]; abel] at hsm_k
          have hV_step := spg_one_step_subopt_le hηk_pos.le hL₁.le hLηk hpl_k hsm_k
          have heta_k : ((k : ℝ) + 1 + t₀ + 1) * ηk = η := by
            dsimp only [ηk, ηSeq]; rw [spgStepSize_apply]; field_simp [hk1.ne']
          have hck_eq : ((k : ℝ) + 1 + t₀ + 1) * (ηk ^ 2 * L₁) = ck := by
            dsimp only [ηk, ηSeq, ck]; rw [spgStepSize_apply]; field_simp [hk1.ne']
          have hak_eq : ((k : ℝ) + 1 + t₀ + 1) * ((1 - μ * ηk + μ * ηk ^ 2 * L₁) *
              (V (θSeq k ω) - VStar)) = ak * Y k ω := by dsimp only [ak, Y]; field_simp [hk0.ne']
          calc Y (k + 1) ω = ((k : ℝ) + 1 + t₀ + 1) * (V (θSeq (k + 1) ω) - VStar) := by
                dsimp only [Y]; push_cast; ring
            _ ≤ ((k : ℝ) + 1 + t₀ + 1) * ((1 - μ * ηk + μ * ηk ^ 2 * L₁) *
                (V (θSeq k ω) - VStar) + ηk * ⟪g (θSeq k ω), Z k ω⟫_ℝ +
                ηk ^ 2 * L₁ * ‖Z k ω‖ ^ 2) := mul_le_mul_of_nonneg_left hV_step hk1.le
            _ = ak * Y k ω + η * ⟪g (θSeq k ω), Z k ω⟫_ℝ + ck * ‖Z k ω‖ ^ 2 := by
                rw [mul_add, mul_add, hak_eq,
                  show ((k : ℝ) + 1 + t₀ + 1) * (ηk * ⟪g (θSeq k ω), Z k ω⟫_ℝ) =
                    η * ⟪g (θSeq k ω), Z k ω⟫_ℝ by rw [← mul_assoc, heta_k],
                  show ((k : ℝ) + 1 + t₀ + 1) * (ηk ^ 2 * L₁ * ‖Z k ω‖ ^ 2) =
                    ck * ‖Z k ω‖ ^ 2 by rw [← mul_assoc, hck_eq]]
      obtain ⟨B_k, hBk_meas, hBk_eq⟩ := exists_measurable_plPrefixEvent_eq_spgHistory P c hγ₀ hγ₁ hτ
        ρ ηSeq θ₁ Z μ k
      obtain ⟨fn_k, hfn_meas, hfn_eq⟩ := exists_measurable_spgIterate_eq_spgHistory P c τ hγ₀ hγ₁
        ρ ηSeq θ₁ Z k
      let Hk := EuclideanSpace ℝ (S × A) × (Fin k → EuclideanSpace ℝ (S × A))
      let y_fn : Hk → ℝ := fun h ↦ ((k : ℝ) + 1 + t₀) * (V (fn_k h) - VStar)
      let g_fn : Hk → EuclideanSpace ℝ (S × A) := fun h ↦ g (fn_k h)
      have hy_meas : Measurable y_fn :=
        measurable_const.mul ((hV_cont.measurable.comp hfn_meas).sub_const VStar)
      have hg_meas : Measurable g_fn := hLip.continuous.measurable.comp hfn_meas
      let φ : Hk × EuclideanSpace ℝ (S × A) → ℝ≥0∞ := fun p ↦
        if p.1 ∈ B_k then
          ENNReal.ofReal (Real.exp (ν * ak * y_fn p.1)) *
            ENNReal.ofReal (Real.exp (ν * η * ⟪g_fn p.1, p.2⟫_ℝ)) *
            ENNReal.ofReal (Real.exp (ν * ck * ‖p.2‖ ^ 2))
        else 0
      have hφ_meas : Measurable φ := Measurable.ite (hBk_meas.preimage measurable_fst)
        (((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (hy_meas.comp measurable_fst)))).mul
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_inner.measurable.comp
              ((hg_meas.comp measurable_fst).prodMk measurable_snd)))))).mul
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul ((continuous_norm.pow 2).measurable.comp measurable_snd)))))
        measurable_const
      have hAk_meas := measurableSet_plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq hZM.measurable_init
        hZM.measurable_noise μ k
      have hY_meas : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (ν' * Y k ω))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.mul ((hV_cont.measurable.comp
            (measurable_spgIterate P c τ hγ₀ hγ₁ ρ ηSeq hZM.measurable_init
              hZM.measurable_noise k)).sub_const VStar))))
      have hlint_step1 :
          ∫⁻ ω in A_ev (k + 1), ENNReal.ofReal (Real.exp (ν * Y (k + 1) ω)) ∂prob ≤
            ∫⁻ ω, φ (spgHistory θ₁ Z k ω, Z k ω) ∂prob := by
        refine (lintegral_mono_set
          (plPrefixEvent_succ_subset P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ k)).trans ?_
        rw [← lintegral_indicator hAk_meas]; refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ A_ev k
        · have hωB : spgHistory θ₁ Z k ω ∈ B_k := by simpa [A_ev, hBk_eq] using hω
          have hφ_eq : φ (spgHistory θ₁ Z k ω, Z k ω) =
              ENNReal.ofReal (Real.exp (ν * ak * Y k ω)) *
                ENNReal.ofReal (Real.exp (ν * η * ⟪g (θSeq k ω), Z k ω⟫_ℝ)) *
                ENNReal.ofReal (Real.exp (ν * ck * ‖Z k ω‖ ^ 2)) := by
            dsimp only [φ]; rw [ite_eq_left hωB]
            rw [show y_fn (spgHistory θ₁ Z k ω) = Y k ω by dsimp only [y_fn, Y]; rw [← hfn_eq ω],
              show g_fn (spgHistory θ₁ Z k ω) = g (θSeq k ω) by
                dsimp only [g_fn, θSeq]; rw [← hfn_eq ω]]
          rw [Set.indicator_of_mem hω, hφ_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (by linarith [mul_le_mul_of_nonneg_left (hpath ω hω) hν₀]))
        · have hωB : spgHistory θ₁ Z k ω ∉ B_k := by simpa [A_ev, hBk_eq] using hω
          rw [Set.indicator_of_notMem hω]; dsimp only [φ]; rw [ite_eq_right hωB]
      have hlint_cond : ∫⁻ ω, φ (spgHistory θ₁ Z k ω, Z k ω) ∂prob ≤
          ENNReal.ofReal (Real.exp (2 * ck * ν * C_M)) *
            ∫⁻ ω in A_ev k, ENNReal.ofReal (Real.exp (ν' * Y k ω)) ∂prob := by
        rw [hZM.lintegral_history_cond k hφ_meas]
        have hRHS_eq : ENNReal.ofReal (Real.exp (2 * ck * ν * C_M)) *
            ∫⁻ ω in A_ev k, ENNReal.ofReal (Real.exp (ν' * Y k ω)) ∂prob =
            ∫⁻ ω, (A_ev k).indicator (fun ω ↦ ENNReal.ofReal (Real.exp (2 * ck * ν * C_M)) *
              ENNReal.ofReal (Real.exp (ν' * Y k ω))) ω ∂prob := by
          rw [← lintegral_indicator hAk_meas, ← lintegral_const_mul _ (hY_meas.indicator hAk_meas)]
          congr 1; ext ω; simp only [Set.indicator]; split_ifs <;> simp
        rw [hRHS_eq]; refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ A_ev k
        · have hωB : spgHistory θ₁ Z k ω ∈ B_k := by simpa [A_ev, hBk_eq] using hω
          have hpull : ∫⁻ z, φ (spgHistory θ₁ Z k ω, z) ∂(κ (θSeq k ω)) =
              ENNReal.ofReal (Real.exp (ν * ak * Y k ω)) *
                ∫⁻ z, ENNReal.ofReal (Real.exp (ν * η * ⟪g (θSeq k ω), z⟫_ℝ)) *
                  ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2)) ∂(κ (θSeq k ω)) := by
            rw [show (fun z ↦ φ (spgHistory θ₁ Z k ω, z)) = fun z ↦
                ENNReal.ofReal (Real.exp (ν * ak * Y k ω)) *
                  (ENNReal.ofReal (Real.exp (ν * η * ⟪g (θSeq k ω), z⟫_ℝ)) *
                    ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2))) from funext fun z ↦ by
                dsimp only [φ]; rw [ite_eq_left hωB]
                rw [show y_fn (spgHistory θ₁ Z k ω) = Y k ω by
                      dsimp only [y_fn, Y]; rw [← hfn_eq ω],
                  show g_fn (spgHistory θ₁ Z k ω) = g (θSeq k ω) by
                    dsimp only [g_fn, θSeq]; rw [← hfn_eq ω], mul_assoc],
              lintegral_const_mul (f := fun z ↦
                  ENNReal.ofReal (Real.exp (ν * η * ⟪g (θSeq k ω), z⟫_ℝ)) *
                    ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2))) _
                ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                  (measurable_const.mul (continuous_const.inner continuous_id).measurable))).mul
                  (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                    (measurable_const.mul (continuous_norm.pow 2).measurable))))]
          rw [Set.indicator_of_mem hω, hpull]
          exact exp_subopt_cond_step_le hSG hL₁ (hV_diff _) (mul_nonneg hk0.le (hV_diff _)) hν₀
            (hνK.trans (inv_anti₀ (by positivity) hK_B₀)) rfl rfl rfl hη
            (div_pos hη (Real.sqrt_pos.mpr hk0))
            (by dsimp only [bk, Y]; rw [div_pow, Real.sq_sqrt hk0.le]; field_simp [hk0.ne'])
            (div_le_self (by positivity) hk1_ge1) (by dsimp only [ck]; positivity)
            (norm_softmaxRegGrad_sq_le_two_mul_sub_opt P c hγ₀ hγ₁ ρ hL₁.le hsmooth hθStar _) rfl
        · have hωB : spgHistory θ₁ Z k ω ∉ B_k := by simpa [A_ev, hBk_eq] using hω
          rw [Set.indicator_of_notMem hω,
            show (fun z ↦ φ (spgHistory θ₁ Z k ω, z)) = fun _ ↦ 0 from
              funext fun _ ↦ by dsimp only [φ]; rw [ite_eq_right hωB]]
          simp
      have hlint_tot :
          ∫⁻ ω in A_ev (k + 1), ENNReal.ofReal (Real.exp (ν * Y (k + 1) ω)) ∂prob ≤
            ENNReal.ofReal (Real.exp (ν * K)) := by
        have hih_lint : ∫⁻ ω in A_ev k, ENNReal.ofReal (Real.exp (ν' * Y k ω)) ∂prob ≤
            ENNReal.ofReal (Real.exp (ν' * K)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_ih
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal ih_int
        have hK_le : 2 * ck * C_M + (ak + B₀ * C₀ * bk ^ 2) * K ≤ K := by
          linarith [(div_le_iff₀ (sub_pos.mpr hak_lt)).mp hK_ratio]
        calc ∫⁻ ω in A_ev (k + 1), ENNReal.ofReal (Real.exp (ν * Y (k + 1) ω)) ∂prob
          _ ≤ ENNReal.ofReal (Real.exp (2 * ck * ν * C_M)) *
                ENNReal.ofReal (Real.exp (ν' * K)) :=
              (hlint_step1.trans hlint_cond).trans (mul_le_mul_of_nonneg_left hih_lint bot_le)
          _ = ENNReal.ofReal (Real.exp (ν * (2 * ck * C_M + (ak + B₀ * C₀ * bk ^ 2) * K))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 2; dsimp only [ν']; ring
          _ ≤ ENNReal.ofReal (Real.exp (ν * K)) :=
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hK_le hν₀))
      have hint_succ : IntegrableOn (fun ω ↦ Real.exp (ν * Y (k + 1) ω)) (A_ev (k + 1)) prob := by
        refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
          ((hV_cont.measurable.comp (measurable_spgIterate P c τ hγ₀ hγ₁ ρ ηSeq
            hZM.measurable_init hZM.measurable_noise (k + 1))).sub_const
            VStar)))).aestronglyMeasurable,
          ?_⟩
        rw [HasFiniteIntegral]
        simp_rw [show ∀ ω, ‖Real.exp (ν * Y (k + 1) ω)‖ₑ =
          ENNReal.ofReal (Real.exp (ν * Y (k + 1) ω)) from
          fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]]
        exact hlint_tot.trans_lt ENNReal.ofReal_lt_top
      refine ⟨hint_succ, ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint_succ
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hlint_tot
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlint_tot
  · intro n _ ν _ _
    have hAn_emp : A_ev n = ∅ := Set.subset_empty_iff.mp
      ((plPrefixEvent_subset_of_le P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ (Nat.zero_le n)).trans_eq
        (Set.not_nonempty_iff_eq_empty.mp hne0))
    change IntegrableOn _ (A_ev n) prob ∧ ∫ ω in A_ev n, _ ∂prob ≤ Real.exp (ν * K)
    rw [hAn_emp]; exact ⟨integrableOn_empty, by simp [(Real.exp_pos _).le]⟩

/-- Finite-step exponential suboptimality tail bound on `plPrefixEvent ... μ n` using only the
first `n` recursion ratio bounds `hK_rec`. -/
theorem exp_subopt_upper_bound_at
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ σ η t₀ L₁ μ K : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S) (hρ : ∀ s : S, 0 < (ρ s).toReal)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)}
    {θStar : EuclideanSpace ℝ (S × A)} (hθStar : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) ≤ K)
    (n : ℕ)
    (hK_rec : ∀ k < n,
      let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      let ηk := spgStepSize η t₀ k
      let ak := (((k : ℝ) + 1 + t₀ + 1) / ((k : ℝ) + 1 + t₀)) * (1 - μ * ηk + μ * ηk ^ 2 * L₁)
      let bk := η / √((k : ℝ) + 1 + t₀)
      let ck := η ^ 2 * L₁ / ((k : ℝ) + 1 + t₀ + 1)
      ak + B₀ * C₀ * bk ^ 2 < 1 ∧ 2 * ck * C_M / (1 - (ak + B₀ * C₀ * bk ^ 2)) ≤ K)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    prob.real (plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n ∩
      {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
        (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ}) ≤
      Real.exp (1 - ((n : ℝ) + 1 + t₀) * δ / K) := by
  have hσ := hSG.pos_sigma
  have hK_pos : 0 < K := by
    have : 0 < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (by positivity) hK_B₀
  rcases le_or_gt 2 (Fintype.card A) with hA | hA1
  · have hmgf := exp_subopt_mgf_induction_le P c hγ₀ hγ₁ hτ ρ hρ hθStar hZM hSG hL₁
      hLip hη hA ht₀_pl hK_B₀ hK_init hK_rec n le_rfl
    let ηSeq := spgStepSize η t₀
    let θSeq := spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z
    let V := fun θ : EuclideanSpace ℝ (S × A) ↦ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ
    let Yn : Ω → ℝ := fun ω ↦ ((n : ℝ) + 1 + t₀) * (V (θSeq n ω) - V θStar)
    have hYn_meas : Measurable Yn := measurable_const.mul
      (((contDiff_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ (n := 0)).continuous.measurable.comp
        (measurable_spgIterate P c τ hγ₀ hγ₁ ρ ηSeq hZM.measurable_init
          hZM.measurable_noise n)).sub_const _)
    have ha7 := (harvey_claim_a7 (measurableSet_plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq
      hZM.measurable_init hZM.measurable_noise μ n) hYn_meas hK_pos (C₁ := 1) fun lam h0 h1 ↦
      by simpa only [one_mul] using hmgf lam h0 h1).1 (((n : ℝ) + 1 + t₀) * δ)
    obtain ⟨_, ht₀_gt, _, _, _⟩ :=
      rec_coeff_lt_one_and_ratio_le Fintype.card_pos hσ hL₁ hη ht₀_pl.1 ht₀_pl.2.1 0
    have hn_pos : 0 < (n : ℝ) + 1 + t₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θSeq n ω)) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ} =
        {ω | ((n : ℝ) + 1 + t₀) * δ ≤ Yn ω} from by
      ext ω; simp only [Set.mem_ofPred_eq, Yn]; exact (mul_le_mul_iff_right₀ hn_pos).symm]
    exact ha7.trans_eq (by rw [one_mul, mul_div_assoc])
  · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hpol_eq : ∀ θ : EuclideanSpace ℝ (S × A), softmaxPolicy θ = softmaxPolicy θStar := by
      intro θ; ext s a
      have ha_eq : ∀ θ' : EuclideanSpace ℝ (S × A), softmaxPolicy θ' s a = 1 := fun θ' ↦ by
        have hts := (softmaxPolicy θ' s).tsum_coe
        rw [tsum_fintype, show (Finset.univ : Finset A) = {a} from by
          ext b; simp [Subsingleton.elim b a], Finset.sum_singleton] at hts
        exact hts
      rw [ha_eq θ, ha_eq θStar]
    have hgap0 : ∀ ω : Ω, mdpRegCostValue P c τ hγ₀ hγ₁
        (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ = 0 :=
      fun ω ↦ by rw [hpol_eq _, sub_self]
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · simp only [mul_zero, zero_div, sub_zero]
      exact ((measureReal_mono (Set.subset_univ _) (measure_ne_top prob _)).trans_eq
        probReal_univ).trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
    · have hemp : {ω : Ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
          (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hgap0 ω]
        exact hδ_pos
      rw [hemp, Set.inter_empty, measureReal_empty]; exact (Real.exp_pos _).le

/-- **Lemma 3 (`lem:LDP:up`), uniform-in-`n` prefix version**: Under `IsWarmStart`,
`IsMarkovZeroMeanNoise`, `IsSubGaussianNoise κ σ`, `L₁`-Lipschitz `softmaxRegGrad`, and
repaired `t₀` and uniform `K` conditions, for EVERY `n : ℕ` (all iterates uniformly) and every
`δ ≥ 0`:
`prob.real (plPrefixEvent ... μ n ∩ {ω | δ ≤ V(θ_n ω) - V(θStar)}) ≤ exp(1 - (n + 1 + t₀) * δ / K)`.
Handles both `Fintype.card A = 1` (zero gap) and `2 ≤ Fintype.card A` (`μ ≤ 2 * L₁`). -/
theorem exp_subopt_upper_bound_prefix
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ K : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {θStar : EuclideanSpace ℝ (S × A)} (hθStar : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) ≤ K)
    (hK_unif : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      (2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤ K)
    (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    prob.real (plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n ∩
      {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
        (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ}) ≤
      Real.exp (1 - ((n : ℝ) + 1 + t₀) * δ / K) := by
  refine exp_subopt_upper_bound_at P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hθStar hZM hSG hL₁ hLip hη
    ht₀_pl hK_B₀ hK_init n (fun k _ ↦ ?_) hδ
  obtain ⟨_, _, _, hlt, hrat⟩ := rec_coeff_lt_one_and_ratio_le Fintype.card_pos hSG.pos_sigma hL₁
    hη ht₀_pl.1 ht₀_pl.2.1 k
  exact ⟨hlt, hrat.trans hK_unif⟩

/-- **Lemma 3 (`lem:LDP:up`), finite-horizon `T` version**: Given a high-probability (`1 - ε / 6`)
uniform PL floor `μ` and finite-horizon `K` bound over `t ∈ Finset.Icc 1 T`, yields
`prob.real (plPrefixEvent ... μ t ∩ {ω | δ ≤ V(θ_{t+1} ω) - V(θStar)}) ≤`
`exp(1 - (t + t₀ + 1) * δ / K)` (and the same bound on `E_μ` for the same `μ`). -/
theorem exp_subopt_upper_bound_le_T
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ ε L₁ μ K : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {θStar : EuclideanSpace ℝ (S × A)} (hθStar : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hη : 0 < η) (hε : 0 < ε) (T : ℕ)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) ≤ K)
    (hK_T : ∀ t ∈ Finset.Icc 1 T,
      let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      let ηt := η / ((t : ℝ) + t₀ + 1)
      let at_ := (((t : ℝ) + t₀ + 1) / ((t : ℝ) + t₀)) * (1 - μ * ηt + μ * ηt ^ 2 * L₁)
      let bt := η / √((t : ℝ) + t₀)
      let ct := η ^ 2 * L₁ / ((t : ℝ) + t₀ + 1)
      2 * ct * C_M / (1 - (at_ + B₀ * C₀ * bt ^ 2)) ≤ K)
    (hE_prob : 1 - ε / 6 ≤ prob.real {ω | ∀ n : ℕ,
      μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)}) :
    0 < ε ∧
    (1 - ε / 6 ≤ prob.real {ω | ∀ n : ℕ,
      μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)}) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ {δ : ℝ}, 0 ≤ δ →
      prob.real (plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ t ∩
        {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
          (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z t ω)) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ}) ≤
        Real.exp (1 - ((t : ℝ) + t₀ + 1) * δ / K) ∧
      prob.real ({ω | ∀ n : ℕ,
        μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
          (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)} ∩
        {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
          (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z t ω)) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ}) ≤
        Real.exp (1 - ((t : ℝ) + t₀ + 1) * δ / K)) := by
  refine ⟨hε, hE_prob, fun t ht {δ} hδ ↦ ?_⟩
  have hpref : prob.real (plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ t ∩
      {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
        (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z t ω)) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ}) ≤
      Real.exp (1 - ((t : ℝ) + t₀ + 1) * δ / K) := by
    have h1 := exp_subopt_upper_bound_at P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hθStar hZM hSG hL₁ hLip
      hη ht₀_pl hK_B₀ hK_init t (fun k hk ↦ ?_) hδ
    · exact h1.trans_eq (by rw [show ((t : ℝ) + 1 + t₀) = (t : ℝ) + t₀ + 1 by ring])
    · obtain ⟨_, _, _, hlt, _⟩ := rec_coeff_lt_one_and_ratio_le Fintype.card_pos hSG.pos_sigma
        hL₁ hη ht₀_pl.1 ht₀_pl.2.1 k
      have hkT := hK_T (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
        hk.trans_le (Finset.mem_Icc.mp ht).2⟩)
      have hcast : ((k + 1 : ℕ) : ℝ) + t₀ = (k : ℝ) + 1 + t₀ := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℝ) + t₀ + 1 = (k : ℝ) + 1 + t₀ + 1 := by push_cast; ring
      refine ⟨hlt, ?_⟩; simpa only [hcast, hcast1, spgStepSize_apply] using hkT
  exact ⟨hpref, le_trans (measureReal_mono (Set.inter_subset_inter_left _
    (plGlobalEvent_subset_plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ t))
    (measure_ne_top prob _)) hpref⟩

/-- **Lemma 3 (`lem:LDP:up`), unified existential version**: Selects a deterministic `μ > 0`
(via `exists_pos_softmaxPlConst_of_step_bounds` with `B_step = L₁⁻¹` and `B_sum = 1`) prior to
choosing `(η, t₀, K)`, so that for every realization and step-size choice satisfying `ht₀_pl` and
`η ^ 2 - 1 ≤ t₀`, the exact same `μ > 0` governs both the `1 - ε / 6` global PL event and the
finite-horizon exponential tail bound. -/
theorem exists_pos_softmaxPlConst_exp_subopt_upper_bound
    {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ ε L₁ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (hΔ : 0 < Δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hL₁ : 0 < L₁) (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
        {θ₁ : Ω → EuclideanSpace ℝ (S × A)}
        {θStar : EuclideanSpace ℝ (S × A)}
        {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
        {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
        {η t₀ K : ℝ} (T : ℕ),
        θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ →
        IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁ →
        IsMarkovZeroMeanNoise prob
          (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ →
        IsSubGaussianNoise κ σ → 0 < η →
        (let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
          let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
          let C₀ := 2 * L₁ * σ ^ 2
          σ ^ 2 / C_M < μ * η - 1 ∧
          μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀) →
        η ^ 2 - 1 ≤ t₀ →
        2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K →
        (∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) ≤ K) →
        (∀ t ∈ Finset.Icc 1 T,
          let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
          let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
          let C₀ := 2 * L₁ * σ ^ 2
          let ηt := η / ((t : ℝ) + t₀ + 1)
          let at_ := (((t : ℝ) + t₀ + 1) / ((t : ℝ) + t₀)) * (1 - μ * ηt + μ * ηt ^ 2 * L₁)
          let bt := η / √((t : ℝ) + t₀)
          let ct := η ^ 2 * L₁ / ((t : ℝ) + t₀ + 1)
          2 * ct * C_M / (1 - (at_ + B₀ * C₀ * bt ^ 2)) ≤ K) →
        (1 - ε / 6 ≤ prob.real {ω | ∀ n : ℕ,
          μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
            (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)}) ∧
        (∀ t ∈ Finset.Icc 1 T, ∀ {δ : ℝ}, 0 ≤ δ →
          prob.real (plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ t ∩
            {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
              (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z t ω)) ρ -
              mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ}) ≤
            Real.exp (1 - ((t : ℝ) + t₀ + 1) * δ / K) ∧
          prob.real ({ω | ∀ n : ℕ,
            μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
              (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)} ∩
            {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
              (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z t ω)) ρ -
              mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ}) ≤
            Real.exp (1 - ((t : ℝ) + t₀ + 1) * δ / K)) := by
  obtain ⟨μ, hμ, hrun⟩ := exists_pos_softmaxPlConst_of_step_bounds P c hγ₀ hγ₁ hτ
    hρ hΔ hσ hε (B_sum := 1) (B_step := L₁⁻¹) zero_le_one (inv_nonneg.mpr hL₁.le)
  refine ⟨μ, hμ, ?_⟩
  intro Ω _ prob _ θ₁ θStar Z κ η t₀ K T hθStar hWarm hZM hSG hη ht₀_pl ht₀_sum
    hK_B₀ hK_init hK_T
  have ht₀_one : 0 < t₀ + 1 := lt_of_lt_of_le (sq_pos_of_pos hη) (by linarith)
  have hη_pos : ∀ n : ℕ, 0 < spgStepSize η t₀ n := fun n ↦ by
    rw [spgStepSize_apply]; exact div_pos hη (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hη_step : ∀ n : ℕ, spgStepSize η t₀ n ≤ L₁⁻¹ := fun n ↦ by
    rw [spgStepSize_apply, div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    have hLη : η ≤ L₁⁻¹ * (t₀ + 2) := (le_inv_mul_iff₀ hL₁).mpr (by linarith [ht₀_pl.2.2])
    exact hLη.trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (inv_nonneg.mpr hL₁.le))
  have hη_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (spgStepSize η t₀ k) ^ 2 ≤ 1 := fun N ↦ by
    have hbd := sum_sq_le_of_step_bound ht₀_one (fun n ↦ (hη_pos n).le)
      (fun n ↦ by rw [spgStepSize_apply]; exact le_of_eq (by ring)) N
    exact hbd.trans ((div_le_one ht₀_one).mpr (by linarith))
  have hE_prob := hrun (fun ω ↦ hWarm.norm_rowCenterLogits_sub_le hτ ω)
    hη_pos hη_step hη_sum hZM hSG
  exact ⟨hE_prob, (exp_subopt_upper_bound_le_T P c hγ₀ hγ₁ hτ ρ hWarm hθStar hZM hSG hL₁ hLip
    hη hε T ht₀_pl hK_B₀ hK_init hK_T hE_prob).2.2⟩

private lemma abs_log_sub_le_inv_mul_abs_sub {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ m⁻¹ * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  have hx_pos : 0 < x := lt_of_lt_of_le hm hx
  have hy_pos : 0 < y := lt_of_lt_of_le hm hy
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx_pos hxy)), neg_sub,
    ← Real.log_div hy_pos.ne' hx_pos.ne', abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
  rw [show y / x - 1 = (y - x) * x⁻¹ by field_simp [hx_pos.ne']] at hlog
  exact hlog.trans ((mul_le_mul_of_nonneg_left (inv_anti₀ hm hx) (sub_nonneg.mpr hxy)).trans_eq
    (mul_comm _ _))

/-- **Global quadratic growth on $\Omega_\mu$**: For every $\mu > 0$ and full-support $\rho$,
there exists $c_{\mathrm{QG}} > 0$ such that for all $\theta$ with
$\mu \le \mathrm{softmaxPlConst}(\theta)$,
$c_{\mathrm{QG}} \|\mathrm{rowCenterLogits}(\theta) - \theta^\star\|_2^2 \le
V^{\pi_\theta}_\tau(\rho) - V^{\pi_{\theta^\star}}_\tau(\rho)$. -/
theorem exists_quadGrowth_rowCentered_of_softmaxPlConst_ge
    {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ) :
    ∃ c_QG : ℝ, 0 < c_QG ∧ ∀ θ : EuclideanSpace ℝ (S × A),
      μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ →
        c_QG * ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 ≤
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
            mdpRegCostValue P c τ hγ₀ hγ₁
              (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ := by
  let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let ρMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal)
  have hρMin : 0 < ρMin := by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal)
    dsimp only [ρMin]; rw [hs₀]; exact hρ s₀
  let C₀ : ℝ := 2 * τ * (1 - γ) * (Fintype.card S : ℝ)⁻¹ * ρMin *
    (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy θ₀))⁻¹
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcardS : 0 < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hκ_pos := mdpVisitationRatioSup_pos P hγ₀ hγ₁ hρ (softmaxPolicy θ₀)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  let qMin : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun sa : S × A ↦ (softmaxPolicy θ₀ sa.1 sa.2).toReal)
  have hqMin : 0 < qMin := by
    obtain ⟨sa₀, _, hsa₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun sa : S × A ↦ (softmaxPolicy θ₀ sa.1 sa.2).toReal)
    dsimp only [qMin]; rw [hsa₀]; exact softmaxPolicy_pos θ₀ sa₀.1 sa₀.2
  let m : ℝ := min √(μ / C₀) qMin
  have hm_pos : 0 < m := lt_min (Real.sqrt_pos.mpr (div_pos hμ hC₀)) hqMin
  let c_QG : ℝ := ((Fintype.card A : ℝ) * (2 * m⁻¹) ^ 2 * ρMin⁻¹ * (2 / τ))⁻¹
  have hcardA : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_QG : 0 < c_QG := by dsimp only [c_QG]; positivity
  refine ⟨c_QG, hc_QG, fun θ hθ ↦ ?_⟩
  have hp_ge : ∀ s a, m ≤ (softmaxPolicy θ s a).toReal := fun s a ↦ by
    have hle : C₀ * Finset.univ.inf' Finset.univ_nonempty
        (fun sa : S × A ↦ (softmaxPolicy θ sa.1 sa.2).toReal ^ 2) =
        softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ := by rw [softmaxPlConst_def]; ring
    have hinf : μ / C₀ ≤ (softmaxPolicy θ s a).toReal ^ 2 :=
      le_trans ((div_le_iff₀ hC₀).mpr (by linarith)) (Finset.inf'_le _ (Finset.mem_univ (s, a)))
    exact (min_le_left _ _).trans ((Real.sqrt_le_sqrt hinf).trans_eq
      (Real.sqrt_sq (softmaxPolicy_pos θ s a).le))
  have hq_ge : ∀ s a, m ≤ (softmaxPolicy θ₀ s a).toReal := fun s a ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (s, a)))
  have hrc_diff : ∀ (v : EuclideanSpace ℝ (S × A)) (s : S) (a : A),
      rowCenterLogits v (s, a) = (Fintype.card A : ℝ)⁻¹ * ∑ b : A, (v (s, a) - v (s, b)) :=
    fun v s a ↦ by
      rw [rowCenterLogits_apply, rowMeanLogits_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcardA.ne', one_mul]
  have hcoord : ∀ s a, |rowCenterLogits θ (s, a) - θ₀ (s, a)| ≤
      2 * m⁻¹ * ∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal| :=
    fun s a ↦ by
      have hrc_0 : θ₀ (s, a) = (Fintype.card A : ℝ)⁻¹ * ∑ b : A, (θ₀ (s, a) - θ₀ (s, b)) := by
        dsimp only [θ₀]
        conv_lhs => rw [← rowCenterLogits_softmaxOptLogits P c hγ₀ hγ₁ hτ]
        exact hrc_diff _ s a
      have hdiff_eq : rowCenterLogits θ (s, a) - θ₀ (s, a) = (Fintype.card A : ℝ)⁻¹ * ∑ b : A,
          ((Real.log (softmaxPolicy θ s a).toReal - Real.log (softmaxPolicy θ₀ s a).toReal) -
            (Real.log (softmaxPolicy θ s b).toReal - Real.log (softmaxPolicy θ₀ s b).toReal)) := by
        rw [hrc_diff θ s a, hrc_0, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [log_toReal_softmaxPolicy θ s a, log_toReal_softmaxPolicy θ s b,
          log_toReal_softmaxPolicy θ₀ s a, log_toReal_softmaxPolicy θ₀ s b]; ring
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hcardA)]
      have hsum_le : |∑ b : A, ((Real.log (softmaxPolicy θ s a).toReal -
            Real.log (softmaxPolicy θ₀ s a).toReal) -
            (Real.log (softmaxPolicy θ s b).toReal - Real.log (softmaxPolicy θ₀ s b).toReal))| ≤
          ∑ b : A, (m⁻¹ * |(softmaxPolicy θ s a).toReal - (softmaxPolicy θ₀ s a).toReal| +
            m⁻¹ * |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
          (abs_sub _ _).trans (add_le_add
            (abs_log_sub_le_inv_mul_abs_sub hm_pos (hp_ge s a) (hq_ge s a))
            (abs_log_sub_le_inv_mul_abs_sub hm_pos (hp_ge s b) (hq_ge s b))))
      have ha_le_sum := Finset.single_le_sum
        (fun b _ ↦ abs_nonneg ((softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal))
        (Finset.mem_univ a)
      have hinvA : (Fintype.card A : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
      calc (Fintype.card A : ℝ)⁻¹ * |∑ b : A, _|
        _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ b : A,
              (m⁻¹ * |(softmaxPolicy θ s a).toReal - (softmaxPolicy θ₀ s a).toReal| +
                m⁻¹ * |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hcardA).le
        _ = m⁻¹ * |(softmaxPolicy θ s a).toReal - (softmaxPolicy θ₀ s a).toReal| +
              (Fintype.card A : ℝ)⁻¹ * ∑ b : A,
                m⁻¹ * |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
              ← mul_assoc, inv_mul_cancel₀ hcardA.ne', one_mul]
        _ ≤ m⁻¹ * ∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal| +
              1 * (m⁻¹ *
                ∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) := by
            rw [← Finset.mul_sum]
            exact add_le_add (mul_le_mul_of_nonneg_left ha_le_sum (inv_pos.mpr hm_pos).le)
              (mul_le_mul_of_nonneg_right hinvA (mul_nonneg (inv_pos.mpr hm_pos).le
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
        _ = 2 * m⁻¹ * ∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal| :=
            by ring
  have hnorm_sq : ‖rowCenterLogits θ - θ₀‖ ^ 2 ≤ (Fintype.card A : ℝ) * (2 * m⁻¹) ^ 2 *
      ∑ s : S, (∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    calc ∑ s : S, ∑ a : A, ‖(rowCenterLogits θ - θ₀) (s, a)‖ ^ 2
      _ ≤ ∑ s : S, ∑ _a : A, (2 * m⁻¹ *
            ∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs, PiLp.sub_apply]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord s a) 2
      _ = (Fintype.card A : ℝ) * (2 * m⁻¹) ^ 2 *
            ∑ s : S,
              (∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) ^ 2 :=
          by simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← Finset.mul_sum]
             ring
  have hsum_rho : ρMin * ∑ s : S,
      (∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) ^ 2 ≤
      ∑ s : S, (ρ s).toReal *
        (∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le _ (Finset.mem_univ s)) (sq_nonneg _)
  have hsum_bd : ∑ s : S,
      (∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) ^ 2 ≤
      ρMin⁻¹ * (2 / τ) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ) := by
    have htv := half_temp_mul_sum_sq_tv_le_mdpRegCostValue_sub P c hγ₀ hγ₁ hτ (softmaxPolicy θ) ρ
    have h2 : ∑ s : S, (ρ s).toReal *
        (∑ b : A, |(softmaxPolicy θ s b).toReal - (softmaxPolicy θ₀ s b).toReal|) ^ 2 ≤
        (2 / τ) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ) := by
      rw [← mul_le_mul_iff_right₀ (by positivity : 0 < τ / 2), ← mul_assoc,
        show (τ / 2) * (2 / τ) = 1 by field_simp [hτ.ne'], one_mul]
      exact htv
    exact ((le_inv_mul_iff₀ hρMin).mpr hsum_rho).trans
      ((mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hρMin).le).trans_eq (by ring))
  have htot : ‖rowCenterLogits θ - θ₀‖ ^ 2 ≤ c_QG⁻¹ *
      (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ) := by
    rw [show c_QG⁻¹ = (Fintype.card A : ℝ) * (2 * m⁻¹) ^ 2 * (ρMin⁻¹ * (2 / τ)) by
      dsimp only [c_QG]; rw [inv_inv]; ring, mul_assoc]
    exact hnorm_sq.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
  exact (mul_le_mul_of_nonneg_left htot hc_QG.le).trans_eq
    (by dsimp only [θ₀]; field_simp [hc_QG.ne'])

/-- **Parameter ball tail bound** (`mainVDec9.tex`, lines 428–433): Combining
`exp_subopt_upper_bound_prefix` with quadratic growth `c_QG * ‖rowCenterLogits θ - θ^\star‖^2 ≤
V(\theta) - V(\theta^\star)` on `{θ | μ ≤ softmaxPlConst ... θ}`, for all `n : ℕ` and `δ ≥ 0`:
`prob.real (A_n ∩ {ω | δ ≤ ‖rowCenterLogits (θ_n ω) - softmaxOptLogits‖}) ≤
  Real.exp (1 - (n + 1 + t₀) * c_QG * δ ^ 2 / K)`. -/
theorem exp_rowCentered_ball_tail_bound
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ K c_QG : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤ K)
    (hK_unif : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      (2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤ K)
    (hc_QG_pos : 0 < c_QG)
    (hc_QG : ∀ θ : EuclideanSpace ℝ (S × A), μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ →
      c_QG * ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 ≤
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ)
    (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    prob.real (plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n ∩
      {ω | δ ≤ ‖rowCenterLogits
          (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω) -
        softmaxOptLogits P c hγ₀ hγ₁ hτ‖}) ≤
      Real.exp (1 - ((n : ℝ) + 1 + t₀) * c_QG * δ ^ 2 / K) := by
  have hsub : plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n ∩
      {ω | δ ≤ ‖rowCenterLogits
          (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω) -
        softmaxOptLogits P c hγ₀ hγ₁ hτ‖} ⊆
      plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n ∩
      {ω | c_QG * δ ^ 2 ≤ mdpRegCostValue P c τ hγ₀ hγ₁
        (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ} := by
    rintro ω ⟨hωA, hωd⟩
    exact ⟨hωA, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hωd 2) hc_QG_pos.le).trans
      (hc_QG _ (mem_plPrefixEvent_iff.mp hωA n le_rfl))⟩
  have hbound := exp_subopt_upper_bound_prefix P c hγ₀ hγ₁ hτ ρ hWarm
    (softmaxOptLogits_mem_optimalParamSet P c hγ₀ hγ₁ hτ ρ) hZM hSG hL₁ hLip hη ht₀_pl
    hK_B₀ hK_init hK_unif n (mul_nonneg hc_QG_pos.le (sq_nonneg δ))
  exact (measureReal_mono hsub (measure_ne_top prob _)).trans
    (hbound.trans_eq (by congr 2; ring))

end Lemma3AndTail

end Papers.arxiv_2311_07411

end
end
