module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v1,
   https://arxiv.org/abs/2311.07411v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.ErrataShiftMGF

/-!
# Erratum 4 Companion: Conditional-LMGF Shift Invariance Counterexample (`arXiv:2311.07411v1`)

This module proves
`Papers.arxiv_2311_07411.erratum_4_projected_requires_shift_invariance_fin_two`,
demonstrating on the `Fin 2 × Fin 2` MDP and state-dependent Rademacher kernel from
`ErrataShiftSetup` and `ErrataShiftMGF` (`γ = 1 / 2 ∈ (0, 1)`, `L_Λ = (1 / 1000)^2 > 0`,
deterministic warm start `θ₁ ≡ b ∈ ker P₀`) that omitting the shift-invariance condition
`hκ_shift` causes **both** the row-centered Theorem 1 upper bound (`limitingLMGF_upper_bound`) and
the row-centered Theorem 2 LDP upper bound (`spg_conditioned_ldp_upper_bound`, `HasLDP`) to fail.

## Main declarations

- `Papers.arxiv_2311_07411.erratum_4_projected_requires_shift_invariance_fin_two`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorem 1 (`\label{lem:cumulant:LMGF}`,
  lines 460–587) and Theorem 2 (`\label{thm:LDP:bound}`, lines 588–608).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2311_07411

section Erratum4ShiftHelpers

private lemma shift_plGlobalEvent_eq_univ :
    plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftηSeq shiftθ₁ shiftZ
      (3 / 2) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun ω ↦ mem_plGlobalEvent_iff.mpr fun n ↦ ?_
  rw [← shiftθSeq_def]
  have hx_bound : ∀ s : Fin 2, |shiftθSeq n ω (s, 0) - shiftθSeq n ω (s, 1)| ≤ 1 / 20 := fun s ↦ by
    fin_cases s <;> dsimp
    · rw [← shiftX_apply]; exact shiftX_abs_le n ω
    · rw [← shiftθSeq_state_symm n ω 0, ← shiftθSeq_state_symm n ω 1, ← shiftX_apply]
      exact shiftX_abs_le n ω
  have hexp_bound : Real.exp (1 / 20) ≤ 20 / 19 := by
    have h1 : (19 : ℝ) / 20 ≤ (Real.exp (1 / 20))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
    have h2 := inv_anti₀ (by norm_num) h1; rw [inv_inv] at h2; exact h2.trans (by norm_num)
  have hp_ge : ∀ sa : Fin 2 × Fin 2,
      19 / 39 ≤ (softmaxPolicy (shiftθSeq n ω) sa.1 sa.2).toReal := by
    rintro ⟨s, a⟩
    have hxb := abs_le.mp (hx_bound s)
    fin_cases a <;> [change 19 / 39 ≤ (softmaxPolicy (shiftθSeq n ω) s 0).toReal;
      change 19 / 39 ≤ (softmaxPolicy (shiftθSeq n ω) s 1).toReal]
    · rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
      have hratio : Real.exp (shiftθSeq n ω (s, 1)) ≤
          (20 / 19) * Real.exp (shiftθSeq n ω (s, 0)) := by
        have hex : Real.exp (shiftθSeq n ω (s, 1) - shiftθSeq n ω (s, 0)) ≤ Real.exp (1 / 20) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hex
        exact hex.trans (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le)
      rw [le_div_iff₀ (by positivity)]; linarith
    · rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
      have hratio : Real.exp (shiftθSeq n ω (s, 0)) ≤
          (20 / 19) * Real.exp (shiftθSeq n ω (s, 1)) := by
        have hex : Real.exp (shiftθSeq n ω (s, 0) - shiftθSeq n ω (s, 1)) ≤ Real.exp (1 / 20) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hex
        exact hex.trans (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le)
      rw [le_div_iff₀ (by positivity)]; linarith
  have hpl_eq : softmaxPlConst shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho (shiftθSeq n ω) =
      8 * Finset.univ.inf' Finset.univ_nonempty
        (fun sa : Fin 2 × Fin 2 ↦ (softmaxPolicy (shiftθSeq n ω) sa.1 sa.2).toReal ^ 2) := by
    rw [softmaxPlConst_def]
    have hρ_inf : Finset.univ.inf' Finset.univ_nonempty
        (fun s : Fin 2 ↦ (shiftRho s).toReal) = 1 / 2 := by
      simp_rw [shiftRho_toReal]; exact Finset.inf'_const Finset.univ_nonempty (1 / 2 : ℝ)
    have hvis : mdpVisitationRatioSup shiftP shiftγ₀ shiftγ₁ shiftRho
        (softmaxPolicy (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ)) = 1 := by
      rw [mdpVisitationRatioSup_def]
      have heq : (fun s : Fin 2 ↦ mdpStateVisitation shiftP shiftγ₀ shiftγ₁ shiftRho
          (softmaxPolicy (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ)) s /
            (shiftRho s).toReal) = fun _ ↦ (1 : ℝ) := by
        ext s; rw [mdpStateVisitation_def, shiftMdp_stateOccupancy, shiftRho_toReal]; norm_num
      rw [heq]; exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)
    rw [hρ_inf, hvis, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]; ring
  have hinf_sq : (19 / 39 : ℝ) ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun sa : Fin 2 × Fin 2 ↦ (softmaxPolicy (shiftθSeq n ω) sa.1 sa.2).toReal ^ 2) :=
    Finset.le_inf' _ _ fun sa _ ↦ pow_le_pow_left₀ (by norm_num) (hp_ge sa) 2
  rw [hpl_eq]; linarith

private lemma shiftX_eq_inner_residual (n : ℕ) (ω : ShiftOmega) :
    shiftX n ω =
      ⟪shiftDir, rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
        shiftθ₁ shiftZ n ω⟫_ℝ := by
  have hrc : rowCenterLogits (shiftθSeq n ω) (0, 0) - rowCenterLogits (shiftθSeq n ω) (0, 1) =
      shiftX n ω := by
    rw [shiftX_apply]; simp only [rowCenterLogits_apply]; ring
  have hrc1 : rowCenterLogits (shiftθSeq n ω) (1, 0) - rowCenterLogits (shiftθSeq n ω) (1, 1) =
      shiftX n ω := by
    rw [shiftX_apply]
    simp only [rowCenterLogits_apply, ← shiftθSeq_state_symm n ω 0,
      ← shiftθSeq_state_symm n ω 1]; ring
  rw [rowCenteredSpgResidual_apply, shiftOptLogits_eq_zero, sub_zero, inner_shiftDir_eq,
    ← shiftηSeq_def, ← shiftθSeq_def, hrc, hrc1]
  ring

end Erratum4ShiftHelpers

section Erratum4ShiftTheorem

/-- **Erratum 4, Part C (`mainVDec9.tex`, lines 460–608).**
When $L_\Lambda > 0$, row-centering alone does not suffice for Theorems 1 and 2 unless
`condLMGF` is also invariant under state-only logit shifts (`hκ_shift`): on `Fin 2 × Fin 2` with
$\gamma = 1 / 2 \in (0, 1)$, $L_\Lambda = (1 / 1000)^2 > 0$, and deterministic initial iterate
$\theta_1 \equiv b \in \ker P_0$ (`‖b‖ = 1`), the state-dependent Rademacher kernel satisfies
Assumptions 1–4, Lemma 3's `t₀` threshold, `1 - ε / 6 ≤ Q.real E_μ`, and
`condLMGF κ z₀ θ₀ = 0 < condLMGF κ z₀ (θ₁ ω)`, yet **both** the row-centered Theorem 1 upper
bound and the row-centered Theorem 2 LDP upper bound fail at small `lam` and small deviations. -/
theorem erratum_4_projected_requires_shift_invariance_fin_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : @Measure Ω mΩ)
      (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (θ₁ : Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (κ : Kernel (EuclideanSpace ℝ (Fin 2 × Fin 2)) (EuclideanSpace ℝ (Fin 2 × Fin 2))),
      let _ := mΩ
      let γ : ℝ := 1 / 2; let τ : ℝ := 32
      let hγ₀ : 0 ≤ γ := by norm_num
      let hγ₁ : γ < 1 := by norm_num
      let hτ : 0 < τ := by norm_num
      let Δ : ℝ := 1; let σ : ℝ := 1 / 1000; let η : ℝ := 2; let t₀ : ℝ := 205
      let L₁ : ℝ := 64; let L_Λ : ℝ := (1 / 1000) ^ 2; let μ : ℝ := 3 / 2; let ε : ℝ := 1 / 2
      let ηSeq := spgStepSize η t₀
      let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
      let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ
      let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
      let θProjSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
        fun n ω ↦ rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)
      ∃ (hρ : ∀ s : Fin 2, 0 < (ρ s).toReal) (hμ_pos : 0 < μ),
        let Ψ := limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
        let I := limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
        IsProbabilityMeasure Q ∧
        0 < γ ∧ γ < 1 ∧ 0 < τ ∧ 0 < Δ ∧ 0 < σ ∧ 0 < η ∧ 0 < L₁ ∧ 0 < L_Λ ∧ 0 < μ ∧ 0 < ε ∧
        ε < 6 ∧
        IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁ ∧
        IsMarkovZeroMeanNoise Q (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z) θ₁ Z κ ∧
        IsSubGaussianNoise κ σ ∧
        IsLipschitzCondLMGF κ L_Λ ∧
        LipschitzWith ⟨L₁, by norm_num⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) ∧
        (∃ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
          condLMGF κ v θ₀ = 0 ∧ ∀ ω, 0 < condLMGF κ v (θ₁ ω)) ∧
        1 - ε / 6 ≤ Q.real E_μ ∧
        (let C_M := (2 * σ * √(Fintype.card (Fin 2 × Fin 2) : ℝ)) ^ 2
          let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
          let C₀ := 2 * L₁ * σ ^ 2
          σ ^ 2 / C_M < μ * η - 1 ∧
          μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧
          L₁ * η - 2 ≤ t₀) ∧
        √(3 * σ ^ 2 / (2 * ε * Δ)) - 1 ≤ t₀ ∧
        (∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule (Fin 2) (Fin 2))),
          1 < η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) ∧
        (∃ lam : EuclideanSpace ℝ (Fin 2 × Fin 2),
          Ψ lam < limsup (fun t : ℕ ↦
            (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(Q[|E_μ]))) atTop ∧
          Ψ lam < limsup (fun n : ℕ ↦
            ((n + 1 : ℝ))⁻¹ * Real.log
              (∫ ω, Real.exp ⟪((n + 1 : ℝ)) • lam, ΔSeq (n + 1) ω⟫_ℝ ∂(Q[|E_μ]))) atTop) ∧
        (∃ F : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)),
          IsClosed F ∧ θ₀ ∉ F ∧ IsGoodRateFunction I ∧ (∀ x, I x = 0 ↔ x = 0) ∧
          0 < sInf (I '' F) ∧
          -(↑(sInf (I '' F)) : EReal) < limsup (fun n : ℕ ↦
            (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((Q[|E_μ]).map (ΔSeq (n + 1))) F))
            atTop ∧
          -(↑(sInf (I '' {θ' | θ' + θ₀ ∈ closure F})) : EReal) < limsup (fun t : ℕ ↦
            (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((Q[|E_μ]).map (θProjSeq t)) F)) atTop ∧
          ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
            (fun n ↦ (Q[|E_μ]).map (ΔSeq (n + 1))) I) := by
  obtain ⟨hSG, hCLMGF, hcond0, hcondBase⟩ := shiftKernel_subGaussian_and_lipschitz
  have hZM := shift_isMarkovZeroMeanNoise
  have hWarm : IsWarmStart shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho 1 shiftθ₁ := by
    rw [isWarmStart_iff]
    refine ⟨shiftRho_pos, zero_lt_one, shiftBase, shiftBase_mem_optimalParamSet, fun _ ↦ ?_⟩
    rw [shiftθ₁_apply, sub_self, norm_zero]; exact zero_le_one
  have hLip : LipschitzWith ⟨(64 : ℝ), by norm_num⟩
      (softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho) :=
    shiftMdp_lipschitzWith_grad
  have hCM_sq : √(Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 := by
    rw [show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht₀_pl : let C_M := (2 * (1 / 1000 : ℝ) * √(Fintype.card (Fin 2 × Fin 2) : ℝ)) ^ 2
      let B₀ := (2 * (2 : ℝ) ^ 2 * 64 * C_M)⁻¹
      let C₀ := 2 * 64 * (1 / 1000 : ℝ) ^ 2
      (1 / 1000 : ℝ) ^ 2 / C_M < (3 / 2 : ℝ) * 2 - 1 ∧
      (3 / 2 : ℝ) * 2 ^ 2 * 64 / (((3 / 2 : ℝ) * 2 - 1) - B₀ * C₀ * 2 ^ 2) - 1 ≤ 205 ∧
      (64 : ℝ) * 2 - 2 ≤ 205 := by
    dsimp only; rw [hCM_sq]; norm_num
  have ht₀_sched : √(3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) - 1 ≤ (205 : ℝ) := by
    have hlt : √(3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hE_univ : plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho
      (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2) = Set.univ := by
    rw [← shiftηSeq_def]; exact shift_plGlobalEvent_eq_univ
  have hE_prob : 1 - (1 / 2 : ℝ) / 6 ≤
      shiftOmegaMeasure.real (plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho
        (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)) := by
    rw [hE_univ, probReal_univ]; norm_num
  have hE_pos : 0 < shiftOmegaMeasure.real (plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ
      shiftRho (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)) := by
    linarith
  have hcond_eq : shiftOmegaMeasure[|plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho
      (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)] = shiftOmegaMeasure := by
    rw [hE_univ, cond_univ]
  have hμ_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hZM' : IsMarkovZeroMeanNoise shiftOmegaMeasure
      (spgIterate shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (spgStepSize 2 205) shiftθ₁ shiftZ)
      shiftθ₁ shiftZ shiftKernel := by
    rw [← shiftηSeq_def, ← shiftθSeq_def]; exact hZM
  have ht₀_gt : (-1 : ℝ) < 205 := by norm_num
  have hc_QG_pos := plQuadGrowthConst_pos shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho
    shiftRho_pos hμ_pos
  have hK_B₀ : 2 * (2 : ℝ) ^ 2 * 64 *
      (2 * (1 / 1000 : ℝ) * √(Fintype.card (Fin 2 × Fin 2) : ℝ)) ^ 2 ≤ 1 := by
    rw [hCM_sq]; norm_num
  have hK_init : ∀ ω : ShiftOmega, ((205 : ℝ) + 1) *
      (mdpRegCostValue shiftP shiftC 32 shiftγ₀ shiftγ₁ (softmaxPolicy (shiftθ₁ ω)) shiftRho -
        mdpRegCostValue shiftP shiftC 32 shiftγ₀ shiftγ₁
          (softmaxPolicy (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ)) shiftRho) ≤
      1 := fun ω ↦ by
    rw [shiftθ₁_apply, ← softmaxPolicy_rowCenterLogits shiftBase, rowCenterLogits_shiftBase,
      shiftOptLogits_eq_zero, sub_self, mul_zero]
    exact zero_le_one
  have hK_unif : let C_M := (2 * (1 / 1000 : ℝ) * √(Fintype.card (Fin 2 × Fin 2) : ℝ)) ^ 2
      let B₀ := (2 * (2 : ℝ) ^ 2 * 64 * C_M)⁻¹
      let C₀ := 2 * 64 * (1 / 1000 : ℝ) ^ 2
      (2 * (2 : ℝ) ^ 2 * 64 * C_M) /
        (((3 / 2 : ℝ) * 2 - 1) - B₀ * C₀ * 2 ^ 2 - (3 / 2) * 2 ^ 2 * 64 / (205 + 2)) ≤ 1 := by
    dsimp only; rw [hCM_sq]; norm_num
  have heig := one_lt_eta_mul_rowCenterHessianEigenvalues_of_prob_pos shiftP shiftC shiftγ₀ shiftγ₁
    shiftτ shiftRho hWarm hZM' hSG (by norm_num : (0 : ℝ) < 64) hLip (by norm_num : (0 : ℝ) < 2)
    ht₀_pl hK_B₀ hK_init hK_unif hc_QG_pos
    (fun θ hθ ↦ plQuadGrowthConst_le shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos
      hμ_pos θ hθ) hE_pos
  have hΨ_eq : ∀ lam : ShiftE,
      limitingLMGF shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos shiftKernel
        (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
        (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) lam =
      limitingLMGFRemainder shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos
        (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1 lam := fun lam ↦ by
    rw [limitingLMGF_def]
    have hint0 : ∫ x in (0 : ℝ)..1, condLMGF shiftKernel
        ((2 : ℝ) • hessPowerScale shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 x lam)
        (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) = 0 := by
      simp_rw [shiftOptLogits_eq_zero, hcond0, intervalIntegral.integral_zero]
    rw [hint0, add_zero]
  obtain ⟨C_r, hC_r_nn, hC_r⟩ := limitingLMGFRemainder_le_cubic shiftP shiftC shiftγ₀ shiftγ₁ shiftτ
    shiftRho shiftRho_pos hμ_pos (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
  let C_r₁ : ℝ := max C_r 1
  have hC_r₁_pos : 0 < C_r₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΨ_cubic : ∀ lam : ShiftE, ‖rowCenterLogits lam‖ ≤ 1 →
      limitingLMGF shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos shiftKernel
        (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
        (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) lam ≤
        C_r₁ * ‖rowCenterLogits lam‖ ^ 3 := fun lam hlam ↦ by
    rw [hΨ_eq]
    exact (hC_r lam hlam).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (norm_nonneg _) 3))
  let c_quad : ℝ := (1 / 1000 : ℝ) ^ 2 / 3200
  have hc_quad_pos : 0 < c_quad := by norm_num [c_quad]
  have hthm1_fail : ∃ lam : ShiftE,
      limitingLMGF shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos shiftKernel
        (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
        (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) lam <
        limsup (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ⟪(t : ℝ) • lam,
          rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
            shiftθ₁ shiftZ t ω⟫_ℝ ∂(shiftOmegaMeasure[|plGlobalEvent shiftP shiftC shiftγ₀
              shiftγ₁ shiftτ shiftRho (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)]))) atTop ∧
      limitingLMGF shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos shiftKernel
        (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
        (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) lam <
        limsup (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ ω, Real.exp ⟪((n + 1 : ℝ)) • lam,
          rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
            shiftθ₁ shiftZ (n + 1) ω⟫_ℝ ∂(shiftOmegaMeasure[|plGlobalEvent shiftP shiftC shiftγ₀
              shiftγ₁ shiftτ shiftRho (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)]))) atTop := by
    let s₁ : ℝ := min (1 / 2) (c_quad / (2 * C_r₁))
    have hs₁_pos : 0 < s₁ := lt_min (by norm_num) (by positivity)
    have hs₁_le1 : s₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hs₁_le_c : s₁ ≤ c_quad / (2 * C_r₁) := min_le_right _ _
    let lam₁ : ShiftE := s₁ • shiftDir
    have hrc_lam₁ : ‖rowCenterLogits lam₁‖ = s₁ := by
      rw [map_smul, rowCenterLogits_shiftDir, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs₁_pos, norm_shiftDir, mul_one]
    have hΨ_lt : limitingLMGF shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos
        shiftKernel (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
        (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) lam₁ < c_quad * s₁ ^ 2 := by
      have h1 := hΨ_cubic lam₁ (by rw [hrc_lam₁]; exact hs₁_le1)
      rw [hrc_lam₁] at h1
      have hcr : C_r₁ * s₁ ≤ c_quad / 2 := by
        have h : s₁ * (2 * C_r₁) ≤ c_quad :=
          (le_div_iff₀ (by positivity : 0 < 2 * C_r₁)).mp hs₁_le_c
        rw [show s₁ * (2 * C_r₁) = (C_r₁ * s₁) * 2 by ring] at h
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr h
      have h2 : C_r₁ * s₁ ^ 3 ≤ (c_quad / 2) * s₁ ^ 2 := by
        calc C_r₁ * s₁ ^ 3 = (C_r₁ * s₁) * s₁ ^ 2 := by ring
          _ ≤ (c_quad / 2) * s₁ ^ 2 := mul_le_mul_of_nonneg_right hcr (sq_nonneg s₁)
      have hstrict : (c_quad / 2) * s₁ ^ 2 < c_quad * s₁ ^ 2 := by
        nlinarith [sq_pos_of_pos hs₁_pos]
      exact lt_of_le_of_lt (le_trans h1 h2) hstrict
    have hcgf_ge : ∀ t : ℕ, 207 ≤ t →
        c_quad * s₁ ^ 2 ≤ (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ⟪(t : ℝ) • lam₁,
          rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
            shiftθ₁ shiftZ t ω⟫_ℝ ∂shiftOmegaMeasure) := fun t ht ↦ by
      have ht_pos : (0 : ℝ) < t := by positivity
      have hinner_eq : (fun ω ↦ Real.exp ⟪(t : ℝ) • lam₁,
          rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
            shiftθ₁ shiftZ t ω⟫_ℝ) = fun ω ↦ Real.exp ((t : ℝ) * s₁ * shiftX t ω) := by
        ext ω
        rw [real_inner_smul_left, real_inner_smul_left, ← shiftX_eq_inner_residual]
        ring_nf
      rw [hinner_eq]
      have hmgf := exp_shiftX_mgf_ge ht hs₁_pos.le hs₁_le1
      have hlog : c_quad * s₁ ^ 2 * t ≤
          Real.log (∫ ω, Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure) := by
        have hint_pos : 0 < ∫ ω, Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure := by
          rw [integral_pos_iff_support_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (integrable_exp_mul_shiftX t ((t : ℝ) * s₁))]
          have hsupp : Function.support (fun ω ↦ Real.exp ((t : ℝ) * s₁ * shiftX t ω)) =
              Set.univ := Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
          rw [hsupp, measure_univ]; exact one_pos
        exact (Real.le_log_iff_exp_le hint_pos).mpr hmgf
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht_pos.le)
      rwa [mul_comm (c_quad * s₁ ^ 2) t, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
    have hbdd_all : ∀ t : ℕ, 1 ≤ t →
        (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure) ≤
          2 * (1 / 1000 : ℝ) ^ 2 * s₁ ^ 2 := fun t ht ↦ by
      have ht_pos : (0 : ℝ) < t := by positivity
      have hup : ∫ ω, Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure ≤
          Real.exp (2 * (1 / 1000 : ℝ) ^ 2 * s₁ ^ 2 * (t : ℝ)) := by
        simpa only [mul_comm s₁ (t : ℝ)] using exp_shiftX_mgf_le ht hs₁_pos.le
      have hint_pos : 0 < ∫ ω, Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (integrable_exp_mul_shiftX t ((t : ℝ) * s₁))]
        have hsupp : Function.support (fun ω ↦ Real.exp ((t : ℝ) * s₁ * shiftX t ω)) =
            Set.univ := Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
        rw [hsupp, measure_univ]; exact one_pos
      have hlog := (Real.log_le_iff_le_exp hint_pos).mpr hup
      calc (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure)
          ≤ (t : ℝ)⁻¹ * (2 * (1 / 1000 : ℝ) ^ 2 * s₁ ^ 2 * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht_pos.le)
        _ = 2 * (1 / 1000 : ℝ) ^ 2 * s₁ ^ 2 := by field_simp [ht_pos.ne']
    have hbdd_seq : IsBoundedUnder (· ≤ ·) atTop (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (∫ ω,
        Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure)) :=
      isBoundedUnder_of_eventually_le ((eventually_ge_atTop 1).mono hbdd_all)
    have hinner_fn : ∀ t : ℕ, (fun ω ↦ Real.exp ⟪(t : ℝ) • lam₁,
        rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
          shiftθ₁ shiftZ t ω⟫_ℝ) = fun ω ↦ Real.exp ((t : ℝ) * s₁ * shiftX t ω) := fun t ↦ by
      ext ω; rw [real_inner_smul_left, real_inner_smul_left, ← shiftX_eq_inner_residual]; ring_nf
    refine ⟨lam₁, ?_, ?_⟩
    · rw [hcond_eq]; simp_rw [hinner_fn]
      have hls : c_quad * s₁ ^ 2 ≤ limsup (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (∫ ω,
          Real.exp ((t : ℝ) * s₁ * shiftX t ω) ∂shiftOmegaMeasure)) atTop := by
        refine le_limsup_of_le hbdd_seq fun b hb ↦ ?_
        obtain ⟨t, htb, ht207⟩ := (hb.and (eventually_ge_atTop 207)).exists
        have h1 := hcgf_ge t ht207
        rw [hinner_fn t] at h1
        exact h1.trans htb
      exact hΨ_lt.trans_le hls
    · rw [hcond_eq]
      have hinner_succ : ∀ n : ℕ, (fun ω ↦ Real.exp ⟪((n + 1 : ℝ)) • lam₁,
          rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
            shiftθ₁ shiftZ (n + 1) ω⟫_ℝ) =
          fun ω ↦ Real.exp (((n + 1 : ℝ)) * s₁ * shiftX (n + 1) ω) := fun n ↦ by
        ext ω; rw [real_inner_smul_left, real_inner_smul_left, ← shiftX_eq_inner_residual]; ring_nf
      simp_rw [hinner_succ]
      have hbdd_succ : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log
          (∫ ω, Real.exp (((n + 1 : ℝ)) * s₁ * shiftX (n + 1) ω) ∂shiftOmegaMeasure)) :=
        isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun n ↦ by
          simpa only [Nat.cast_add, Nat.cast_one] using hbdd_all (n + 1) (Nat.succ_pos n))
      have hls : c_quad * s₁ ^ 2 ≤ limsup (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ ω,
          Real.exp (((n + 1 : ℝ)) * s₁ * shiftX (n + 1) ω) ∂shiftOmegaMeasure)) atTop := by
        refine le_limsup_of_le hbdd_succ fun b hb ↦ ?_
        obtain ⟨n, hnb, hn207⟩ := (hb.and (eventually_ge_atTop 207)).exists
        have h1 := hcgf_ge (n + 1) (by omega)
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hinner_fn (n + 1), hcast] at h1
        exact h1.trans hnb
      exact hΨ_lt.trans_le hls
  let I := limitingRateFn shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos
    shiftKernel (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
    (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ)
  have hI_good : IsGoodRateFunction I :=
    isGoodRateFunction_limitingRateFn shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos
      hμ_pos shiftKernel (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
      (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ)
  have _ := hZM.isMarkovKernel
  have hI_zero : ∀ x, I x = 0 ↔ x = 0 := fun x ↦
    limitingRateFn_eq_zero_iff shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho shiftRho_pos hμ_pos
      ht₀_gt (by norm_num) (by positivity) hSG
      (fun θ ↦ ⟨hZM.integrable_id θ, hZM.integral_eq_zero θ⟩) (by norm_num)
      (fun i ↦ (heig i).le) (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) x
  have hthm2_fail : ∃ F : Set ShiftE,
      IsClosed F ∧ softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ ∉ F ∧
      IsGoodRateFunction I ∧ (∀ x, I x = 0 ↔ x = 0) ∧ 0 < sInf (I '' F) ∧
      -(↑(sInf (I '' F)) : EReal) < limsup (fun n : ℕ ↦
        (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((shiftOmegaMeasure[|plGlobalEvent shiftP
          shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)]).map
            (rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
              shiftθ₁ shiftZ (n + 1))) F)) atTop ∧
      -(↑(sInf (I '' {θ' | θ' + softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ ∈
          closure F})) : EReal) <
        limsup (fun t : ℕ ↦ (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log
          (((shiftOmegaMeasure[|plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho
            (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)]).map
              (fun ω ↦ rowCenterLogits (spgIterate shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho
                (spgStepSize 2 205) shiftθ₁ shiftZ t ω))) F))
          atTop ∧
      ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ (shiftOmegaMeasure[|plGlobalEvent
        shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho (spgStepSize 2 205)
          shiftθ₁ shiftZ (3 / 2)]).map
          (rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
            shiftθ₁ shiftZ (n + 1))) I := by
    let C_LDP : ℝ := 9 * (1 / 1000 : ℝ) ^ 2 / (c_quad / 2) ^ 2
    let c_I : ℝ := (1 / 2 : ℝ) / √(2 * C_r₁)
    have hC_LDP_pos : 0 < C_LDP := by positivity
    have hc_I_pos : 0 < c_I := by positivity
    let s₂ : ℝ := min 1 (min (4 * C_r₁ / c_quad) ((c_I / C_LDP) ^ 2 / c_quad)) / 2
    have hs₂_pos : 0 < s₂ := by positivity
    have hs₂_le1 : s₂ ≤ 1 := by
      calc s₂ ≤ min 1 _ / 2 := le_rfl
        _ ≤ 1 / 2 := by gcongr; exact min_le_left _ _
        _ ≤ 1 := by norm_num
    let δ : ℝ := (c_quad / 2) * s₂
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_Cr : δ ≤ 2 * C_r₁ := by
      have h1 : s₂ ≤ 4 * C_r₁ / c_quad :=
        ((div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 2))).trans
          ((min_le_right _ _).trans (min_le_left _ _))
      calc δ = (c_quad / 2) * s₂ := rfl
        _ ≤ (c_quad / 2) * (4 * C_r₁ / c_quad) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * C_r₁ := by field_simp [hc_quad_pos.ne']; ring
    have hδ_lt_ratio : δ < (c_I / C_LDP) ^ 2 := by
      have h1 : s₂ < (c_I / C_LDP) ^ 2 / c_quad := by
        have hle : s₂ ≤ ((c_I / C_LDP) ^ 2 / c_quad) / 2 :=
          div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
        linarith [show 0 < (c_I / C_LDP) ^ 2 / c_quad by positivity]
      calc δ = (c_quad / 2) * s₂ := rfl
        _ ≤ c_quad * s₂ := by linarith
        _ < c_quad * ((c_I / C_LDP) ^ 2 / c_quad) := mul_lt_mul_of_pos_left h1 hc_quad_pos
        _ = (c_I / C_LDP) ^ 2 := by field_simp [hc_quad_pos.ne']
    have hrate_gap : C_LDP * δ ^ 2 < c_I * δ * √δ := by
      have hsqrt_lt : √δ < c_I / C_LDP := Real.sqrt_lt' (by positivity) |>.mpr hδ_lt_ratio
      have hCLDP_lt : C_LDP * √δ < c_I := (lt_div_iff₀' hC_LDP_pos).mp hsqrt_lt
      calc C_LDP * δ ^ 2
          = (C_LDP * √δ) * (δ * √δ) := by
            rw [mul_assoc, ← mul_assoc √δ δ, mul_comm √δ δ, mul_assoc,
              Real.mul_self_sqrt hδ_pos.le, sq]
        _ < c_I * (δ * √δ) := mul_lt_mul_of_pos_right hCLDP_lt (by positivity)
        _ = c_I * δ * √δ := by ring
    let F : Set ShiftE := {x | δ ≤ ⟪shiftDir, x⟫_ℝ}
    have hF_closed : IsClosed F :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    have h0F : softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ ∉ F := by
      rw [shiftOptLogits_eq_zero]; simp [F, hδ_pos]
    have hI_F_ge : ENNReal.ofReal (c_I * δ * √δ) ≤ sInf (I '' F) := by
      refine le_sInf ?_
      rintro y ⟨x, hxF, rfl⟩
      let u : ℝ := √(δ / (2 * C_r₁))
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr hδ_le_Cr)
      let lam : ShiftE := u • shiftDir
      have hlam_rc : ‖rowCenterLogits lam‖ ≤ 1 := by
        rw [map_smul, rowCenterLogits_shiftDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu_nn,
          norm_shiftDir, mul_one]
        exact hu_le1
      have hΨ_le := hΨ_cubic lam hlam_rc
      have hlam_norm : ‖rowCenterLogits lam‖ = u := by
        rw [map_smul, rowCenterLogits_shiftDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu_nn,
          norm_shiftDir, mul_one]
      rw [hlam_norm] at hΨ_le
      have hu_sq : u ^ 2 = δ / (2 * C_r₁) := Real.sq_sqrt (by positivity)
      have hCr_val : C_r₁ * u ^ 3 = (δ / 2) * u := by
        calc C_r₁ * u ^ 3 = (C_r₁ * u ^ 2) * u := by ring
          _ = (C_r₁ * (δ / (2 * C_r₁))) * u := by rw [hu_sq]
          _ = (δ / 2) * u := by field_simp [hC_r₁_pos.ne']
      have hinner_ge : u * δ ≤ ⟪lam, x⟫_ℝ := by
        rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left hxF hu_nn
      have hval_ge : c_I * δ * √δ ≤ ⟪lam, x⟫_ℝ - limitingLMGF shiftP shiftC shiftγ₀ shiftγ₁ shiftτ
          shiftRho shiftRho_pos hμ_pos shiftKernel (1 / 1000) 2 205 64 ((1 / 1000 : ℝ) ^ 2) 1
          (softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ) lam := by
        have hcI_eq : c_I * δ * √δ = (δ / 2) * u := by
          dsimp only [c_I, u]
          rw [Real.sqrt_div hδ_pos.le]; ring
        linarith
      dsimp only [I]; rw [limitingRateFn_apply]
      exact (ENNReal.ofReal_le_ofReal hval_ge).trans (ofReal_inner_sub_le_fenchelLegendre _ lam x)
    have hinf_pos : 0 < sInf (I '' F) :=
      (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hI_F_ge
    have hinf_lt : -(↑(sInf (I '' F)) : EReal) < -((C_LDP * δ ^ 2 : ℝ) : EReal) := by
      have h1 : ((c_I * δ * √δ : ℝ) : EReal) ≤ (↑(sInf (I '' F)) : EReal) := by
        have hcoe : ((c_I * δ * √δ : ℝ) : EReal) =
            (↑(ENNReal.ofReal (c_I * δ * √δ)) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
        rw [hcoe]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hI_F_ge
      have h2 : -(↑(sInf (I '' F)) : EReal) ≤ -((c_I * δ * √δ : ℝ) : EReal) :=
        EReal.neg_le_neg_iff.mpr h1
      have h3 : -((c_I * δ * √δ : ℝ) : EReal) < -((C_LDP * δ ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_neg]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      exact h2.trans_lt h3
    obtain ⟨T₀, hT₀⟩ := prob_shiftX_ge_lower hs₂_pos hs₂_le1
    let ΔSeq := rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
      shiftθ₁ shiftZ
    let θProjSeq : ℕ → ShiftOmega → ShiftE := fun n ω ↦
      rowCenterLogits (spgIterate shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho
        (spgStepSize 2 205) shiftθ₁ shiftZ n ω)
    have hpre_eq : ∀ t : ℕ, (ΔSeq t) ⁻¹' F = {ω | δ ≤ shiftX t ω} := fun t ↦ by
      ext ω
      dsimp only [F, ΔSeq]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [← shiftX_eq_inner_residual]
    have hproj_eq : ∀ t : ℕ, (θProjSeq t) ⁻¹' F = {ω | δ ≤ shiftX t ω} := fun t ↦ by
      ext ω
      have h1 : θProjSeq t ω = ΔSeq t ω := by
        dsimp only [θProjSeq, ΔSeq]
        rw [rowCenteredSpgResidual_apply, shiftOptLogits_eq_zero, sub_zero]
      dsimp only [F]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, h1]
      dsimp only [ΔSeq]
      rw [← shiftX_eq_inner_residual]
    have hΔ_meas : ∀ n : ℕ, Measurable (ΔSeq n) := fun n ↦
      measurable_rowCenteredSpgResidual shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho 2 205
        hZM.measurable_init hZM.measurable_noise n
    have hθP_meas : ∀ n : ℕ, Measurable (θProjSeq n) := fun n ↦
      rowCenterLogits.continuous.measurable.comp (measurable_spgIterate shiftP shiftC 32
        shiftγ₀ shiftγ₁ shiftRho (spgStepSize 2 205) hZM.measurable_init hZM.measurable_noise n)
    have hls_prob : ∀ (sFn : ℕ → ℕ), Tendsto sFn atTop atTop →
        (-((C_LDP * δ ^ 2 : ℝ) : EReal)) ≤
          limsup (fun k : ℕ ↦ (((sFn k : ℝ≥0))⁻¹ : EReal) *
            ENNReal.log (ENNReal.ofReal ((1 / 3 : ℝ) * Real.exp (-(C_LDP * δ ^ 2 * sFn k)))))
            atTop := by
      intro sFn hs_tend
      have hs_pos : ∀ᶠ k in atTop, (0 : ℝ) < (sFn k : ℝ) := by
        filter_upwards [hs_tend (eventually_ge_atTop 1)] with k hk
        exact_mod_cast hk
      have hrewrite : ∀ᶠ k in atTop,
          (((sFn k : ℝ≥0))⁻¹ : EReal) *
            ENNReal.log (ENNReal.ofReal ((1 / 3 : ℝ) * Real.exp (-(C_LDP * δ ^ 2 * sFn k)))) =
          ((Real.log (1 / 3) * (sFn k : ℝ)⁻¹ - C_LDP * δ ^ 2 : ℝ) : EReal) := by
        filter_upwards [hs_pos] with k hk
        have hpos_m : 0 < (1 / 3 : ℝ) * Real.exp (-(C_LDP * δ ^ 2 * sFn k)) := by positivity
        rw [ENNReal.log_ofReal_of_pos hpos_m, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
          Real.log_exp]
        have hcast : (((sFn k : ℝ≥0))⁻¹ : EReal) = (((sFn k : ℝ)⁻¹ : ℝ) : EReal) := by
          change ((((sFn k : ℝ≥0))⁻¹ : ℝ) : EReal) = _
          simp
        rw [hcast, ← EReal.coe_mul]
        congr 1; field_simp [hk.ne']; ring
      have hinv_tend : Tendsto (fun k : ℕ ↦ (sFn k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hs_tend)
      have hreal_tend : Tendsto (fun k : ℕ ↦ Real.log (1 / 3) * (sFn k : ℝ)⁻¹ - C_LDP * δ ^ 2)
          atTop (𝓝 (Real.log (1 / 3) * 0 - C_LDP * δ ^ 2)) :=
        (hinv_tend.const_mul _).sub_const _
      rw [mul_zero, zero_sub] at hreal_tend
      have hereal_tend : Tendsto
          (fun k : ℕ ↦ ((Real.log (1 / 3) * (sFn k : ℝ)⁻¹ - C_LDP * δ ^ 2 : ℝ) : EReal))
          atTop (𝓝 (-((C_LDP * δ ^ 2 : ℝ) : EReal))) := by
        simpa [EReal.coe_neg] using EReal.tendsto_coe.mpr hreal_tend
      rw [Filter.limsup_congr hrewrite, hereal_tend.limsup_eq]
    have hΔ_ge : -((C_LDP * δ ^ 2 : ℝ) : EReal) ≤
        limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) *
          ENNReal.log (((shiftOmegaMeasure[|plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ
            shiftRho (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)]).map
              (ΔSeq (n + 1))) F)) atTop := by
      rw [hcond_eq]
      refine (hls_prob (fun n ↦ n + 1) (tendsto_add_atTop_nat 1)).trans (Filter.limsup_le_limsup ?_)
      filter_upwards [eventually_ge_atTop T₀] with n hn
      have hn' : T₀ ≤ n + 1 := hn.trans (Nat.le_succ n)
      have hmeas : ENNReal.ofReal ((1 / 3 : ℝ) * Real.exp (-(C_LDP * δ ^ 2 * (n + 1 : ℕ)))) ≤
          ((shiftOmegaMeasure.map (ΔSeq (n + 1))) F) := by
        rw [Measure.map_apply (hΔ_meas (n + 1)) hF_closed.measurableSet, hpre_eq (n + 1),
          ← MeasureTheory.ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hT₀ (n + 1) hn')
      have hnn : (0 : EReal) ≤ (((n + 1 : ℝ≥0))⁻¹ : EReal) := by
        change (0 : EReal) ≤ ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal)
        exact EReal.coe_nonneg.mpr (by positivity)
      have hcast : (((((fun k ↦ k + 1) n : ℕ) : ℝ≥0))⁻¹ : EReal) =
          (((n + 1 : ℝ≥0))⁻¹ : EReal) := by simp
      rw [hcast]
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmeas) hnn
    have hθP_ge : -((C_LDP * δ ^ 2 : ℝ) : EReal) ≤
        limsup (fun t : ℕ ↦ (((t : ℝ≥0))⁻¹ : EReal) *
          ENNReal.log (((shiftOmegaMeasure[|plGlobalEvent shiftP shiftC shiftγ₀ shiftγ₁ shiftτ
            shiftRho (spgStepSize 2 205) shiftθ₁ shiftZ (3 / 2)]).map (θProjSeq t)) F)) atTop := by
      rw [hcond_eq]
      refine (hls_prob id tendsto_id).trans (Filter.limsup_le_limsup ?_)
      filter_upwards [eventually_ge_atTop T₀] with t ht
      have hmeas : ENNReal.ofReal ((1 / 3 : ℝ) * Real.exp (-(C_LDP * δ ^ 2 * (t : ℕ)))) ≤
          ((shiftOmegaMeasure.map (θProjSeq t)) F) := by
        rw [Measure.map_apply (hθP_meas t) hF_closed.measurableSet, hproj_eq t,
          ← MeasureTheory.ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hT₀ t ht)
      have hnn : (0 : EReal) ≤ (((t : ℝ≥0))⁻¹ : EReal) := by
        change (0 : EReal) ≤ ((((t : ℝ≥0))⁻¹ : ℝ) : EReal)
        exact EReal.coe_nonneg.mpr (by positivity)
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmeas) hnn
    have hshift_inf : sInf (I '' {θ' | θ' + softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ ∈
        closure F}) = sInf (I '' F) := by
      rw [shiftOptLogits_eq_zero, hF_closed.closure_eq,
        show {θ' : ShiftE | θ' + 0 ∈ F} = F from by ext _; simp]
    refine ⟨F, hF_closed, h0F, hI_good, hI_zero, hinf_pos, hinf_lt.trans_le hΔ_ge, ?_, ?_⟩
    · rw [hshift_inf]; exact hinf_lt.trans_le hθP_ge
    · intro hldp
      have hup := hldp.upper_bound F hF_closed
      rw [← sInf_image] at hup
      exact not_lt_of_ge hup (hinf_lt.trans_le hΔ_ge)
  refine ⟨ShiftOmega, inferInstance, shiftOmegaMeasure, shiftP, shiftC, shiftRho, shiftθ₁, shiftZ,
    shiftKernel, shiftRho_pos, hμ_pos, instIsProbShiftOmega, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hWarm, ?_, hSG, hCLMGF, hLip,
    ⟨shiftDir, by rw [shiftOptLogits_eq_zero]; exact hcond0 shiftDir,
      fun _ ↦ by rw [shiftθ₁_apply]; exact hcondBase⟩,
    hE_prob, ht₀_pl, ht₀_sched, heig, hthm1_fail, hthm2_fail⟩
  rw [← shiftηSeq_def, ← shiftθSeq_def]; exact hZM

end Erratum4ShiftTheorem

end Papers.arxiv_2311_07411

end
end
