module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, C. Rodriguez, "Special
   Cosserat rods with rate-dependent evolving natural configurations", arXiv:2304.04633 (v1),
   https://arxiv.org/abs/2304.04633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04633.IsolatedTorsionCreep

/-!
# Counterexample Witnesses for Source Discrepancies (`arXiv:2304.04633v1`)

This module provides explicit, machine-checked counterexamples for the three algebraic and
typographical discrepancies in `arXiv:2304.04633v1` documented in
`Papers/arxiv_2304_04633/README.md` (`## Formalization Notes`):

* `erratum_prop_maxdissuniform_length_scaling_counterexample`,
  `erratum_prop_maxdissuniform_statement_false`: Section 4.2, Proposition 4.2
  (`\label{p:maxdissuniform}`, lines 993–994) for rod length $L = 2 \neq 1$.
* `erratum_creep_matrix_exp_factor_counterexample`: Section 5.3, closed-form matrix exponential
  $e^{-t\mathbf{A}}$ (lines 1326–1340) missing the $1/\delta$ factor on $\sinh(\delta t)\mathbf{B}$.
* `erratum_zero_visc_creep_coeff_counterexample`: Section 5.3, zero-viscosity ($\mu = 0$) Duhamel
  formula for $u(t)$ (line 1384) missing $1/\alpha$ on $m(t)$, multiplying the integral by $\alpha$,
  and writing $\alpha_d \mu_d$ in place of $\alpha_d / \mu_d$ in the exponent.
-/

@[expose] public section

namespace Papers.arxiv_2304_04633

/-- Counterexample for Proposition 4.2 (`eq:dotmfupequnif` / `eq:constunif` when `L ≠ 1`): on
`[0, 2]`, the unscaled uniform rate `u̇_d = -∫_0^2 ∂_{u_d} ψ ds = ![0, 0, 2]` violates the
dissipation balance constraint (`totalDissipation = 8 ≠ 4 = dissipationSupply`), whereas the
length-scaled rate `![0, 0, 1]` satisfies it. -/
theorem erratum_prop_maxdissuniform_length_scaling_counterexample :
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let g : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
    let unscaled : Fin 3 → ℝ := ![0, 0, 2]
    let scaled : Fin 3 → ℝ := ![0, 0, 1]
    totalDissipation 2 (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I)
        (fun _ ↦ unscaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ≠
      dissipationSupply 2 (fun _ ↦ 0) (fun _ ↦ 0) g (fun _ ↦ 0)
        (fun _ ↦ unscaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
    totalDissipation 2 (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I)
        (fun _ ↦ scaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) =
      dissipationSupply 2 (fun _ ↦ 0) (fun _ ↦ 0) g (fun _ ↦ 0)
        (fun _ ↦ scaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro I g unscaled scaled
  have hunscaled_tot :
      totalDissipation 2 (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I)
        (fun _ ↦ unscaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = 8 := by
    rw [totalDissipation_def, pointwiseQuadDissipation_def]
    have hpt : (fun _ : ℝ ↦ (0 : Fin 3 → ℝ) ⬝ᵥ Matrix.mulVec I 0 +
        (0 : Fin 3 → ℝ) ⬝ᵥ Matrix.mulVec I 0 +
        unscaled ⬝ᵥ Matrix.mulVec I unscaled + (0 : Fin 3 → ℝ) ⬝ᵥ Matrix.mulVec I 0) =
        fun _ ↦ (4 : ℝ) := by
      ext _; simp [I, unscaled, dotProduct, Fin.sum_univ_three]; norm_num
    rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  have hunscaled_sup :
      dissipationSupply 2 (fun _ ↦ 0) (fun _ ↦ 0) g (fun _ ↦ 0)
        (fun _ ↦ unscaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = 4 := by
    rw [dissipationSupply_def]
    have hpt : (fun s : ℝ ↦ (0 : Fin 3 → ℝ) ⬝ᵥ 0 + (0 : Fin 3 → ℝ) ⬝ᵥ 0 +
        g s ⬝ᵥ unscaled + (0 : Fin 3 → ℝ) ⬝ᵥ 0) = fun _ ↦ (2 : ℝ) := by
      ext _; simp [g, unscaled, dotProduct, Fin.sum_univ_three]
    rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  have hscaled_tot :
      totalDissipation 2 (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I) (fun _ ↦ I)
        (fun _ ↦ scaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = 2 := by
    rw [totalDissipation_def, pointwiseQuadDissipation_def]
    have hpt : (fun _ : ℝ ↦ (0 : Fin 3 → ℝ) ⬝ᵥ Matrix.mulVec I 0 +
        (0 : Fin 3 → ℝ) ⬝ᵥ Matrix.mulVec I 0 +
        scaled ⬝ᵥ Matrix.mulVec I scaled + (0 : Fin 3 → ℝ) ⬝ᵥ Matrix.mulVec I 0) =
        fun _ ↦ (1 : ℝ) := by
      ext _; simp [I, scaled, dotProduct, Fin.sum_univ_three]
    rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  have hscaled_sup :
      dissipationSupply 2 (fun _ ↦ 0) (fun _ ↦ 0) g (fun _ ↦ 0)
        (fun _ ↦ scaled) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = 2 := by
    rw [dissipationSupply_def]
    have hpt : (fun s : ℝ ↦ (0 : Fin 3 → ℝ) ⬝ᵥ 0 + (0 : Fin 3 → ℝ) ⬝ᵥ 0 +
        g s ⬝ᵥ scaled + (0 : Fin 3 → ℝ) ⬝ᵥ 0) = fun _ ↦ (1 : ℝ) := by
      ext _; simp [g, scaled, dotProduct, Fin.sum_univ_three]
    rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  rw [hunscaled_tot, hunscaled_sup, hscaled_tot, hscaled_sup]
  exact ⟨by norm_num, rfl⟩

/-- Direct refutation of the literal unscaled Proposition 4.2 statement (`eq:dotmfupequnif` /
`eq:constunif`, `EvolvingNatConfigSCRod.tex:979-1020`): the claim that for all `L > 0`,
positive definite constant/spatial viscosity tensors `M, N, Md, Nd`, and integrable fields, the
unscaled candidate `dud_unscaled = Md⁻¹ *ᵥ ∫_0^L (-∂_{u_d} ψ) ds` satisfies the constraint
`totalDissipation = dissipationSupply` is false (witnessed at `L = 2`). -/
theorem erratum_prop_maxdissuniform_statement_false :
    ¬ (∀ (L : ℝ), 0 < L →
      ∀ (M N : ℝ → Matrix (Fin 3) (Fin 3) ℝ), (∀ s, (M s).PosDef) → (∀ s, (N s).PosDef) →
      ∀ (Md Nd : Matrix (Fin 3) (Fin 3) ℝ), Md.PosDef → Nd.PosDef →
      ∀ (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ),
        IntervalIntegrable neg_grad_ud MeasureTheory.volume 0 L →
        IntervalIntegrable neg_grad_vd MeasureTheory.volume 0 L →
        let dud_unscaled : Fin 3 → ℝ :=
          Matrix.mulVec Md⁻¹ (∫ s in (0 : ℝ)..L, neg_grad_ud s)
        let dvd_unscaled : Fin 3 → ℝ :=
          Matrix.mulVec Nd⁻¹ (∫ s in (0 : ℝ)..L, neg_grad_vd s)
        let du_star : ℝ → Fin 3 → ℝ := fun s ↦ Matrix.mulVec (M s)⁻¹ (m_eff s)
        let dv_star : ℝ → Fin 3 → ℝ := fun s ↦ Matrix.mulVec (N s)⁻¹ (n_eff s)
        totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
            (fun _ ↦ dud_unscaled) (fun _ ↦ dvd_unscaled) du_star dv_star =
          dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
            (fun _ ↦ dud_unscaled) (fun _ ↦ dvd_unscaled) du_star dv_star) := by
  intro hstmt
  have hL := hstmt 2 (by norm_num) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ Matrix.PosDef.one) (fun _ ↦ Matrix.PosDef.one)
    1 1 Matrix.PosDef.one Matrix.PosDef.one
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ ![0, 0, 1]) (fun _ ↦ 0)
    intervalIntegrable_const intervalIntegrable_const
  have hint_ud : Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹
      (∫ s in (0 : ℝ)..(2 : ℝ), (![0, 0, 1] : Fin 3 → ℝ)) = ![0, 0, 2] := by
    rw [intervalIntegral.integral_const, sub_zero, inv_one, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp
  have hint_vd : Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹
      (∫ s in (0 : ℝ)..(2 : ℝ), (0 : Fin 3 → ℝ)) = 0 := by simp
  have hzero : (fun s : ℝ ↦ Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹
      (0 : Fin 3 → ℝ)) = fun _ ↦ 0 := by ext s; simp
  simp only [hint_ud, hint_vd, hzero] at hL
  exact erratum_prop_maxdissuniform_length_scaling_counterexample.1 hL

/-- Counterexample for `eq:5.27`: at `α = α_d = μ_d = μ = 1` and `t = 1`, omitting `1 / δ`
(where `δ = √5 / 2 ≠ 1`) fails to equal `e^{-A}`, whereas `creepMatrixExpFormula 1 1 1 1 1`
equals `e^{-A}`. -/
theorem erratum_creep_matrix_exp_factor_counterexample :
    let A := creepMatrix 1 1 1 1
    let B := creepTracelessMat 1 1 1 1
    let lam : ℝ := 1 / (2 * 1) + (1 + 1) / (2 * 1)
    let del : ℝ := creepDelta 1 1 1 1
    Real.exp (-lam * 1) •
        (Real.cosh (del * 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sinh (del * 1) • B) ≠
      NormedSpace.exp (-(1 : ℝ) • A) ∧
    creepMatrixExpFormula 1 1 1 1 1 = NormedSpace.exp (-(1 : ℝ) • A) := by
  intro A B lam del
  have hcorr : creepMatrixExpFormula 1 1 1 1 1 = NormedSpace.exp (-(1 : ℝ) • A) :=
    (exp_neg_smul_creepMatrix_eq zero_lt_one zero_lt_one zero_lt_one 1).symm
  refine ⟨?_, hcorr⟩
  intro h
  rw [← hcorr] at h
  have h01 := congrFun (congrFun h 0) 1
  simp only [creepMatrixExpFormula_def, B, lam, del, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, smul_eq_mul, mul_zero,
    zero_sub, mul_neg, mul_one] at h01
  simp only [creepTracelessMat_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01
  have hdel_pos : 0 < creepDelta 1 1 1 1 := creepDelta_pos zero_lt_one zero_lt_one zero_lt_one
  have hdel1 : creepDelta 1 1 1 1 = 1 := by
    field_simp [hdel_pos.ne'] at h01
    exact h01
  have hsq := creepDelta_sq 1 1 1 1 zero_lt_one zero_lt_one
  rw [hdel1] at hsq
  norm_num at hsq

/-- Counterexample for `eq:5.35` (`μ = 0`): at `α = 2, α_d = 1, μ_d = 1` and constant torsion
`m(τ) = 1`, the unscaled formula `m(t) + (α/μ_d) ∫_0^t e^{-α_d μ_d (t-τ)} m(τ) dτ` fails
`α (u(1) - u_d(1)) = m(1)` (`2 * ((3 - 2 e⁻¹) - (1 - e⁻¹)) = 4 - 2 e⁻¹ ≠ 1`), whereas
`zeroViscCreepTwist` satisfies `2 * (u(1) - u_d(1)) = 1`. -/
theorem erratum_zero_visc_creep_coeff_counterexample :
    let ud1 := zeroViscCreepNatTwist 1 1 (fun _ ↦ 1) 1
    let u_paper := (1 : ℝ) + 2 * ∫ τ in (0 : ℝ)..1, Real.exp (-(1 : ℝ) * (1 - τ)) * 1
    let u_corr := zeroViscCreepTwist 2 1 1 (fun _ ↦ 1) 1
    2 * (u_paper - ud1) ≠ 1 ∧ 2 * (u_corr - ud1) = 1 := by
  intro ud1 u_paper u_corr
  have hud1_val : ud1 = 1 - Real.exp (-1) := by
    have h := (zeroViscStepCreep_eq_and_tendsto (m₀ := 1) zero_lt_two zero_lt_one zero_lt_one).2.1 1
    simpa [ud1] using h
  have hup_val : u_paper = 3 - 2 * Real.exp (-1) := by
    have h1 : (∫ τ in (0 : ℝ)..1, Real.exp (-(1 : ℝ) * (1 - τ)) * 1) = ud1 := by
      dsimp only [ud1]
      rw [zeroViscCreepNatTwist_def]
      simp
    dsimp only [u_paper]
    rw [h1, hud1_val]
    ring
  have hcorr_eq : 2 * (u_corr - ud1) = 1 :=
    (hasDerivAt_zeroViscCreep (α := 2) (αd := 1) (μd := 1) two_ne_zero one_ne_zero
      continuous_const 1).1
  refine ⟨?_, hcorr_eq⟩
  rw [hup_val, hud1_val]
  intro h
  have hexp : Real.exp (-1 : ℝ) = 3 / 2 := by linarith
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Papers.arxiv_2304_04633
