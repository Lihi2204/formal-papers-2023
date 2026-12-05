module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.BlockBFGSFourVarAux

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Four-Variable Superlinear Convergence for Randomized Block BFGS and Block DFP

This module completes the probabilistic four-variable recurrence argument for Theorem 5.5 and
Appendix E (`symmetric-rank-k-preprint.tex`,
lines 1152–1167, 1854–1961) of Chengchang Liu, Cheng Chen, and Luo Luo,
*Symmetric Rank-$k$ Methods*, `arXiv:2303.16188v7`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.integral_div_newtonDecrement_randBlockBFGSIter_le_of_coverage`,
  `Papers.arxiv_2303_16188.integral_div_newtonDecrement_randBlockDFPIter_le_of_coverage`:
  expected one-step Newton decrement ratio decay
  $\mathbb{E}[\lambda(x_{t+1}) / \lambda(x_t)] \le 2 d \eta_0 (1 - k / (d \varkappa))^t$
  for $2 \le d$ and $0 < k < d$, parameterized by the three-regime coverage disjunction
  `bfgsBound0 ∨ bfgsBound1 ∨ bfgsBound2`.

## Source correspondence

- Section 5 (`symmetric-rank-k-preprint.tex`, lines 1152–1167) and Appendix E
  (`symmetric-rank-k-preprint.tex`, lines 1854–1961): Theorem 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

section GenericFourVar

section BqnWhitened

variable {d k : ℕ}
  {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
    Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
  (hupd_meas : ∀ {Ω : Type} [MeasurableSpace Ω]
    {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
    Measurable G → Measurable A → Measurable V →
    Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
  (hupd_loewner : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
    A.PosDef → G.PosDef → 1 ≤ η → A ≤ G → G ≤ η • A → IsUnit (Vᵀ * V) →
    A ≤ upd G A V ∧ upd G A V ≤ η • A)
  (hupd_secant : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
    A.PosDef → G.PosDef → IsUnit (Vᵀ * V) → upd G A V * V = A * V)
  (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
  (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
  (hd : 2 ≤ d) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
  (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
  (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
  (hlin : ∀ U : ℕ → Matrix (Fin d) (Fin k) ℝ, (∀ s, IsUnit ((U s)ᵀ * U s)) →
    ∀ s : ℕ, hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ≤ (bqnState upd f M x₀ G₀ U s).2 ∧
      (bqnState upd f M x₀ G₀ U s).2 ≤
        (3 * η₀ / 2) • hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ∧
      newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 ≤
        (1 - 1 / (2 * η₀)) ^ s * newtonDecrement f x₀)
  (hupd_whitened : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} (v : EuclideanSpace ℝ (Fin d)),
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A → A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) →
    A ≤ G →
    let S_A := CFC.sqrt A
    let W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun V ↦ S_A * (upd G A V)⁻¹ * S_A
    (∫ V, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W V) v‖ ∂(stdGaussianMatrix d k) ≤
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * whitenedProjL2Coeff d k L μ *
        bfgsMeasure A G * ‖v‖) ∧
    (∫ V, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W V) v‖ ^ 2 ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2))

include hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  hupd_whitened

private lemma bqn_fubini_resW (m : ℕ) :
    (∫ U, bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResW upd f M x₀ G₀ m U
        ∂(stdGaussianSeqMeasure d k) ≤
      bqnQ d k L μ * (whitenedProjL2Coeff d k L μ / √(bqnQ d k L μ)) *
        (bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1)) *
        ∫ U, bqnW upd f M x₀ G₀ m U *
          (bqnDelta upd f M x₀ G₀ m U + 2 * (d : ℝ) * bqnLseq upd f M x₀ G₀ m U)
          ∂(stdGaussianSeqMeasure d k)) ∧
    (∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResW upd f M x₀ G₀ m U) ^ 2
        ∂(stdGaussianSeqMeasure d k) ≤
      bqnQ d k L μ * ∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * bqnLseq upd f M x₀ G₀ (m + 1) U) ^ 2
        ∂(stdGaussianSeqMeasure d k)) := by
  have hf := hL.differentiable; let q := bqnQ d k L μ; let cL2 := whitenedProjL2Coeff d k L μ
  let γ := cL2 / √q; let W := bqnW upd f M x₀ G₀; let δ := bqnDelta upd f M x₀ G₀
  let Lseq := bqnLseq upd f M x₀ G₀; let resW := bqnResW upd f M x₀ G₀
  obtain ⟨_, hq_pos, _, _, _, hγ_nn, hsq_cL2, _, hρ_pos, _, hL0_pos⟩ :=
    bqn_params_bounds hL hμ hd hk_lt hη₀
  obtain ⟨_, _, _, hWL2_int, hW_tot_int, _, _, _, _⟩ := bqn_seq_integrable hupd_meas hupd_loewner
    hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  have hbdd := bqn_pointwise_bdd hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit
    hG₀_lo hG₀_hi hlin
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  obtain ⟨hx1, hH1, hGt, hW1⟩ := bqn_prefix_meas_tuple hupd_meas f M x₀ G₀ m
  let ΦW : (Finset.range m → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun p ↦
      let pm := bqnPrefixState upd f M x₀ G₀ m p.1
      let x1 := qnNextPoint f pm.1 pm.2; let H1 := hessianMatrix f x1
      Real.exp (-2 * bqnPrefixStepSum upd f M x₀ G₀ m p.1) * M *
        weightedNorm H1 (toEuclideanCLM (𝕜 := ℝ)
          (H1⁻¹ - (upd (qnScaledEst f M pm.1 pm.2) H1 p.2)⁻¹) (gradient f x1))
  have hΦW_meas : Measurable ΦW := (hW1.mul measurable_const).mul
    (measurable_whitenedInv_res hH1 (hupd_meas hGt hH1 measurable_snd)
      ((measurable_gradient_bqn f).comp hx1))
  have hΦW_eq : ∀ U, ΦW ((Finset.range m).restrict U, U m) = W (m + 1) U * M * resW m U :=
    fun U ↦ by
      dsimp only [ΦW, W, resW]
      simp only [bqnW_def, bqnResW_def, bqnHess_def, bqnRseq_def]
      rw [← bqnState_eq_prefix upd f M x₀ G₀ U m, bqnPrefixStepSum_eq upd f M x₀ G₀ U m,
        ← bqnState_succ_fst upd f M x₀ G₀ U m, ← bqnState_succ_snd upd f M x₀ G₀ U m]
  have hΦW_pt : ∀ U u,
      let st1 := bqnState upd f M x₀ G₀ U (m + 1); let H1 := bqnHess upd f M x₀ G₀ (m + 1) U
      let S1 := CFC.sqrt H1; let v1 := toEuclideanCLM (𝕜 := ℝ) (S1 * H1⁻¹) (gradient f st1.1)
      let G_tilde := qnScaledEst f M (bqnState upd f M x₀ G₀ U m).1 (bqnState upd f M x₀ G₀ U m).2
      ΦW ((Finset.range m).restrict U, u) =
        (W (m + 1) U * M) * ‖toEuclideanCLM (𝕜 := ℝ) (1 - S1 * (upd G_tilde H1 u)⁻¹ * S1) v1‖ :=
    fun U u ↦ by
      have hH1_pd := posDef_hessianMatrix hf hμ (h2f (bqnState upd f M x₀ G₀ U (m + 1)).1)
      dsimp only [ΦW, W]
      simp only [bqnW_def, bqnRseq_def, bqnHess_def]
      rw [← bqnState_eq_prefix upd f M x₀ G₀ U m, bqnPrefixStepSum_eq upd f M x₀ G₀ U m,
        ← bqnState_succ_fst upd f M x₀ G₀ U m, ← norm_one_sub_whitenedInv_eq_weightedNorm hH1_pd]
  constructor
  · let C := q * γ * (bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1))
    refine ((bqn_fubini_step hk_lt.le m hΦW_meas (by positivity) hΦW_eq
      (fun U hU ↦ (hbdd U hU).2.2.1 m) ((hW_tot_int m).const_mul C) fun U hU ↦ ?_).2).trans_eq
        (integral_const_mul C _)
    have hp := hpw hU m; have hp1 := hpw hU (m + 1)
    let st1 := bqnState upd f M x₀ G₀ U (m + 1); let H1 := bqnHess upd f M x₀ G₀ (m + 1) U
    have hH1_eq : H1 = hessianMatrix f st1.1 := bqnHess_def upd f M x₀ G₀ (m + 1) U
    have hH1_b : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H1 ∧
        H1 ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      hH1_eq ▸ hessianMatrix_bounds hL hμ (h2f st1.1)
    let S1 := CFC.sqrt H1; let v1 := toEuclideanCLM (𝕜 := ℝ) (S1 * H1⁻¹) (gradient f st1.1)
    let G_tilde := qnScaledEst f M (bqnState upd f M x₀ G₀ U m).1 (bqnState upd f M x₀ G₀ U m).2
    have hv1_norm : ‖v1‖ = bqnLam upd f M x₀ G₀ (m + 1) U := by
      dsimp only [v1, S1]; rw [hH1_eq, bqnLam_def]
      exact (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin U hU (m + 1)).1).1
    rw [(integral_congr_ae (ae_of_all _ (hΦW_pt U))).trans (integral_const_mul _ _)]
    have hwh := (hupd_whitened v1 hH1_b.1 hH1_b.2 hp.2.2.1.1).1
    rw [← bqnQ_def d k L μ] at hwh
    change _ ≤ √q * cL2 * bfgsMeasure H1 G_tilde * ‖v1‖ at hwh
    calc (W (m + 1) U * M) * ∫ u, ‖toEuclideanCLM (𝕜 := ℝ) _ v1‖ ∂(stdGaussianMatrix d k)
        ≤ (W (m + 1) U * M) * (√q * cL2 * bfgsMeasure H1 G_tilde * ‖v1‖) :=
          mul_le_mul_of_nonneg_left hwh (mul_nonneg hp1.1.1.le hSC.nonneg)
      _ = (q * γ) * (Lseq (m + 1) U) * (W (m + 1) U * bfgsMeasure H1 G_tilde) := by
          rw [hsq_cL2, hv1_norm]; dsimp only [Lseq]; rw [bqnLseq_def]; ring
      _ ≤ C * (W m U * (δ m U + 2 * (d : ℝ) * Lseq m U)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp1.2.1.2.2.2.2 (mul_nonneg hq_pos.le hγ_nn))
            hp.2.2.1.2.2 (mul_nonneg hp1.1.1.le hp.2.2.1.2.1) (by positivity)
  · refine ((bqn_fubini_step hk_lt.le m (Φ := fun p ↦ ΦW p ^ 2) (hΦW_meas.pow_const 2)
      (sq_nonneg _) (fun U ↦ by rw [hΦW_eq])
      (fun U hU ↦ ⟨sq_nonneg _, pow_le_pow_left₀ ((hbdd U hU).2.2.1 m).1 ((hbdd U hU).2.2.1 m).2 2⟩)
      ((hWL2_int (m + 1)).const_mul q) fun U hU ↦ ?_).2).trans_eq (integral_const_mul q _)
    have hp := hpw hU m
    let st1 := bqnState upd f M x₀ G₀ U (m + 1); let H1 := bqnHess upd f M x₀ G₀ (m + 1) U
    have hH1_eq : H1 = hessianMatrix f st1.1 := bqnHess_def upd f M x₀ G₀ (m + 1) U
    have hH1_b : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H1 ∧
        H1 ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      hH1_eq ▸ hessianMatrix_bounds hL hμ (h2f st1.1)
    let S1 := CFC.sqrt H1; let v1 := toEuclideanCLM (𝕜 := ℝ) (S1 * H1⁻¹) (gradient f st1.1)
    let G_tilde := qnScaledEst f M (bqnState upd f M x₀ G₀ U m).1 (bqnState upd f M x₀ G₀ U m).2
    have hv1_norm : ‖v1‖ = bqnLam upd f M x₀ G₀ (m + 1) U := by
      dsimp only [v1, S1]; rw [hH1_eq, bqnLam_def]
      exact (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin U hU (m + 1)).1).1
    rw [(integral_congr_ae (ae_of_all _ fun u ↦ by
      rw [hΦW_pt U u, mul_pow])).trans (integral_const_mul _ _)]
    have hwh := (hupd_whitened v1 hH1_b.1 hH1_b.2 hp.2.2.1.1).2
    rw [← bqnQ_def d k L μ] at hwh
    change _ ≤ q * ‖v1‖ ^ 2 at hwh
    exact (mul_le_mul_of_nonneg_left hwh (sq_nonneg _)).trans_eq (by
      rw [hv1_norm, bqnLseq_def]; ring)

private lemma bqn_phi_succ1 (m : ℕ) :
    let q := bqnQ d k L μ; let γ := whitenedProjL2Coeff d k L μ / √q
    let W_inv := bfgsWInv d η₀; let ρ := bfgsRho d η₀; let L0 := bfgsL0 d η₀
    let psi := bqnPsi upd f L μ M x₀ G₀; let phi := bqnPhi upd f L μ M x₀ G₀
    phi (m + 1) ≤ (1 + L0 * ρ ^ (m + 1) / 2) *
      (W_inv * γ * L0 * ρ ^ (m + 1) * psi m + (L0 * ρ ^ (m + 1) / 2) * phi m) / q := by
  intro q γ W_inv ρ L0 psi phi
  let μ_seq := stdGaussianSeqMeasure d k; let W := bqnW upd f M x₀ G₀
  let δ := bqnDelta upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  let resW := bqnResW upd f M x₀ G₀
  obtain ⟨_, hq_pos, _, _, _, hγ_nn, _, hW_ge1, hρ_pos, _, hL0_pos⟩ :=
    bqn_params_bounds hL hμ hd hk_lt hη₀
  change 0 < q at hq_pos; change 0 ≤ γ at hγ_nn; change 1 ≤ W_inv at hW_ge1
  change 0 < ρ at hρ_pos; change 0 < L0 at hL0_pos
  obtain ⟨_, hWL_int, _, _, _, _, hWMresW_int, _, _⟩ := bqn_seq_integrable hupd_meas hupd_loewner
    hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  have hP_all : ∀ᵐ U ∂μ_seq, ∀ s, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  have hpsi_eq : ∫ U, W m U * (δ m U + 2 * (d : ℝ) * Lseq m U) ∂μ_seq = q ^ m * psi m := by
    dsimp only [psi]; rw [bqnPsi_def]; exact (mul_div_cancel₀ _ (pow_pos hq_pos m).ne').symm
  have hphi_eq : ∫ U, W (m + 1) U * Lseq (m + 1) U ∂μ_seq = q ^ (m + 1) * phi m := by
    dsimp only [phi]; rw [bqnPhi_def]; exact (mul_div_cancel₀ _ (pow_pos hq_pos (m + 1)).ne').symm
  have h1 := integral_mono_ae (hWL_int (m + 2))
    (((hWMresW_int m).add ((hWL_int (m + 1)).const_mul _)).const_mul _)
    (bqn_Mstep_and_WL_step_pw hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit
      hG₀_lo hG₀_hi hlin m).2
  rw [integral_const_mul] at h1; dsimp only [Pi.add_apply] at h1
  rw [integral_add (hWMresW_int m) ((hWL_int (m + 1)).const_mul _),
    integral_const_mul, hphi_eq] at h1
  have hpsi_nn : 0 ≤ psi m := by
    dsimp only [psi]; rw [bqnPsi_def]; simp only [bqnLseq_def, bqnLam_def]
    exact div_nonneg (integral_nonneg_of_ae (hP_all.mono fun U hU ↦
      mul_nonneg (hpw hU m).1.1.le (add_nonneg (hpw hU m).2.1.1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
          (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _))))))
      (pow_nonneg hq_pos.le _)
  have hf1 := (bqn_fubini_resW hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit
    hG₀_lo hG₀_hi hlin hupd_whitened m).1
  change _ ≤ q * γ * (L0 * ρ ^ (m + 1)) * _ at hf1; rw [hpsi_eq] at hf1
  have hW_mul : γ * (L0 * ρ ^ (m + 1)) * psi m ≤ W_inv * γ * L0 * ρ ^ (m + 1) * psi m :=
    (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hγ_nn (by positivity)) hpsi_nn)
      hW_ge1).trans_eq (by ring)
  have hres_le : ∫ U, W (m + 1) U * M * resW m U ∂μ_seq ≤
      q ^ (m + 1) * (W_inv * γ * L0 * ρ ^ (m + 1) * psi m) :=
    (hf1.trans_eq (by rw [pow_succ]; ring)).trans
      (mul_le_mul_of_nonneg_left hW_mul (pow_nonneg hq_pos.le _))
  have h2 : ∫ U, W (m + 2) U * Lseq (m + 2) U ∂μ_seq ≤ q ^ (m + 1) * ((1 + L0 * ρ ^ (m + 1) / 2) *
      (W_inv * γ * L0 * ρ ^ (m + 1) * psi m + (L0 * ρ ^ (m + 1) / 2) * phi m)) :=
    (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hres_le le_rfl) (by positivity))).trans_eq
      (by ring)
  dsimp only [phi]; rw [bqnPhi_def, pow_succ, ← div_div]
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 (pow_nonneg hq_pos.le _))
    hq_pos.le).trans_eq (by rw [mul_div_cancel_left₀ _ (pow_pos hq_pos (m + 1)).ne'])

private lemma bqn_U_bar_le (hU_nn : ∀ m, 0 ≤ bqnUSeq upd f L μ M x₀ G₀ m)
    (hU0 : bqnUSeq upd f L μ M x₀ G₀ 0 ≤ bfgsRho d η₀ * bfgsL0 d η₀ / √(bqnQ d k L μ)) (m : ℕ) :
    let q := bqnQ d k L μ; let ρ := bfgsRho d η₀; let L0 := bfgsL0 d η₀
    bqnUSeq upd f L μ M x₀ G₀ m ≤ (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ))) := by
  intro q ρ L0
  let μ_seq := stdGaussianSeqMeasure d k; let W := bqnW upd f M x₀ G₀
  let Lseq := bqnLseq upd f M x₀ G₀; let resW := bqnResW upd f M x₀ G₀
  let U_seq := bqnUSeq upd f L μ M x₀ G₀
  obtain ⟨_, hq_pos, hsq_pos, _, _, _, _, _, hρ_pos, hρ_lt1, hL0_pos⟩ :=
    bqn_params_bounds hL hμ hd hk_lt hη₀
  change 0 < q at hq_pos; change 0 < √q at hsq_pos
  change 0 < ρ at hρ_pos; change ρ < 1 at hρ_lt1; change 0 < L0 at hL0_pos
  obtain ⟨_, _, _, hWL2_int, _, _, _, hWMresW2_int, _⟩ := bqn_seq_integrable hupd_meas hupd_loewner
    hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  obtain ⟨_, _, _, _, hm_L, _, hm_W, hm_resW, _⟩ := bqn_seq_meas hupd_meas f M x₀ G₀
  have hP_all : ∀ᵐ U ∂μ_seq, ∀ s, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  have hU_eq : ∀ j, √(∫ U, (W (j + 1) U * Lseq (j + 1) U) ^ 2 ∂μ_seq) =
      √q ^ (j + 1) * U_seq j := fun j ↦ by
    dsimp only [U_seq]; rw [bqnUSeq_def]
    exact (mul_div_cancel₀ _ (pow_pos hsq_pos (j + 1)).ne').symm
  have hstep : ∀ j, U_seq (j + 1) ≤ (1 + (L0 / (2 * √q)) * ρ ^ (j + 1)) * U_seq j := fun j ↦ by
    let c2 : ℝ := L0 * ρ ^ (j + 1) / 2
    have hsq_pw : ∀ᵐ U ∂μ_seq, (W (j + 2) U * Lseq (j + 2) U) ^ 2 ≤
        (W (j + 1) U * M * resW j U + c2 * (W (j + 1) U * Lseq (j + 1) U)) ^ 2 :=
      hP_all.mono fun U hU ↦ by
        have hp1 := hpw hU (j + 1)
        have hR_le := hp1.2.1.2.2.2.1.trans hp1.2.1.2.2.2.2
        have hR2_le : bqnRseq upd f M x₀ G₀ (j + 1) U ^ 2 / 2 ≤ c2 * Lseq (j + 1) U := by
          have hmul := mul_le_mul hR_le hp1.2.1.2.2.2.1 hp1.2.1.2.2.1 (by positivity)
          dsimp [c2]; linarith [sq (bqnRseq upd f M x₀ G₀ (j + 1) U)]
        have hmwl := mul_le_mul_of_nonneg_left ((bqn_Mstep_and_WL_step_pw hupd_loewner hupd_secant
          h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin j).1 hU)
          (Real.exp_nonneg (-2 * ∑ i ∈ Finset.range (j + 2), bqnRseq upd f M x₀ G₀ i U))
        have hres_nn : 0 ≤ resW j U := by
          dsimp only [resW]; rw [bqnResW_def]; exact weightedNorm_nonneg _ _
        have hmul := mul_le_mul hp1.1.2.2.2.2.2.2 (add_le_add (le_refl (M * resW j U)) hR2_le)
          (add_nonneg (mul_nonneg hSC.nonneg hres_nn)
            (div_nonneg (sq_nonneg _) zero_le_two)) hp1.1.1.le
        have hlin_le : W (j + 2) U * Lseq (j + 2) U ≤
            W (j + 1) U * M * resW j U + c2 * (W (j + 1) U * Lseq (j + 1) U) := by
          dsimp only [W, Lseq, resW] at hmwl hmul ⊢
          simp only [bqnW_def, bqnLseq_def, bqnRseq_def] at hmwl hmul ⊢
          simp only [bqnResW_def, bqnHess_def, bqnLam_def] at hmwl hmul ⊢
          rw [mul_assoc (Real.exp _)] at hmul
          exact (hmwl.trans hmul).trans_eq (by ring)
        have hWL_nn : 0 ≤ W (j + 2) U * Lseq (j + 2) U := by
          dsimp only [W, Lseq]; rw [bqnW_def, bqnLseq_def, bqnLam_def]
          exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _))
        exact pow_le_pow_left₀ hWL_nn hlin_le 2
    have hZ2 := integrable_const_mul_sq_bqn c2 (hWL2_int (j + 1))
    have hsum2 := integrable_add_sq_bqn (((hm_W (j + 1)).mul measurable_const).mul (hm_resW j))
      (measurable_const.mul ((hm_W (j + 1)).mul (hm_L (j + 1)))) (hWMresW2_int j) hZ2
    have hmink := sqrt_integral_add_sq_le (((hm_W (j + 1)).mul measurable_const).mul (hm_resW j))
      (measurable_const.mul ((hm_W (j + 1)).mul (hm_L (j + 1)))) (hWMresW2_int j) hZ2
    dsimp only [Pi.mul_apply] at hmink
    have hfW2 := (bqn_fubini_resW hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀
      hinit hG₀_lo hG₀_hi hlin hupd_whitened j).2
    change _ ≤ q * _ at hfW2
    rw [sqrt_integral_const_mul_sq_bqn (by positivity), hU_eq j] at hmink
    have hsq_le : √(∫ U, (W (j + 2) U * Lseq (j + 2) U) ^ 2 ∂μ_seq) ≤
        (√q + c2) * (√q ^ (j + 1) * U_seq j) :=
      ((Real.sqrt_le_sqrt (integral_mono_ae (hWL2_int (j + 2)) hsum2 hsq_pw)).trans
        hmink).trans ((add_le_add ((Real.sqrt_le_sqrt hfW2).trans_eq
          (by rw [Real.sqrt_mul hq_pos.le, hU_eq j])) le_rfl).trans_eq (by ring))
    dsimp only [U_seq]; rw [bqnUSeq_def, pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hsq_le (pow_nonneg hsq_pos.le _)) hsq_pos.le).trans_eq (by
        rw [← mul_assoc, mul_comm (√q + c2), mul_assoc,
          mul_div_cancel_left₀ _ (pow_pos hsq_pos (j + 1)).ne',
          mul_div_right_comm, add_div, div_self hsq_pos.ne']
        dsimp only [c2]; rw [div_div, div_mul_eq_mul_div])
  exact (geom_exp_bound (by positivity) hρ_pos hρ_lt1 hU_nn hstep m).trans (by
    rw [show (L0 / (2 * √q)) * ρ / (1 - ρ) = L0 * ρ / (2 * √q * (1 - ρ)) by
      rw [div_mul_eq_mul_div, div_div]]
    exact mul_le_mul_of_nonneg_right hU0 (Real.exp_nonneg _))

private lemma bqn_rat_bound (n : ℕ) :
    let μ_seq := stdGaussianSeqMeasure d k
    let q := bqnQ d k L μ; let γ := whitenedProjL2Coeff d k L μ / √q
    let W_inv := bfgsWInv d η₀; let psi := bqnPsi upd f L μ M x₀ G₀
    Integrable (fun U ↦ bqnResW upd f M x₀ G₀ n U / bqnLam upd f M x₀ G₀ (n + 1) U) μ_seq ∧
    ∫ U, bqnResW upd f M x₀ G₀ n U / bqnLam upd f M x₀ G₀ (n + 1) U ∂μ_seq ≤
      q ^ (n + 1) * (W_inv * γ * psi n) := by
  intro μ_seq q γ W_inv psi
  have hf := hL.differentiable; let cL2 := whitenedProjL2Coeff d k L μ
  let W := bqnW upd f M x₀ G₀; let δ := bqnDelta upd f M x₀ G₀
  let lam := bqnLam upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  let resW := bqnResW upd f M x₀ G₀
  obtain ⟨_, hq_pos, _, _, _, hγ_nn, hsq_cL2, hW_ge1, _, _, _⟩ :=
    bqn_params_bounds hL hμ hd hk_lt hη₀
  change 0 < q at hq_pos; change 0 ≤ γ at hγ_nn; change √q * cL2 = q * γ at hsq_cL2
  change 1 ≤ W_inv at hW_ge1
  have hW_tot_int := (bqn_seq_integrable hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt
    hη₀ hinit hG₀_lo hG₀_hi hlin).2.2.2.2.1
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  have hpsi_eq : ∫ U, W n U * (δ n U + 2 * (d : ℝ) * Lseq n U) ∂μ_seq = q ^ n * psi n := by
    dsimp only [psi]; rw [bqnPsi_def]; exact (mul_div_cancel₀ _ (pow_pos hq_pos n).ne').symm
  let Φ_rat : (Finset.range n → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun p ↦
      let pn := bqnPrefixState upd f M x₀ G₀ n p.1
      let x1 := qnNextPoint f pn.1 pn.2; let H1 := hessianMatrix f x1
      weightedNorm H1 (toEuclideanCLM (𝕜 := ℝ)
        (H1⁻¹ - (upd (qnScaledEst f M pn.1 pn.2) H1 p.2)⁻¹) (gradient f x1)) /
        newtonDecrement f x1
  have hΦr_meas : Measurable Φ_rat := by
    obtain ⟨hx1, hH1, hGt, _⟩ := bqn_prefix_meas_tuple hupd_meas f M x₀ G₀ n
    exact (measurable_whitenedInv_res hH1 (hupd_meas hGt hH1 measurable_snd)
      ((measurable_gradient_bqn f).comp hx1)).div (measurable_newtonDecrement_comp_bqn hx1)
  obtain ⟨hInt, hle⟩ := bqn_fubini_step hk_lt.le n
    (g := fun U ↦ resW n U / lam (n + 1) U) hΦr_meas zero_le_one
    (fun U ↦ by
      dsimp only [Φ_rat, resW, lam]
      simp only [bqnResW_def, bqnLam_def, bqnHess_def]
      rw [← bqnState_eq_prefix upd f M x₀ G₀ U n, ← bqnState_succ_fst upd f M x₀ G₀ U n,
        ← bqnState_succ_snd upd f M x₀ G₀ U n])
    (fun U hU ↦ by
      dsimp only [resW, lam]; rw [bqnResW_def, bqnLam_def]
      refine ⟨div_nonneg (weightedNorm_nonneg _ _) (newtonDecrement_nonneg f _), ?_⟩
      rcases (newtonDecrement_nonneg f (bqnState upd f M x₀ G₀ U (n + 1)).1).eq_or_lt with
          h0 | hpos
      · rw [← h0, div_zero]; exact zero_le_one
      · exact (div_le_one hpos).mpr (by
          simpa only [bqnResW_def, bqnLam_def] using (hpw hU n).2.2.2.1))
    ((hW_tot_int n).const_mul (W_inv * q * γ)) fun U hU ↦ by
      have hp := hpw hU n; have hp1 := hpw hU (n + 1)
      let st1 := bqnState upd f M x₀ G₀ U (n + 1); let H1 := bqnHess upd f M x₀ G₀ (n + 1) U
      let G_tilde := qnScaledEst f M
        (bqnState upd f M x₀ G₀ U n).1 (bqnState upd f M x₀ G₀ U n).2
      have hH1_eq : H1 = hessianMatrix f st1.1 := bqnHess_def upd f M x₀ G₀ (n + 1) U
      have hH1_pd0 := posDef_hessianMatrix hf hμ (h2f st1.1)
      have hH1_b : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H1 ∧
          H1 ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) :=
        hH1_eq ▸ hessianMatrix_bounds hL hμ (h2f st1.1)
      let S1 := CFC.sqrt H1; let v1 := toEuclideanCLM (𝕜 := ℝ) (S1 * H1⁻¹) (gradient f st1.1)
      have hv1_norm : ‖v1‖ = lam (n + 1) U := by
        dsimp only [v1, S1, lam]; rw [hH1_eq, bqnLam_def]
        exact (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin U hU (n + 1)).1).1
      rw [show ∫ u, Φ_rat ((Finset.range n).restrict U, u) ∂(stdGaussianMatrix d k) =
          (∫ u, ‖toEuclideanCLM (𝕜 := ℝ) (1 - S1 * (upd G_tilde H1 u)⁻¹ * S1) v1‖
            ∂(stdGaussianMatrix d k)) / lam (n + 1) U from by
        rw [← integral_div]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only [Φ_rat, lam, H1, st1, v1, S1, G_tilde]
        simp only [bqnLam_def, bqnHess_def]
        rw [← bqnState_eq_prefix upd f M x₀ G₀ U n, ← bqnState_succ_fst upd f M x₀ G₀ U n,
          ← norm_one_sub_whitenedInv_eq_weightedNorm hH1_pd0]]
      rcases (newtonDecrement_nonneg f st1.1).eq_or_lt with h0 | hpos
      · rw [show lam (n + 1) U = 0 from by dsimp only [lam]; rw [bqnLam_def]; exact h0.symm,
          div_zero]
        rw [bqnLseq_def, bqnLam_def]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hq_pos.le) hγ_nn)
          (mul_nonneg hp.1.1.le (add_nonneg hp.2.1.1
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
              (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)))))
      · have hwh := (hupd_whitened v1 hH1_b.1 hH1_b.2 hp.2.2.1.1).1
        rw [← bqnQ_def d k L μ] at hwh
        change _ ≤ √q * cL2 * bfgsMeasure H1 G_tilde * ‖v1‖ at hwh
        have hdiv : (∫ u, ‖toEuclideanCLM (𝕜 := ℝ) (1 - S1 * (upd G_tilde H1 u)⁻¹ * S1) v1‖
              ∂(stdGaussianMatrix d k)) / lam (n + 1) U ≤ q * γ * bfgsMeasure H1 G_tilde := by
          dsimp only [lam, st1] at hpos hv1_norm ⊢
          simp only [bqnLam_def] at hpos hv1_norm ⊢
          rw [div_le_iff₀ hpos]
          exact hwh.trans_eq (by rw [hsq_cL2, hv1_norm])
        have hW_ne : W (n + 1) U ≠ 0 := hp1.1.1.ne'
        calc _ ≤ q * γ * bfgsMeasure H1 G_tilde := hdiv
          _ = (1 / W (n + 1) U) * (q * γ) * (W (n + 1) U * bfgsMeasure H1 G_tilde) := by
              field_simp [hW_ne]
          _ ≤ W_inv * (q * γ) * (W n U * (δ n U + 2 * (d : ℝ) * Lseq n U)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hp1.1.2.2.1 (mul_nonneg hq_pos.le hγ_nn))
                hp.2.2.1.2.2 (mul_nonneg hp1.1.1.le hp.2.2.1.2.1)
                (mul_nonneg (by linarith) (mul_nonneg hq_pos.le hγ_nn))
          _ = (W_inv * q * γ) * (W n U * (δ n U + 2 * (d : ℝ) * Lseq n U)) := by ring
  refine ⟨hInt, ?_⟩
  rw [integral_const_mul, hpsi_eq] at hle; exact hle.trans_eq (by rw [pow_succ]; ring)

private lemma bqn_final_ratio_step (n : ℕ)
    (hfour : (1 + bfgsRho d η₀ * bfgsL0 d η₀ / 2) * bfgsWInv d η₀ *
      ((whitenedProjL2Coeff d k L μ / √(bqnQ d k L μ)) * bqnPsi upd f L μ M x₀ G₀ n +
        bqnPhi upd f L μ M x₀ G₀ n / 2) ≤ 2 * (d : ℝ) * η₀) :
    ∫ U, bqnLam upd f M x₀ G₀ (n + 2) U / bqnLam upd f M x₀ G₀ (n + 1) U
        ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (bqnQ d k L μ) ^ (n + 1) := by
  have hf := hL.differentiable
  let μ_seq := stdGaussianSeqMeasure d k; let q := bqnQ d k L μ
  let γ := whitenedProjL2Coeff d k L μ / √q; let W_inv := bfgsWInv d η₀
  let ρ := bfgsRho d η₀; let L0 := bfgsL0 d η₀; let W := bqnW upd f M x₀ G₀
  let lam := bqnLam upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  let resW := bqnResW upd f M x₀ G₀; let psi := bqnPsi upd f L μ M x₀ G₀
  let phi := bqnPhi upd f L μ M x₀ G₀
  obtain ⟨_, hq_pos, _, _, _, _, _, _, hρ_pos, hρ_lt1, hL0_pos⟩ :=
    bqn_params_bounds hL hμ hd hk_lt hη₀
  change 0 < q at hq_pos; change 0 < ρ at hρ_pos; change ρ < 1 at hρ_lt1; change 0 < L0 at hL0_pos
  have hWL_int := (bqn_seq_integrable hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀
    hinit hG₀_lo hG₀_hi hlin).2.1
  obtain ⟨_, _, _, hm_lam, hm_L, _, _, _, _⟩ := bqn_seq_meas hupd_meas f M x₀ G₀
  have hP_all : ∀ᵐ U ∂μ_seq, ∀ s, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  obtain ⟨hInt_resW_div, hrat_bound⟩ := bqn_rat_bound hupd_meas hupd_loewner hupd_secant h2f hL hμ
    hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin hupd_whitened n
  have hphi_eq : ∫ U, W (n + 1) U * Lseq (n + 1) U ∂μ_seq = q ^ (n + 1) * phi n := by
    dsimp only [phi]; rw [bqnPhi_def]; exact (mul_div_cancel₀ _ (pow_pos hq_pos (n + 1)).ne').symm
  have hL_int : Integrable (fun U ↦ Lseq (n + 1) U / 2) μ_seq :=
    (integrable_of_ae_bdd_nonneg (L0 * ρ ^ (n + 1)) (hm_L (n + 1)) (hP_all.mono fun _ hU ↦ by
      rw [bqnLseq_def, bqnLam_def]
      exact ⟨mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _),
        by simpa only [bqnLseq_def, bqnLam_def] using (hpw hU (n + 1)).2.1.2.2.2.2⟩)).div_const 2
  have hL_bound : ∫ U, Lseq (n + 1) U / 2 ∂μ_seq ≤ q ^ (n + 1) * (W_inv * (phi n / 2)) := by
    have hpwL : ∀ᵐ U ∂μ_seq, Lseq (n + 1) U / 2 ≤ (W_inv / 2) * (W (n + 1) U * Lseq (n + 1) U) :=
      hP_all.mono fun U hU ↦ by
        have hp1 := hpw hU (n + 1); have hW_ne : W (n + 1) U ≠ 0 := hp1.1.1.ne'
        have hL_nn : 0 ≤ Lseq (n + 1) U := by
          dsimp only [Lseq]; rw [bqnLseq_def, bqnLam_def]
          exact mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
        calc Lseq (n + 1) U / 2
            = (1 / W (n + 1) U) / 2 * (W (n + 1) U * Lseq (n + 1) U) := by field_simp [hW_ne]
          _ ≤ (W_inv / 2) * (W (n + 1) U * Lseq (n + 1) U) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp1.1.2.2.1 zero_le_two)
                (mul_nonneg hp1.1.1.le hL_nn)
    exact ((integral_mono_ae hL_int ((hWL_int (n + 1)).const_mul (W_inv / 2)) hpwL).trans_eq
      (integral_const_mul (W_inv / 2) _)).trans_eq (by rw [hphi_eq]; ring)
  have hmain_pw : ∀ᵐ U ∂μ_seq, lam (n + 2) U / lam (n + 1) U ≤
      (1 + ρ * L0 / 2) * (resW n U / lam (n + 1) U + Lseq (n + 1) U / 2) :=
    hP_all.mono fun U hU ↦ by
      have hp1 := hpw hU (n + 1)
      let st := bqnState upd f M x₀ G₀ U
      rcases (newtonDecrement_nonneg f (st (n + 1)).1).eq_or_lt with h0 | hpos
      · have hlam0 : lam (n + 1) U = 0 := by
          dsimp only [lam]; rw [bqnLam_def]; exact h0.symm
        have hL_nn : 0 ≤ Lseq (n + 1) U := by
          dsimp only [Lseq]; rw [bqnLseq_def, bqnLam_def]
          exact mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
        rw [hlam0, div_zero, div_zero, zero_add]
        exact mul_nonneg (by positivity) (div_nonneg hL_nn zero_le_two)
      · have hH1_pd := posDef_hessianMatrix hf hμ (h2f (st (n + 1)).1)
        have hstep := quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin U hU (n + 1)).1
        have hdec := hstep.2.2
        have hst1 : (st (n + 2)).1 = qnNextPoint f (st (n + 1)).1 (st (n + 1)).2 :=
          bqnState_succ_fst upd f M x₀ G₀ U (n + 1)
        have hr_le : localNorm f (st (n + 1)).1 ((st (n + 2)).1 - (st (n + 1)).1) ≤
            lam (n + 1) U := by
          dsimp only [lam]; rw [bqnLam_def, hst1]; exact hstep.2.1
        rw [← hst1, norm_one_sub_whitenedInv_eq_weightedNorm hH1_pd
          (gradient f (st (n + 1)).1)] at hdec
        have hR_le : bqnRseq upd f M x₀ G₀ (n + 1) U ≤ ρ * L0 := by
          have hpow : ρ ^ (n + 1) ≤ ρ := by
            rw [pow_succ']
            exact mul_le_of_le_one_right hρ_pos.le (pow_le_one₀ hρ_pos.le hρ_lt1.le)
          exact (hp1.2.1.2.2.2.1.trans hp1.2.1.2.2.2.2).trans
            ((mul_le_mul_of_nonneg_left hpow hL0_pos.le).trans_eq (mul_comm _ _))
        have hquad : M * localNorm f (st (n + 1)).1 ((st (n + 2)).1 - (st (n + 1)).1) ^ 2 /
            2 / lam (n + 1) U ≤ Lseq (n + 1) U / 2 := by
          have hr_nn := localNorm_nonneg f (st (n + 1)).1 ((st (n + 2)).1 - (st (n + 1)).1)
          dsimp only [lam, Lseq] at hr_le ⊢
          simp only [bqnLam_def, bqnLseq_def] at hr_le ⊢
          rw [div_le_iff₀ hpos]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hr_nn hr_le 2) hSC.nonneg) zero_le_two).trans_eq (by ring)
        have hdiv : lam (n + 2) U / lam (n + 1) U ≤
            (1 + bqnRseq upd f M x₀ G₀ (n + 1) U / 2) * (resW n U / lam (n + 1) U +
              M * localNorm f (st (n + 1)).1 ((st (n + 2)).1 - (st (n + 1)).1) ^ 2 / 2 /
                lam (n + 1) U) := by
          dsimp only [lam, resW]
          simp only [bqnLam_def, bqnResW_def, bqnHess_def, bqnRseq_def]
          exact (div_le_div_of_nonneg_right hdec hpos.le).trans_eq (by dsimp [st]; ring)
        have hres_nn : 0 ≤ resW n U := by
          dsimp only [resW]; rw [bqnResW_def]; exact weightedNorm_nonneg _ _
        have hpos' : 0 < lam (n + 1) U := by dsimp only [lam]; rw [bqnLam_def]; exact hpos
        exact hdiv.trans (mul_le_mul (by linarith) (add_le_add_right hquad _)
          (add_nonneg (div_nonneg hres_nn hpos'.le)
            (div_nonneg (div_nonneg (mul_nonneg hSC.nonneg (sq_nonneg _)) zero_le_two) hpos'.le))
          (by positivity))
  have hInt_final_lhs : Integrable (fun U ↦ lam (n + 2) U / lam (n + 1) U) μ_seq :=
    integrable_of_ae_bdd_nonneg ((1 + ρ * L0 / 2) * (1 + L0 * ρ ^ (n + 1) / 2))
      ((hm_lam (n + 2)).div (hm_lam (n + 1))) (by
        filter_upwards [hP_all, hmain_pw] with U hU hm
        have hres_le1 : resW n U / lam (n + 1) U ≤ 1 := by
          dsimp only [resW, lam]; rw [bqnResW_def, bqnLam_def]
          rcases (newtonDecrement_nonneg f (bqnState upd f M x₀ G₀ U (n + 1)).1).eq_or_lt with
              h0 | hpos
          · rw [← h0, div_zero]; exact zero_le_one
          · exact (div_le_one hpos).mpr (by
              simpa only [bqnResW_def, bqnLam_def] using (hpw hU n).2.2.2.1)
        have hlam_nn : ∀ s, 0 ≤ lam s U := fun s ↦ by
          dsimp only [lam]; rw [bqnLam_def]; exact newtonDecrement_nonneg f _
        exact ⟨div_nonneg (hlam_nn (n + 2)) (hlam_nn (n + 1)),
          hm.trans (mul_le_mul_of_nonneg_left (add_le_add hres_le1
            (div_le_div_of_nonneg_right (hpw hU (n + 1)).2.1.2.2.2.2 zero_le_two))
            (by positivity))⟩)
  calc ∫ U, lam (n + 2) U / lam (n + 1) U ∂μ_seq
      ≤ ∫ U, (1 + ρ * L0 / 2) * (resW n U / lam (n + 1) U + Lseq (n + 1) U / 2) ∂μ_seq :=
        integral_mono_ae hInt_final_lhs ((hInt_resW_div.add hL_int).const_mul _) hmain_pw
    _ = (1 + ρ * L0 / 2) * ((∫ U, resW n U / lam (n + 1) U ∂μ_seq) +
          ∫ U, Lseq (n + 1) U / 2 ∂μ_seq) := by
        rw [integral_const_mul, integral_add hInt_resW_div hL_int]
    _ ≤ (1 + ρ * L0 / 2) * (q ^ (n + 1) * (W_inv * γ * psi n) +
          q ^ (n + 1) * (W_inv * (phi n / 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hrat_bound hL_bound) (by positivity)
    _ = q ^ (n + 1) * ((1 + ρ * L0 / 2) * W_inv * (γ * psi n + phi n / 2)) := by ring
    _ ≤ q ^ (n + 1) * (2 * (d : ℝ) * η₀) := mul_le_mul_of_nonneg_left hfour (pow_nonneg hq_pos.le _)
    _ = 2 * (d : ℝ) * η₀ * q ^ (n + 1) := by ring

end BqnWhitened

private lemma integral_div_newtonDecrement_bqn_le_of_coverage {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_meas : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V →
      Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (hupd_loewner : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
      A.PosDef → G.PosDef → 1 ≤ η → A ≤ G → G ≤ η • A → IsUnit (Vᵀ * V) →
      A ≤ upd G A V ∧ upd G A V ≤ η • A)
    (hupd_secant : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
      A.PosDef → G.PosDef → IsUnit (Vᵀ * V) → upd G A V * V = A * V)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 2 ≤ d) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hupd_sigma1 : ∀ {G A : Matrix (Fin d) (Fin d) ℝ},
      μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A → A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) →
      A ≤ G → ∫ V, bfgsMeasure A (upd G A V) ∂(stdGaussianMatrix d k) ≤
        (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * bfgsMeasure A G)
    (hupd_sigma2 : ∀ {G A : Matrix (Fin d) (Fin d) ℝ},
      μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A → A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) →
      A ≤ G → ∫ V, bfgsMeasure A (upd G A V) ^ 2 ∂(stdGaussianMatrix d k) ≤
        whitenedProjL2Coeff d k L μ ^ 2 * bfgsMeasure A G ^ 2)
    (hupd_whitened : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} (v : EuclideanSpace ℝ (Fin d)),
      μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A → A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) →
      A ≤ G →
      let S_A := CFC.sqrt A
      let W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
        fun V ↦ S_A * (upd G A V)⁻¹ * S_A
      (∫ V, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W V) v‖ ∂(stdGaussianMatrix d k) ≤
        √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * whitenedProjL2Coeff d k L μ *
          bfgsMeasure A G * ‖v‖) ∧
      (∫ V, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W V) v‖ ^ 2 ∂(stdGaussianMatrix d k) ≤
        (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2))
    (hlin : ∀ U : ℕ → Matrix (Fin d) (Fin k) ℝ, (∀ s, IsUnit ((U s)ᵀ * U s)) →
      ∀ s : ℕ, hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ≤ (bqnState upd f M x₀ G₀ U s).2 ∧
        (bqnState upd f M x₀ G₀ U s).2 ≤
          (3 * η₀ / 2) • hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ∧
        newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 ≤
          (1 - 1 / (2 * η₀)) ^ s * newtonDecrement f x₀)
    (hcov :
      let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
      let γ := whitenedProjL2Coeff d k L μ / √q
      let W_inv := bfgsWInv d η₀
      let ρ := bfgsRho d η₀
      let L0 := bfgsL0 d η₀
      let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
      bfgsBound0 d q γ W_inv ρ L0 η₀ ∨
        bfgsBound1 d q γ W_inv ρ L0 η₀ ∨
        bfgsBound2 d q γ W_inv ρ L0 U_bar η₀)
    (t : ℕ) :
    ∫ U, newtonDecrement f (bqnState upd f M x₀ G₀ U (t + 1)).1 /
          newtonDecrement f (bqnState upd f M x₀ G₀ U t).1
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ^ t := by
  rcases t with _ | n
  · obtain ⟨_, _, _, hm_lam, _, _, _, _, _⟩ := bqn_seq_meas hupd_meas f M x₀ G₀
    have hle1_ae : ∀ᵐ U ∂(stdGaussianSeqMeasure d k),
        0 ≤ bqnLam upd f M x₀ G₀ 1 U / bqnLam upd f M x₀ G₀ 0 U ∧
          bqnLam upd f M x₀ G₀ 1 U / bqnLam upd f M x₀ G₀ 0 U ≤ 1 :=
      (ae_forall_stdGaussianSeq hk_lt.le).mono fun U hU ↦ by
        simp only [bqnLam_def]
        refine ⟨div_nonneg (newtonDecrement_nonneg f _) (newtonDecrement_nonneg f _), ?_⟩
        rcases (newtonDecrement_nonneg f (bqnState upd f M x₀ G₀ U 0).1).eq_or_lt with h0 | hpos
        · rw [← h0, div_zero]; exact zero_le_one
        · rw [div_le_one hpos]
          have h1 := (hlin U hU 1).2.2; rw [pow_one] at h1; rw [bqnState_zero]
          exact h1.trans (mul_le_of_le_one_left (newtonDecrement_nonneg f x₀)
            (sub_le_self _ (by positivity)))
    rw [show (fun U ↦ newtonDecrement f (bqnState upd f M x₀ G₀ U (0 + 1)).1 /
          newtonDecrement f (bqnState upd f M x₀ G₀ U 0).1) =
        fun U ↦ bqnLam upd f M x₀ G₀ 1 U / bqnLam upd f M x₀ G₀ 0 U from
      funext fun U ↦ by simp only [bqnLam_def]]
    refine (integral_mono_ae
      (integrable_of_ae_bdd_nonneg 1 ((hm_lam 1).div (hm_lam 0)) hle1_ae)
      (integrable_const (1 : ℝ)) (hle1_ae.mono fun _ h ↦ h.2)).trans ?_
    simp only [integral_const, probReal_univ, one_smul, pow_zero, mul_one]
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; nlinarith
  · have hd_pos : 0 < d := by omega
    obtain ⟨_, hq_pos, _, _, _, hγ_nn, _, hW_ge1, hρ_pos, hρ_lt1, hL0_pos⟩ :=
      bqn_params_bounds hL hμ hd hk_lt hη₀
    obtain ⟨hphi_nn, hV_nn, hU_nn, hpsi0, hphi_geo, hphi0, hV0, hU0, hU_geo⟩ :=
      bqn_seq_base_bounds hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit
        hG₀_lo hG₀_hi hlin hupd_sigma1 hupd_sigma2
    obtain ⟨hpsi_succ, hV_succ⟩ := bqn_psi_V_succ hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC
      hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin hupd_sigma1 hupd_sigma2
    have hcov' :
        let q := bqnQ d k L μ
        let γ := whitenedProjL2Coeff d k L μ / √q
        let W_inv := bfgsWInv d η₀
        let ρ := bfgsRho d η₀
        let L0 := bfgsL0 d η₀
        let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
        bfgsBound0 d q γ W_inv ρ L0 η₀ ∨
          bfgsBound1 d q γ W_inv ρ L0 η₀ ∨
          bfgsBound2 d q γ W_inv ρ L0 U_bar η₀ := by
      simpa only [← bqnQ_def] using hcov
    have hfour := bfgs_fourVar_ratio_le hd_pos hq_pos hγ_nn hW_ge1 hρ_pos hρ_lt1 hL0_pos.le
      (by positivity) hη₀ hphi_nn hV_nn hU_nn hpsi0 hphi0 hV0 hU0 hpsi_succ hV_succ
      (bqn_phi_succ1 hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo
        hG₀_hi hlin hupd_whitened)
      (bqn_phi_succ2 hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo
        hG₀_hi hlin hV_nn)
      hphi_geo
      (bqn_U_succ hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo
        hG₀_hi hlin hV_nn)
      (bqn_U_bar_le hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo
        hG₀_hi hlin hupd_whitened hU_nn hU0)
      hU_geo hcov' n
    simpa only [bqnLam_def, bqnQ_def] using
      bqn_final_ratio_step hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit
        hG₀_lo hG₀_hi hlin hupd_whitened n hfour

end GenericFourVar

/-! ### 3. Public Theorem 5.5 Bounds for Randomized Block BFGS and Block DFP -/

/-- Theorem 5.5 expected one-step Newton decrement
ratio decay for randomized block BFGS (`2 ≤ d`, `k < d`), parameterized by the
three-regime coverage disjunction `bfgsBound0 ∨ bfgsBound1 ∨ bfgsBound2`. -/
theorem integral_div_newtonDecrement_randBlockBFGSIter_le_of_coverage {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 2 ≤ d) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hcov :
      let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
      let γ := whitenedProjL2Coeff d k L μ / √q
      let W_inv := bfgsWInv d η₀
      let ρ := bfgsRho d η₀
      let L0 := bfgsL0 d η₀
      let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
      bfgsBound0 d q γ W_inv ρ L0 η₀ ∨
        bfgsBound1 d q γ W_inv ρ L0 η₀ ∨
        bfgsBound2 d q γ W_inv ρ L0 U_bar η₀)
    (t : ℕ) :
    ∫ U, newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U (t + 1)) /
          newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t)
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ^ t := by
  have hμL : μ ≤ L := (one_le_condNumber (by omega) hL hμ).1
  simp only [randBlockBFGSIter_def, ← bqnState_eq_randBlockBFGSState]
  exact integral_div_newtonDecrement_bqn_le_of_coverage
    (fun hG hA hV ↦ measurable_blockBFGSUpdate hG hA hV)
    (fun hA hG hη hAG hGη hV ↦ blockBFGSUpdate_le_smul hA hG hη hAG hGη hV)
    (fun hA hG hV ↦ blockBFGSUpdate_mul_eq_of_posDef hG hA hV)
    h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi
    (fun hμA hAL hAG ↦ integral_bfgsMeasure_blockBFGSUpdate_le hμ.pos hμA hAL hAG hk_lt.le)
    (fun hμA hAL hAG ↦ integral_bfgsMeasure_blockBFGSUpdate_sq_le hμ.pos hμL hμA hAL hAG hk_lt.le)
    (fun v hμA hAL hAG ↦ by
      have h := integral_one_sub_whitenedInverse_mulVec_norm_blockBFGSUpdate_le hμ.pos hμL
        hμA hAL hAG hk_lt.le v
      exact ⟨h.2.2.1, h.2.2.2⟩)
    (fun U hU s ↦ by
      simpa only [randBlockBFGSIter_def, randBlockBFGSEst_def, bqnState_eq_randBlockBFGSState] using
        randBlockBFGS_linear_convergence hL.differentiable h2f hμ hSC hη₀
          (init_bfgs_implies_linear hd hη₀ hinit) hG₀_lo hG₀_hi hU s)
    hcov t

/-- Theorem 5.5 expected one-step Newton decrement
ratio decay for randomized block DFP (`2 ≤ d`, `k < d`), parameterized by the
three-regime coverage disjunction `bfgsBound0 ∨ bfgsBound1 ∨ bfgsBound2`. -/
theorem integral_div_newtonDecrement_randBlockDFPIter_le_of_coverage {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 2 ≤ d) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hcov :
      let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
      let γ := whitenedProjL2Coeff d k L μ / √q
      let W_inv := bfgsWInv d η₀
      let ρ := bfgsRho d η₀
      let L0 := bfgsL0 d η₀
      let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
      bfgsBound0 d q γ W_inv ρ L0 η₀ ∨
        bfgsBound1 d q γ W_inv ρ L0 η₀ ∨
        bfgsBound2 d q γ W_inv ρ L0 U_bar η₀)
    (t : ℕ) :
    ∫ U, newtonDecrement f (randBlockDFPIter f M x₀ G₀ U (t + 1)) /
          newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t)
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ^ t := by
  have hμL : μ ≤ L := (one_le_condNumber (by omega) hL hμ).1
  simp only [randBlockDFPIter_def, ← bqnState_eq_randBlockDFPState]
  exact integral_div_newtonDecrement_bqn_le_of_coverage
    (fun hG hA hV ↦ measurable_blockDFPUpdate hG hA hV)
    (fun hA _ hη hAG hGη hV ↦ blockDFPUpdate_le_smul hA hη hAG hGη hV)
    (fun hA _ hV ↦ blockDFPUpdate_mul_eq_of_posDef _ hA hV)
    h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi
    (fun hμA hAL hAG ↦ integral_bfgsMeasure_blockDFPUpdate_le hμ.pos hμA hAL hAG hk_lt.le)
    (fun hμA hAL hAG ↦ integral_bfgsMeasure_blockDFPUpdate_sq_le hμ.pos hμL hμA hAL hAG hk_lt.le)
    (fun v hμA hAL hAG ↦ by
      have h := integral_one_sub_whitenedInverse_mulVec_norm_blockDFPUpdate_le hμ.pos hμL
        hμA hAL hAG hk_lt.le v
      exact ⟨h.2.2.1, h.2.2.2⟩)
    (fun U hU s ↦ by
      simpa only [randBlockDFPIter_def, randBlockDFPEst_def, bqnState_eq_randBlockDFPState] using
        randBlockDFP_linear_convergence hL.differentiable h2f hμ hSC hη₀
          (init_bfgs_implies_linear hd hη₀ hinit) hG₀_lo hG₀_hi hU s)
    hcov t

end Papers.arxiv_2303_16188
