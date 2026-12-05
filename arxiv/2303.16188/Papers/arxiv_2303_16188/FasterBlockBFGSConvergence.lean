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

public import Papers.arxiv_2303_16188.FasterBlockBFGSUpdate

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2303_16188.BlockBFGSConvergence
import Papers.arxiv_2303_16188.BlockBFGSInvariant
import Papers.arxiv_2303_16188.SRkNewtonRecovery

/-!
# Local Superlinear and Full-Rank Quadratic Convergence of Faster Randomized Block BFGS

This module formalizes Theorem 5.8 (`\label{thm:fasterBFGS}`,
Appendix F), Remark 5.9 (identity-multiple initialization `G₀ = L • 1`, `L₀ = (1 / √L) • 1`),
and Remark 5.10 (full-rank $k = d$ global quadratic convergence for Algorithms 2 and 3)
of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*, `arXiv:2303.16188v7`,
under standard Lean axioms, together with an explicit non-degenerate joint-hypothesis witness.

## Main declarations

- `Papers.arxiv_2303_16188.integrable_div_newtonDecrement_fasterRandBlockBFGSIter`:
  Bochner integrability of $U \mapsto \lambda(x_{t+1}) / \lambda(x_t)$ under
  `stdGaussianSeqMeasure d k` for all $k \le d$.
- `Papers.arxiv_2303_16188.integral_div_newtonDecrement_fasterRandBlockBFGSIter_le`:
  Theorem 5.8, establishing
  $\mathbb{E}[\lambda(x_{t+1}) / \lambda(x_t)] \le 2 d \eta_0 (1 - k / d)^t$ for all $k < d$,
  $0 < \mu \le L$, $M \ge 0$, $1 \le \eta_0$, and $t \in \mathbb{N}$ without condition-number
  degradation.
- `Papers.arxiv_2303_16188.ae_randBlockBFGSIter_self_newtonDecrement_le_sq`,
  `Papers.arxiv_2303_16188.ae_randBlockDFPIter_self_newtonDecrement_le_sq`,
  `Papers.arxiv_2303_16188.ae_fasterRandBlockBFGSIter_self_newtonDecrement_le_sq`:
  Remark 5.10 global quadratic convergence $\lambda(x_{t+1}) \le M \lambda(x_t)^2$ almost surely
  for all $t \ge 1$ when $k = d$ for randomized block BFGS, block DFP, and faster block BFGS.
- `Papers.arxiv_2303_16188.initial_identity_loewner_condNumber`:
  Remark 5.9 initialization `G₀ = L • 1`, `L₀ = (1 / √L) • 1` with `η₀ = condNumber L μ`.
- `Papers.arxiv_2303_16188.nonvacuous_joint_hypotheses_witness`:
  Unconditional non-degenerate joint witness (`d = 2`, `k = 1`, `0 < λ(x₀)`, `M = 1`)
  satisfying all standing hypotheses of Theorems 4.3, 5.5, and 5.8.

## Source correspondence

- Section 5 (`symmetric-rank-k-preprint.tex`, lines 1263–1288) and Appendix F
  (`symmetric-rank-k-preprint.tex`, lines 1964–1984):
  - Theorem 5.8:
    `integral_div_newtonDecrement_fasterRandBlockBFGSIter_le`.
  - Remark 5.9 (`G₀ = L I_d`, `L₀ = L^{-1/2} I_d`): `initial_identity_loewner_condNumber`.
  - Remark 5.10 ($k = d$ global quadratic convergence):
    `ae_randBlockBFGSIter_self_newtonDecrement_le_sq`,
    `ae_randBlockDFPIter_self_newtonDecrement_le_sq`,
    `ae_fasterRandBlockBFGSIter_self_newtonDecrement_le_sq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Private Helpers for Integrability, Pathwise Contraction, and Prefix Fubini -/

private lemma posDef_of_le_fast {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)

private lemma scaled_factor_transpose_mul_fast {d : ℕ} {c : ℝ} (hc : 0 < c)
    {G Lmat : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (hLL : Lmatᵀ * Lmat = G⁻¹) :
    ((1 / √c) • Lmat)ᵀ * ((1 / √c) • Lmat) = (c • G)⁻¹ := by
  have hdetG : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hdetcG : IsUnit (c • G).det := isUnit_iff_ne_zero.mpr (hG.smul hc).det_pos.ne'
  have hmul : (c • G) * ((1 / c) • G⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one_div_cancel hc.ne', one_smul,
      Matrix.mul_nonsing_inv G hdetG]
  have hinv : (c • G)⁻¹ = (1 / c) • G⁻¹ := by
    calc (c • G)⁻¹ = (c • G)⁻¹ * ((c • G) * ((1 / c) • G⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = ((c • G)⁻¹ * (c • G)) * ((1 / c) • G⁻¹) := by rw [Matrix.mul_assoc]
      _ = (1 / c) • G⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdetcG, Matrix.one_mul]
  rw [transpose_smul, smul_mul_smul_comm, hLL, hinv]
  congr 1
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc.le]

private lemma extend_prefix_ok_fast {α : Type*} {P : α → Prop} {t : ℕ}
    (w : Finset.range t → α) (u : α) (hw : ∀ i, P (w i)) (hu : P u) :
    ∃ U : ℕ → α, (Finset.range t).restrict U = w ∧ U t = u ∧ ∀ s : ℕ, P (U s) := by
  refine ⟨fun s ↦ if hs : s < t then w ⟨s, Finset.mem_range.mpr hs⟩ else u, ?_, ?_, ?_⟩
  · ext ⟨s, hs⟩
    have hlt : s < t := Finset.mem_range.mp hs
    change (if hs' : s < t then w ⟨s, Finset.mem_range.mpr hs'⟩ else u) = w ⟨s, hs⟩
    split_ifs; rfl
  · simp
  · intro s; dsimp only; split_ifs
    · exact hw _
    · exact hu

private lemma faster_state_const_of_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U₁ U₂ : ℕ → Matrix (Fin d) (Fin 0) ℝ) (t : ℕ) :
    fasterRandBlockBFGSState f M x₀ G₀ L₀ U₁ t =
      fasterRandBlockBFGSState f M x₀ G₀ L₀ U₂ t := by
  induction t with
  | zero => rw [fasterRandBlockBFGSState_zero, fasterRandBlockBFGSState_zero]
  | succ t ih =>
    rw [fasterRandBlockBFGSState_succ, fasterRandBlockBFGSState_succ]
    dsimp only
    rw [ih, blockBFGSUpdate_zero_cols, blockBFGSUpdate_zero_cols,
      updateL_zero_cols, updateL_zero_cols]

private lemma faster_init_implies_bfgsL0 {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 4) * (((d : ℝ) - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2))) :
    M * newtonDecrement f x₀ ≤ bfgsL0 d η₀ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη₀_pos : 0 < η₀ := by linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfrac : ((d : ℝ) - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2) ≤ 1 / (η₀ * (d : ℝ)) := by
    rw [show 1 / (η₀ * (d : ℝ)) = (d : ℝ) / (η₀ * (d : ℝ) ^ 2) by
      field_simp [hd_pos.ne', hη₀_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hbound : (Real.log 2 / 4) * (((d : ℝ) - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2)) ≤ bfgsL0 d η₀ := by
    rw [bfgsL0_def]
    refine (mul_le_mul_of_nonneg_left hfrac (by
      exact div_nonneg (Real.log_nonneg one_le_two) (by norm_num))).trans_eq ?_
    ring
  exact hinit.trans hbound

private lemma faster_pathwise_rho_bound {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ bfgsL0 d η₀)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹)
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ} (hU : ∀ s, IsUnit ((U s)ᵀ * U s)) :
    ∀ t : ℕ, M * newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ≤
      (M * newtonDecrement f x₀) * bfgsRho d η₀ ^ t := by
  let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U
  let G := fasterRandBlockBFGSEst f M x₀ G₀ L₀ U
  let aseq := fasterEtaSeq f M η₀ x₀ G₀ L₀ U
  let Lseq : ℕ → ℝ := fun j ↦ M * newtonDecrement f (x j)
  let Rseq : ℕ → ℝ := fun j ↦ M * localNorm f (x j) (x (j + 1) - x j)
  let bseq : ℕ → ℝ := fun j ↦
    let lam := newtonDecrement f (x j)
    let r := localNorm f (x j) (x (j + 1) - x j)
    M * (if lam = 0 then 0 else r ^ 2 / lam - lam / aseq j ^ 2)
  have hinit_lin : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀) := by
    refine init_bfgs_implies_linear hd hη₀ ?_
    exact hinit.trans_eq (by rw [bfgsL0_def]; ring)
  have hinv := fasterRandBlockBFGS_invariants hf h2f hμ hSC hη₀ hG₀_lo hG₀_hi hL₀ hU
  have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
    hG₀_lo hG₀_hi hL₀ hU
  have hL_nn : ∀ t, 0 ≤ Lseq t := fun t ↦ mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hR_nn : ∀ t, 0 ≤ Rseq t := fun t ↦ mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
  have ha_lo : ∀ t, η₀ ≤ aseq t := fun t ↦ by
    induction t with
    | zero => rw [show aseq 0 = η₀ from fasterEtaSeq_zero _ _ _ _ _ _ _]
    | succ t ih =>
      have h0 : 0 ≤ Rseq t := hR_nn t
      have hsq : 1 ≤ (1 + Rseq t) ^ 2 := by nlinarith
      dsimp only [aseq]
      rw [fasterEtaSeq_succ]
      change η₀ ≤ (1 + Rseq t) ^ 2 * aseq t
      exact ih.trans (le_mul_of_one_le_left (by linarith) hsq)
  have ha_hi : ∀ t, aseq t ≤ η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j) := fun t ↦ by
    induction t with
    | zero =>
      rw [show aseq 0 = η₀ from fasterEtaSeq_zero _ _ _ _ _ _ _]
      simp
    | succ t ih =>
      have h1e : 1 + Rseq t ≤ Real.exp (Rseq t) := by linarith [Real.add_one_le_exp (Rseq t)]
      have hsq : (1 + Rseq t) ^ 2 ≤ Real.exp (2 * Rseq t) :=
        (pow_le_pow_left₀ (by linarith [hR_nn t]) h1e 2).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      dsimp only [aseq]
      rw [fasterEtaSeq_succ]
      change (1 + Rseq t) ^ 2 * aseq t ≤ _
      calc (1 + Rseq t) ^ 2 * aseq t
          ≤ Real.exp (2 * Rseq t) * (η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j)) :=
            mul_le_mul hsq ih (by linarith [ha_lo t]) (Real.exp_nonneg _)
        _ = η₀ * Real.exp (2 * ∑ j ∈ Finset.range (t + 1), Rseq j) := by
            rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring
  have hL0 : Lseq 0 ≤ bfgsL0 d η₀ := by
    simpa only [Lseq, x, fasterRandBlockBFGSIter_zero] using hinit
  have hL_geo : ∀ t, Lseq t ≤ Lseq 0 * (1 - 1 / (2 * η₀)) ^ t := fun t ↦
    (mul_le_mul_of_nonneg_left (hlin t).2.2 hSC.nonneg).trans_eq
      (by dsimp [Lseq, x]; rw [fasterRandBlockBFGSIter_zero]; ring)
  have hstep_all : ∀ t, Rseq t ≤ Lseq t ∧ 0 ≤ bseq t ∧
      Rseq t ≤ Lseq t / aseq t + √(Lseq t * bseq t) ∧
      Lseq (t + 1) ≤ (1 + Rseq t / 2) *
        ((1 - 1 / aseq t) * Lseq t - (aseq t / (2 * (aseq t + 1))) * bseq t + Rseq t ^ 2 / 2) ∧
      Lseq (t + 1) ≤ (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) * Lseq t := fun t ↦ by
    obtain ⟨_, hlo, hhi, _, _, _⟩ := hinv t
    have ha_t : 1 ≤ aseq t := hη₀.trans (ha_lo t)
    have href := quasiNewton_step_refined_bounds hf h2f hμ hSC ha_t hlo hhi
    have hx1 : x (t + 1) = qnNextPoint f (x t) (G t) := fasterRandBlockBFGSIter_succ _ _ _ _ _ _ t
    have hRL : Rseq t ≤ Lseq t := by
      dsimp only [Rseq, Lseq]
      rw [hx1]
      exact mul_le_mul_of_nonneg_left href.1.2 hSC.nonneg
    have hsqrt := sqrt_eta_diff_le ha_t (localNorm_nonneg f _ _) href.1.1 href.1.2
    have hb_nn : 0 ≤ bseq t := by
      dsimp only [bseq]
      rw [hx1]
      exact mul_nonneg hSC.nonneg hsqrt.1
    have hR_ub : Rseq t ≤ Lseq t / aseq t + √(Lseq t * bseq t) := by
      let lam := newtonDecrement f (x t)
      let r := localNorm f (x t) (qnNextPoint f (x t) (G t) - x t)
      let B0 := if lam = 0 then 0 else r ^ 2 / lam - lam / aseq t ^ 2
      have h1 := mul_le_mul_of_nonneg_left hsqrt.2.1 hSC.nonneg
      have hmul_sq : M * √(lam * B0) = √(Lseq t * bseq t) :=
        calc M * √(lam * B0) = √(M ^ 2) * √(lam * B0) := by rw [Real.sqrt_sq hSC.nonneg]
          _ = √(M ^ 2 * (lam * B0)) := (Real.sqrt_mul (sq_nonneg M) (lam * B0)).symm
          _ = √(Lseq t * bseq t) := by
              congr 1; dsimp [Lseq, bseq, lam, B0, r]; rw [hx1]; ring
      dsimp only [Rseq]
      rw [hx1]
      change M * r ≤ M * (lam / aseq t + √(lam * B0)) at h1
      rw [mul_add, hmul_sq,
        show M * (lam / aseq t) = Lseq t / aseq t by dsimp [Lseq, lam]; ring] at h1
      exact h1
    have hL_step1 : Lseq (t + 1) ≤ (1 + Rseq t / 2) *
        ((1 - 1 / aseq t) * Lseq t - (aseq t / (2 * (aseq t + 1))) * bseq t + Rseq t ^ 2 / 2) := by
      have hmul := mul_le_mul_of_nonneg_left (href.2.trans (mul_le_mul_of_nonneg_left
        (add_le_add hsqrt.2.2 le_rfl)
        (add_nonneg zero_le_one
          (div_nonneg (mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)) zero_le_two))))
        hSC.nonneg
      dsimp only [Lseq, Rseq, bseq]
      rw [hx1]
      exact hmul.trans_eq (by ring)
    have hL_step2 : Lseq (t + 1) ≤ (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) * Lseq t := by
      have hM2 : M * newtonDecrement f (x t) ≤ 2 := by
        have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
          (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
          (sub_le_self _ (by positivity))
        have hlt : Lseq t ≤ bfgsL0 d η₀ :=
          (hL_geo t).trans ((mul_le_mul_of_nonneg_left hpow (hL_nn 0)).trans (by linarith))
        have h2 : Real.log 2 / (8 * η₀) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [log_two_lt_upper]
        exact hlt.trans ((bfgsL0_le hd hη₀).trans h2)
      have hq := quasiNewton_step_newtonDecrement_le hf h2f hSC
        (posDef_of_le_fast (posDef_hessianMatrix hf hμ (h2f (x t))) hlo) ha_t hlo hhi hM2
      have hmul := mul_le_mul_of_nonneg_left hq hSC.nonneg
      rw [← qnNextPoint_def, ← hx1] at hmul
      exact hmul.trans_eq (by
        have ha_ne : aseq t ≠ 0 := by linarith
        dsimp [Lseq]; field_simp [ha_ne]; ring)
    exact ⟨hRL, hb_nn, hR_ub, hL_step1, hL_step2⟩
  have hmain := bfgs_pathwise_W_rho_bound hd hη₀ hL_nn hR_nn (fun t ↦ (hstep_all t).2.1)
    (fun t ↦ (hstep_all t).1) hL0 ha_lo ha_hi hL_geo (fun t ↦ (hstep_all t).2.2.1)
    (fun t ↦ (hstep_all t).2.2.2.1) (fun t ↦ (hstep_all t).2.2.2.2)
  intro t
  simpa only [Lseq, x, fasterRandBlockBFGSIter_zero] using (hmain 0 t).2.2

private lemma faster_delta_fubini_step {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit_lin : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) (t : ℕ) :
    let μ_seq := stdGaussianSeqMeasure d k
    let x := fun s U ↦ fasterRandBlockBFGSIter f M x₀ G₀ L₀ U s
    let G := fun s U ↦ fasterRandBlockBFGSEst f M x₀ G₀ L₀ U s
    let δ := fun s U ↦ bfgsMeasure (hessianMatrix f (x s U)) (G s U)
    let lam := fun s U ↦ newtonDecrement f (x s U)
    Integrable (δ t) μ_seq ∧
      Integrable (δ (t + 1)) μ_seq ∧
      ∫ U, δ (t + 1) U ∂μ_seq ≤
        (1 - (k : ℝ) / (d : ℝ)) *
          ∫ U, (1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U) ∂μ_seq := by
  intro μ_seq x G δ lam
  have hM_nn : 0 ≤ M := hSC.nonneg
  let ν := stdGaussianMatrix d k
  let Bδ : ℝ := (d : ℝ) * (3 * η₀ / 2 - 1)
  have hBδ_nn : 0 ≤ Bδ := mul_nonneg (Nat.cast_nonneg d) (by linarith)
  have hae_U : ∀ᵐ U ∂μ_seq, ∀ s : ℕ, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hm_δ : ∀ s, Measurable (δ s) := fun s ↦
    measurable_bfgsMeasure_comp
      ((measurable_hessianMatrix_bqn f).comp (measurable_fasterRandBlockBFGSIter f M x₀ G₀ L₀ s))
      (measurable_fasterRandBlockBFGSEst f M x₀ G₀ L₀ s)
  have hm_lam : ∀ s, Measurable (lam s) := fun s ↦
    measurable_newtonDecrement_comp_bqn (measurable_fasterRandBlockBFGSIter f M x₀ G₀ L₀ s)
  have hδ_int : ∀ s, Integrable (δ s) μ_seq := fun s ↦ by
    refine (integrable_const Bδ).mono' (hm_δ s).aestronglyMeasurable ?_
    filter_upwards [hae_U] with U hU
    have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
      hG₀_lo hG₀_hi hL₀ hU s
    have hH_pd := posDef_hessianMatrix hf hμ (h2f (x s U))
    rw [Real.norm_of_nonneg (bfgsMeasure_nonneg hH_pd hlin.1)]
    exact bfgsMeasure_le_card_mul_sub_one hH_pd hlin.2.1
  let Φ : (Finset.range t → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun p ↦
      let pt := fasterRandBlockBFGSPrefixState f M x₀ G₀ L₀ t p.1
      let x1 := qnNextPoint f pt.1 pt.2.1
      let H1 := hessianMatrix f x1
      let r := localNorm f pt.1 (x1 - pt.1)
      let G_tilde := (1 + M * r) • pt.2.1
      let L_tilde := (1 / √(1 + M * r)) • pt.2.2
      bfgsMeasure H1 (blockBFGSUpdate G_tilde H1 (L_tildeᵀ * p.2))
  have hΦ_meas : Measurable Φ := by
    have hpt : Measurable (fun p : (Finset.range t → Matrix (Fin d) (Fin k) ℝ) ×
        Matrix (Fin d) (Fin k) ℝ ↦ fasterRandBlockBFGSPrefixState f M x₀ G₀ L₀ t p.1) :=
      (measurable_fasterRandBlockBFGSPrefixState (k := k) f M x₀ G₀ L₀ t).comp measurable_fst
    have hx1 := measurable_qnNextPoint_bqn (f := f) hpt.fst hpt.snd.fst
    have hH1 := (measurable_hessianMatrix_bqn f).comp hx1
    have hr := measurable_localNorm_comp_bqn (f := f) hpt.fst (hx1.sub hpt.fst)
    have hfac := (measurable_const (a := (1 : ℝ))).add ((measurable_const (a := M)).mul hr)
    have hGt := continuous_smul.measurable.comp (hfac.prodMk hpt.snd.fst)
    have hLt := continuous_smul.measurable.comp
      (((measurable_const (a := (1 : ℝ))).div (Real.continuous_sqrt.measurable.comp hfac)).prodMk
        hpt.snd.snd)
    have hV := TauCeti.measurable_matrix_mul.comp
      ((continuous_id.matrix_transpose.measurable.comp hLt).prodMk measurable_snd)
    exact measurable_bfgsMeasure_comp hH1 (measurable_blockBFGSUpdate hGt hH1 hV)
  have hΦ_eval : ∀ U, Φ ((Finset.range t).restrict U, U t) = δ (t + 1) U := fun U ↦ by
    dsimp only [Φ, δ, G, x]
    rw [← fasterRandBlockBFGSState_eq_prefix, fasterRandBlockBFGSIter_succ,
      fasterRandBlockBFGSEst_succ, fasterRandBlockBFGSIter_def,
      fasterRandBlockBFGSEst_def, fasterRandBlockBFGSFactor_def]
  have hΦ_bdd : ∀ w u, (∀ i, IsUnit ((w i)ᵀ * w i)) → IsUnit (uᵀ * u) →
      0 ≤ Φ (w, u) ∧ Φ (w, u) ≤ Bδ := fun w u hw hu ↦ by
    obtain ⟨U, hres, hUt, hU⟩ :=
      extend_prefix_ok_fast (P := fun V : Matrix (Fin d) (Fin k) ℝ ↦ IsUnit (Vᵀ * V)) w u hw hu
    rw [← hres, ← hUt, hΦ_eval U]
    have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
      hG₀_lo hG₀_hi hL₀ hU (t + 1)
    have hH_pd := posDef_hessianMatrix hf hμ (h2f (x (t + 1) U))
    exact ⟨bfgsMeasure_nonneg hH_pd hlin.1, bfgsMeasure_le_card_mul_sub_one hH_pd hlin.2.1⟩
  obtain ⟨hInt_lhs, hInt_rhs, hEq⟩ := integral_restrict_eval_infinitePi_ae
    ν t hΦ_meas (ae_isUnit_transpose_mul_stdGaussianMatrix hk_lt.le) hBδ_nn hΦ_bdd
  rw [← stdGaussianSeqMeasure_def] at hInt_lhs hInt_rhs hEq
  have hInt_δ1 : Integrable (δ (t + 1)) μ_seq := hInt_lhs.congr (ae_of_all _ hΦ_eval)
  have hq_nn : 0 ≤ 1 - (k : ℝ) / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [sub_nonneg, div_le_one hd_pos]
    exact Nat.cast_le.mpr hk_lt.le
  let B_rhs : ℝ :=
    (1 + M * newtonDecrement f x₀) ^ 2 * (Bδ + 2 * (d : ℝ) * M * newtonDecrement f x₀)
  have hRHS_int : Integrable (fun U ↦
      (1 - (k : ℝ) / (d : ℝ)) * ((1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U)))
      μ_seq := by
    have hmeas_rhs : Measurable (fun U ↦
        (1 - (k : ℝ) / (d : ℝ)) *
          ((1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U))) :=
      measurable_const.mul
        (((measurable_const.add (measurable_const.mul (hm_lam t))).pow_const 2).mul
          ((hm_δ t).add (measurable_const.mul (hm_lam t))))
    refine (integrable_const ((1 - (k : ℝ) / (d : ℝ)) * B_rhs)).mono'
      hmeas_rhs.aestronglyMeasurable ?_
    filter_upwards [hae_U] with U hU
    have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
      hG₀_lo hG₀_hi hL₀ hU t
    have hH_pd := posDef_hessianMatrix hf hμ (h2f (x t U))
    have hδ_nn := bfgsMeasure_nonneg hH_pd hlin.1
    have hδ_le := bfgsMeasure_le_card_mul_sub_one hH_pd hlin.2.1
    have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
      (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
      (sub_le_self _ (by positivity))
    have hlam_nn : 0 ≤ lam t U := newtonDecrement_nonneg f _
    have hlam_le : lam t U ≤ newtonDecrement f x₀ :=
      hlin.2.2.trans (mul_le_of_le_one_left (newtonDecrement_nonneg f x₀) hpow)
    have hsq_le : (1 + M * lam t U) ^ 2 ≤ (1 + M * newtonDecrement f x₀) ^ 2 :=
      pow_le_pow_left₀ (by linarith [mul_nonneg hM_nn hlam_nn])
        (by linarith [mul_le_mul_of_nonneg_left hlam_le hM_nn]) 2
    have hlin_le : δ t U + 2 * (d : ℝ) * M * lam t U ≤
      Bδ + 2 * (d : ℝ) * M * newtonDecrement f x₀ :=
      add_le_add hδ_le (mul_le_mul_of_nonneg_left hlam_le (by positivity))
    have hprod_nn : 0 ≤ (1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U) :=
      mul_nonneg (sq_nonneg _) (add_nonneg hδ_nn (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg hq_nn hprod_nn)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hsq_le hlin_le
      (add_nonneg hδ_nn (by positivity)) (sq_nonneg _)) hq_nn
  have hinner_ae : ∀ᵐ U ∂μ_seq, ∫ u, Φ ((Finset.range t).restrict U, u) ∂ν ≤
      (1 - (k : ℝ) / (d : ℝ)) *
        ((1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U)) := by
    filter_upwards [hae_U] with U hU
    have hinv_t := fasterRandBlockBFGS_invariants hf h2f hμ hSC hη₀ hG₀_lo hG₀_hi hL₀ hU t
    have hlin_t := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
      hG₀_lo hG₀_hi hL₀ hU t
    have hHn_pd := posDef_hessianMatrix hf hμ (h2f (x (t + 1) U))
    let r := localNorm f (x t U) (x (t + 1) U - x t U)
    have hr_nn : 0 ≤ r := localNorm_nonneg f _ _
    have hr_comm : localNorm f (x t U) (x t U - x (t + 1) U) = r := localNorm_sub_comm f _ _ _
    have hsc := strong_selfConcordant_bfgs_bounds hf h2f hμ hSC (by linarith : 1 ≤ 3 * η₀ / 2)
      hlin_t.1 hlin_t.2.1 (x_plus := x (t + 1) U)
    rw [hr_comm] at hsc
    have h1Mr_pos : 0 < 1 + M * r := by linarith [mul_nonneg hM_nn hr_nn]
    have hLt_sq := scaled_factor_transpose_mul_fast h1Mr_pos hinv_t.2.2.2.1 hinv_t.2.2.2.2.1
    have hrew : (fun u ↦ Φ ((Finset.range t).restrict U, u)) = fun u ↦
        bfgsMeasure (hessianMatrix f (x (t + 1) U))
          (blockBFGSUpdate ((1 + M * r) • G t U) (hessianMatrix f (x (t + 1) U))
            (((1 / √(1 + M * r)) • fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t)ᵀ * u)) := by
      ext u
      dsimp only [Φ, x, G, r]
      rw [← fasterRandBlockBFGSState_eq_prefix, fasterRandBlockBFGSIter_succ,
        fasterRandBlockBFGSIter_def, fasterRandBlockBFGSEst_def, fasterRandBlockBFGSFactor_def]
    rw [hrew, integral_bfgsMeasure_blockBFGSUpdate_scaled_eq hHn_pd hsc.1.1 hLt_sq hk_lt.le]
    have hr_le : r ≤ lam t U := by
      simpa only [r, lam, x, G, fasterRandBlockBFGSIter_succ] using
        (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC hlin_t.1).2.1
    have hδ_nn := bfgsMeasure_nonneg (posDef_hessianMatrix hf hμ (h2f (x t U))) hlin_t.1
    have hsq_le : (1 + M * r) ^ 2 ≤ (1 + M * lam t U) ^ 2 :=
      pow_le_pow_left₀ h1Mr_pos.le (by linarith [mul_le_mul_of_nonneg_left hr_le hM_nn]) 2
    have hlin_le : δ t U + 2 * (d : ℝ) * M * r ≤ δ t U + 2 * (d : ℝ) * M * lam t U := by
      have hm := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ 2 * (d : ℝ) * M)
      linarith
    have hprod_le : (1 + M * r) ^ 2 * (δ t U + 2 * (d : ℝ) * M * r) ≤
        (1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U) :=
      mul_le_mul hsq_le hlin_le (add_nonneg hδ_nn (by positivity)) (sq_nonneg _)
    have hsc2 : bfgsMeasure (hessianMatrix f (x (t + 1) U)) ((1 + M * r) • G t U) ≤
        (1 + M * r) ^ 2 * (δ t U + 2 * (d : ℝ) * M * r) := by
      simpa only [δ, x, G, mul_assoc] using hsc.2
    have hmeas_le : bfgsMeasure (hessianMatrix f (x (t + 1) U)) ((1 + M * r) • G t U) ≤
        (1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U) :=
      hsc2.trans hprod_le
    exact mul_le_mul_of_nonneg_left hmeas_le hq_nn
  refine ⟨hδ_int t, hInt_δ1, ?_⟩
  calc ∫ U, δ (t + 1) U ∂μ_seq
      = ∫ U, Φ ((Finset.range t).restrict U, U t) ∂μ_seq := integral_congr_ae (ae_of_all _ fun U ↦
          (hΦ_eval U).symm)
    _ = ∫ U, (∫ u, Φ ((Finset.range t).restrict U, u) ∂ν) ∂μ_seq := hEq
    _ ≤ ∫ U, (1 - (k : ℝ) / (d : ℝ)) *
          ((1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U)) ∂μ_seq :=
        integral_mono_ae hInt_rhs hRHS_int hinner_ae
    _ = (1 - (k : ℝ) / (d : ℝ)) *
          ∫ U, (1 + M * lam t U) ^ 2 * (δ t U + 2 * (d : ℝ) * M * lam t U) ∂μ_seq :=
        integral_const_mul _ _

/-! ### 2. Integrability of One-Step Ratios for Faster Randomized Block BFGS -/

/-- Bochner integrability of the one-step Newton decrement ratio
`U ↦ newtonDecrement f (x_{t+1}) / newtonDecrement f (x_t)` for faster randomized block BFGS
under `stdGaussianSeqMeasure d k` for all `k ≤ d`. -/
theorem integrable_div_newtonDecrement_fasterRandBlockBFGSIter {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_le : k ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) (t : ℕ) :
    Integrable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)) /
        newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t))
      (stdGaussianSeqMeasure d k) := by
  have hf := hL.differentiable
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hconst : (fun U : ℕ → Matrix (Fin d) (Fin 0) ℝ ↦
        newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)) /
          newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)) =
        fun _ ↦ newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ 0 (t + 1)) /
          newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ 0 t) := funext fun U ↦ by
      simp only [fasterRandBlockBFGSIter_def]
      rw [faster_state_const_of_zero f M x₀ G₀ L₀ U 0 (t + 1),
        faster_state_const_of_zero f M x₀ G₀ L₀ U 0 t]
    rw [hconst]
    exact integrable_const _
  · by_cases hd2 : 2 ≤ d
    · have hmeas : ∀ s, Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
          newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U s)) := fun s ↦
        measurable_newtonDecrement_comp_bqn (measurable_fasterRandBlockBFGSIter f M x₀ G₀ L₀ s)
      let L_init := M * newtonDecrement f x₀
      have hL_nn : 0 ≤ L_init := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f x₀)
      refine (integrable_const ((1 + L_init / 2) * (3 * η₀ / 2 - 1 + L_init / 2))).mono'
        ((hmeas (t + 1)).div (hmeas t)).aestronglyMeasurable ?_
      filter_upwards [ae_forall_stdGaussianSeq hk_le] with U hU
      have hnn := div_nonneg
        (newtonDecrement_nonneg f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)))
        (newtonDecrement_nonneg f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t))
      rw [Real.norm_of_nonneg hnn]
      rcases (newtonDecrement_nonneg f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)).eq_or_lt with
          h0 | hpos
      · rw [← h0, div_zero]; exact mul_nonneg (by linarith) (by linarith)
      · rw [div_le_iff₀ hpos]
        obtain ⟨hlo, hhi, hlam⟩ := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀
          hinit hG₀_lo hG₀_hi hL₀ hU t
        have h1 := quasiNewton_step_one_add_le (δ := 3 * η₀ / 2 - 1) hf h2f hμ hSC
          (by linarith) hlo (by simpa only [add_sub_cancel] using hhi)
        dsimp only at h1
        have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
          (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
          (sub_le_self _ (by positivity))
        have hr_le := (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC hlo).2.1
        have hMr : M * localNorm f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
            (qnNextPoint f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
              (fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t) -
              fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ≤ L_init :=
          mul_le_mul_of_nonneg_left
            (hr_le.trans (hlam.trans (by nlinarith [newtonDecrement_nonneg f x₀]))) hSC.nonneg
        have hMr_nn : 0 ≤ M * localNorm f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
            (qnNextPoint f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
              (fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t) -
              fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) :=
          mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
        rw [fasterRandBlockBFGSIter_succ]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) hpos.le)
    · have hkd : k = d := by omega
      subst k
      let newtonPt : ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
        Nat.rec (x₀, G₀) fun _ p ↦ let x' := qnNextPoint f p.1 p.2; (x', hessianMatrix f x')
      refine (integrable_const (newtonDecrement f (newtonPt (t + 1)).1 /
        newtonDecrement f (newtonPt t).1)).congr ?_
      filter_upwards [ae_fasterRandBlockBFGSEst_self_eq_hessianMatrix hf h2f hμ hSC hG₀_lo hL₀]
        with U hU
      have heq_s : ∀ s, (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U s,
          fasterRandBlockBFGSEst f M x₀ G₀ L₀ U s) = newtonPt s := fun s ↦ by
        induction s with
        | zero => rw [fasterRandBlockBFGSIter_zero, fasterRandBlockBFGSEst_zero]; rfl
        | succ s ih =>
          have hx : fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (s + 1) = (newtonPt (s + 1)).1 := by
            rw [fasterRandBlockBFGSIter_succ]
            simp only [newtonPt, ← ih]
          exact Prod.ext hx (by rw [(hU (s + 1) (Nat.succ_le_succ (Nat.zero_le s))).1, hx])
      rw [congrArg (fun p ↦ newtonDecrement f p.1) (heq_s (t + 1)),
        congrArg (fun p ↦ newtonDecrement f p.1) (heq_s t)]

/-! ### 3. Theorem 5.8: Faster Randomized Block BFGS Superlinear Convergence -/

private lemma integral_div_faster_of_M_zero {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f 0)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) (t : ℕ) :
    ∫ U, newtonDecrement f (fasterRandBlockBFGSIter f 0 x₀ G₀ L₀ U (t + 1)) /
          newtonDecrement f (fasterRandBlockBFGSIter f 0 x₀ G₀ L₀ U t)
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / (d : ℝ)) ^ t := by
  let μ_seq := stdGaussianSeqMeasure d k
  let x : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun s U ↦ fasterRandBlockBFGSIter f 0 x₀ G₀ L₀ U s
  let G : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun s U ↦ fasterRandBlockBFGSEst f 0 x₀ G₀ L₀ U s
  let δ : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → ℝ :=
    fun s U ↦ bfgsMeasure (hessianMatrix f (x s U)) (G s U)
  let lam : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → ℝ :=
    fun s U ↦ newtonDecrement f (x s U)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nn : 0 ≤ 1 - (k : ℝ) / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]
    exact Nat.cast_le.mpr hk_lt.le
  have hinit_lin : (0 : ℝ) * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀) := by
    rw [zero_mul]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)
  have hfub : ∀ s, Integrable (δ s) μ_seq ∧ Integrable (δ (s + 1)) μ_seq ∧
      ∫ U, δ (s + 1) U ∂μ_seq ≤ (1 - (k : ℝ) / (d : ℝ)) * ∫ U, δ s U ∂μ_seq := fun s ↦ by
    have hf0 := faster_delta_fubini_step hf h2f hμ hSC hk_lt hη₀ hinit_lin hG₀_lo hG₀_hi hL₀ s
    simpa only [zero_mul, add_zero, one_pow, one_mul, mul_zero] using hf0
  have hδ_pow : ∀ s, ∫ U, δ s U ∂μ_seq ≤ (1 - (k : ℝ) / (d : ℝ)) ^ s * ((d : ℝ) * (η₀ - 1)) := by
    intro s
    induction s with
    | zero =>
      rw [pow_zero, one_mul]
      have h0 : (fun U ↦ δ 0 U) = fun _ ↦ bfgsMeasure (hessianMatrix f x₀) G₀ := by
        ext U; simp [δ, x, G]
      rw [h0, integral_const, probReal_univ, one_smul]
      exact bfgsMeasure_le_card_mul_sub_one (posDef_hessianMatrix hf hμ (h2f x₀)) hG₀_hi
    | succ s ih =>
      exact (hfub s).2.2.trans
        ((mul_le_mul_of_nonneg_left ih hq_nn).trans_eq (by rw [pow_succ']; ring))
  have hae_U : ∀ᵐ U ∂μ_seq, ∀ s : ℕ, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hdiv_le_ae : ∀ᵐ U ∂μ_seq, lam (t + 1) U / lam t U ≤ δ t U := by
    filter_upwards [hae_U] with U hU
    have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
      hG₀_lo hG₀_hi hL₀ hU t
    have hH_pd := posDef_hessianMatrix hf hμ (h2f (x t U))
    have hδ_nn := bfgsMeasure_nonneg hH_pd hlin.1
    have hG_δ := le_one_add_bfgsMeasure_smul hH_pd hlin.1
    have h1 := quasiNewton_step_one_add_le (δ := δ t U) hf h2f hμ hSC hδ_nn hlin.1 hG_δ
    have hstep : lam (t + 1) U ≤ δ t U * lam t U := by
      dsimp only [lam, x, G]
      rw [fasterRandBlockBFGSIter_succ]
      simpa only [zero_mul, zero_div, add_zero, one_mul] using h1
    rcases (newtonDecrement_nonneg f (x t U)).eq_or_lt with h0 | hpos
    · rw [show lam t U = 0 from h0.symm, div_zero]
      exact hδ_nn
    · exact (div_le_iff₀ hpos).mpr hstep
  have hm_lam : ∀ s, Measurable (lam s) := fun s ↦
    measurable_newtonDecrement_comp_bqn (measurable_fasterRandBlockBFGSIter f 0 x₀ G₀ L₀ s)
  have hInt_div : Integrable (fun U ↦ lam (t + 1) U / lam t U) μ_seq := by
    refine (hfub t).1.mono' ((hm_lam (t + 1)).div (hm_lam t)).aestronglyMeasurable ?_
    filter_upwards [hdiv_le_ae] with U hle
    have hnn := div_nonneg (newtonDecrement_nonneg f (x (t + 1) U))
      (newtonDecrement_nonneg f (x t U))
    rwa [Real.norm_of_nonneg hnn]
  have h_eta_le : (d : ℝ) * (η₀ - 1) ≤ 2 * (d : ℝ) * η₀ := by
    nlinarith
  calc ∫ U, lam (t + 1) U / lam t U ∂μ_seq
      ≤ ∫ U, δ t U ∂μ_seq := integral_mono_ae hInt_div (hfub t).1 hdiv_le_ae
    _ ≤ (1 - (k : ℝ) / (d : ℝ)) ^ t * ((d : ℝ) * (η₀ - 1)) := hδ_pow t
    _ ≤ (1 - (k : ℝ) / (d : ℝ)) ^ t * (2 * (d : ℝ) * η₀) :=
        mul_le_mul_of_nonneg_left h_eta_le (pow_nonneg hq_nn t)
    _ = 2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / (d : ℝ)) ^ t := by ring

private lemma faster_lam0_le {d k : ℕ} {M η₀ lam₀ : ℝ}
    (hd : 2 ≤ d) (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀) (hM_pos : 0 < M)
    (hinit : M * lam₀ ≤ (Real.log 2 / 4) * (((d : ℝ) - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2))) :
    let α : ℝ := (d : ℝ) / (k : ℝ)
    let β : ℝ := η₀ / 0.725
    lam₀ ≤ Real.log 2 / (β * (2 * M + max (2 * (d : ℝ) * M) (M / 2) * (α / (α - 1)))) := by
  intro α β
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
  have hkd_r : (k : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hk_lt
  have hdk_pos : 0 < (d : ℝ) - (k : ℝ) := sub_pos.mpr hkd_r
  have hη₀_pos : 0 < η₀ := by linarith
  have hmax : max (2 * (d : ℝ) * M) (M / 2) = 2 * (d : ℝ) * M :=
    max_eq_left (by nlinarith)
  have hα_eq : α / (α - 1) = (d : ℝ) / ((d : ℝ) - (k : ℝ)) := by
    dsimp [α]; field_simp [(by linarith : (k : ℝ) ≠ 0), hdk_pos.ne']
  have hden_pos : 0 < β * (2 * M + max (2 * (d : ℝ) * M) (M / 2) * (α / (α - 1))) := by
    rw [hmax, hα_eq]
    have hβ_pos : 0 < β := div_pos hη₀_pos (by norm_num)
    positivity
  rw [le_div_iff₀' hden_pos, hmax, hα_eq]
  have hrew : β * (2 * M + 2 * (d : ℝ) * M * ((d : ℝ) / ((d : ℝ) - (k : ℝ)))) * lam₀ =
      (2 * ((d : ℝ) - (k : ℝ) +
        (d : ℝ) ^ 2) * η₀ / (0.725 * ((d : ℝ) - (k : ℝ)))) * (M * lam₀) := by
    dsimp [β]; field_simp [hdk_pos.ne']
  have hfac_nn : 0 ≤
    2 * ((d : ℝ) - (k : ℝ) + (d : ℝ) ^ 2) * η₀ / (0.725 * ((d : ℝ) - (k : ℝ))) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hinit hfac_nn
  have hid : (2 * ((d : ℝ) - (k : ℝ) + (d : ℝ) ^ 2) * η₀ / (0.725 * ((d : ℝ) - (k : ℝ)))) *
      ((Real.log 2 / 4) * (((d : ℝ) - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2))) =
      Real.log 2 * ((1 + ((d : ℝ) - (k : ℝ)) / (d : ℝ) ^ 2) / 1.45) := by
    field_simp [hdk_pos.ne', hη₀_pos.ne', (by linarith : (d : ℝ) ≠ 0)]
    ring
  have hdk_le : 4 * ((d : ℝ) - (k : ℝ)) ≤ (d : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((d : ℝ) - 2)]
  have hratio_le : (1 + ((d : ℝ) - (k : ℝ)) / (d : ℝ) ^ 2) / 1.45 ≤ 1 := by
    have hd2_pos : 0 < (d : ℝ) ^ 2 := by positivity
    have h1 : ((d : ℝ) - (k : ℝ)) / (d : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hd2_pos (by norm_num)]; linarith
    rw [div_le_one (by norm_num)]; linarith
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [hrew]
  exact hmul.trans (hid.trans_le (by nlinarith))

private lemma integral_div_faster_of_M_pos {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hM_pos : 0 < M) (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 4) * (((d : ℝ) - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) (t : ℕ) :
    ∫ U, newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)) /
          newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / (d : ℝ)) ^ t := by
  have hf := hL.differentiable
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hη₀_pos : 0 < η₀ := by linarith
  have hinit_L0 := faster_init_implies_bfgsL0 hk_lt hη₀ hinit
  have hinit_lin : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀) := by
    refine init_bfgs_implies_linear hd2 hη₀ ?_
    exact hinit_L0.trans_eq (by rw [bfgsL0_def]; ring)
  let μ_seq := stdGaussianSeqMeasure d k
  let x : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun s U ↦ fasterRandBlockBFGSIter f M x₀ G₀ L₀ U s
  let G : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun s U ↦ fasterRandBlockBFGSEst f M x₀ G₀ L₀ U s
  let lam : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → ℝ :=
    fun s U ↦ newtonDecrement f (x s U)
  let δ : ℕ → (ℕ → Matrix (Fin d) (Fin k) ℝ) → ℝ :=
    fun s U ↦ bfgsMeasure (hessianMatrix f (x s U)) (G s U)
  let α : ℝ := (d : ℝ) / (k : ℝ)
  let β : ℝ := η₀ / 0.725
  let lam₀ : ℝ := newtonDecrement f x₀
  have hα : 1 < α := (one_lt_div hk_r_pos).mpr (Nat.cast_lt.mpr hk_lt)
  have hβ : 1 < β := by dsimp [β]; rw [one_lt_div (by norm_num)]; linarith
  have hae_U : ∀ᵐ U ∂μ_seq, ∀ s : ℕ, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hm_lam : ∀ s, Measurable (lam s) := fun s ↦
    measurable_newtonDecrement_comp_bqn (measurable_fasterRandBlockBFGSIter f M x₀ G₀ L₀ s)
  have hlam_int : ∀ s, Integrable (lam s) μ_seq := fun s ↦ by
    refine (integrable_const lam₀).mono' (hm_lam s).aestronglyMeasurable ?_
    filter_upwards [hae_U] with U hU
    have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
      hG₀_lo hG₀_hi hL₀ hU s
    have hpow : (1 - 1 / (2 * η₀)) ^ s ≤ 1 := pow_le_one₀
      (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
      (sub_le_self _ (by positivity))
    rw [Real.norm_of_nonneg (newtonDecrement_nonneg f _)]
    exact hlin.2.2.trans (mul_le_of_le_one_left (newtonDecrement_nonneg f x₀) hpow)
  have hδ_fub : ∀ s, Integrable (δ s) μ_seq ∧ Integrable (δ (s + 1)) μ_seq ∧
      ∫ U, δ (s + 1) U ∂μ_seq ≤ (1 - (k : ℝ) / (d : ℝ)) *
        ∫ U, (1 + M * lam s U) ^ 2 * (δ s U + 2 * (d : ℝ) * M * lam s U) ∂μ_seq := fun s ↦
    faster_delta_fubini_step hf h2f hμ hSC hk_lt hη₀ hinit_lin hG₀_lo hG₀_hi hL₀ s
  have hlam_step : ∀ s, ∀ᵐ U ∂μ_seq,
      lam (s + 1) U ≤ (1 + M * lam s U) ^ 2 * (δ s U + (M / 2) * lam s U) * lam s U := fun s ↦ by
    filter_upwards [hae_U] with U hU
    have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
      hG₀_lo hG₀_hi hL₀ hU s
    have hH_pd := posDef_hessianMatrix hf hμ (h2f (x s U))
    have hδ_nn := bfgsMeasure_nonneg hH_pd hlin.1
    have hG_δ := le_one_add_bfgsMeasure_smul hH_pd hlin.1
    have h1 := quasiNewton_step_one_add_le (δ := δ s U) hf h2f hμ hSC hδ_nn hlin.1 hG_δ
    have hr_le : localNorm f (x s U) (qnNextPoint f (x s U) (G s U) - x s U) ≤ lam s U :=
      (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC hlin.1).2.1
    have hlam_nn : 0 ≤ lam s U := newtonDecrement_nonneg f _
    have hMr_nn : 0 ≤ M * localNorm f (x s U) (qnNextPoint f (x s U) (G s U) - x s U) :=
      mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
    have h1_le : 1 + M * localNorm f (x s U) (qnNextPoint f (x s U) (G s U) - x s U) / 2 ≤
        (1 + M * lam s U) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hr_le hSC.nonneg
      nlinarith [sq_nonneg (M * lam s U)]
    have h2_le : δ s U + M * localNorm f (x s U) (qnNextPoint f (x s U) (G s U) - x s U) / 2 ≤
        δ s U + (M / 2) * lam s U := by
      have hm := mul_le_mul_of_nonneg_left hr_le hSC.nonneg
      linarith
    have hstep : lam (s + 1) U ≤
        (1 + M * localNorm f (x s U) (qnNextPoint f (x s U) (G s U) - x s U) / 2) *
        (δ s U + M * localNorm f (x s U) (qnNextPoint f (x s U) (G s U) - x s U) / 2) *
        lam s U := by
      simpa only [lam, x, G, fasterRandBlockBFGSIter_succ] using h1
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h1_le h2_le (by linarith) (sq_nonneg _)) hlam_nn)
  have h1α_eq : 1 - 1 / α = 1 - (k : ℝ) / (d : ℝ) := by
    dsimp [α]; field_simp [hd_pos.ne', hk_r_pos.ne']
  have hmax_c : max (2 * (d : ℝ) * M) (M / 2) = 2 * (d : ℝ) * M := by
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
    exact max_eq_left (by nlinarith)
  have hinit_s : ∀ᵐ U ∂μ_seq, δ 0 U + max (2 * (d : ℝ) * M) (M / 2) * lam 0 U ≤ (d : ℝ) * η₀ := by
    rw [hmax_c]
    refine ae_of_all _ fun U ↦ ?_
    have hδ0 : δ 0 U ≤ (d : ℝ) * (η₀ - 1) := by
      simpa only [δ, x, G, fasterRandBlockBFGSIter_zero, fasterRandBlockBFGSEst_zero] using
        bfgsMeasure_le_card_mul_sub_one (posDef_hessianMatrix hf hμ (h2f x₀)) hG₀_hi
    have h2d_le : 2 * (d : ℝ) * (M * lam₀) ≤ (d : ℝ) := by
      have hm : M * lam₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)) := by
        exact hinit_L0.trans_eq (by rw [bfgsL0_def]; ring)
      have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (d : ℝ))
      have hdiv : 2 * (d : ℝ) * (Real.log 2 / (4 * η₀ * (d : ℝ))) = Real.log 2 / (2 * η₀) := by
        field_simp [hd_pos.ne', hη₀_pos.ne']; ring
      have hlog : Real.log 2 / (2 * η₀) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith [log_two_lt_upper]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (by omega)
      linarith
    have hlam0_eq : lam 0 U = lam₀ := by simp only [lam, x, lam₀, fasterRandBlockBFGSIter_zero]
    rw [hlam0_eq]
    linarith
  have hlam_geom : ∀ s, ∀ᵐ U ∂μ_seq, lam s U ≤ (1 - 1 / β) ^ s * lam₀ := fun s ↦ by
    filter_upwards [hae_U] with U hU
    have hp := faster_pathwise_rho_bound hf h2f hμ hSC hd2 hη₀ hinit_L0 hG₀_lo hG₀_hi hL₀ hU s
    have hrho_le2 : bfgsRho d η₀ ≤ bfgsRho 2 η₀ := bfgsRho_antitone_dim (by norm_num) hd2 hη₀
    have hrho_pos : 0 ≤ bfgsRho d η₀ := (bfgsRho_pos hd2 hη₀).le
    have hrho2_le : bfgsRho 2 η₀ ≤ 1 - 1 / β := by
      have hgap := one_sub_bfgsRho_two_ge hη₀
      have h1β : 1 / β = 0.725 / η₀ := by dsimp [β]; field_simp [hη₀_pos.ne']
      linarith
    have hpow_le : bfgsRho d η₀ ^ s ≤ (1 - 1 / β) ^ s :=
      pow_le_pow_left₀ hrho_pos (hrho_le2.trans hrho2_le) s
    have hM_le : M * lam s U ≤ M * ((1 - 1 / β) ^ s * lam₀) :=
      hp.trans ((mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f x₀))).trans_eq (by dsimp [lam₀]; ring))
    exact (mul_le_mul_iff_right₀ hM_pos).mp hM_le
  have hrec := (integral_div_le_of_superlinear_rec hSC.nonneg (by positivity) (by positivity)
    hα hβ (newtonDecrement_nonneg f x₀)
    (faster_lam0_le hd2 hk_pos hk_lt hη₀ hM_pos hinit)
    hlam_int (fun s ↦ (hδ_fub s).1) (fun _ ↦ ae_of_all _ fun _ ↦ newtonDecrement_nonneg f _)
    (fun s ↦ (hae_U.mono fun U hU ↦ by
      have hlin := fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit_lin
        hG₀_lo hG₀_hi hL₀ hU s
      exact bfgsMeasure_nonneg (posDef_hessianMatrix hf hμ (h2f (x s U))) hlin.1))
    hlam_step (fun s ↦ h1α_eq ▸ (hδ_fub s).2.2) hinit_s hlam_geom).2 t
  rw [h1α_eq] at hrec
  exact hrec.trans_eq (by ring)

/-- **Theorem 5.8 (`\label{thm:fasterBFGS}`, Appendix F):**
Expected one-step Newton decrement ratio decay for faster randomized block BFGS (Algorithm 3)
across all admissible `k < d`, `0 < μ ≤ L`, `M ≥ 0`, `1 ≤ η₀`, and
`t : ℕ`, eliminating the condition-number dependence from the superlinear convergence rate. -/
theorem integral_div_newtonDecrement_fasterRandBlockBFGSIter_le {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 4) * (((d : ℝ) - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) (t : ℕ) :
    ∫ U, newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)) /
          newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / (d : ℝ)) ^ t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hinit0 : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)) := by
      exact (faster_init_implies_bfgsL0 hk_lt hη₀ hinit).trans_eq (by rw [bfgsL0_def]; ring)
    have h0 := integral_div_newtonDecrement_randBlockBFGSIter_le_of_zero h2f hL hμ hSC
      hk_lt hη₀ hinit0 hG₀_lo hG₀_hi t
    simp only [Nat.cast_zero, zero_div, sub_zero, one_pow, mul_one] at h0 ⊢
    refine h0.trans_eq' ?_
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    dsimp only
    rw [(fasterRandBlockBFGS_eq_of_zero_cols f M x₀ G₀ L₀ U (t + 1)).1,
      (fasterRandBlockBFGS_eq_of_zero_cols f M x₀ G₀ L₀ U t).1]
  · rcases hSC.nonneg.eq_or_lt with hM0 | hM_pos
    · have hSC0 : IsStronglySelfConcordant f 0 := hM0 ▸ hSC
      simpa only [← hM0] using
        integral_div_faster_of_M_zero hL.differentiable h2f hμ hSC0 hk_pos hk_lt hη₀
          hG₀_lo hG₀_hi hL₀ t
    · exact integral_div_faster_of_M_pos h2f hL hμ hSC hM_pos hk_pos hk_lt hη₀
        hinit hG₀_lo hG₀_hi hL₀ t

/-! ### 4. Remark 5.10: Full-Rank `k = d` Global Quadratic Convergence -/

/-- **Remark 5.10 (Algorithm 2(a), randomized block BFGS at `k = d`):**
Almost surely under `stdGaussianSeqMeasure d d`, for every `t ≥ 1`,
`λ(x_{t+1}) ≤ M * λ(x_t) ^ 2` holds globally without requiring `M * λ(x_t) ≤ 2`. -/
theorem ae_randBlockBFGSIter_self_newtonDecrement_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ t : ℕ, 1 ≤ t →
      newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U (t + 1)) ≤
        M * newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t) ^ 2 := by
  rw [stdGaussianSeqMeasure_def]
  filter_upwards [ae_randBlockBFGSIter_self_le_sq hf h2f hμ hSC hG₀_lo] with U hU t ht
  have hx : randBlockBFGSIter f M x₀ G₀ U (t + 1) =
      qnNextPoint f (randBlockBFGSIter f M x₀ G₀ U t) (randBlockBFGSEst f M x₀ G₀ U t) := by
    rw [randBlockBFGSIter_succ, qnNextPoint_def]
  rw [hx, (hU t ht).1]
  exact newtonDecrement_qnNextPoint_hessian_le_sq hf h2f hμ hSC

/-- **Remark 5.10 (Algorithm 2(b), randomized block DFP at `k = d`):**
Almost surely under `stdGaussianSeqMeasure d d`, for every `t ≥ 1`,
`λ(x_{t+1}) ≤ M * λ(x_t) ^ 2` holds globally without requiring `M * λ(x_t) ≤ 2`. -/
theorem ae_randBlockDFPIter_self_newtonDecrement_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ t : ℕ, 1 ≤ t →
      newtonDecrement f (randBlockDFPIter f M x₀ G₀ U (t + 1)) ≤
        M * newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t) ^ 2 := by
  rw [stdGaussianSeqMeasure_def]
  filter_upwards [ae_randBlockDFPIter_self_le_sq hf h2f hμ hSC hG₀_lo] with U hU t ht
  have hx : randBlockDFPIter f M x₀ G₀ U (t + 1) =
      qnNextPoint f (randBlockDFPIter f M x₀ G₀ U t) (randBlockDFPEst f M x₀ G₀ U t) := by
    rw [randBlockDFPIter_succ, qnNextPoint_def]
  rw [hx, (hU t ht).1]
  exact newtonDecrement_qnNextPoint_hessian_le_sq hf h2f hμ hSC

/-- **Remark 5.10 (Algorithm 3, faster randomized block BFGS at `k = d`):**
Almost surely under `stdGaussianSeqMeasure d d`, for every `t ≥ 1`,
`λ(x_{t+1}) ≤ M * λ(x_t) ^ 2` holds globally without requiring `M * λ(x_t) ≤ 2`. -/
theorem ae_fasterRandBlockBFGSIter_self_newtonDecrement_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ t : ℕ, 1 ≤ t →
      newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)) ≤
        M * newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ^ 2 := by
  filter_upwards [ae_fasterRandBlockBFGSEst_self_eq_hessianMatrix hf h2f hμ hSC hG₀_lo hL₀]
    with U hU t ht
  rw [fasterRandBlockBFGSIter_succ, (hU t ht).1]
  exact newtonDecrement_qnNextPoint_hessian_le_sq hf h2f hμ hSC

/-! ### 5. Remark 5.9 and Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- **Remark 5.9 (`symmetric-rank-k-preprint.tex`, lines 1278–1281):**
Setting `G₀ = L • 1` and `L₀ = (1 / √L) • 1` satisfies the initial Loewner sandwich
`hessianMatrix f x₀ ≤ G₀ ≤ condNumber L μ • hessianMatrix f x₀`, `1 ≤ condNumber L μ`, and the
inverse factorization `L₀ᵀ * L₀ = G₀⁻¹` required by Theorems 5.5 and 5.8. -/
theorem initial_identity_loewner_condNumber {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L) (hμ : IsMuStronglyConvex f μ) :
    1 ≤ condNumber L μ ∧
      hessianMatrix f x₀ ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      L • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ condNumber L μ • hessianMatrix f x₀ ∧
      ((1 / √L) • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *
        ((1 / √L) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (L • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ := by
  obtain ⟨hμL, hϰ⟩ := one_le_condNumber hd hL hμ
  have hL_pos : 0 < L := lt_of_lt_of_le hμ.pos hμL
  obtain ⟨hlo, hhi⟩ := hessianMatrix_bounds hL hμ (h2f x₀)
  refine ⟨hϰ, hhi, ?_, ?_⟩
  · rw [condNumber_def, Matrix.le_iff]
    have hpsd := (Matrix.le_iff.mp hlo).smul (div_nonneg hL_pos.le hμ.pos.le)
    rwa [smul_sub, smul_smul, div_mul_cancel₀ _ hμ.pos.ne'] at hpsd
  · have hsq : ((1 / √L) • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *
        ((1 / √L) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (1 / L) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [transpose_smul, transpose_one, smul_mul_smul_comm, Matrix.mul_one,
        div_mul_div_comm, one_mul, Real.mul_self_sqrt hL_pos.le]
    have hmul : (L • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        ((1 / L) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      rw [smul_mul_smul_comm, mul_one_div_cancel hL_pos.ne', one_smul, Matrix.mul_one]
    have hdetL : IsUnit (L • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact (IsUnit.mk0 L hL_pos.ne').pow _
    rw [hsq]
    calc (1 / L) • (1 : Matrix (Fin d) (Fin d) ℝ)
        = ((L • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * (L • 1)) * ((1 / L) • 1) := by
          rw [nonsing_inv_mul _ hdetL, Matrix.one_mul]
      _ = (L • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * ((L • 1) * ((1 / L) • 1)) := by
          rw [Matrix.mul_assoc]
      _ = (L • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Unconditional non-degenerate joint-hypothesis witness (`d = 2`, `k = 1`, `L = 2`, `μ = 1`,
`M = 1`, `η₀ = 2`, `0 < λ(x₀)`) satisfying all standing hypotheses of Theorems 4.3, 5.5, and 5.8. -/
theorem nonvacuous_joint_hypotheses_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (G₀ L₀ : Matrix (Fin 2) (Fin 2) ℝ),
      Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧
        IsLSmooth f 2 ∧ IsMuStronglyConvex f 1 ∧ IsStronglySelfConcordant f 1 ∧
        0 < newtonDecrement f x₀ ∧
        1 * newtonDecrement f x₀ ≤
          (Real.log 2 / 4) * (((2 : ℝ) - (1 : ℝ)) / (2 * (2 : ℝ) ^ 2)) ∧
        1 * newtonDecrement f x₀ ≤
          (Real.log 2 / 4) *
            (((2 : ℝ) * condNumber 2 1 - (1 : ℝ)) / (2 * (2 : ℝ) ^ 2 * condNumber 2 1)) ∧
        hessianMatrix f x₀ ≤ G₀ ∧ G₀ ≤ (2 : ℝ) • hessianMatrix f x₀ ∧
        L₀ᵀ * L₀ = G₀⁻¹ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hf_at : ∀ x : E, HasFDerivAt f (innerSL ℝ x) x := by
    intro x
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
    refine Metric.eventually_nhds_iff.mpr ⟨2 * c, by positivity, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hid : f (x + h) - f x - innerSL ℝ x h = (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      dsimp only [f]
      rw [norm_add_sq_real, innerSL_apply_apply]
      ring
    rw [hid, Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    nlinarith [norm_nonneg h]
  have hf : Differentiable ℝ f := fun x ↦ (hf_at x).differentiableAt
  have hfderiv_eq : fderiv ℝ f = innerSL ℝ := funext fun x ↦ (hf_at x).fderiv
  have h2f : Differentiable ℝ (fderiv ℝ f) := by
    rw [hfderiv_eq]; exact (innerSL ℝ).differentiable
  have hgrad : ∀ x : E, gradient f x = x := fun x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    change inner ℝ ((toDual ℝ E).symm (fderiv ℝ f x)) v = inner ℝ x v
    rw [toDual_symm_apply, hfderiv_eq, innerSL_apply_apply]
  have hhess : ∀ x : E, hessianMatrix f x = 1 := fun x ↦ by
    have hfd2 : fderiv ℝ (⇑(innerSL ℝ)) x = innerSL ℝ :=
      (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).hasFDerivAt.fderiv
    ext i j
    rw [hessianMatrix_apply, hfderiv_eq, hfd2, innerSL_apply_apply,
      EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul, PiLp.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hL : IsLSmooth f 2 := isLSmooth_iff.mpr ⟨hf, by norm_num, fun x y ↦ by
    rw [hgrad x, hgrad y]; linarith [norm_nonneg (x - y)]⟩
  have hμ : IsMuStronglyConvex f 1 := by
    refine isMuStronglyConvex_iff.mpr ⟨zero_lt_one, convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have ha' : a = 1 - b := by linarith
    dsimp only [f]
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right,
      conj_trivial, smul_eq_mul, ha']
    ring_nf
    exact le_rfl
  have hSC : IsStronglySelfConcordant f 1 := by
    refine isStronglySelfConcordant_iff.mpr ⟨zero_le_one, fun x y w z ↦ ?_⟩
    rw [hhess y, hhess x, hhess w, sub_self, Matrix.le_iff, sub_zero]
    exact Matrix.PosSemidef.one.smul (mul_nonneg zero_le_one (localNorm_nonneg f z (y - x)))
  let x₀ : E := EuclideanSpace.single 0 (1 / 100 : ℝ)
  have hlam : newtonDecrement f x₀ = 1 / 100 := by
    rw [newtonDecrement_def, hhess x₀, inv_one, weightedNorm_one, hgrad x₀]
    simp only [x₀, PiLp.norm_single]
    norm_num
  obtain ⟨_, hlo, hhi, hLL⟩ :=
    initial_identity_loewner_condNumber (by norm_num : 0 < 2) h2f hL hμ (x₀ := x₀)
  refine ⟨f, x₀, (2 : ℝ) • 1, (1 / √2) • 1, hf, h2f, hL, hμ, hSC, ?_, ?_, ?_, hlo, ?_, hLL⟩
  · rw [hlam]; norm_num
  · have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [hlam]; linarith
  · have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [hlam, condNumber_def]; linarith
  · simpa only [condNumber_def, show (2 : ℝ) / 1 = 2 by norm_num] using hhi

end Papers.arxiv_2303_16188
