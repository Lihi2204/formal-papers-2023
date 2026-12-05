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

public import Papers.arxiv_2301_02386.MartingaleResidues

/-!
# Primal Dual-Elimination Map and Asymptotic Gradient Continuity

Continuous primal-only surrogate `gradOmegaOfPrimal` for the exact `ω`-gradient of the augmented
Lagrangian along `admmRun` (`arXiv:2301.02386v1`, `main.tex`,
Section 3 and Appendix B):

1. **Continuous KKT multiplier surrogate (`kktLambdaScalar`, `kktLambdaVec`)**:
   globally continuous complex maps encoding the exact dual variable `Λ_{j,k}` predicted by the
   AGM/IPM `u`-subproblem optimality equation away from zero (`d_{j,k} > 0`) and continuously
   extended across `d_{j,k} = 0`.
2. **Primal-only `ω`-gradient (`gradOmegaOfPrimal`)**:
   global continuity (`continuous_gradOmegaOfPrimal`) and uniform continuity on primal closed balls
   `Metric.closedBall 0 C ×ˢ Metric.closedBall 0 C`
   (`uniformContinuousOn_gradOmegaOfPrimal_closedBall`).
3. **Almost-sure asymptotic approximation (`ae_tendsto_gradOmega_sub_primal`)**:
   via last-visit representations (`admmRun_u_eq_at_lastVisitSucc`,
   `admmRun_lambda_eq_at_lastVisitSucc`), proves
   `gradOmegaAugLagrangian ... u^{t+1} ω^t z^t Λ^t - gradOmegaOfPrimal ... ω^t z^t → 0` a.s.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- `Theorem \ref{thm:kkt}` (`lines 577–579`, proof `lines 1182–1273`): pathwise elimination of
  `(u^{t+1}, Λ^t)` in `∇_ω ℒ(ω^t)` in favor of a uniformly continuous function of `(ω^t, z^t)`.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2301_02386

section PrimalGradientContinuity

/-- Continuous scalar surrogate predicting the KKT multiplier `Λ_{j,k}` from `u_{j,k}` under
AGM or IPM fidelity, regularized continuously below the positive lower-bound radius when `d > 0`. -/
@[expose] noncomputable def kktLambdaScalar (metric : FidelityMetric) (β₁ d : ℝ) (ζ : ℂ) : ℂ :=
  if d = 0 then -ζ
  else match metric with
    | .agm =>
        -((1 - Real.sqrt d / max ‖ζ‖ (Real.sqrt d / (2 * (1 + β₁))) : ℝ) : ℂ) * ζ
    | .ipm =>
        -((1 - d / (max ‖ζ‖ (Real.sqrt (d / (1 + β₁)) / 2)) ^ 2 : ℝ) : ℂ) * ζ

/-- Definitional unfolding of `kktLambdaScalar`. -/
theorem kktLambdaScalar_def (metric : FidelityMetric) (β₁ d : ℝ) (ζ : ℂ) :
    kktLambdaScalar metric β₁ d ζ =
      if d = 0 then -ζ
      else match metric with
        | .agm =>
            -((1 - Real.sqrt d / max ‖ζ‖ (Real.sqrt d / (2 * (1 + β₁))) : ℝ) : ℂ) * ζ
        | .ipm =>
            -((1 - d / (max ‖ζ‖ (Real.sqrt (d / (1 + β₁)) / 2)) ^ 2 : ℝ) : ℂ) * ζ := rfl

/-- Global continuity of `kktLambdaScalar metric β₁ d` whenever `0 < β₁` and `0 ≤ d`. -/
theorem continuous_kktLambdaScalar (metric : FidelityMetric) {β₁ d : ℝ}
    (hβ₁ : 0 < β₁) (hd : 0 ≤ d) :
    Continuous (kktLambdaScalar metric β₁ d) := by
  by_cases hd0 : d = 0
  · have hfn : kktLambdaScalar metric β₁ d = fun ζ ↦ -ζ := by
      ext ζ; simp [kktLambdaScalar_def, hd0]
    rw [hfn]
    exact continuous_neg
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    cases metric with
    | agm =>
      have hr0_pos : 0 < Real.sqrt d / (2 * (1 + β₁)) :=
        div_pos (Real.sqrt_pos.mpr hd_pos) (by positivity)
      have hfn : kktLambdaScalar .agm β₁ d = fun ζ ↦
          -((1 - Real.sqrt d / max ‖ζ‖ (Real.sqrt d / (2 * (1 + β₁))) : ℝ) : ℂ) * ζ := by
        ext ζ; simp [kktLambdaScalar_def, hd0]
      rw [hfn]
      have hden : Continuous (fun ζ : ℂ ↦ max ‖ζ‖ (Real.sqrt d / (2 * (1 + β₁)))) :=
        continuous_norm.max continuous_const
      have hne : ∀ ζ : ℂ, max ‖ζ‖ (Real.sqrt d / (2 * (1 + β₁))) ≠ 0 := fun ζ ↦
        (lt_of_lt_of_le hr0_pos (le_max_right _ _)).ne'
      have hcoef : Continuous (fun ζ : ℂ ↦
          -((1 - Real.sqrt d / max ‖ζ‖ (Real.sqrt d / (2 * (1 + β₁))) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_const.div hden hne))).neg
      exact hcoef.mul continuous_id
    | ipm =>
      have hr0_pos : 0 < Real.sqrt (d / (1 + β₁)) / 2 :=
        div_pos (Real.sqrt_pos.mpr (div_pos hd_pos (by linarith))) zero_lt_two
      have hfn : kktLambdaScalar .ipm β₁ d = fun ζ ↦
          -((1 - d / (max ‖ζ‖ (Real.sqrt (d / (1 + β₁)) / 2)) ^ 2 : ℝ) : ℂ) * ζ := by
        ext ζ; simp [kktLambdaScalar_def, hd0]
      rw [hfn]
      have hden : Continuous (fun ζ : ℂ ↦
          (max ‖ζ‖ (Real.sqrt (d / (1 + β₁)) / 2)) ^ 2) :=
        (continuous_norm.max continuous_const).pow 2
      have hne : ∀ ζ : ℂ, (max ‖ζ‖ (Real.sqrt (d / (1 + β₁)) / 2)) ^ 2 ≠ 0 := fun ζ ↦
        pow_ne_zero 2 (lt_of_lt_of_le hr0_pos (le_max_right _ _)).ne'
      have hcoef : Continuous (fun ζ : ℂ ↦
          -((1 - d / (max ‖ζ‖ (Real.sqrt (d / (1 + β₁)) / 2)) ^ 2 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_const.div hden hne))).neg
      exact hcoef.mul continuous_id

/-- Coordinatewise continuous KKT multiplier surrogate vector on `EuclideanSpace ℂ (Fin (m * m))`.
-/
@[expose] noncomputable def kktLambdaVec {m : ℕ} (metric : FidelityMetric) (β₁ : ℝ)
    (d : Fin (m * m) → ℝ) (w : EuclideanSpace ℂ (Fin (m * m))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  WithLp.toLp 2 (fun k ↦ kktLambdaScalar metric β₁ (d k) (w k))

/-- Definitional unfolding of `kktLambdaVec`. -/
theorem kktLambdaVec_def {m : ℕ} (metric : FidelityMetric) (β₁ : ℝ)
    (d : Fin (m * m) → ℝ) (w : EuclideanSpace ℂ (Fin (m * m))) :
    kktLambdaVec metric β₁ d w =
      WithLp.toLp 2 (fun k ↦ kktLambdaScalar metric β₁ (d k) (w k)) := rfl

/-- Coordinate evaluation of `kktLambdaVec`. -/
@[simp, grind =]
theorem kktLambdaVec_apply {m : ℕ} (metric : FidelityMetric) (β₁ : ℝ)
    (d : Fin (m * m) → ℝ) (w : EuclideanSpace ℂ (Fin (m * m))) (k : Fin (m * m)) :
    kktLambdaVec metric β₁ d w k = kktLambdaScalar metric β₁ (d k) (w k) := rfl

/-- Global continuity of `kktLambdaVec metric β₁ d` when `0 < β₁` and `∀ k, 0 ≤ d k`. -/
theorem continuous_kktLambdaVec {m : ℕ} (metric : FidelityMetric) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    {d : Fin (m * m) → ℝ} (hd : ∀ k, 0 ≤ d k) :
    Continuous (kktLambdaVec metric β₁ d) := by
  have hfn : kktLambdaVec metric β₁ d =
      fun w ↦ WithLp.toLp 2 (fun k ↦ kktLambdaScalar metric β₁ (d k) (w k)) :=
    funext (kktLambdaVec_def metric β₁ d)
  rw [hfn]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m * m) ↦ ℂ)).comp (continuous_pi fun k ↦ ?_)
  exact (continuous_kktLambdaScalar metric hβ₁ (hd k)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) k)

/-- Primal-only surrogate for `∇_ω ℒ` obtained by setting `u_j = ℱ(ω ∘ S_j z)` and
`Λ_j = kktLambdaVec metric β₁ (d j) (u_j)`. -/
@[expose] noncomputable def gradOmegaOfPrimal (m n N : ℕ) [NeZero m]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (β₁ : ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  gradOmegaAugLagrangian m n N S β₁
    (WithLp.toLp 2 fun j : Fin N ↦ dftEquiv m (probeMaskMul (S j) ω z))
    ω z
    (WithLp.toLp 2 fun j : Fin N ↦
      kktLambdaVec metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) ω z)))

/-- Definitional unfolding of `gradOmegaOfPrimal`. -/
theorem gradOmegaOfPrimal_def (m n N : ℕ) [NeZero m]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (β₁ : ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n))) :
    gradOmegaOfPrimal m n N metric S d β₁ ω z =
      gradOmegaAugLagrangian m n N S β₁
        (WithLp.toLp 2 fun j : Fin N ↦ dftEquiv m (probeMaskMul (S j) ω z))
        ω z
        (WithLp.toLp 2 fun j : Fin N ↦
          kktLambdaVec metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) ω z))) := rfl

private lemma continuous_probeMaskMul_pair {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
      probeMaskMul S p.1 p.2) := by
  have hfn : (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
      probeMaskMul S p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun k ↦ p.1 k * maskMul S p.2 k) := by ext p k; rfl
  rw [hfn]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (m * m) ↦ ℂ)).comp (continuous_pi fun k ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) k).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) k).comp
        ((maskMul S).continuous.comp continuous_snd)))

/-- Global continuity of `gradOmegaOfPrimal` in `(ω, z)`. -/
theorem continuous_gradOmegaOfPrimal (m n N : ℕ) [NeZero m]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k) {β₁ : ℝ} (hβ₁ : 0 < β₁) :
    Continuous (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
      gradOmegaOfPrimal m n N metric S d β₁ p.1 p.2) := by
  let emb : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) →
      ADMMPoint m n N := fun p ↦
    ADMMPoint.mk
      (WithLp.toLp 2 fun j : Fin N ↦ dftEquiv m (probeMaskMul (S j) p.1 p.2))
      p.1
      0
      p.2
      (WithLp.toLp 2 fun j : Fin N ↦
        kktLambdaVec metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) p.1 p.2)))
      0
  have hemb : Continuous emb := by
    have hu : Continuous (fun p :
        EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
        WithLp.toLp 2 fun j : Fin N ↦ dftEquiv m (probeMaskMul (S j) p.1 p.2)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))).comp
        (continuous_pi fun j ↦ (dftEquiv m).continuous.comp (continuous_probeMaskMul_pair (S j)))
    have hΛ : Continuous (fun p :
        EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
        WithLp.toLp 2 fun j : Fin N ↦
          kktLambdaVec metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) p.1 p.2))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))).comp
        (continuous_pi fun j ↦ (continuous_kktLambdaVec metric hβ₁ (hd j)).comp
          ((dftEquiv m).continuous.comp (continuous_probeMaskMul_pair (S j))))
    have hprod : Continuous (fun p :
        EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
        ((WithLp.toLp 2 fun j : Fin N ↦ dftEquiv m (probeMaskMul (S j) p.1 p.2),
          p.1, (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))), p.2,
          WithLp.toLp 2 fun j : Fin N ↦
            kktLambdaVec metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) p.1 p.2)),
          (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))) :
          ADMMProdType m n N)) :=
      hu.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_snd.prodMk (hΛ.prodMk continuous_const))))
    exact (admmPointHomeomorphProd m n N).symm.continuous.comp hprod
  have hcomp : (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
      gradOmegaOfPrimal m n N metric S d β₁ p.1 p.2) =
      fun p ↦ gradOmegaAugLagrangian m n N S β₁
        (emb p).u (emb p).ω (emb p).z (emb p).Λ := by
    ext p; rfl
  rw [hcomp]
  exact (continuous_gradOmegaAugLagrangian_admmPoint m n N S β₁).comp hemb

/-- Uniform continuity of `gradOmegaOfPrimal` on primal closed balls
`Metric.closedBall 0 C ×ˢ Metric.closedBall 0 C`. -/
theorem uniformContinuousOn_gradOmegaOfPrimal_closedBall (m n N : ℕ) [NeZero m]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (C : ℝ) :
    UniformContinuousOn
      (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
        gradOmegaOfPrimal m n N metric S d β₁ p.1 p.2)
      (Metric.closedBall (0 : EuclideanSpace ℂ (Fin (m * m))) C ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n * n))) C) :=
  ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m * m))) C).prod
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n * n))) C)).uniformContinuousOn_of_continuous
    (continuous_gradOmegaOfPrimal m n N metric S hd hβ₁).continuousOn

private lemma norm_uUpdateScalar_eq' {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    {β₁ d : ℝ} (hβ₁ : 0 < β₁) (hd : 0 ≤ d) (w : ℂ) :
    ‖uUpdateScalar c₀ metric β₁ d w‖ = uUpdateRadius metric β₁ d ‖w‖ := by
  rw [uUpdateScalar_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (uUpdateRadius_nonneg metric hβ₁ hd (norm_nonneg w))]
  by_cases hw : w = 0
  · simp [hw, hc₀]
  · rw [sgnWith_of_ne_zero c₀ hw, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw), mul_one]

private lemma uUpdateRadius_agm_ge_div {β₁ d r : ℝ} (hβ₁ : 0 < β₁) (hr : 0 ≤ r) :
    Real.sqrt d / (1 + β₁) ≤ uUpdateRadius .agm β₁ d r := by
  rw [uUpdateRadius_def]
  exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hβ₁.le hr]) (by linarith)

/-- Exact dual reconstruction identity at any `u`-subproblem update: for
`u = uUpdateVec ... (w - β₁⁻¹ • Λ)`, `Λ k = kktLambdaScalar ... (u k) - β₁ * (u k - w k)`. -/
theorem eq_kktLambdaScalar_sub_of_uUpdateVec {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    {m : ℕ} {β₁ : ℝ} (hβ₁ : 0 < β₁) {d : Fin (m * m) → ℝ} (hd : ∀ k, 0 ≤ d k)
    (w Λ : EuclideanSpace ℂ (Fin (m * m))) (k : Fin (m * m)) :
    let u := uUpdateVec c₀ metric β₁ d (w - β₁⁻¹ • Λ)
    Λ k = kktLambdaScalar metric β₁ (d k) (u k) - (β₁ : ℂ) * (u k - w k) := by
  dsimp only
  set w' := w - β₁⁻¹ • Λ
  set u := uUpdateVec c₀ metric β₁ d w'
  have hkkt := uUpdateVec_kkt_eq hc₀ metric hβ₁ hd w Λ
  have hdiff_coord : (Λ + β₁ • (u - w)) k = Λ k + (β₁ : ℂ) * (u k - w k) := by
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Complex.real_smul]
  have hsign_mul_norm : ∀ (z s : ℂ), s ∈ signSet z → s * (‖z‖ : ℂ) = z := fun z s hs ↦ by
    rcases mem_signSet_iff.mp hs with ⟨rfl, _⟩ | ⟨hz, rfl⟩
    · simp
    · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  cases metric with
  | agm =>
    rcases hkkt with ⟨s, hs_mem, hs_eq⟩
    have hk := hs_eq k
    rw [hdiff_coord] at hk
    have hΛ_eq : Λ k = -(s k * ((‖u k‖ - Real.sqrt (d k) : ℝ) : ℂ)) - (β₁ : ℂ) * (u k - w k) :=
      eq_sub_of_add_eq (add_eq_zero_iff_neg_eq.mp (by linear_combination hk)).symm
    rw [hΛ_eq]
    congr 1
    by_cases hdk : d k = 0
    · rw [kktLambdaScalar_def]
      simp only [hdk, ↓reduceIte, Real.sqrt_zero, sub_zero]
      rw [hsign_mul_norm (u k) (s k) (hs_mem k)]
    · have hdk_pos : 0 < d k := lt_of_le_of_ne (hd k) (Ne.symm hdk)
      have hrad_ge : Real.sqrt (d k) / (1 + β₁) ≤ ‖u k‖ := by
        change Real.sqrt (d k) / (1 + β₁) ≤ ‖uUpdateScalar c₀ .agm β₁ (d k) (w' k)‖
        rw [norm_uUpdateScalar_eq' hc₀ .agm hβ₁ (hd k) (w' k)]
        exact uUpdateRadius_agm_ge_div hβ₁ (norm_nonneg _)
      have hpos_div : 0 < Real.sqrt (d k) / (1 + β₁) :=
        div_pos (Real.sqrt_pos.mpr hdk_pos) (by linarith)
      have hu_ge_half : Real.sqrt (d k) / (2 * (1 + β₁)) ≤ ‖u k‖ := by
        have h1 : Real.sqrt (d k) / (2 * (1 + β₁)) ≤ Real.sqrt (d k) / (1 + β₁) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.sqrt_pos.mpr hdk_pos]
        exact h1.trans hrad_ge
      have hu_pos : 0 < ‖u k‖ := lt_of_lt_of_le hpos_div hrad_ge
      have hu_ne : u k ≠ 0 := norm_pos_iff.mp hu_pos
      have hs_eq' : s k = u k / (‖u k‖ : ℂ) :=
        (mem_signSet_iff.mp (hs_mem k)).resolve_left (fun h ↦ hu_ne h.1) |>.2
      rw [kktLambdaScalar_def]
      simp only [hdk, ↓reduceIte, max_eq_left hu_ge_half]
      rw [hs_eq', Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
      have huc : (‖u k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      field_simp [huc]
  | ipm =>
    rcases hkkt with ⟨hne0, s, hs_mem, hs_eq⟩
    have hk := hs_eq k
    rw [hdiff_coord] at hk
    have hΛ_eq : Λ k = -(s k * ((if d k = 0 then ‖u k‖
        else ‖u k‖ - d k / ‖u k‖ : ℝ) : ℂ)) - (β₁ : ℂ) * (u k - w k) :=
      eq_sub_of_add_eq (add_eq_zero_iff_neg_eq.mp (by linear_combination hk)).symm
    rw [hΛ_eq]
    congr 1
    by_cases hdk : d k = 0
    · rw [kktLambdaScalar_def]
      simp only [hdk, ↓reduceIte]
      rw [hsign_mul_norm (u k) (s k) (hs_mem k)]
    · have hdk_pos : 0 < d k := lt_of_le_of_ne (hd k) (Ne.symm hdk)
      have hu_ne : u k ≠ 0 := hne0 k hdk_pos
      have hu_pos : 0 < ‖u k‖ := norm_pos_iff.mpr hu_ne
      have hrad_ge : Real.sqrt (d k / (1 + β₁)) ≤ ‖u k‖ := by
        change Real.sqrt (d k / (1 + β₁)) ≤ ‖uUpdateScalar c₀ .ipm β₁ (d k) (w' k)‖
        rw [norm_uUpdateScalar_eq' hc₀ .ipm hβ₁ (hd k) (w' k)]
        exact uUpdateRadius_ipm_ge_sqrt_div hβ₁ (hd k) (norm_nonneg _)
      have hu_ge_half : Real.sqrt (d k / (1 + β₁)) / 2 ≤ ‖u k‖ :=
        (half_le_self (Real.sqrt_nonneg _)).trans hrad_ge
      have hs_eq' : s k = u k / (‖u k‖ : ℂ) :=
        (mem_signSet_iff.mp (hs_mem k)).resolve_left (fun h ↦ hu_ne h.1) |>.2
      rw [kktLambdaScalar_def]
      simp only [hdk, ↓reduceIte, max_eq_left hu_ge_half]
      rw [hs_eq', Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
        Complex.ofReal_div, Complex.ofReal_pow]
      have huc : (‖u k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      field_simp [huc]

private lemma uniformContinuousOn_kktLambdaVec_closedBall {m : ℕ} (metric : FidelityMetric)
    {β₁ : ℝ} (hβ₁ : 0 < β₁) {d : Fin (m * m) → ℝ} (hd : ∀ k, 0 ≤ d k) (R : ℝ) :
    UniformContinuousOn (kktLambdaVec metric β₁ d)
      (Metric.closedBall (0 : EuclideanSpace ℂ (Fin (m * m))) R) :=
  (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m * m))) R).uniformContinuousOn_of_continuous
    (continuous_kktLambdaVec metric hβ₁ hd).continuousOn

private lemma norm_probeMaskMul_sub_le' {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : IsBinarySubwindowMask S)
    {M : ℝ} {ω₁ ω₂ : EuclideanSpace ℂ (Fin (m * m))}
    {z₁ z₂ : EuclideanSpace ℂ (Fin (n * n))}
    (hω₂ : ‖ω₂‖ ≤ M) (hz₁ : ‖z₁‖ ≤ M) :
    ‖probeMaskMul S ω₁ z₁ - probeMaskMul S ω₂ z₂‖ ≤ M * ‖ω₁ - ω₂‖ + M * ‖z₁ - z₂‖ := by
  have hsplit : probeMaskMul S ω₁ z₁ - probeMaskMul S ω₂ z₂ =
      vecMul (ω₁ - ω₂) (maskMul S z₁) + vecMul ω₂ (maskMul S (z₁ - z₂)) := by
    simp only [probeMaskMul_def, map_sub, sub_vecMul, vecMul_sub]
    abel
  rw [hsplit]
  have h1 : ‖vecMul (ω₁ - ω₂) (maskMul S z₁)‖ ≤ M * ‖ω₁ - ω₂‖ := by
    calc ‖vecMul (ω₁ - ω₂) (maskMul S z₁)‖
        ≤ linfNorm (ω₁ - ω₂) * ‖maskMul S z₁‖ := norm_vecMul_le_linfNorm_mul _ _
      _ ≤ ‖ω₁ - ω₂‖ * ‖z₁‖ :=
          mul_le_mul (linfNorm_le_norm _) (hS.norm_maskMul_le z₁) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖ω₁ - ω₂‖ * M := mul_le_mul_of_nonneg_left hz₁ (norm_nonneg _)
      _ = M * ‖ω₁ - ω₂‖ := mul_comm _ _
  have h2 : ‖vecMul ω₂ (maskMul S (z₁ - z₂))‖ ≤ M * ‖z₁ - z₂‖ := by
    calc ‖vecMul ω₂ (maskMul S (z₁ - z₂))‖
        ≤ linfNorm ω₂ * ‖maskMul S (z₁ - z₂)‖ := norm_vecMul_le_linfNorm_mul _ _
      _ ≤ ‖ω₂‖ * ‖z₁ - z₂‖ :=
          mul_le_mul (linfNorm_le_norm _) (hS.norm_maskMul_le _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ M * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hω₂ (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Almost-sure vanishing of the discrepancy between the exact `ω`-gradient
`gradOmegaAugLagrangian m n N S β₁ (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ`
and the continuous primal-only surrogate
`gradOmegaOfPrimal m n N metric S d β₁ (run t ω₀).ω (run t ω₀).z`. -/
theorem ae_tendsto_gradOmega_sub_primal {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    (m n N b : ℕ) [NeZero m] [NeZero n] (hb0 : 0 < b) (hbN : b ≤ N)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (h_iid : IsIIDSample batch (uniformBatchMeasure N b) μ)
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch h_iid.measurable pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 ≤ C) (hRd : 0 ≤ R_dual)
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
    (hδω_sq : Summable (fun t ↦ δω t ^ 2)) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    ∀ᵐ ω₀ ∂μ,
      let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      Tendsto (fun t ↦
        gradOmegaAugLagrangian m n N S β₁
          (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ -
        gradOmegaOfPrimal m n N metric S d β₁ (run t ω₀).ω (run t ω₀).z) atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := h_iid.isProbabilityMeasure_left
  obtain ⟨M, _, _, _, hM_pos, _, _, _, hpt_bdd, _, _, _⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch h_iid.measurable pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
  have hprimal := ae_tendsto_primal_and_lastVisit m n N b hb0 hbN hc₀ metric S hS hd hlam hα0
    hβ₁ hβ₂ δω δz gOmega gZ batch h_iid pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    hδω_sq hδz_sq
  have hres := ae_tendsto_u_v_dual_residues m n N b hb0 hbN hc₀ metric S hS hd hlam hα0 hβ₁
    hβ₂ δω δz gOmega gZ batch h_iid pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    hδω_sq hδz_sq
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  let R := max M (C ^ 2)
  filter_upwards [hprimal, hres] with ω₀
    ⟨hω_step, hz_step, hvisit, hω_lv, hz_lv⟩ ⟨hΛ_step, _, _, _, hu_dft, hu_step⟩
  have heq_grad_sub : ∀ t,
      gradOmegaAugLagrangian m n N S β₁
        (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ -
      gradOmegaOfPrimal m n N metric S d β₁ (run t ω₀).ω (run t ω₀).z =
        -∑ j : Fin N, β₁ • vecMul (vecConj (maskMul (S j) (run t ω₀).z))
          ((dftEquiv m).symm
            (((run (t + 1) ω₀).u j -
                dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) +
              β₁⁻¹ • ((run t ω₀).Λ j - kktLambdaVec metric β₁ (d j)
                (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))))) := fun t ↦ by
    rw [gradOmegaOfPrimal_def, gradOmegaAugLagrangian_def, gradOmegaAugLagrangian_def,
      sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, ← vecMul_sub]
    congr 2
    rw [sub_sub_sub_cancel_right, ← map_sub]
    exact congrArg (dftEquiv m).symm (by dsimp only; rw [smul_sub]; abel)
  have hcoord_err : ∀ j : Fin N,
      Tendsto (fun t ↦ (run (t + 1) ω₀).u j -
        dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (run t ω₀).Λ j -
        kktLambdaVec metric β₁ (d j)
          (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))) atTop (𝓝 0) := by
    intro j
    have hu1_diff : Tendsto (fun t ↦ (run (t + 1) ω₀).u j -
        dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) atTop (𝓝 0) := by
      have hid : (fun t ↦ (run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) = fun t ↦
          ((run (t + 1) ω₀).u j - (run t ω₀).u j) +
            ((run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) :=
        funext fun t ↦ by abel
      rw [hid]
      have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
        j).tendsto 0).comp hu_step
      simpa only [Function.comp_def, PiLp.sub_apply, PiLp.zero_apply, add_zero] using
        h1.add (hu_dft j)
    refine ⟨hu1_diff, ?_⟩
    let s := fun t ↦ lastVisitSucc j (fun k ↦ batch k ω₀) (t + 1)
    have hs_top : Tendsto s atTop atTop := (hvisit j).comp (tendsto_add_atTop_nat 1)
    have hpos_ev : ∀ᶠ t in atTop, 0 < s t := hs_top.eventually (eventually_gt_atTop 0)
    have hτ_top : Tendsto (fun t ↦ s t - 1) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun K ↦ ?_
      obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hs_top (K + 1)
      exact ⟨T, fun t ht ↦ by have := hT t ht; omega⟩
    have hΛ_step_j : Tendsto (fun τ ↦ (run (τ + 1) ω₀).Λ j - (run τ ω₀).Λ j) atTop (𝓝 0) := by
      have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
        j).tendsto 0).comp hΛ_step
      simpa only [Function.comp_def, PiLp.sub_apply, PiLp.zero_apply] using h1
    have hΛ_t_τ : Tendsto (fun t ↦ (run t ω₀).Λ j - (run (s t - 1) ω₀).Λ j) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ᶠ t in atTop,
          ‖(run t ω₀).Λ j - (run (s t - 1) ω₀).Λ j‖ ≤
            ‖(run (s t - 1 + 1) ω₀).Λ j - (run (s t - 1) ω₀).Λ j‖ := by
        filter_upwards [hpos_ev] with t ht
        by_cases hj : j ∈ batch t ω₀
        · have hs_eq : s t = t + 1 := by simp [s, lastVisitSucc_succ, hj]
          rw [hs_eq, Nat.add_sub_cancel, sub_self, norm_zero]
          exact norm_nonneg _
        · have hs_eq : s t = lastVisitSucc j (fun k ↦ batch k ω₀) t := by
            simp [s, lastVisitSucc_succ, hj]
          have hΛ_eq := admmRun_lambda_eq_at_lastVisitSucc m n N true c₀ metric S d lam α β₁ β₂
            δω δz gOmega gZ batch pt₀ ω₀ j t
          rw [hΛ_eq, ← hs_eq, Nat.sub_add_cancel ht]
      have hlim : Tendsto (fun t ↦ ‖(run (s t - 1 + 1) ω₀).Λ j - (run (s t - 1) ω₀).Λ j‖)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, norm_zero] using (hΛ_step_j.comp hτ_top).norm
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim
    have hω_t_τ : Tendsto (fun t ↦ (run t ω₀).ω - (run (s t - 1) ω₀).ω) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ᶠ t in atTop,
          ‖(run t ω₀).ω - (run (s t - 1) ω₀).ω‖ ≤
            ‖(run (s t - 1 + 1) ω₀).ω - (run (s t - 1) ω₀).ω‖ +
            ‖(run t ω₀).ω - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω‖ := by
        filter_upwards [hpos_ev] with t ht
        by_cases hj : j ∈ batch t ω₀
        · have hs_eq : s t = t + 1 := by simp [s, lastVisitSucc_succ, hj]
          rw [hs_eq, Nat.add_sub_cancel, sub_self, norm_zero]
          exact add_nonneg (norm_nonneg _) (norm_nonneg _)
        · have hs_eq : s t = lastVisitSucc j (fun k ↦ batch k ω₀) t := by
            simp [s, lastVisitSucc_succ, hj]
          have htri : ‖(run t ω₀).ω - (run (s t - 1) ω₀).ω‖ ≤
              ‖(run t ω₀).ω - (run (s t) ω₀).ω‖ + ‖(run (s t) ω₀).ω - (run (s t - 1) ω₀).ω‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have h1 : ‖(run t ω₀).ω - (run (s t) ω₀).ω‖ =
              ‖(run t ω₀).ω - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω‖ := by
            rw [hs_eq]
          have h2 : ‖(run (s t) ω₀).ω - (run (s t - 1) ω₀).ω‖ =
              ‖(run (s t - 1 + 1) ω₀).ω - (run (s t - 1) ω₀).ω‖ := by
            rw [Nat.sub_add_cancel ht]
          linarith
      have hlim : Tendsto (fun t ↦
          ‖(run (s t - 1 + 1) ω₀).ω - (run (s t - 1) ω₀).ω‖ +
            ‖(run t ω₀).ω - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω‖)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, norm_zero, add_zero] using
          (hω_step.comp hτ_top).norm.add (hω_lv j).norm
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim
    have hz_t_τ : Tendsto (fun t ↦ (run t ω₀).z - (run (s t - 1) ω₀).z) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ᶠ t in atTop,
          ‖(run t ω₀).z - (run (s t - 1) ω₀).z‖ ≤
            ‖(run (s t - 1 + 1) ω₀).z - (run (s t - 1) ω₀).z‖ +
            ‖(run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z‖ := by
        filter_upwards [hpos_ev] with t ht
        by_cases hj : j ∈ batch t ω₀
        · have hs_eq : s t = t + 1 := by simp [s, lastVisitSucc_succ, hj]
          rw [hs_eq, Nat.add_sub_cancel, sub_self, norm_zero]
          exact add_nonneg (norm_nonneg _) (norm_nonneg _)
        · have hs_eq : s t = lastVisitSucc j (fun k ↦ batch k ω₀) t := by
            simp [s, lastVisitSucc_succ, hj]
          have htri : ‖(run t ω₀).z - (run (s t - 1) ω₀).z‖ ≤
              ‖(run t ω₀).z - (run (s t) ω₀).z‖ + ‖(run (s t) ω₀).z - (run (s t - 1) ω₀).z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have h1 : ‖(run t ω₀).z - (run (s t) ω₀).z‖ =
              ‖(run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z‖ := by
            rw [hs_eq]
          have h2 : ‖(run (s t) ω₀).z - (run (s t - 1) ω₀).z‖ =
              ‖(run (s t - 1 + 1) ω₀).z - (run (s t - 1) ω₀).z‖ := by
            rw [Nat.sub_add_cancel ht]
          linarith
      have hlim : Tendsto (fun t ↦
          ‖(run (s t - 1 + 1) ω₀).z - (run (s t - 1) ω₀).z‖ +
            ‖(run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z‖)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, norm_zero, add_zero] using
          (hz_step.comp hτ_top).norm.add (hz_lv j).norm
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim
    have hf_diff : Tendsto (fun t ↦
        dftEquiv m (probeMaskMul (S j) (run (s t - 1) ω₀).ω (run (s t - 1) ω₀).z) -
          dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ t,
          ‖dftEquiv m (probeMaskMul (S j) (run (s t - 1) ω₀).ω (run (s t - 1) ω₀).z) -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ ≤
            C * ‖(run (s t - 1) ω₀).ω - (run t ω₀).ω‖ +
              C * ‖(run (s t - 1) ω₀).z - (run t ω₀).z‖ := fun t ↦ by
        rw [← map_sub, (dftEquiv m).norm_map]
        exact norm_probeMaskMul_sub_le' (S j) (hS j) (hbdd_primal _ _).1 (hbdd_primal _ _).2
      have hlim : Tendsto (fun t ↦
          C * ‖(run (s t - 1) ω₀).ω - (run t ω₀).ω‖ +
            C * ‖(run (s t - 1) ω₀).z - (run t ω₀).z‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t ↦ ‖(run (s t - 1) ω₀).ω - (run t ω₀).ω‖) atTop (𝓝 0) := by
          simpa only [norm_sub_rev, norm_zero] using hω_t_τ.norm
        have h2 : Tendsto (fun t ↦ ‖(run (s t - 1) ω₀).z - (run t ω₀).z‖) atTop (𝓝 0) := by
          simpa only [norm_sub_rev, norm_zero] using hz_t_τ.norm
        simpa only [mul_zero, add_zero] using (h1.const_mul C).add (h2.const_mul C)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
    have hu_fτ : Tendsto (fun t ↦ (run (t + 1) ω₀).u j -
        dftEquiv m (probeMaskMul (S j) (run (s t - 1) ω₀).ω (run (s t - 1) ω₀).z))
        atTop (𝓝 0) := by
      have hid : (fun t ↦ (run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (s t - 1) ω₀).ω (run (s t - 1) ω₀).z)) = fun t ↦
          ((run (t + 1) ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) -
            (dftEquiv m (probeMaskMul (S j) (run (s t - 1) ω₀).ω (run (s t - 1) ω₀).z) -
              dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) := funext fun _ ↦ by abel
      rw [hid]
      simpa only [sub_self] using hu1_diff.sub hf_diff
    have hkkt_k_diff : Tendsto (fun t ↦
        kktLambdaVec metric β₁ (d j) ((run (t + 1) ω₀).u j) -
        kktLambdaVec metric β₁ (d j)
          (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))) atTop (𝓝 0) := by
      have huc := uniformContinuousOn_kktLambdaVec_closedBall (m := m) metric hβ₁ (hd j) R
      rw [Metric.uniformContinuousOn_iff] at huc
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hu1_diff δ hδ_pos
      refine ⟨T, fun t ht ↦ ?_⟩
      have hu_mem : (run (t + 1) ω₀).u j ∈
          Metric.closedBall (0 : EuclideanSpace ℂ (Fin (m * m))) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((PiLp.norm_apply_le _ j).trans (hpt_bdd (t + 1) ω₀).1).trans (le_max_left _ _)
      have hf_mem : dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z) ∈
          Metric.closedBall (0 : EuclideanSpace ℂ (Fin (m * m))) R := by
        rw [Metric.mem_closedBall, dist_zero_right, (dftEquiv m).norm_map]
        have hpm : ‖probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z‖ ≤ C ^ 2 := by
          rw [probeMaskMul_def]
          calc ‖vecMul (run t ω₀).ω (maskMul (S j) (run t ω₀).z)‖
              ≤ linfNorm (run t ω₀).ω * ‖maskMul (S j) (run t ω₀).z‖ :=
                norm_vecMul_le_linfNorm_mul _ _
            _ ≤ ‖(run t ω₀).ω‖ * ‖(run t ω₀).z‖ :=
                mul_le_mul (linfNorm_le_norm _) ((hS j).norm_maskMul_le _)
                  (norm_nonneg _) (norm_nonneg _)
            _ ≤ C * C := mul_le_mul (hbdd_primal t ω₀).1 (hbdd_primal t ω₀).2 (norm_nonneg _) hC
            _ = C ^ 2 := (sq C).symm
        exact hpm.trans (le_max_right _ _)
      have hdist : dist ((run (t + 1) ω₀).u j)
          (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) < δ := by
        have h1 := hT t ht
        rwa [dist_zero_right, ← dist_eq_norm] at h1
      rw [dist_zero_right, ← dist_eq_norm]
      exact hδ _ hu_mem _ hf_mem hdist
    have hΛ_τ_eq : ∀ᶠ t in atTop,
        (run (s t - 1) ω₀).Λ j =
          kktLambdaVec metric β₁ (d j) ((run (t + 1) ω₀).u j) -
          β₁ • ((run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (s t - 1) ω₀).ω (run (s t - 1) ω₀).z)) := by
      filter_upwards [hpos_ev] with t ht
      have hj_mem : j ∈ batch (s t - 1) ω₀ := mem_pred_of_lastVisitSucc_pos ht
      obtain ⟨τ, hτ⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      have hτ_sub : s t - 1 = τ := by rw [hτ, Nat.succ_sub_one]
      rw [hτ_sub]
      have hj_mem' : j ∈ batch τ ω₀ := by rwa [← hτ_sub]
      have hu_eq : (run (t + 1) ω₀).u j = uUpdateVec c₀ metric β₁ (d j)
          (dftEquiv m (probeMaskMul (S j) (run τ ω₀).ω (run τ ω₀).z) - β₁⁻¹ • (run τ ω₀).Λ j) := by
        have h1 := admmRun_u_eq_at_lastVisitSucc m n N true c₀ metric S d lam α β₁ β₂ δω δz
          gOmega gZ batch pt₀ ω₀ j (t + 1)
        change (run (t + 1) ω₀).u j = (run (s t) ω₀).u j at h1
        rw [h1, hτ]
        dsimp only [run]
        rw [admmRun_succ, admmStep_u_apply]
        simp only [hj_mem', ↓reduceIte]
      ext k
      have hsc := eq_kktLambdaScalar_sub_of_uUpdateVec hc₀ metric hβ₁ (hd j)
        (dftEquiv m (probeMaskMul (S j) (run τ ω₀).ω (run τ ω₀).z)) ((run τ ω₀).Λ j) k
      dsimp only at hsc
      rw [← hu_eq] at hsc
      simpa [kktLambdaVec_apply, PiLp.sub_apply, PiLp.smul_apply, Complex.real_smul] using hsc
    have hΛ_err : Tendsto (fun t ↦ (run t ω₀).Λ j -
        kktLambdaVec metric β₁ (d j)
          (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))) atTop (𝓝 0) := by
      have hid : ∀ᶠ t in atTop,
          (run t ω₀).Λ j - kktLambdaVec metric β₁ (d j)
            (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) =
          ((run t ω₀).Λ j - (run (s t - 1) ω₀).Λ j) +
            (kktLambdaVec metric β₁ (d j) ((run (t + 1) ω₀).u j) -
              kktLambdaVec metric β₁ (d j)
                (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))) -
            β₁ • ((run (t + 1) ω₀).u j -
              dftEquiv m (probeMaskMul (S j) (run (s t - 1) ω₀).ω (run (s t - 1) ω₀).z)) := by
        filter_upwards [hΛ_τ_eq] with t ht
        rw [ht]; abel
      refine Tendsto.congr' (hid.mono fun _ h ↦ h.symm) ?_
      simpa only [add_zero, sub_zero, smul_zero] using
        ((hΛ_t_τ.add hkkt_k_diff).sub (hu_fτ.const_smul β₁))
    exact hΛ_err
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ t, ‖gradOmegaAugLagrangian m n N S β₁
        (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ -
      gradOmegaOfPrimal m n N metric S d β₁ (run t ω₀).ω (run t ω₀).z‖ ≤
      ∑ j : Fin N, β₁ * C *
        (‖(run (t + 1) ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ +
          β₁⁻¹ * ‖(run t ω₀).Λ j - kktLambdaVec metric β₁ (d j)
            (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))‖) := fun t ↦ by
    rw [heq_grad_sub t, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg hβ₁.le]
    have hconj : linfNorm (vecConj (maskMul (S j) (run t ω₀).z)) ≤ C := by
      rw [linfNorm_le_iff _ hC]
      intro p
      rw [vecConj_apply, norm_star]
      exact ((hS j).norm_maskMul_apply_le_linfNorm _ p).trans
        ((linfNorm_le_norm _).trans (hbdd_primal t ω₀).2)
    have hvm := norm_vecMul_le_linfNorm_mul (vecConj (maskMul (S j) (run t ω₀).z))
      ((dftEquiv m).symm
        (((run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) +
          β₁⁻¹ • ((run t ω₀).Λ j - kktLambdaVec metric β₁ (d j)
            (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)))))
    rw [(dftEquiv m).symm.norm_map] at hvm
    have hdiff : ‖((run (t + 1) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) +
        β₁⁻¹ • ((run t ω₀).Λ j - kktLambdaVec metric β₁ (d j)
          (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)))‖ ≤
        ‖(run (t + 1) ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ +
          β₁⁻¹ * ‖(run t ω₀).Λ j - kktLambdaVec metric β₁ (d j)
            (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ₁.le)]
    calc β₁ * ‖vecMul _ _‖
        ≤ β₁ * (linfNorm (vecConj (maskMul (S j) (run t ω₀).z)) * _) :=
          mul_le_mul_of_nonneg_left hvm hβ₁.le
      _ ≤ β₁ * (C * _) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hconj hdiff (norm_nonneg _) hC) hβ₁.le
      _ = β₁ * C * _ := by ring
  have hsum_lim : Tendsto (fun t ↦ ∑ j : Fin N, β₁ * C *
      (‖(run (t + 1) ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ +
        β₁⁻¹ * ‖(run t ω₀).Λ j - kktLambdaVec metric β₁ (d j)
          (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))‖))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j : Fin N, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have h1 := (hcoord_err j).1.norm
    have h2 := ((hcoord_err j).2.norm).const_mul β₁⁻¹
    simpa only [norm_zero, mul_zero, add_zero] using (h1.add h2).const_mul (β₁ * C)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hsum_lim

end PrimalGradientContinuity

end Papers.arxiv_2301_02386
