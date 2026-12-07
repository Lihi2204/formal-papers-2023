module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v2), https://arxiv.org/abs/2303.05607v2, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.HigherOrderSensitivity
public import Papers.arxiv_2303_05607.PredictorErrorBound

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Intended-Domain Witnesses Across the Full MPC and Predictor–Corrector Pipeline

Concrete, non-degenerate intended-domain instantiations covering `arXiv:2303.05607v2`:
1. **Constrained Parametric NLP (`demoNLP`)**: QP `J(w, p) = (1 / 2) * (w_0 - p_0)^2 + w_1^2`
   with `w_0 + w_1 - (1 + p_0) = 0` and `w_0 ≤ 0`, verifying $C^3$/$C^2$ regularity, KKT, LICQ,
   strict complementarity, SSOSC, `kktMatrix` nonsingularity, Fiacco $C^2$/$C^1$ local branch,
   Theorem 1 Taylor bounds, Algorithm 1 basin, and `tendsto_localKKTRadius_zero`.
2. **Finite-Horizon MPC (`demoMPC`)**: Horizon-2 LQ MPC (`MPCProblem 1 1 1`) with closed-form
   optimal input `demoMPCInput`, feedback policy `demoMPCPolicy` (`IsOptimalPolicy` and
   `Dynamics.IsMPCFeedbackLaw`), and `singleShootingNLP` cost agreement.
3. **Policy & Sublevel Cover (`demoPolicy_predictor_and_corrector_bounds`)**: `SampleRegionCover` on
   `[-1 / 2, 1 / 2]`, exact affine KKT branch `demoBranch`, `demoPolicy`,
   `HasQuadraticPredictorError`, `HasRichParametrization`, Theorem 2, and Algorithm 1 / Theorem 3.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. Constrained Parametric NLP Full-Pipeline Witness (`demoNLP`) -/

section DemoNLPWitness

/-- Concrete 2-variable parametric QP (`n_w = 2`, `n_p = 1`, `n_c = 1`, `n_g = 1`). -/
@[expose] noncomputable def demoNLP : ParametricNLP 2 1 1 1 where
  obj w p := (1 / 2 : ℝ) * (w.ofLp 0 - p.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2
  eqCon _ w p := w.ofLp 0 + w.ofLp 1 - (1 + p.ofLp 0)
  ineqCon _ w _ := w.ofLp 0

/-- Base parameter `p₀ = 0 ∈ ℝ^1`. -/
@[expose] noncomputable def demoP0 : EuclideanSpace ℝ (Fin 1) := 0

/-- Base primal KKT point `w₀^* = (0, 1) ∈ ℝ^2` at `p₀ = 0`. -/
@[expose] noncomputable def demoW0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Base equality multiplier `λ₀^* = -2`. -/
@[expose] def demoLam0 : Fin 1 → ℝ := fun _ ↦ -2

/-- Base inequality multiplier `μ₀^* = 2`. -/
@[expose] def demoMu0 : Fin 1 → ℝ := fun _ ↦ 2

private lemma demoNLP_hasFDerivAt_obj (w : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt (fun x ↦ demoNLP.obj x p)
    ((w.ofLp 0 - p.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (2 * w.ofLp 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) w := by
  let q0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let q1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine (((((q0.hasFDerivAt (x := w)).sub_const (p.ofLp 0)).pow 2).const_mul
    (1 / 2 : ℝ)).fun_add ((q1.hasFDerivAt (x := w)).pow 2)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, q0, q1, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul]; ring

private lemma demoNLP_hasFDerivAt_eqCon (w : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt (fun x ↦ demoNLP.eqCon 0 x p)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) w :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)).fun_add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w))).sub_const (1 + p.ofLp 0)

private lemma demoNLP_hasFDerivAt_ineqCon (w : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt (fun x ↦ demoNLP.ineqCon 0 x p)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt

private lemma demoNLP_hasFDerivAt_lagrangian (w : EuclideanSpace ℝ (Fin 2))
    (lam mu : Fin 1 → ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x ↦ demoNLP.lagrangian x p lam mu)
      ((w.ofLp 0 - p.ofLp 0 + lam 0 + mu 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 * w.ofLp 1 + lam 0) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) w := by
  have hev : (fun x ↦ demoNLP.lagrangian x p lam mu) =
      fun x ↦ demoNLP.obj x p + lam 0 * demoNLP.eqCon 0 x p + mu 0 * demoNLP.ineqCon 0 x p :=
    funext fun x ↦ by simp [Optimization.ParametricNLP.lagrangian_apply]
  refine (hev ▸ (((demoNLP_hasFDerivAt_obj w p).fun_add ((demoNLP_hasFDerivAt_eqCon w p).const_mul
    (lam 0))).fun_add ((demoNLP_hasFDerivAt_ineqCon w p).const_mul (mu 0)))).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

private lemma demoNLP_hasLICQ_at (w : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 1)) :
    demoNLP.HasLICQ w p := by
  rw [demoNLP.hasLICQ_iff, Optimization.ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]
  intro lam mu _ hsum
  have h0 := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single 0 1)) hsum
  have h1 := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single 1 1)) hsum
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_apply, smul_apply,
    (demoNLP_hasFDerivAt_eqCon w p).fderiv, (demoNLP_hasFDerivAt_ineqCon w p).fderiv, smul_eq_mul,
    zero_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one] at h0 h1
  exact ⟨funext fun i ↦ by fin_cases i; change lam 0 = 0; linarith,
    funext fun j ↦ by fin_cases j; change mu 0 = 0; linarith⟩

private lemma demoNLP_hasSSOSC_at (w : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin 1 → ℝ)
    (p : EuclideanSpace ℝ (Fin 1)) : demoNLP.HasSSOSC w lam mu p := by
  rw [demoNLP.hasSSOSC_iff, Optimization.ParametricNLP.hasSOSC_iff]
  intro d _ hd_ne
  let q0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let q1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ (fun x ↦ demoNLP.lagrangian x p lam mu) y)
      (q0.smulRight q0 + ((2 : ℝ) • q1).smulRight q1) w := by
    rw [(funext fun y ↦ (demoNLP_hasFDerivAt_lagrangian y lam mu p).fderiv :
      (fun y ↦ fderiv ℝ (fun x ↦ demoNLP.lagrangian x p lam mu) y) = _)]
    refine (((((q0.hasFDerivAt (x := w)).sub_const (p.ofLp 0)).add_const
      (lam 0 + mu 0)).smul_const q0).fun_add ((((q1.hasFDerivAt (x := w)).const_mul
      (2 : ℝ)).add_const (lam 0)).smul_const q1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, smul_apply, q0, q1, PiLp.proj_apply, smul_eq_mul]; ring)
  rw [h2.fderiv]; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, q0, q1,
    PiLp.proj_apply, smul_eq_mul]
  have hsq : 0 < (d.ofLp 0) ^ 2 + (d.ofLp 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : d.ofLp 0 = 0 := by nlinarith [sq_nonneg (d.ofLp 0), sq_nonneg (d.ofLp 1)]
    have h1 : d.ofLp 1 = 0 := by nlinarith [sq_nonneg (d.ofLp 0), sq_nonneg (d.ofLp 1)]
    apply hd_ne; ext r; fin_cases r <;> simp [h0, h1]
  nlinarith [sq_nonneg (d.ofLp 0), sq_nonneg (d.ofLp 1)]

/-- `demoNLP` satisfies joint $C^3$ regularity at `(demoW0, demoP0)`. -/
theorem demoNLP_hasC3Regularity : demoNLP.HasC3Regularity demoW0 demoP0 := by
  let pW0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  let pW1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  let pP0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  exact ⟨(((contDiff_const.mul ((pW0.contDiff.sub pP0.contDiff).pow 2)).add
      (pW1.contDiff.pow 2) : ContDiff ℝ ⊤ _).of_le (by norm_num)).contDiffAt,
    fun i ↦ by fin_cases i; exact (((pW0.contDiff.add pW1.contDiff).sub
      (contDiff_const.add pP0.contDiff) : ContDiff ℝ ⊤ _).of_le (by norm_num)).contDiffAt,
    fun j ↦ by fin_cases j; exact ((pW0.contDiff : ContDiff ℝ ⊤ _).of_le
      (by norm_num)).contDiffAt⟩

/-- `demoNLP` satisfies joint $C^2$ regularity at `(demoW0, demoP0)`. -/
theorem demoNLP_hasC2Regularity : demoNLP.HasC2Regularity demoW0 demoP0 :=
  demoNLP_hasC3Regularity.hasC2Regularity

/-- `demoNLP` has active inequality finset `{0}` at `(demoW0, demoP0)`. -/
theorem demoNLP_activeFinset : demoNLP.activeFinset demoW0 demoP0 = {0} := by
  ext j; fin_cases j; simp [ParametricNLP.mem_activeFinset_iff, demoNLP, demoW0]

/-- `(demoW0, demoLam0, demoMu0)` is a KKT point of `demoNLP` at `demoP0`. -/
theorem demoNLP_isKKTPoint : demoNLP.IsKKTPoint demoW0 demoLam0 demoMu0 demoP0 := by
  rw [demoNLP.isKKTPoint_iff]
  refine ⟨⟨fun i ↦ by fin_cases i; simp [demoNLP, demoP0, demoW0],
    fun j ↦ by fin_cases j; simp [demoNLP, demoW0]⟩, fun j ↦ by fin_cases j; norm_num [demoMu0],
    fun j ↦ by fin_cases j; simp [demoNLP, demoW0], PiLp.ext fun r ↦ ?_⟩
  rw [PiLp.zero_apply, ParametricNLP.lagrangianGrad_def, ← coordDerivW_eq_gradient_apply,
    coordDerivW_def, (demoNLP_hasFDerivAt_lagrangian demoW0 demoLam0 demoMu0 demoP0).fderiv]
  fin_cases r <;> simp [demoP0, demoLam0, demoMu0, demoW0]

/-- `demoNLP` satisfies LICQ at `(demoW0, demoP0)`. -/
theorem demoNLP_hasLICQ : demoNLP.HasLICQ demoW0 demoP0 := demoNLP_hasLICQ_at demoW0 demoP0

/-- `demoNLP` satisfies strict complementarity at `(demoW0, demoMu0, demoP0)`. -/
theorem demoNLP_hasStrictComplementarity :
    demoNLP.HasStrictComplementarity demoW0 demoMu0 demoP0 := by
  rw [demoNLP.hasStrictComplementarity_iff]; intro j hj
  rw [demoNLP_activeFinset, Finset.mem_singleton] at hj; subst hj; norm_num [demoMu0]

/-- `demoNLP` satisfies SSOSC at `(demoW0, demoLam0, demoMu0, demoP0)`. -/
theorem demoNLP_hasSSOSC : demoNLP.HasSSOSC demoW0 demoLam0 demoMu0 demoP0 :=
  demoNLP_hasSSOSC_at demoW0 demoLam0 demoMu0 demoP0

private lemma demoNLP_kktMatrix_isUnit_base :
    IsUnit (kktMatrix demoNLP ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0 demoP0) := by
  have h := kktMatrix_isUnit_of_hasLICQ_hasSSOSC demoNLP demoNLP_hasC2Regularity.contDiffAt_obj_x
    demoNLP_hasC2Regularity.contDiffAt_eqCon_x demoNLP_hasC2Regularity.contDiffAt_ineqCon_x
    (fun j hj ↦ absurd (demoNLP_activeFinset ▸ Finset.mem_singleton_self 0)
      (by fin_cases j; exact hj))
    demoNLP_hasLICQ demoNLP_hasSSOSC
  rwa [demoNLP_activeFinset] at h

/-- **Full-pipeline verification on `demoNLP`**: jointly instantiates `kktMatrix` nonsingularity,
Fiacco's $C^2$/$C^1$ local branch, Theorem 1 Taylor bounds, Algorithm 1 basin,
  and vanishing radius. -/
theorem demoNLP_joint_regularity_and_pipeline :
    IsUnit (kktMatrix demoNLP {0} demoW0 demoLam0 demoMu0 demoP0) ∧
      (∃ (sStar : EuclideanSpace ℝ (Fin 1) → ActiveState 2 1 ({0} : Finset (Fin 1))) (L_s : ℝ)
        (U : Set (EuclideanSpace ℝ (Fin 1))) (V : Set (ActiveState 2 1 ({0} : Finset (Fin 1)))),
        0 < L_s ∧ IsOpen U ∧ demoP0 ∈ U ∧ IsOpen V ∧
        ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0 ∈ V ∧
        sStar demoP0 = ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0 ∧
        ContDiffOn ℝ 2 sStar U ∧ ContDiffOn ℝ 1 sStar U ∧ HasStrictFDerivAt sStar
          (sensitivityMatrix demoNLP {0} demoW0 demoLam0 demoMu0
            demoP0).toEuclideanLin.toContinuousLinearMap demoP0 ∧
        Tendsto (fun Δp : EuclideanSpace ℝ (Fin 1) ↦ ‖sStar (demoP0 + Δp) -
          linearPredictor demoNLP {0} demoW0 demoLam0 demoMu0 demoP0 Δp‖ / ‖Δp‖)
          (𝓝[≠] 0) (𝓝 0) ∧
        ∀ p ∈ U, compactKKTMap demoNLP {0} (sStar p) p = 0 ∧ demoNLP.IsKKTPoint (stateW (sStar p))
          (stateLam (sStar p)) (stateMu (sStar p)) p ∧
          demoNLP.activeFinset (stateW (sStar p)) p = {0} ∧ demoNLP.HasLICQ (stateW (sStar p)) p ∧
          demoNLP.HasStrictComplementarity (stateW (sStar p)) (stateMu (sStar p)) p ∧
          demoNLP.HasSSOSC (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
          Optimization.IsStrictLocalMinOn (fun x ↦ demoNLP.obj x p) (demoNLP.feasibleSet p)
            (stateW (sStar p)) ∧ Optimization.IsIsolatedLocalMinOn (fun x ↦ demoNLP.obj x p)
            (demoNLP.feasibleSet p) (stateW (sStar p)) ∧
          ‖sStar p - ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0‖ ≤
            L_s * ‖p - demoP0‖ ∧ (∀ s ∈ V, compactKKTMap demoNLP {0} s p = 0 ↔ s = sStar p)) ∧
      (∃ (sStar : EuclideanSpace ℝ (Fin 1) → ActiveState 2 1 ({0} : Finset (Fin 1)))
        (r : ℝ) (L_d : NNReal), 0 < r ∧
        sStar demoP0 = ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0 ∧
        ContDiffOn ℝ 2 sStar (closedBall demoP0 r) ∧
        ∀ Δp : EuclideanSpace ℝ (Fin 1), ‖Δp‖ ≤ r → demoNLP.IsKKTPoint
          (stateW (sStar (demoP0 + Δp))) (stateLam (sStar (demoP0 + Δp)))
          (stateMu (sStar (demoP0 + Δp))) (demoP0 + Δp) ∧
          demoNLP.activeFinset (stateW (sStar (demoP0 + Δp))) (demoP0 + Δp) = {0} ∧
          ‖sStar (demoP0 + Δp) - linearPredictor demoNLP {0}
            demoW0 demoLam0 demoMu0 demoP0 Δp‖ ≤ ((L_d : ℝ) / 2) * ‖Δp‖ ^ 2) ∧
      (∃ (sStar : EuclideanSpace ℝ (Fin 1) → ActiveState 2 1 ({0} : Finset (Fin 1)))
        (ρ r_loc : ℝ), 0 < ρ ∧ 0 < r_loc ∧
        sStar demoP0 = ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0 ∧
        ∀ Δp : EuclideanSpace ℝ (Fin 1), ‖Δp‖ ≤ ρ → demoNLP.IsKKTPoint
          (stateW (sStar (demoP0 + Δp))) (stateLam (sStar (demoP0 + Δp)))
          (stateMu (sStar (demoP0 + Δp))) (demoP0 + Δp) ∧
          demoNLP.activeFinset (stateW (sStar (demoP0 + Δp))) (demoP0 + Δp) = {0} ∧
          Tendsto (augmentSampleState demoNLP {0} demoW0 demoLam0 demoMu0 demoP0 Δp)
            atTop (𝓝 (sStar (demoP0 + Δp))) ∧
          ∀ ε_tol > 0, ∃ k : ℕ, augmentSampleState demoNLP {0} demoW0 demoLam0 demoMu0 demoP0 Δp k ∈
            localKKTSublevelSet demoNLP {0} (demoP0 + Δp) (sStar (demoP0 + Δp)) r_loc ε_tol) ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        Tendsto (fun ε_tol ↦ localKKTRadius demoNLP {0} demoP0
          (ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0)
          (ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0) δ ε_tol)
          (𝓝[≥] 0) (𝓝 0)) := by
  have hBranch := exists_local_kkt_branch_contDiff2 demoNLP demoNLP_hasC3Regularity
    demoNLP_isKKTPoint demoNLP_hasLICQ demoNLP_hasSSOSC demoNLP_hasStrictComplementarity
  have hQuad := exists_quadratic_predictor_error_of_contDiff3 demoNLP demoNLP_hasC3Regularity
    demoNLP_isKKTPoint demoNLP_hasLICQ demoNLP_hasSSOSC demoNLP_hasStrictComplementarity
  have hBasin := exists_predictorCorrector_basin_of_contDiff3 demoNLP demoNLP_hasC3Regularity
    demoNLP_isKKTPoint demoNLP_hasLICQ demoNLP_hasSSOSC demoNLP_hasStrictComplementarity
  rw [demoNLP_activeFinset] at hBranch hQuad hBasin
  obtain ⟨sStar₁, L_s, U, V, hLs, hU, hpU, hV, hsV, hs0₁, hcd2₁, hsd₁, hprop₁⟩ := hBranch
  let sBase := ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0
  have hmu : stateMu sBase = demoMu0 := by ext j; fin_cases j; simp [sBase]
  exact ⟨demoNLP_kktMatrix_isUnit_base, ⟨sStar₁, L_s, U, V, hLs, hU, hpU, hV, hsV, hs0₁, hcd2₁,
    hcd2₁.of_le (by norm_num), hsd₁, linearPredictor_first_order_taylor demoNLP {0} hs0₁
      hsd₁.hasFDerivAt, hprop₁⟩, hQuad, hBasin, tendsto_localKKTRadius_zero demoNLP demoP0 sBase
    (by simp [sBase, demoNLP_activeFinset]) demoNLP_hasC2Regularity.contDiffAt_obj_x
    demoNLP_hasC2Regularity.contDiffAt_eqCon_x demoNLP_hasC2Regularity.contDiffAt_ineqCon_x
    (by simpa [sBase] using demoNLP_hasLICQ) (by simpa [sBase, hmu] using demoNLP_isKKTPoint)
    (by simpa [sBase, hmu] using demoNLP_hasStrictComplementarity)
    (by simpa [sBase, hmu] using demoNLP_hasSSOSC)⟩

end DemoNLPWitness

/-! ### 2. Concrete Finite-Horizon MPC Witness (`demoMPC`) -/

section DemoMPCWitness

/-- Concrete horizon-2 LQ discrete-time MPC problem (`n_x = 1`, `n_u = 1`, `n_d = 1`). -/
@[expose] noncomputable def demoMPC : MPCProblem 1 1 1 where
  horizon := 2; stageCost _ u := (u.ofLp 0) ^ 2; terminalCost x := (x.ofLp 0) ^ 2
  dynamics x u d := x + u + d; stateSet := Set.univ; inputSet := Set.univ; terminalSet := Set.univ

/-- Closed-form globally optimal control sequence `u_0^* = u_1^* = -(x_0 + 2 d) / 3`. -/
@[expose] noncomputable def demoMPCInput (x₀ d : EuclideanSpace ℝ (Fin 1)) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ -(x₀.ofLp 0 + 2 * d.ofLp 0) / 3

/-- Closed-form optimal MPC feedback law `π^*(x_0, d) = -(x_0 + 2 d) / 3` for `demoMPC`. -/
@[expose] noncomputable def demoMPCPolicy
    (x₀ d : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := demoMPCInput x₀ d 0

private lemma demoMPC_horizonCost_apply (x₀ d : EuclideanSpace ℝ (Fin 1))
    (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    demoMPC.horizonCost x₀ d u = ((u 0).ofLp 0) ^ 2 + ((u 1).ofLp 0) ^ 2 +
      (x₀.ofLp 0 + (u 0).ofLp 0 + (u 1).ofLp 0 + 2 * d.ofLp 0) ^ 2 := by
  have hs1 : demoMPC.stateSeq x₀ d u 1 = x₀ + u (0 : Fin 2) + d :=
    demoMPC.stateSeq_succ_lt x₀ d u (k := 0) (by decide)
  have hs2 : demoMPC.stateSeq x₀ d u 2 = demoMPC.stateSeq x₀ d u 1 + u (1 : Fin 2) + d :=
    demoMPC.stateSeq_succ_lt x₀ d u (k := 1) (by decide)
  change (∑ k : Fin 2, ((u k).ofLp 0) ^ 2) + ((demoMPC.stateSeq x₀ d u 2).ofLp 0) ^ 2 = _
  rw [Fin.sum_univ_two, hs2, hs1]; simp only [PiLp.add_apply]; ring

/-- **Finite-horizon MPC optimality and single-shooting NLP verification (`demoMPC`)**. -/
theorem demoMPC_optimal_and_singleShooting :
    (∀ x₀ d : EuclideanSpace ℝ (Fin 1), demoMPC.IsOptimalInputSeq x₀ d (demoMPCInput x₀ d) ∧
      (∀ u, demoMPC.IsOptimalInputSeq x₀ d u → u = demoMPCInput x₀ d) ∧
      demoMPC.optimalValue x₀ d = (x₀.ofLp 0 + 2 * d.ofLp 0) ^ 2 / 3) ∧
    demoMPC.IsOptimalPolicy demoMPCPolicy (by decide : 0 < demoMPC.horizon) ∧
    (∀ d : EuclideanSpace ℝ (Fin 1), Dynamics.IsMPCFeedbackLaw (fun x v ↦ demoMPC.dynamics x v d)
      demoMPC.stageCost demoMPC.terminalCost Set.univ (demoMPC.stateSet ×ˢ demoMPC.inputSet)
      demoMPC.terminalSet demoMPC.horizon (by decide : 1 ≤ demoMPC.horizon)
      (fun x₀ ↦ demoMPCPolicy x₀ d)) ∧
    (∀ (x₀ d : EuclideanSpace ℝ (Fin 1)) (u : Fin demoMPC.horizon → EuclideanSpace ℝ (Fin 1)),
      (demoMPC.singleShootingNLP Fin.elim0).obj
          (packInputSeq demoMPC.horizon 1 u) (packStateParam 1 1 x₀ d) =
        demoMPC.horizonCost x₀ d u ∧
      (demoMPC.singleShootingNLP Fin.elim0).obj
          (packInputSeq demoMPC.horizon 1 (demoMPCInput x₀ d)) (packStateParam 1 1 x₀ d) =
        demoMPC.optimalValue x₀ d) := by
  have hOpt : ∀ x₀ d : EuclideanSpace ℝ (Fin 1),
    demoMPC.IsOptimalInputSeq x₀ d (demoMPCInput x₀ d) ∧
      (∀ u, demoMPC.IsOptimalInputSeq x₀ d u → u = demoMPCInput x₀ d) ∧
      demoMPC.optimalValue x₀ d = (x₀.ofLp 0 + 2 * d.ofLp 0) ^ 2 / 3 := fun x₀ d ↦ by
    have hid : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1), demoMPC.horizonCost x₀ d u =
        (x₀.ofLp 0 + 2 * d.ofLp 0) ^ 2 / 3 + (1 / 2 : ℝ) * ((u 0).ofLp 0 - (u 1).ofLp 0) ^ 2 +
        (3 / 2 : ℝ) * ((u 0).ofLp 0 + (u 1).ofLp 0 + 2 * (x₀.ofLp 0 + 2 * d.ofLp 0) / 3) ^ 2 :=
      fun u ↦ by rw [demoMPC_horizonCost_apply]; ring
    have hopt : demoMPC.horizonCost x₀ d (demoMPCInput x₀ d) =
        (x₀.ofLp 0 + 2 * d.ofLp 0) ^ 2 / 3 := by
      rw [demoMPC_horizonCost_apply]; simp only [demoMPCInput]; ring
    have ho : demoMPC.IsOptimalInputSeq x₀ d (demoMPCInput x₀ d) :=
      ⟨⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _, Set.mem_univ _⟩, fun u _ ↦ by
        let u2 : Fin 2 → EuclideanSpace ℝ (Fin 1) := u
        have hnn : 0 ≤ (1 / 2 : ℝ) * ((u2 0).ofLp 0 - (u2 1).ofLp 0) ^ 2 + (3 / 2 : ℝ) *
            ((u2 0).ofLp 0 + (u2 1).ofLp 0 + 2 * (x₀.ofLp 0 + 2 * d.ofLp 0) / 3) ^ 2 := by
          positivity
        change demoMPC.horizonCost x₀ d (demoMPCInput x₀ d) ≤ demoMPC.horizonCost x₀ d u2
        linarith [hid u2]⟩
    refine ⟨ho, fun u hu ↦ ?_, (demoMPC.optimalValue_eq_of_isOptimalInputSeq ho).trans hopt⟩
    let u2 : Fin 2 → EuclideanSpace ℝ (Fin 1) := u
    have hle : demoMPC.horizonCost x₀ d u2 ≤ demoMPC.horizonCost x₀ d (demoMPCInput x₀ d) :=
      hu.2 (demoMPCInput x₀ d) ho.1
    have h0 : (u2 0).ofLp 0 - (u2 1).ofLp 0 = 0 := by
      nlinarith [hid u2, sq_nonneg ((u2 0).ofLp 0 - (u2 1).ofLp 0),
        sq_nonneg ((u2 0).ofLp 0 + (u2 1).ofLp 0 + 2 * (x₀.ofLp 0 + 2 * d.ofLp 0) / 3)]
    have h1 : (u2 0).ofLp 0 + (u2 1).ofLp 0 + 2 * (x₀.ofLp 0 + 2 * d.ofLp 0) / 3 = 0 := by
      nlinarith [hid u2, sq_nonneg ((u2 0).ofLp 0 - (u2 1).ofLp 0),
        sq_nonneg ((u2 0).ofLp 0 + (u2 1).ofLp 0 + 2 * (x₀.ofLp 0 + 2 * d.ofLp 0) / 3)]
    exact (by ext k i; fin_cases i; fin_cases k <;> simp [u2, demoMPCInput] <;> linarith :
      u2 = demoMPCInput x₀ d)
  exact ⟨hOpt, fun x₀ d _ ↦ ⟨demoMPCInput x₀ d, (hOpt x₀ d).1, rfl⟩,
    (demoMPC.isOptimalPolicy_iff_isMPCFeedbackLaw demoMPCPolicy
      (by decide : 1 ≤ demoMPC.horizon)).1 (fun x₀ d _ ↦ ⟨demoMPCInput x₀ d, (hOpt x₀ d).1, rfl⟩),
    fun x₀ d u ↦ ⟨demoMPC.singleShootingNLP_obj_eq_horizonCost Fin.elim0 x₀ d u,
      (demoMPC.singleShootingNLP_obj_eq_horizonCost Fin.elim0 x₀ d (demoMPCInput x₀ d)).trans
        (demoMPC.optimalValue_eq_of_isOptimalInputSeq (hOpt x₀ d).1).symm⟩⟩

end DemoMPCWitness

/-! ### 3. Concrete Policy & Cover Witness (`demoPolicy_predictor_and_corrector_bounds`) -/

section DemoPolicyCoverWitness

/-- Non-degenerate 1-region parameter cover on `[-1 / 2, 1 / 2]` centered at `demoP0 = 0`. -/
@[expose] noncomputable def demoCover : SampleRegionCover 1 1 where
  paramSet := {p : EuclideanSpace ℝ (Fin 1) | p.ofLp 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
  basePoints _ := demoP0
  regions _ := {Δp : EuclideanSpace ℝ (Fin 1) | Δp.ofLp 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
  base_mem _ := by simp [demoP0]; norm_num
  zero_mem_region _ := by simp; norm_num
  cover p hp := Set.mem_iUnion.2 ⟨0, p, hp, by simp [demoP0]⟩

/-- Exact KKT branch `s^*(p) = ((0, 1 + p_0), -2 (1 + p_0), 2 + 3 p_0)` for `demoNLP`. -/
@[expose] noncomputable def demoBranch (p : EuclideanSpace ℝ (Fin 1)) : PrimalDual 2 1 1 :=
  ((1 + p.ofLp 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
    fun _ ↦ -2 * (1 + p.ofLp 0), fun _ ↦ 2 + 3 * p.ofLp 0)

/-- Active-chart embedding `s_A^*(p) = activeProjection {0} (demoBranch p)` of `demoBranch`. -/
@[expose] noncomputable def demoActiveBranch (p : EuclideanSpace ℝ (Fin 1)) :
    ActiveState 2 1 ({0} : Finset (Fin 1)) :=
  activeProjection ({0} : Finset (Fin 1)) (demoBranch p)

/-- Affine parametric feedback policy `π(p; θ) = θ_0 + θ_1 p_0` extracting `w_1`. -/
@[expose] noncomputable def demoPolicy : ParametricPolicy 2 1 1 2 where
  eval p θ := WithLp.toLp 2 fun _ ↦ θ.ofLp 0 + θ.ofLp 1 * p.ofLp 0
  actionSlice _ := 1
  injective_actionSlice a b _ := Subsingleton.elim a b

/-- Exact realizing policy parameter `θ_hat = (1, 1) ∈ ℝ^2` reproducing `u^*(p) = 1 + p_0`. -/
@[expose] noncomputable def demoThetaHat : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)

private abbrev demoAct : Finset (Fin 1) := {0}

private noncomputable def demoSensitivityDir : ActiveState 2 1 demoAct :=
  ofPrimalDual demoAct (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (fun _ ↦ -2) (fun _ ↦ 3)

private noncomputable def demoBranchDerivCLM :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ActiveState 2 1 demoAct :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight demoSensitivityDir

private lemma demoActiveBranch_eq_add (p : EuclideanSpace ℝ (Fin 1)) :
    demoActiveBranch p = ofPrimalDual demoAct demoW0 demoLam0 demoMu0 + demoBranchDerivCLM p := by
  refine PiLp.ext fun k ↦ ?_; rcases k with r | (i | ⟨j, _⟩)
  · fin_cases r <;> simp [demoActiveBranch, activeProjection_def, demoBranch, demoBranchDerivCLM,
      demoSensitivityDir, demoW0]
  · fin_cases i; simp [demoActiveBranch, activeProjection_def, demoBranch, demoBranchDerivCLM,
      demoSensitivityDir, demoLam0]; ring
  · fin_cases j; simp [demoActiveBranch, activeProjection_def, demoBranch, demoBranchDerivCLM,
      demoSensitivityDir, demoMu0]; ring

private lemma demoBranch_kkt_on_paramSet {p : EuclideanSpace ℝ (Fin 1)}
    (hp : p ∈ demoCover.paramSet) :
    demoNLP.IsKKTPoint (demoBranch p).1 (demoBranch p).2.1 (demoBranch p).2.2 p ∧
      demoNLP.activeFinset (demoBranch p).1 p = {0} ∧ demoNLP.HasLICQ (demoBranch p).1 p ∧
      demoNLP.HasStrictComplementarity (demoBranch p).1 (demoBranch p).2.2 p ∧
      demoNLP.HasSSOSC (demoBranch p).1 (demoBranch p).2.1 (demoBranch p).2.2 p := by
  rcases hp with ⟨hp_lo, hp_hi⟩
  have hw0 : (demoBranch p).1.ofLp 0 = 0 := by simp [demoBranch]
  have hw1 : (demoBranch p).1.ofLp 1 = 1 + p.ofLp 0 := by simp [demoBranch]
  have hact : demoNLP.activeFinset (demoBranch p).1 p = {0} := by
    ext j; fin_cases j; simp [ParametricNLP.mem_activeFinset_iff, demoNLP, hw0]
  refine ⟨?_, hact, demoNLP_hasLICQ_at _ _, by
    rw [demoNLP.hasStrictComplementarity_iff]; intro j hj
    rw [hact, Finset.mem_singleton] at hj; subst hj; simp only [demoBranch]; linarith,
    demoNLP_hasSSOSC_at _ _ _ _⟩
  rw [demoNLP.isKKTPoint_iff]
  refine ⟨⟨fun i ↦ by fin_cases i; simp [demoNLP, hw0, hw1],
    fun j ↦ by fin_cases j; simp [demoNLP, hw0]⟩,
      fun j ↦ by fin_cases j; simp only [demoBranch]; linarith,
    fun j ↦ by fin_cases j; simp [demoNLP, hw0], PiLp.ext fun r ↦ ?_⟩
  rw [PiLp.zero_apply, ParametricNLP.lagrangianGrad_def, ← coordDerivW_eq_gradient_apply,
    coordDerivW_def, (demoNLP_hasFDerivAt_lagrangian (demoBranch p).1
      (demoBranch p).2.1 (demoBranch p).2.2 p).fderiv]
  fin_cases r
  · simp [demoBranch]; ring
  · simp [demoBranch]

private lemma demoNLP_coordSecondDerivW_lagrangian (w : EuclideanSpace ℝ (Fin 2))
    (lam mu : Fin 1 → ℝ) (p : EuclideanSpace ℝ (Fin 1)) (r s : Fin 2) :
    coordSecondDerivW (fun y ↦ demoNLP.lagrangian y p lam mu) w r s =
      if r = 0 ∧ s = 0 then 1 else if r = 1 ∧ s = 1 then 2 else 0 := by
  have h0 : (fun y ↦ coordDerivW (fun x ↦ demoNLP.lagrangian x p lam mu) y ⟨0, by decide⟩) =
      fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y - p.ofLp 0 + (lam 0 + mu 0) := by
    ext y; rw [coordDerivW_def, (demoNLP_hasFDerivAt_lagrangian y lam mu p).fderiv]; simp; ring
  have h1 : (fun y ↦ coordDerivW (fun x ↦ demoNLP.lagrangian x p lam mu) y ⟨1, by decide⟩) =
      fun y ↦ 2 * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y + lam 0 := by
    ext y; rw [coordDerivW_def, (demoNLP_hasFDerivAt_lagrangian y lam mu p).fderiv]; simp
  have hd0 := ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)).sub_const
    (p.ofLp 0)).add_const (lam 0 + mu 0)).fderiv
  have hd1 := ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)).const_mul
    (2 : ℝ)).add_const (lam 0)).fderiv
  fin_cases r <;> fin_cases s <;> rw [coordSecondDerivW_def] <;>
    first | (rw [h0, hd0]; simp) | (rw [h1, hd1]; simp)

private lemma demoBranchDerivCLM_eq_sensitivityMatrix :
    demoBranchDerivCLM = (sensitivityMatrix demoNLP demoAct demoW0 demoLam0 demoMu0
      demoP0).toEuclideanLin.toContinuousLinearMap := by
  let H₀ : Matrix (ActiveIndex 2 1 demoAct) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ (demoSensitivityDir : ActiveState 2 1 demoAct).ofLp row
  have hM_mul : kktMatrix demoNLP demoAct demoW0 demoLam0 demoMu0 demoP0 * H₀ =
      -paramSensitivityMatrix demoNLP demoAct demoW0 demoLam0 demoMu0 demoP0 := by
    ext row q; rw [Matrix.mul_apply, Matrix.neg_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hfeq := (demoNLP_hasFDerivAt_eqCon demoW0 demoP0).fderiv
    have hfineq := (demoNLP_hasFDerivAt_ineqCon demoW0 demoP0).fderiv
    have hneg := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      (x := demoP0)).fun_neg.fderiv
    have hzero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) demoP0 = 0 :=
      (hasFDerivAt_const (0 : ℝ) demoP0).fderiv
    rcases row with r | (i | ⟨j, _⟩)
    · simp_rw [kktMatrix_ww, demoNLP_coordSecondDerivW_lagrangian, kktMatrix_w_eq, kktMatrix_w_ineq]
      have hcw : ∀ k : Fin 2, (fun y ↦ coordDerivW (fun x ↦ demoNLP.lagrangian x y demoLam0
          demoMu0) demoW0 k) = if k = 0 then fun y ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) y)
          else fun _ ↦ 0 := fun k ↦ by
        fin_cases k <;> ext y <;> rw [coordDerivW_def,
          (demoNLP_hasFDerivAt_lagrangian demoW0 demoLam0 demoMu0 y).fderiv] <;>
          simp [demoW0, demoLam0, demoMu0]
      fin_cases r <;> fin_cases q <;> rw [paramSensitivityMatrix_w, coordDerivP_def, hcw] <;>
        split_ifs with h
      · rw [hneg]; simp [H₀, coordDerivW_def, hfeq, hfineq, demoSensitivityDir]; norm_num
      · exact absurd rfl h
      · exact absurd h (by decide)
      · rw [hzero]; simp [H₀, coordDerivW_def, hfeq, hfineq, demoSensitivityDir]
    · fin_cases i; fin_cases q
      rw [paramSensitivityMatrix_eq, coordDerivP_def, (funext fun y ↦ by simp [demoNLP, demoW0] :
        (fun y ↦ demoNLP.eqCon _ demoW0 y) = fun y ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) y)),
        hneg]
      simp [H₀, coordDerivW_def, hfeq, demoSensitivityDir]
    · fin_cases j; fin_cases q
      rw [paramSensitivityMatrix_ineq, coordDerivP_def, (funext fun y ↦ by simp [demoNLP, demoW0] :
        (fun y ↦ demoNLP.ineqCon _ demoW0 y) = fun _ ↦ 0), hzero]
      simp [H₀, coordDerivW_def, hfineq, demoSensitivityDir]
  set M := kktMatrix demoNLP demoAct demoW0 demoLam0 demoMu0 demoP0
  set H := sensitivityMatrix demoNLP demoAct demoW0 demoLam0 demoMu0 demoP0
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 demoNLP_kktMatrix_isUnit_base
  have hH_eq : H = H₀ := calc
    H = M⁻¹ * (M * H) := (Matrix.nonsing_inv_mul_cancel_left M H hdet).symm
    _ = M⁻¹ * (M * H₀) := by rw [kktMatrix_mul_sensitivityMatrix demoNLP demoAct demoW0 demoLam0
      demoMu0 demoP0 demoNLP_kktMatrix_isUnit_base, hM_mul]
    _ = H₀ := Matrix.nonsing_inv_mul_cancel_left M H₀ hdet
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun k ↦ ?_
  change (demoBranchDerivCLM v).ofLp k = (H *ᵥ v.ofLp) k
  rw [hH_eq]; simp [demoBranchDerivCLM, H₀, Matrix.mulVec, dotProduct, mul_comm]

private lemma demoNLP_linearPredictor_eq (Δp : EuclideanSpace ℝ (Fin 1)) :
    linearPredictor demoNLP demoAct demoW0 demoLam0 demoMu0 demoP0 Δp =
      demoActiveBranch (demoP0 + Δp) := by
  rw [linearPredictor_def, demoActiveBranch_eq_add, demoP0, zero_add]
  exact congr_arg _ (congr_fun
    (congr_arg DFunLike.coe demoBranchDerivCLM_eq_sensitivityMatrix.symm) Δp)

private lemma demoRegion_norm_le {Δp : EuclideanSpace ℝ (Fin 1)}
    (hΔp : Δp.ofLp 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : ‖Δp‖ ≤ 1 / 2 := by
  rw [EuclideanSpace.norm_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact abs_le.2 ⟨by linarith [hΔp.1], by linarith [hΔp.2]⟩

private lemma demoCover_hasQuadraticPredictorError :
    HasQuadraticPredictorError demoNLP demoCover (fun _ ↦ demoAct)
      (fun _ ↦ demoW0) (fun _ ↦ demoLam0) (fun _ ↦ demoMu0) demoBranch (fun _ ↦ 0) := by
  have hbranch_fd : ∀ δ : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦
      activeProjection demoAct (demoBranch (demoP0 + x))) demoBranchDerivCLM δ := fun δ ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        activeProjection demoAct (demoBranch (demoP0 + x))) =
        fun x ↦ ofPrimalDual demoAct demoW0 demoLam0 demoMu0 + demoBranchDerivCLM x :=
      funext fun x ↦ by rw [demoP0, zero_add]; exact demoActiveBranch_eq_add x
    rw [heq]; simpa only [zero_add] using
      (hasFDerivAt_const (ofPrimalDual demoAct demoW0 demoLam0 demoMu0) δ).fun_add
        demoBranchDerivCLM.hasFDerivAt
  simpa using hasQuadraticPredictorError_of_lipschitzDerivative demoNLP demoCover
    (fun _ ↦ demoAct) (fun _ ↦ demoW0) (fun _ ↦ demoLam0) (fun _ ↦ demoMu0)
    demoBranch (fun _ ↦ (0 : NNReal))
    (fun _ x hx y hy a b ha hb _ ↦ by
      simp only [demoCover, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hx hy ⊢; constructor <;> nlinarith)
    (fun i _ _ j hj ↦ by fin_cases i; fin_cases j; exact absurd (Finset.mem_singleton_self 0) hj)
    (fun i ↦ by
      fin_cases i; simpa [demoCover, demoActiveBranch, demoP0] using demoActiveBranch_eq_add demoP0)
    (fun i δ _ ↦ by fin_cases i; exact (hbranch_fd δ).differentiableAt)
    (fun i ↦ by
      fin_cases i; dsimp only [demoCover]; rw [(hbranch_fd 0).fderiv]
      exact demoBranchDerivCLM_eq_sensitivityMatrix)
    (fun i x _ y _ ↦ by
      fin_cases i; dsimp only [demoCover]; rw [(hbranch_fd x).fderiv, (hbranch_fd y).fderiv]; simp)

private lemma demoPolicy_sublevel_bound_at (p : EuclideanSpace ℝ (Fin 1))
    (hp : p ∈ demoCover.paramSet) (k : ℕ) {ε_tol : ℝ} (hε : 0 ≤ ε_tol) :
    let sCenter : ActiveState 2 1 demoAct := ofPrimalDual demoAct demoW0 demoLam0 demoMu0
    let sHat := augmentSampleState demoNLP demoAct demoW0 demoLam0 demoMu0 demoP0 (p - demoP0) k
    sHat ∈ localKKTSublevelSet demoNLP demoAct p sCenter 2 ε_tol ∧
    ‖sHat - demoActiveBranch p‖ ≤
      localKKTRadius demoNLP demoAct p (demoActiveBranch p) sCenter 2 ε_tol ∧
    ‖demoPolicy.extractActiveAction sHat - demoPolicy.extractActiveAction (demoActiveBranch p)‖ ≤
      localKKTRadius demoNLP demoAct p (demoActiveBranch p) sCenter 2 ε_tol := by
  intro sCenter sHat
  have hM_eq : kktMatrix demoNLP demoAct (stateW (demoActiveBranch p))
      (stateLam (demoActiveBranch p)) (stateMu (demoActiveBranch p)) p =
      kktMatrix demoNLP demoAct demoW0 demoLam0 demoMu0 demoP0 := by
    ext row col; rcases row with r | (i | ⟨j, _⟩) <;> rcases col with s | (i' | ⟨j', _⟩) <;>
      first | rfl | rw [kktMatrix_ww, kktMatrix_ww, demoNLP_coordSecondDerivW_lagrangian,
        demoNLP_coordSecondDerivW_lagrangian] |
      ((try fin_cases i); (try fin_cases i'); (try fin_cases j); (try fin_cases j');
        simp [coordDerivW_def, (demoNLP_hasFDerivAt_eqCon _ _).fderiv,
          (demoNLP_hasFDerivAt_ineqCon _ _).fderiv])
  have hzero : compactKKTMap demoNLP demoAct (demoActiveBranch p) p = 0 := by
    rw [compactKKTMap_eq_zero_iff]
    obtain ⟨hkkt_p, hact_p, _⟩ := demoBranch_kkt_on_paramSet hp
    have hkkt' := (demoNLP.isKKTPoint_iff (demoBranch p).1 (demoBranch p).2.1
      (demoBranch p).2.2 p).1 hkkt_p
    have hmu : stateMu (demoActiveBranch p) = (demoBranch p).2.2 := by
      ext j; fin_cases j; simp [demoActiveBranch, activeProjection_def]
    refine ⟨by simpa [demoActiveBranch, activeProjection_def, hmu,
        ParametricNLP.lagrangianGrad_def] using hkkt'.2.2.2,
      by simpa [demoActiveBranch, activeProjection_def] using hkkt'.1.1,
      fun j hj ↦ by simpa [demoActiveBranch, activeProjection_def] using
        (demoNLP.mem_activeFinset_iff).1 (hact_p ▸ hj)⟩
  have hsHat_eq : sHat = demoActiveBranch p := by
    dsimp only [sHat]; rw [augmentSampleState_def, demoNLP_linearPredictor_eq, add_sub_cancel]
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [predictorCorrectorIter_succ, ih]
      exact (newtonCorrectorStep_eq_self_iff demoNLP demoAct (demoActiveBranch p) p
        (demoNLP_hasFDerivAt_obj _ p).differentiableAt
        (fun _ ↦ (demoNLP_hasFDerivAt_eqCon _ p).differentiableAt)
        (fun _ ↦ (demoNLP_hasFDerivAt_ineqCon _ p).differentiableAt)
        (hM_eq ▸ demoNLP_kktMatrix_isUnit_base)).2 hzero
  have hball : sHat ∈ Metric.closedBall sCenter 2 := by
    rw [hsHat_eq, Metric.mem_closedBall, dist_eq_norm, demoActiveBranch_eq_add]
    have hdir : ‖demoSensitivityDir‖ ≤ 4 := le_of_sq_le_sq (by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [demoSensitivityDir]; norm_num) (by norm_num)
    have hp_abs : |p.ofLp 0| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
    change ‖sCenter + (p.ofLp 0) • demoSensitivityDir - sCenter‖ ≤ 2
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs]; nlinarith [norm_nonneg demoSensitivityDir]
  have hsHat_mem : sHat ∈ localKKTSublevelSet demoNLP demoAct p sCenter 2 ε_tol :=
    ⟨hball, by simpa [hsHat_eq, hzero] using hε⟩
  exact ⟨hsHat_mem, predictorCorrector_sublevel_error_bound demoPolicy demoNLP demoAct p
    (sStar := demoActiveBranch p) hsHat_mem⟩

/-- **Theorem 2 & Theorem 3 Policy and Sublevel Cover Witness**: instantiates `SampleRegionCover`,
`ParametricPolicy`, `HasQuadraticPredictorError`, `HasRichParametrization`, Theorem 2, and
Algorithm 1 / Theorem 3 (`predictorCorrector_sublevel_error_bound`) on `demoNLP`. -/
theorem demoPolicy_predictor_and_corrector_bounds :
    demoCover.regionRadius 0 = 1 / 2 ∧
      (∀ p ∈ demoCover.paramSet,
        demoNLP.IsKKTPoint (demoBranch p).1 (demoBranch p).2.1 (demoBranch p).2.2 p ∧
        demoNLP.activeFinset (demoBranch p).1 p = ({0} : Finset (Fin 1)) ∧
        demoNLP.HasLICQ (demoBranch p).1 p ∧
        demoNLP.HasStrictComplementarity (demoBranch p).1 (demoBranch p).2.2 p ∧
        demoNLP.HasSSOSC (demoBranch p).1 (demoBranch p).2.1 (demoBranch p).2.2 p) ∧
      HasQuadraticPredictorError demoNLP demoCover (fun _ ↦ ({0} : Finset (Fin 1)))
        (fun _ ↦ demoW0) (fun _ ↦ demoLam0) (fun _ ↦ demoMu0) demoBranch (fun _ ↦ 0) ∧
      HasRichParametrization demoPolicy demoCover.paramSet
        (piecewiseAffineAction demoNLP demoCover (fun _ ↦ ({0} : Finset (Fin 1)))
          (fun _ ↦ demoW0) (fun _ ↦ demoLam0) (fun _ ↦ demoMu0) (fun _ ↦ 0) demoPolicy) ∧
      (∃ θ_hat : EuclideanSpace ℝ (Fin 2), ∀ p ∈ demoCover.paramSet,
        ‖demoPolicy.eval p θ_hat - demoPolicy.extractAction (demoBranch p).1‖ ≤
          maxPredictorActionBound demoCover (fun _ ↦ 0) Nat.zero_lt_one) ∧
      (∀ p ∈ demoCover.paramSet, ∀ (k : ℕ) {ε_tol : ℝ}, 0 ≤ ε_tol →
        let sCenter : ActiveState 2 1 ({0} : Finset (Fin 1)) :=
          ofPrimalDual ({0} : Finset (Fin 1)) demoW0 demoLam0 demoMu0
        let sHat := augmentSampleState demoNLP ({0} : Finset (Fin 1))
          demoW0 demoLam0 demoMu0 demoP0 (p - demoP0) k
        sHat ∈ localKKTSublevelSet demoNLP ({0} : Finset (Fin 1)) p sCenter 2 ε_tol ∧
        ‖sHat - demoActiveBranch p‖ ≤
          localKKTRadius demoNLP ({0} : Finset (Fin 1)) p (demoActiveBranch p) sCenter 2 ε_tol ∧
        ‖demoPolicy.extractActiveAction sHat -
            demoPolicy.extractActiveAction (demoActiveBranch p)‖ ≤
          localKKTRadius demoNLP ({0} : Finset (Fin 1)) p
            (demoActiveBranch p) sCenter 2 ε_tol) := by
  let A : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
  let wBase : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ demoW0
  let lamBase : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ demoLam0
  let muBase : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ demoMu0
  let regionIdx : EuclideanSpace ℝ (Fin 1) → Fin 1 := fun _ ↦ 0
  have hrad : demoCover.regionRadius 0 = 1 / 2 := by
    rw [demoCover.regionRadius_def]
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨0, ⟨0, demoCover.zero_mem_region 0, norm_zero⟩⟩
      (by rintro r ⟨Δp, hΔp, rfl⟩; exact demoRegion_norm_le hΔp) (fun w hw ↦ ?_)
    let Δp : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    refine ⟨‖Δp‖, ⟨Δp, ⟨by norm_num [Δp], by norm_num [Δp]⟩, rfl⟩, ?_⟩
    have hnorm : ‖Δp‖ = 1 / 2 := by rw [EuclideanSpace.norm_eq]; simp [Δp]
    linarith
  have hrich : HasRichParametrization demoPolicy demoCover.paramSet
      (piecewiseAffineAction demoNLP demoCover A wBase lamBase muBase regionIdx demoPolicy) := by
    refine ⟨demoThetaHat, fun p _ ↦ ?_⟩
    rw [piecewiseAffineAction_apply, piecewiseAffineState_apply]
    simp only [A, wBase, lamBase, muBase, regionIdx, demoCover, demoNLP_linearPredictor_eq]
    refine PiLp.ext fun k ↦ ?_; fin_cases k
    simp [ParametricPolicy.extractActiveAction_def, demoPolicy, demoThetaHat, demoActiveBranch,
      activeProjection_def, demoBranch, demoP0]
  have hDet := predictor_only_policy_error_deterministic demoNLP demoCover A wBase lamBase muBase
    regionIdx demoPolicy demoBranch (fun _ ↦ 0) Nat.zero_lt_one
    (fun p hp ↦ by simpa [regionIdx, demoCover, demoP0] using hp)
    (fun i ↦ by fin_cases i; exact ⟨1 / 2, fun r ⟨Δp, hΔp, hr⟩ ↦ hr ▸ demoRegion_norm_le hΔp⟩)
    demoCover_hasQuadraticPredictorError hrich
  exact ⟨hrad, fun p hp ↦ demoBranch_kkt_on_paramSet hp,
    demoCover_hasQuadraticPredictorError, hrich, hDet,
    fun p hp k _ hε ↦ demoPolicy_sublevel_bound_at p hp k hε⟩

end DemoPolicyCoverWitness

end Papers.arxiv_2303_05607
