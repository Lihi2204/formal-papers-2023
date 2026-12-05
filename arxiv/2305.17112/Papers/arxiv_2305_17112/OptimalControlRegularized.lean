module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2305_17112.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Regularized Stochastic Optimal Control & HJB Verification (`arXiv:2305.17112v1`)

Formalization of Appendix C Steps 1–5 of Yuan, Shah, Bentz, and Cameron, *Optimal control for
sampling the transition path process and estimating rates* (`arXiv:2305.17112v1`), under standard
Lean axioms: regularization of the exit cost and committor, Girsanov + Jensen lower bound,
Hamiltonian quadratic minimization, Cole–Hopf transformation, transparent exit-diffusion HJB
verification, and uniform finite-horizon Novikov bounds.

## Main declarations

* Step 1 (Regularization): `regCommittor_ge_exp_neg`, `regCommittor_le_one`,
  `itoGenerator_regCommittor`, `neumann_regCommittor`, `tendsto_regCommittor`,
  `tendsto_neg_log_regCommittor`, `regCommittor_eq_integral_exp_neg_regExitCost`,
  `expectedRegCost_zero_control`.
* Step 2 (Girsanov & Jensen lower bound): `jensen_exp_neg_lower_bound`,
  `girsanov_jensen_regCost_lower_bound`, `finiteHorizon_multiGirsanov_probMeasure`.
* Step 3 (HJB quadratic minimization): `controlledHamiltonian_eq_sq_add`,
  `le_controlledHamiltonian`, `controlledHamiltonian_eq_min_iff`,
  `hasGradientAt_controlQuadratic`, `controlQuadratic_critical_iff`, `sInf_controlledHamiltonian`.
* Step 4 (Cole–Hopf transformation & regularized HJB verification):
  `optimalControl_eq_inv_smul_gradient`, `gradient_neg_log`, `hessianMatrix_neg_log_apply`,
  `trace_diffTensor_hessianMatrix_neg_log`, `cole_hopf_hjb`, `controlledHamiltonian_neg_log`,
  `neumann_neg_log`,
  `isClassicalExitHJBSolution_regCommittor`, `satisfiesExitTransversality_zero_of_ae_lt_top`,
  `IsExitDiffusion`, `le_expectedDiscountedExitCost_of_isExitDiffusion`,
  `eq_expectedDiscountedExitCost_of_isExitDiffusion`, `regOptimalCost_le`, `regOptimalCost_eq_sInf`,
  `regOptimalCost_le_of_isAdmissibleExitDiffusion`,
  `regOptimalCost_eq_sInf_of_isAdmissibleExitDiffusion`.
* Step 5 (Regularized optimal control bound & finite-horizon Novikov): `regOptimalControl_eq`,
  `norm_transpose_mul_regOptimalControl_le`, `finiteHorizon_novikov_of_bounded_control`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

variable {d r : ℕ}

/-! ### Step 1: Regularization of the exit cost and forward committor -/

section Step1

/-- For `0 ≤ q x` and `0 ≤ N`, the regularized committor satisfies `e^{-N} ≤ q_N⁺(x)`. -/
theorem regCommittor_ge_exp_neg {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq0 : 0 ≤ q x) (hN : 0 ≤ N) :
    Real.exp (-N) ≤ regCommittor q N x := by
  rw [regCommittor_apply]
  have hexp : Real.exp (-N) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hN)
  nlinarith

/-- For `q x ≤ 1` and `0 ≤ N`, the regularized committor satisfies `q_N⁺(x) ≤ 1`. -/
theorem regCommittor_le_one {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq1 : q x ≤ 1) (hN : 0 ≤ N) :
    regCommittor q N x ≤ 1 := by
  rw [regCommittor_apply]
  have hexp : Real.exp (-N) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hN)
  nlinarith

/-- Positivity of the regularized committor when `0 ≤ q x` and `0 ≤ N`. -/
theorem regCommittor_pos {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq0 : 0 ≤ q x) (hN : 0 ≤ N) :
    0 < regCommittor q N x :=
  lt_of_lt_of_le (Real.exp_pos (-N)) (regCommittor_ge_exp_neg hq0 hN)

/-- Boundary value of `q_N⁺` where `q = 0`: `q_N⁺(x) = e^{-N}`. -/
theorem regCommittor_eq_exp_neg_of_eq_zero {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hq : q x = 0) :
    regCommittor q N x = Real.exp (-N) := by
  rw [regCommittor_apply, hq]; ring

/-- Boundary value of `q_N⁺` where `q = 1`: `q_N⁺(x) = 1`. -/
theorem regCommittor_eq_one_of_eq_one {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hq : q x = 1) :
    regCommittor q N x = 1 := by
  rw [regCommittor_apply, hq]; ring

private lemma regCommittor_eq_smul_add_const (q : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ) :
    regCommittor q N = (1 - Real.exp (-N)) • q + fun _ ↦ Real.exp (-N) := by
  ext y; simp only [regCommittor_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Gradient of the regularized committor: `∇ q_N⁺(x) = (1 - e^{-N}) ∇ q⁺(x)`. -/
theorem gradient_regCommittor {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) :
    gradient (regCommittor q N) x = (1 - Real.exp (-N)) • gradient q x := by
  have hsm : DifferentiableAt ℝ ((1 - Real.exp (-N)) • q) x := hq.const_smul (1 - Real.exp (-N))
  rw [regCommittor_eq_smul_add_const, TauCeti.gradient_add hsm (differentiableAt_const _),
    TauCeti.gradient_const_smul, conj_trivial]
  have hconst : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-N)) x = 0 := by
    rw [gradient, show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-N)) x = 0 from
      fderiv_const_apply _, map_zero]
  rw [hconst, add_zero]

/-- Infinitesimal generator applied to `q_N⁺`: `ℒ q_N⁺(x) = (1 - e^{-N}) ℒ q⁺(x)`. -/
theorem itoGenerator_regCommittor
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) :
    itoGenerator b σ (regCommittor q N) x = (1 - Real.exp (-N)) * itoGenerator b σ q x := by
  have hsm : ContDiffAt ℝ 2 ((1 - Real.exp (-N)) • q) x := hq.const_smul (1 - Real.exp (-N))
  rw [regCommittor_eq_smul_add_const, itoGenerator_add b σ hsm contDiffAt_const,
    itoGenerator_smul, itoGenerator_const, add_zero]

/-- Harmonicity of `q` is preserved by regularization: `ℒ q(x) = 0 → ℒ q_N⁺(x) = 0`. -/
theorem itoGenerator_regCommittor_eq_zero
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) (hpde : itoGenerator b σ q x = 0) :
    itoGenerator b σ (regCommittor q N) x = 0 := by
  rw [itoGenerator_regCommittor b σ N hq, hpde, mul_zero]

/-- Directional derivative along a boundary normal `n`:
`⟪n, ∇ q_N⁺(x)⟫ = (1 - e^{-N}) ⟪n, ∇ q⁺(x)⟫`. -/
theorem neumann_regCommittor {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (n : EuclideanSpace ℝ (Fin d))
    (hq : DifferentiableAt ℝ q x) :
    ⟪n, gradient (regCommittor q N) x⟫_ℝ = (1 - Real.exp (-N)) * ⟪n, gradient q x⟫_ℝ := by
  rw [gradient_regCommittor N hq, real_inner_smul_right]

/-- Pointwise convergence `q_N⁺(x) → q⁺(x)` as `N → ∞`. -/
theorem tendsto_regCommittor (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N : ℝ ↦ regCommittor q N x) atTop (𝓝 (q x)) := by
  have hexp : Tendsto (fun N : ℝ ↦ Real.exp (-N)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa [regCommittor_apply] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)

/-- Convergence `-log q_N⁺(x) → -log q⁺(x)` as `N → ∞` whenever `0 < q⁺(x)`. -/
theorem tendsto_neg_log_regCommittor {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : 0 < q x) :
    Tendsto (fun N : ℝ ↦ -Real.log (regCommittor q N x)) atTop (𝓝 (-Real.log (q x))) :=
  ((Real.continuousAt_log hq.ne').neg.tendsto).comp (tendsto_regCommittor q x)

/-- Feynman–Kac expectation representation of the regularized committor:
`𝔼[exp(-g_N(X_τ))] = q_N⁺(x)` when `X_τ ∈ closure A ∪ closure B` a.s. and
`q(x) = P(X_τ ∈ closure B)`. -/
theorem regCommittor_eq_integral_exp_neg_regExitCost {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : Ω → ℝ≥0∞}
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hAB : Disjoint (closure A) (closure B))
    (hexit : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → X (τ ω).toReal ω ∈ closure A ∪ closure B)
    (hEB : MeasurableSet {ω | X (τ ω).toReal ω ∈ closure B})
    (hq : q x = P.real {ω | X (τ ω).toReal ω ∈ closure B}) :
    ∫ ω, Real.exp (-regExitCost A N (X (τ ω).toReal ω)) ∂P = regCommittor q N x := by
  set E_B : Set Ω := {ω | X (τ ω).toReal ω ∈ closure B}
  have hae : (fun ω ↦ Real.exp (-regExitCost A N (X (τ ω).toReal ω))) =ᵐ[P]
      fun ω ↦ E_B.indicator (fun _ ↦ (1 : ℝ)) ω + E_Bᶜ.indicator (fun _ ↦ Real.exp (-N)) ω := by
    filter_upwards [hfin, hexit] with ω hωfin hωexit
    by_cases hB : ω ∈ E_B
    · have hnotA : X (τ ω).toReal ω ∉ closure A := Set.disjoint_right.mp hAB hB
      simp [E_B, hB, regExitCost_of_notMem A N hnotA]
    · have hA : X (τ ω).toReal ω ∈ closure A := (hωexit hωfin).resolve_right hB
      have hBc : ω ∈ E_Bᶜ := hB
      simp [hB, hBc, regExitCost_of_mem A N hA]
  rw [integral_congr_ae hae,
    integral_add ((integrable_const (1 : ℝ)).indicator hEB)
      ((integrable_const (Real.exp (-N))).indicator hEB.compl),
    integral_indicator_const _ hEB, integral_indicator_const _ hEB.compl,
    smul_eq_mul, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hEB, ← hq, regCommittor_apply]

/-- Zero-control regularized expected cost: `C_x[N; 0] = N (1 - q⁺(x))`. -/
theorem expectedRegCost_zero_control {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ} (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : Ω → ℝ≥0∞}
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hAB : Disjoint (closure A) (closure B))
    (hexit : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → X (τ ω).toReal ω ∈ closure A ∪ closure B)
    (hEB : MeasurableSet {ω | X (τ ω).toReal ω ∈ closure B})
    (hq : q x = P.real {ω | X (τ ω).toReal ω ∈ closure B}) :
    expectedRegCost P σ A N X (0 : ℝ → Ω → EuclideanSpace ℝ (Fin d)) τ = N * (1 - q x) := by
  set E_B : Set Ω := {ω | X (τ ω).toReal ω ∈ closure B}
  rw [expectedRegCost_def, expectedDiscountedExitCost_def]
  simp only [Pi.zero_apply]
  have hae : (fun ω ↦
      (∫ s in exitInterval τ ω,
        Real.exp (-(0 : ℝ) * s) * controlRunningCost σ (X s ω) (0 : EuclideanSpace ℝ (Fin d))) +
      if τ ω ≠ ⊤ then
        Real.exp (-(0 : ℝ) * (τ ω).toReal) * regExitCost A N (X (τ ω).toReal ω)
      else 0) =ᵐ[P] fun ω ↦ E_Bᶜ.indicator (fun _ ↦ N) ω := by
    filter_upwards [hfin, hexit] with ω hωfin hωexit
    have hrun : (∫ s in exitInterval τ ω,
        Real.exp (-(0 : ℝ) * s) *
          controlRunningCost σ (X s ω) (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
      simp [controlRunningCost_apply]
    rw [hrun, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd hωfin h, neg_zero, zero_mul,
      Real.exp_zero, one_mul]
    by_cases hB : ω ∈ E_B
    · have hnotA : X (τ ω).toReal ω ∉ closure A := Set.disjoint_right.mp hAB hB
      rw [regExitCost_of_notMem A N hnotA, Set.indicator_of_notMem (not_not.mpr hB)]
    · have hA : X (τ ω).toReal ω ∈ closure A := (hωexit hωfin).resolve_right hB
      rw [regExitCost_of_mem A N hA, Set.indicator_of_mem hB]
  rw [integral_congr_ae hae, integral_indicator_const _ hEB.compl, smul_eq_mul,
    probReal_compl_eq_one_sub hEB, ← hq, mul_comm]

end Step1

/-! ### Step 2: Girsanov change of measure and Jensen lower bound -/

section Step2

/-- Abstract Jensen lower bound for an exponentially tilted expectation with zero-mean martingale
term: if `𝔼[exp(-(G + I + (1/2) J))] = q_val` and `𝔼[I] = 0`, then
`-log q_val ≤ 𝔼[(1/2) J + G]`. -/
theorem jensen_exp_neg_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G I J : Ω → ℝ} {q_val : ℝ}
    (hG : Integrable G P) (hI : Integrable I P) (hJ : Integrable J P)
    (hI0 : ∫ ω, I ω ∂P = 0)
    (hexp_int : Integrable (fun ω ↦ Real.exp (-(G ω + I ω + (1 / 2 : ℝ) * J ω))) P)
    (hq_eq : ∫ ω, Real.exp (-(G ω + I ω + (1 / 2 : ℝ) * J ω)) ∂P = q_val) :
    -Real.log q_val ≤ ∫ ω, ((1 / 2 : ℝ) * J ω + G ω) ∂P := by
  let Z : Ω → ℝ := fun ω ↦ -(G ω + I ω + (1 / 2 : ℝ) * J ω)
  have hGI : Integrable (fun ω ↦ G ω + I ω) P := hG.add hI
  have hJ' : Integrable (fun ω ↦ (1 / 2 : ℝ) * J ω) P := hJ.const_mul (1 / 2 : ℝ)
  have hZ : Integrable Z P := (hGI.add hJ').neg
  have hjensen : Real.exp (∫ ω, Z ω ∂P) ≤ q_val := by
    rw [← hq_eq]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hZ hexp_int
  have hZ_int : ∫ ω, Z ω ∂P = -∫ ω, ((1 / 2 : ℝ) * J ω + G ω) ∂P := by
    simp only [Z]
    rw [integral_neg, integral_add hGI hJ', integral_add hG hI, hI0, add_zero,
      integral_const_mul, integral_add hJ' hG, integral_const_mul]
    ring
  have hlog : ∫ ω, Z ω ∂P ≤ Real.log q_val := by
    have h := Real.log_le_log (Real.exp_pos (∫ ω, Z ω ∂P)) hjensen
    rwa [Real.log_exp] at h
  linarith

/-- Girsanov + Jensen regularized cost lower bound: if the Girsanov-tilted terminal expectation
equals `q_N⁺(x)` and the stochastic integral term `I` has zero expectation, then
`-log q_N⁺(x) ≤ C_x[N; v]`. -/
theorem girsanov_jensen_regCost_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {N : ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Y v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : Ω → ℝ≥0∞}
    {I : Ω → ℝ}
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hG : Integrable (fun ω ↦ regExitCost A N (Y (τ ω).toReal ω)) P)
    (hI : Integrable I P)
    (hJ : Integrable (fun ω ↦
      ∫ s in exitInterval τ ω, ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ^ 2) P)
    (hI0 : ∫ ω, I ω ∂P = 0)
    (hZ_int : Integrable (fun ω ↦
      Real.exp (-regExitCost A N (Y (τ ω).toReal ω)) *
        Real.exp (-I ω - (1 / 2 : ℝ) *
          ∫ s in exitInterval τ ω, ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ^ 2)) P)
    (hgir : ∫ ω,
      Real.exp (-regExitCost A N (Y (τ ω).toReal ω)) *
        Real.exp (-I ω - (1 / 2 : ℝ) *
          ∫ s in exitInterval τ ω, ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ^ 2) ∂P =
      regCommittor q N x) :
    -Real.log (regCommittor q N x) ≤ expectedRegCost P σ A N Y v τ := by
  set G : Ω → ℝ := fun ω ↦ regExitCost A N (Y (τ ω).toReal ω)
  set J : Ω → ℝ := fun ω ↦
    ∫ s in exitInterval τ ω, ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ^ 2
  have hexp_eq : (fun ω ↦ Real.exp (-(G ω + I ω + (1 / 2 : ℝ) * J ω))) =
      fun ω ↦ Real.exp (-G ω) * Real.exp (-I ω - (1 / 2 : ℝ) * J ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  have hlb : -Real.log (regCommittor q N x) ≤ ∫ ω, ((1 / 2 : ℝ) * J ω + G ω) ∂P :=
    jensen_exp_neg_lower_bound hG hI hJ hI0 (hexp_eq.symm ▸ hZ_int)
      (by simpa only [hexp_eq] using hgir)
  have hcost_eq : expectedRegCost P σ A N Y v τ = ∫ ω, ((1 / 2 : ℝ) * J ω + G ω) ∂P := by
    rw [expectedRegCost_def, expectedDiscountedExitCost_def]
    refine integral_congr_ae (hfin.mono fun ω hωfin ↦ ?_)
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, controlRunningCost_apply,
      integral_const_mul, ite_eq_left_iff.mpr fun h ↦ absurd hωfin h, J, G]
  rwa [← hcost_eq] at hlb

/-- Finite-horizon multi-dimensional Girsanov probability measure for a bounded locally Brownian
integrable drift integrand `-H` on `MultiWienerSpace (Fin r)`. -/
theorem finiteHorizon_multiGirsanov_probMeasure
    {H : Fin r → ℝ≥0 → MultiWienerSpace (Fin r) → ℝ}
    (hH : ∀ k, TauCeti.LocallyBrownianIntegrable (multiWienerFiltration (Fin r))
      (multiWienerMeasure (Fin r)) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) :
    IsProbabilityMeasure (multiGirsanovMeasure (-H) T) := by
  refine isProbabilityMeasure_multiGirsanovMeasure (K := K) (fun k ↦ ?_) (fun k s hs ω ↦ ?_)
  · have heq : (-H) k = fun t ω ↦ (-1 : ℝ) * H k t ω := by ext t ω; simp
    rw [heq]; exact (hH k).const_mul (-1 : ℝ)
  · simpa [abs_neg] using hbdd k s hs ω

end Step2

/-! ### Step 3: HJB quadratic minimization and criticality equivalence -/

section Step3

/-- Exact completion-of-the-square identity for the controlled Hamiltonian. -/
theorem controlledHamiltonian_eq_sq_add
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    controlledHamiltonian b σ x v c =
      (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (v + gradient c x)‖ ^ 2 +
        (itoGenerator b σ c x - (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (gradient c x)‖ ^ 2) := by
  rw [controlledHamiltonian_apply, itoGenerator_apply, inner_add_left, map_add, norm_add_sq_real]
  have hcross : ⟪(diffTensor σ x).toEuclideanLin v, gradient c x⟫_ℝ =
      ⟪(σ x)ᵀ.toEuclideanLin v, (σ x)ᵀ.toEuclideanLin (gradient c x)⟫_ℝ := by
    rw [real_inner_comm, diffTensor_apply, inner_diffTensor_toEuclideanLin, real_inner_comm]
  rw [hcross]; ring

/-- Pointwise HJB lower bound on the controlled Hamiltonian. -/
theorem le_controlledHamiltonian
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    itoGenerator b σ c x - (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (gradient c x)‖ ^ 2 ≤
      controlledHamiltonian b σ x v c := by
  rw [controlledHamiltonian_eq_sq_add]
  linarith [sq_nonneg ‖(σ x)ᵀ.toEuclideanLin (v + gradient c x)‖]

/-- Characterization of minimizers of the controlled Hamiltonian: equality holds iff
`σ(x)ᵀ v = -σ(x)ᵀ ∇c(x)`. -/
theorem controlledHamiltonian_eq_min_iff
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    controlledHamiltonian b σ x v c =
        itoGenerator b σ c x - (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (gradient c x)‖ ^ 2 ↔
      (σ x)ᵀ.toEuclideanLin v = -(σ x)ᵀ.toEuclideanLin (gradient c x) := by
  rw [controlledHamiltonian_eq_sq_add]
  constructor
  · intro h
    have hzero : (σ x)ᵀ.toEuclideanLin (v + gradient c x) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [map_add] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  · intro h; rw [map_add, h, neg_add_cancel, norm_zero]; ring

/-- Gradient of the convex control quadratic `w ↦ (1/2) ‖σ(x)ᵀ w‖² + ⟪σ(x) σ(x)ᵀ w, g⟫`:
its gradient at `v` is `σ(x) σ(x)ᵀ (v + g)`. -/
theorem hasGradientAt_controlQuadratic
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x g v : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun w ↦ (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin w‖ ^ 2 +
        ⟪(diffTensor σ x).toEuclideanLin w, g⟫_ℝ)
      ((diffTensor σ x).toEuclideanLin (v + g)) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (σ x)ᵀ.toEuclideanLin.toContinuousLinearMap
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (diffTensor σ x).toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ⟪A w, A w⟫_ℝ)
      ((1 / 2 : ℝ) • ((innerSL ℝ (A v)).comp A + (innerSL ℝ (A v)).comp A)) v := by
    have hinner := HasFDerivAt.inner ℝ (A.hasFDerivAt (x := v)) (A.hasFDerivAt (x := v))
    have hder : HasFDerivAt (fun w ↦ ⟪A w, A w⟫_ℝ)
        ((innerSL ℝ (A v)).comp A + (innerSL ℝ (A v)).comp A) v := by
      refine hinner.congr_fderiv ?_
      ext h; simp [real_inner_comm]
    exact hder.const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun w ↦ ⟪D w, g⟫_ℝ) ((innerSL ℝ g).comp D) v := by
    have hlin : (fun w ↦ ⟪D w, g⟫_ℝ) = fun w ↦ ((innerSL ℝ g).comp D) w := by
      ext w; simp [real_inner_comm]
    rw [hlin]; exact ((innerSL ℝ g).comp D).hasFDerivAt
  have hfn : (fun w ↦ (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin w‖ ^ 2 +
      ⟪(diffTensor σ x).toEuclideanLin w, g⟫_ℝ) =
      fun w ↦ (1 / 2 : ℝ) * ⟪A w, A w⟫_ℝ + ⟪D w, g⟫_ℝ := by
    ext w; simp [A, D]
  rw [hfn]
  refine (h1.add h2).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, A, D,
    LinearMap.coe_toContinuousLinearMap']
  have hAv : ⟪(σ x)ᵀ.toEuclideanLin v, (σ x)ᵀ.toEuclideanLin h⟫_ℝ =
      ⟪(diffTensor σ x).toEuclideanLin v, h⟫_ℝ := by
    rw [real_inner_comm, ← inner_diffTensor_toEuclideanLin, ← diffTensor_apply, real_inner_comm]
  have hAg : ⟪g, (diffTensor σ x).toEuclideanLin h⟫_ℝ =
      ⟪(diffTensor σ x).toEuclideanLin g, h⟫_ℝ := by
    rw [diffTensor_apply, inner_diffTensor_toEuclideanLin, real_inner_comm,
      ← inner_diffTensor_toEuclideanLin, ← diffTensor_apply, real_inner_comm]
  rw [map_add, inner_add_left, hAv, hAg]; ring

/-- Critical-point equivalence `σ(x) σ(x)ᵀ (v + g) = 0 ↔ σ(x)ᵀ v = -σ(x)ᵀ g`. -/
theorem controlQuadratic_critical_iff
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v g : EuclideanSpace ℝ (Fin d)) :
    (diffTensor σ x).toEuclideanLin (v + g) = 0 ↔
      (σ x)ᵀ.toEuclideanLin v = -((σ x)ᵀ.toEuclideanLin g) := by
  rw [diffTensor_apply, diffTensor_toEuclideanLin_eq_zero_iff, map_add, add_eq_zero_iff_eq_neg]

/-- Exact infimum of the controlled Hamiltonian over unconstrained controls `v ∈ ℝ^d`. -/
theorem sInf_controlledHamiltonian
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    sInf (Set.range fun v ↦ controlledHamiltonian b σ x v c) =
      itoGenerator b σ c x - (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (gradient c x)‖ ^ 2 := by
  let m := itoGenerator b σ c x - (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (gradient c x)‖ ^ 2
  have hmem : m ∈ Set.range (fun v ↦ controlledHamiltonian b σ x v c) := by
    refine ⟨-gradient c x, ?_⟩
    dsimp only
    rw [controlledHamiltonian_eq_sq_add, neg_add_cancel, map_zero, norm_zero]
    simp [m]
  have hlb : ∀ y ∈ Set.range (fun v ↦ controlledHamiltonian b σ x v c), m ≤ y := by
    rintro _ ⟨v, rfl⟩; exact le_controlledHamiltonian b σ x v c
  exact le_antisymm (csInf_le ⟨m, hlb⟩ hmem) (le_csInf ⟨m, hmem⟩ hlb)

end Step3

/-! ### Step 4: Cole–Hopf transformation and regularized HJB verification -/

section Step4

private lemma gradient_log {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) (hq0 : q x ≠ 0) :
    gradient (fun y ↦ Real.log (q y)) x = (q x)⁻¹ • gradient q x :=
  ((Real.hasDerivAt_log hq0).comp_hasGradientAt hq.hasGradientAt).gradient

/-- Explicit formula `optimalControl q x = (q x)⁻¹ • gradient q x` when `q x ≠ 0`. -/
theorem optimalControl_eq_inv_smul_gradient {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) (hq0 : q x ≠ 0) :
    optimalControl q x = (q x)⁻¹ • gradient q x := by
  rw [optimalControl_apply, gradient_log hq hq0]

/-- Chain rule for the gradient of `-log q`: `∇(-log q)(x) = -(q(x))⁻¹ • ∇q(x)`. -/
theorem gradient_neg_log {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) (hq0 : q x ≠ 0) :
    gradient (fun y ↦ -Real.log (q y)) x = -(q x)⁻¹ • gradient q x := by
  have hneg : (fun y ↦ -Real.log (q y)) = -(fun y ↦ Real.log (q y)) := rfl
  rw [hneg, TauCeti.gradient_neg, gradient_log hq hq0, neg_smul]

/-- Coordinate Hessian chain rule for `φ ∘ q` at a `C²` point `x`. -/
theorem hessianMatrix_comp_apply {φ dφ : ℝ → ℝ} {φ'' : ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x)
    (hφ : ∀ᶠ t in 𝓝 (q x), HasDerivAt φ (dφ t) t)
    (hdφ : HasDerivAt dφ φ'' (q x)) (i j : Fin d) :
    hessianMatrix (fun y ↦ φ (q y)) x i j =
      dφ (q x) * hessianMatrix q x i j + φ'' * gradient q x i * gradient q x j := by
  have hq_diff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q y :=
    (hq.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hfderiv_ev : fderiv ℝ (fun z ↦ φ (q z)) =ᶠ[𝓝 x] fun y ↦ dφ (q y) • fderiv ℝ q y := by
    filter_upwards [hq.continuousAt.eventually hφ, hq_diff_ev] with y hφy hqy
    exact (hφy.comp_hasFDerivAt y hqy.hasFDerivAt).fderiv
  have hq_diff : DifferentiableAt ℝ q x := hq.differentiableAt (by norm_num)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdφ_comp : HasFDerivAt (fun y ↦ dφ (q y)) (φ'' • fderiv ℝ q x) x :=
    hdφ.comp_hasFDerivAt x hq_diff.hasFDerivAt
  have hprod : HasFDerivAt (fun y ↦ dφ (q y) • fderiv ℝ q y)
      (dφ (q x) • fderiv ℝ (fderiv ℝ q) x + (φ'' • fderiv ℝ q x).smulRight (fderiv ℝ q x)) x :=
    hdφ_comp.smul hf_diff.hasFDerivAt
  rw [hessianMatrix_apply, hfderiv_ev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hessianMatrix_apply]
  have hcoord : ∀ k : Fin d, fderiv ℝ q x (EuclideanSpace.single k 1) = gradient q x k := fun k ↦ by
    have h1 : ⟪EuclideanSpace.single k (1 : ℝ), gradient q x⟫_ℝ =
        fderiv ℝ q x (EuclideanSpace.single k 1) := by simp
    have h2 : ⟪EuclideanSpace.single k (1 : ℝ), gradient q x⟫_ℝ = gradient q x k := by
      rw [EuclideanSpace.inner_single_left]; simp
    exact h1.symm.trans h2
  rw [hcoord i, hcoord j]

/-- Trace of `(σ σᵀ)` against a rank-one outer product `g ⊗ g`: equals `‖σᵀ g‖²`. -/
theorem trace_diffTensor_outer (σ : Matrix (Fin d) (Fin r) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace ((σ * σᵀ) * Matrix.of fun i j ↦ g i * g j) = ‖σᵀ.toEuclideanLin g‖ ^ 2 := by
  rw [trace_mul_transpose_mul_eq_sum, ← inner_diffTensor_self, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.of_apply, RCLike.inner_apply, conj_trivial]
  have hmul : (σ * σᵀ).toEuclideanLin g i = ∑ j : Fin d, (σ * σᵀ) i j * g j := by
    change Matrix.mulVec (σ * σᵀ) g.ofLp i = _
    simp [Matrix.mulVec, dotProduct]
  rw [hmul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Hessian entry formula for `-log q` at a `C²` point with `q(x) ≠ 0`. -/
theorem hessianMatrix_neg_log_apply {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : ContDiffAt ℝ 2 q x) (hq0 : q x ≠ 0) (i j : Fin d) :
    hessianMatrix (fun y ↦ -Real.log (q y)) x i j =
      -(q x)⁻¹ * hessianMatrix q x i j + (q x)⁻¹ ^ 2 * gradient q x i * gradient q x j := by
  have hφ : ∀ᶠ t in 𝓝 (q x), HasDerivAt (fun s ↦ -Real.log s) (-t⁻¹) t :=
    (eventually_ne_nhds hq0).mono fun t ht ↦ (Real.hasDerivAt_log ht).neg
  have hdφ : HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((q x)⁻¹ ^ 2) (q x) := by
    convert (hasDerivAt_inv hq0).neg using 1; field_simp [hq0]
  exact hessianMatrix_comp_apply hq hφ hdφ i j

/-- Diffusion-weighted Hessian trace formula for `-log q`:
`tr(σ σᵀ ∇²(-log q)) = -(1/q) tr(σ σᵀ ∇²q) + (1/q²) ‖σᵀ ∇q‖²`. -/
theorem trace_diffTensor_hessianMatrix_neg_log
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) (hq0 : q x ≠ 0) :
    Matrix.trace (diffTensor σ x * hessianMatrix (fun y ↦ -Real.log (q y)) x) =
      -(q x)⁻¹ * Matrix.trace (diffTensor σ x * hessianMatrix q x) +
        (q x)⁻¹ ^ 2 * ‖(σ x)ᵀ.toEuclideanLin (gradient q x)‖ ^ 2 := by
  have hmat : hessianMatrix (fun y ↦ -Real.log (q y)) x =
      (-(q x)⁻¹) • hessianMatrix q x +
        ((q x)⁻¹ ^ 2) • Matrix.of fun i j ↦ gradient q x i * gradient q x j := by
    ext i j; rw [hessianMatrix_neg_log_apply hq hq0 i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
  rw [hmat, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, diffTensor_apply,
    trace_diffTensor_outer]

/-- Cole–Hopf HJB identity:
`ℒ(-log q)(x) - (1/2) ‖σ(x)ᵀ ∇(-log q)(x)‖² = -(1 / q(x)) ℒ q(x)`. -/
theorem cole_hopf_hjb
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) (hq0 : q x ≠ 0) :
    itoGenerator b σ (fun y ↦ -Real.log (q y)) x -
        (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (gradient (fun y ↦ -Real.log (q y)) x)‖ ^ 2 =
      -(q x)⁻¹ * itoGenerator b σ q x := by
  rw [itoGenerator_apply, itoGenerator_apply,
    gradient_neg_log (hq.differentiableAt (by norm_num)) hq0,
    trace_diffTensor_hessianMatrix_neg_log σ hq hq0, real_inner_smul_right, map_smul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  ring

/-- Controlled Hamiltonian evaluated on `-log q`:
`H(x, v, -log q) = (1/2) ‖σ(x)ᵀ (v - ∇ log q(x))‖² - (1 / q(x)) ℒ q(x)`. -/
theorem controlledHamiltonian_neg_log
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d)) (hq : ContDiffAt ℝ 2 q x) (hq0 : q x ≠ 0) :
    controlledHamiltonian b σ x v (fun y ↦ -Real.log (q y)) =
      (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin (v - optimalControl q x)‖ ^ 2 -
        (q x)⁻¹ * itoGenerator b σ q x := by
  rw [controlledHamiltonian_eq_sq_add, cole_hopf_hjb b σ hq hq0]
  have hsub : v + gradient (fun y ↦ -Real.log (q y)) x = v - optimalControl q x := by
    have hneg : (fun y ↦ -Real.log (q y)) = -(fun y ↦ Real.log (q y)) := rfl
    rw [hneg, TauCeti.gradient_neg, optimalControl_apply, sub_eq_add_neg]
  rw [hsub]; ring

/-- Neumann boundary condition transformation under `-log`:
`⟪n, ∇(-log q)(x)⟫ = -(1 / q(x)) ⟪n, ∇q(x)⟫`. -/
theorem neumann_neg_log {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (n : EuclideanSpace ℝ (Fin d)) (hq : DifferentiableAt ℝ q x) (hq0 : q x ≠ 0) :
    ⟪n, gradient (fun y ↦ -Real.log (q y)) x⟫_ℝ = -(q x)⁻¹ * ⟪n, gradient q x⟫_ℝ := by
  rw [gradient_neg_log hq hq0, real_inner_smul_right]

/-- Classical exit-time HJB solution for the regularized optimal control problem:
`(-log q_N⁺, v_N*)` solves the zero-discount HJB equation on `D` with exit cost `g_N`. -/
theorem isClassicalExitHJBSolution_regCommittor
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    (hN : 0 ≤ N) (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_nonneg : ∀ x ∈ D, 0 ≤ q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1)) :
    IsClassicalExitHJBSolution
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
      (fun y ↦ -Real.log (regCommittor q N y)) (regOptimalControl q N) := by
  rw [isClassicalExitHJBSolution_iff]
  have hreg_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 (regCommittor q N) x := fun x hx ↦ by
    rw [regCommittor_eq_smul_add_const]
    exact ((hq_c2 x hx).const_smul (1 - Real.exp (-N))).add contDiffAt_const
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hA : x ∈ closure A
    · rw [regExitCost_of_mem A N hA, regCommittor_eq_exp_neg_of_eq_zero N ((hbdy x hx).1 hA),
        Real.log_exp, neg_neg]
    · rw [regExitCost_of_notMem A N hA, regCommittor_eq_one_of_eq_one N ((hbdy x hx).2 hA),
        Real.log_one, neg_zero]
  · intro x hx v _
    have hH : ellipticHamiltonian (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w)
        (fun y _ ↦ σ y) (controlRunningCost σ) 0 x v (fun y ↦ -Real.log (regCommittor q N y)) =
        controlledHamiltonian b σ x v (fun y ↦ -Real.log (regCommittor q N y)) := by
      rw [controlledHamiltonian_def]
    rw [hH, controlledHamiltonian_neg_log b σ v (hreg_c2 x hx)
        (regCommittor_pos (hq_nonneg x hx) hN).ne',
      itoGenerator_regCommittor_eq_zero N (hq_c2 x hx) (hpde x hx), mul_zero, sub_zero]
    positivity
  · intro x hx
    refine ⟨Set.mem_univ _, ?_⟩
    rw [policyEllipticOp_apply]
    have hH : ellipticHamiltonian (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w)
        (fun y _ ↦ σ y) (controlRunningCost σ) 0 x (regOptimalControl q N x)
        (fun y ↦ -Real.log (regCommittor q N y)) =
        controlledHamiltonian b σ x (regOptimalControl q N x)
          (fun y ↦ -Real.log (regCommittor q N y)) := by
      rw [controlledHamiltonian_def]
    rw [hH, controlledHamiltonian_neg_log b σ (regOptimalControl q N x) (hreg_c2 x hx)
        (regCommittor_pos (hq_nonneg x hx) hN).ne',
      regOptimalControl_def, sub_self, map_zero, norm_zero,
      itoGenerator_regCommittor_eq_zero N (hq_c2 x hx) (hpde x hx)]
    ring

/-- Zero-discount exit transversality: on a finite measure space, if `|Q| ≤ M` on a set `S`
containing `Y_T` a.s. on `{T < τ}` and `τ < ⊤` a.s., then
`SatisfiesExitTransversality P 0 Q Y τ`. -/
theorem satisfiesExitTransversality_zero_of_ae_lt_top {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M : ℝ} {S : Set E} {Q : E → ℝ}
    {Y : ℝ → Ω → E} {τ : Ω → ℝ≥0∞}
    (hM : 0 ≤ M) (hbdd : ∀ x ∈ S, |Q x| ≤ M)
    (hmem : ∀ T : ℝ, 0 ≤ T → ∀ᵐ ω ∂P, ENNReal.ofReal T < τ ω → Y T ω ∈ S)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    SatisfiesExitTransversality P 0 Q Y τ := by
  classical
  rw [satisfiesExitTransversality_iff]
  let F : ℝ → Ω → ℝ := fun T ω ↦
    if ENNReal.ofReal (max T 0) < τ ω then Real.exp (-(0 : ℝ) * T) * Q (Y T ω) else 0
  let G : ℝ → Ω → ℝ := fun T ω ↦ if AEStronglyMeasurable (F T) P then F T ω else 0
  have hint_eq : (fun T : ℝ ↦ ∫ ω, F T ω ∂P) = fun T : ℝ ↦ ∫ ω, G T ω ∂P := by
    ext T
    by_cases hmeas : AEStronglyMeasurable (F T) P
    · simp only [G, ite_eq_left_iff.mpr fun h ↦ absurd hmeas h]
    · simp only [G, ite_eq_right_iff.mpr fun h ↦ absurd h hmeas, integral_zero]
      exact integral_undef fun hInt ↦ hmeas hInt.aestronglyMeasurable
  rw [hint_eq]
  have hG_meas : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (G T) P :=
    Filter.Eventually.of_forall fun T ↦ by
      by_cases hmeas : AEStronglyMeasurable (F T) P
      · simpa only [G, ite_eq_left_iff.mpr fun h ↦ absurd hmeas h] using hmeas
      · simpa only [G, ite_eq_right_iff.mpr fun h ↦ absurd h hmeas] using
          (aestronglyMeasurable_const (b := (0 : ℝ)))
  have hG_bound : ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂P, ‖G T ω‖ ≤ M :=
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
      (hmem T hT).mono fun ω hω ↦ by
        dsimp only [G, F]
        split_ifs with hmeas hlt
        · rw [max_eq_left hT] at hlt
          rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
          exact hbdd _ (hω hlt)
        · simpa using hM
        · simpa using hM
  have hG_lim : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ G T ω) atTop (𝓝 0) :=
    hfin.mono fun ω hωfin ↦ tendsto_const_nhds.congr' <|
      (eventually_gt_atTop (max (τ ω).toReal 0)).mono fun T hT ↦ by
        have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT.le
        have hTτ : (τ ω).toReal < T := lt_of_le_of_lt (le_max_left _ _) hT
        have hnotlt : ¬ ENNReal.ofReal (max T 0) < τ ω := by
          rw [max_eq_left hT0, not_lt]
          calc τ ω = ENNReal.ofReal (τ ω).toReal := (ENNReal.ofReal_toReal hωfin).symm
            _ ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal hTτ.le
        dsimp only [G, F]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt, ite_self]
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ M)
      hG_meas hG_bound (integrable_const M) hG_lim

/-- Transparent admissibility predicate for a controlled exit diffusion `(X, α, τ)` from `x₀`,
built on `ExitTimeVerification`'s `HasStoppedItoDynkinExpansion` and `SatisfiesExitTransversality`
so both HJB verification and concrete `MultiWienerSpace` witnesses can construct/eliminate it. -/
def IsExitDiffusion {d d' : ℕ} {A Ω : Type*} [MeasurableSpace Ω]
    (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)
    (f : EuclideanSpace ℝ (Fin d) → A → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (P : Measure Ω)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A) (τ : Ω → ℝ≥0∞) : Prop :=
  (X 0 =ᵐ[P] fun _ ↦ x₀) ∧
  (∀ᵐ ω ∂P, ∀ s ∈ exitInterval τ ω, X s ω ∈ D ∧ α s ω ∈ U) ∧
  (∀ᵐ ω ∂P, τ ω ≠ ⊤ → X (τ ω).toReal ω ∈ frontier D) ∧
  SatisfiesExitTransversality P γ Q X τ ∧
  (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω))
    (exitInterval τ ω) volume) ∧
  Integrable (fun ω ↦ ∫ s in exitInterval τ ω, ‖Real.exp (-γ * s) * f (X s ω) (α s ω)‖) P ∧
  Integrable (fun ω ↦
    if τ ω ≠ ⊤ then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P ∧
  (∀ T : ℝ, 0 ≤ T →
    Integrable (fun ω ↦ stoppedDiscountedValue γ Q X τ T ω) P ∧
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..stoppedTime τ T ω,
      Real.exp (-γ * s) * f (X s ω) (α s ω)) P ∧
    AEStronglyMeasurable (fun ω ↦ if τ ω ≤ ENNReal.ofReal T then
      Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P) ∧
  (∀ T : ℝ, 0 ≤ T →
    ∃ I : (ℝ → Ω → Fin d' → ℝ) → ℝ → Ω → ℝ,
      HasStoppedItoDynkinExpansion b Φ γ Q X α τ I T ∧
      Integrable (fun ω ↦ I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω) P ∧
      ∫ ω, I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω ∂P = 0 ∧
      ∀ᵐ ω ∂P, IntervalIntegrable
        (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) volume 0 T)

@[simp, grind =] theorem isExitDiffusion_iff {d d' : ℕ} {A Ω : Type*} [MeasurableSpace Ω]
    {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ}
    {f : EuclideanSpace ℝ (Fin d) → A → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {P : Measure Ω}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ → Ω → A} {τ : Ω → ℝ≥0∞} :
    IsExitDiffusion b Φ f g γ D U Q P x₀ X α τ ↔
      (X 0 =ᵐ[P] fun _ ↦ x₀) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ exitInterval τ ω, X s ω ∈ D ∧ α s ω ∈ U) ∧
      (∀ᵐ ω ∂P, τ ω ≠ ⊤ → X (τ ω).toReal ω ∈ frontier D) ∧
      SatisfiesExitTransversality P γ Q X τ ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω))
        (exitInterval τ ω) volume) ∧
      Integrable (fun ω ↦ ∫ s in exitInterval τ ω, ‖Real.exp (-γ * s) * f (X s ω) (α s ω)‖) P ∧
      Integrable (fun ω ↦
        if τ ω ≠ ⊤ then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P ∧
      (∀ T : ℝ, 0 ≤ T →
        Integrable (fun ω ↦ stoppedDiscountedValue γ Q X τ T ω) P ∧
        Integrable (fun ω ↦ ∫ s in (0 : ℝ)..stoppedTime τ T ω,
          Real.exp (-γ * s) * f (X s ω) (α s ω)) P ∧
        AEStronglyMeasurable (fun ω ↦ if τ ω ≤ ENNReal.ofReal T then
          Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P) ∧
      (∀ T : ℝ, 0 ≤ T →
        ∃ I : (ℝ → Ω → Fin d' → ℝ) → ℝ → Ω → ℝ,
          HasStoppedItoDynkinExpansion b Φ γ Q X α τ I T ∧
          Integrable (fun ω ↦ I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω) P ∧
          ∫ ω, I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω ∂P = 0 ∧
          ∀ᵐ ω ∂P, IntervalIntegrable
            (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) volume 0 T) := by
  rw [IsExitDiffusion]

/-- Classical HJB verification lower bound for any transparent `IsExitDiffusion`, proved directly
from `expected_td_residual_eq` and `tendsto_expected_stoppedValue_add_cost`. -/
theorem le_expectedDiscountedExitCost_of_isExitDiffusion {d d' : ℕ} {A Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ}
    {f : EuclideanSpace ℝ (Fin d) → A → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → A}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ → Ω → A} {τ : Ω → ℝ≥0∞}
    (hhjb : IsClassicalExitHJBSolution b Φ f g γ D U Q u)
    (hadm : IsExitDiffusion b Φ f g γ D U Q P x₀ X α τ) :
    Q x₀ ≤ expectedDiscountedExitCost P f g γ X α τ := by
  rw [isClassicalExitHJBSolution_iff] at hhjb
  rw [isExitDiffusion_iff] at hadm
  obtain ⟨hbdy, hHnonneg, _⟩ := hhjb
  obtain ⟨hX0, hDU, hexit_bdy, htrans, hcost_intOn, hcost_dom, hterm_int, hT_int, hito⟩ := hadm
  refine ge_of_tendsto (tendsto_expected_stoppedValue_add_cost hbdy hexit_bdy htrans hcost_intOn
    hcost_dom hterm_int (fun T hT ↦ (hT_int T hT).1) (fun T hT ↦ (hT_int T hT).2.1)
    (fun T hT ↦ (hT_int T hT).2.2)) ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  obtain ⟨I, hexp, hI_int, hI_zero, hdrift⟩ := hito T hT
  have hI0 : ∀ ω, I (stoppedDispersionIntegrand Φ γ Q X α τ) 0 ω = 0 := fun ω ↦ by
    have h0 := ((hasStoppedItoDynkinExpansion_iff b Φ γ Q X α τ).1 hexp) 0 ⟨le_rfl, hT⟩ ω
    simp only [intervalIntegral.integral_same, add_zero] at h0
    linarith
  have hZ0_eq : (fun ω ↦ stoppedDiscountedValue γ Q X τ 0 ω) =ᵐ[P] fun _ ↦ Q x₀ :=
    hX0.mono fun ω hω ↦ by dsimp only; rw [stoppedDiscountedValue_zero, hω]
  have hcost_path : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω))
      volume (stoppedTime τ 0 ω) (stoppedTime τ T ω) := hcost_intOn.mono fun ω hω ↦ by
    rw [stoppedTime_zero, intervalIntegrable_iff_integrableOn_Ioo_of_le (stoppedTime_nonneg τ T ω)]
    exact hω.mono_set fun s hs ↦
      (mem_exitInterval_iff _ _ _).mpr ⟨hs.1.le, ((lt_stoppedTime_iff hs.1.le).1 hs.2).2⟩
  have htd := expected_td_residual_eq hexp le_rfl hT le_rfl hdrift hcost_path
    ((integrable_const (Q x₀)).congr hZ0_eq.symm) (hT_int T hT).1
    (by simpa [stoppedTime_zero] using (hT_int T hT).2.1) (by simp [hI0]) hI_int
    (by simpa [hI0] using hI_zero)
  have hZ0_val : ∫ ω, stoppedDiscountedValue γ Q X τ 0 ω ∂P = Q x₀ := by
    rw [integral_congr_ae hZ0_eq, integral_const, probReal_univ, one_smul]
  have hrhs_nonneg : 0 ≤ ∫ ω, (∫ s in stoppedTime τ 0 ω..stoppedTime τ T ω,
      Real.exp (-γ * s) * ellipticHamiltonian b Φ f γ (X s ω) (α s ω) Q) ∂P :=
    integral_nonneg_of_ae (hDU.mono fun ω hω ↦ by
      dsimp only
      rw [stoppedTime_zero, intervalIntegral.integral_of_le (stoppedTime_nonneg τ T ω)]
      refine integral_nonneg_of_ae ?_
      have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ stoppedTime τ T ω := by
        rw [ae_iff]; simp [measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with s hs hne
      have hmem : s ∈ exitInterval τ ω := (mem_exitInterval_iff _ _ _).mpr
        ⟨hs.1.le, ((lt_stoppedTime_iff hs.1.le).1 (lt_of_le_of_ne hs.2 hne)).2⟩
      exact mul_nonneg (Real.exp_nonneg _) (hHnonneg _ (hω s hmem).1 _ (hω s hmem).2))
  simp only [stoppedTime_zero] at htd hrhs_nonneg
  linarith

/-- Classical HJB verification equality for any transparent `IsExitDiffusion` via
`feynmanKac_exitTime`. -/
theorem eq_expectedDiscountedExitCost_of_isExitDiffusion {d d' : ℕ} {A Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ}
    {f : EuclideanSpace ℝ (Fin d) → A → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → A}
    {x₀ : EuclideanSpace ℝ (Fin d)} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hhjb : IsClassicalExitHJBSolution b Φ f g γ D U Q u)
    (hadm : IsExitDiffusion b Φ f g γ D U Q P x₀ X
      (fun s ω ↦ u (X s ω)) (firstExitTime D X)) :
    Q x₀ = expectedDiscountedExitCost P f g γ X (fun s ω ↦ u (X s ω)) (firstExitTime D X) := by
  rw [isClassicalExitHJBSolution_iff] at hhjb
  rw [isExitDiffusion_iff] at hadm
  obtain ⟨hbdy, _, hu⟩ := hhjb
  obtain ⟨hX0, _, hexit_bdy, htrans, hcost_intOn, hcost_dom, hterm_int, hT_int, hito⟩ := hadm
  exact feynmanKac_exitTime hX0 (fun x hx ↦ (hu x hx).2) hbdy hexit_bdy htrans hcost_intOn
    hcost_dom hterm_int (fun T hT ↦ (hT_int T hT).1) (fun T hT ↦ (hT_int T hT).2.1)
    (fun T hT ↦ (hT_int T hT).2.2) hito

/-- Regularized HJB verification lower bound: `-log q_N⁺(x₀) ≤ C_{x₀}[N; v]` for every
transparent admissible exit diffusion. -/
theorem regOptimalCost_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {Y v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : Ω → ℝ≥0∞}
    (hN : 0 ≤ N) (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_nonneg : ∀ x ∈ D, 0 ≤ q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hadm : IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
      (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y v τ) :
    -Real.log (regCommittor q N x₀) ≤ expectedRegCost P σ A N Y v τ := by
  rw [expectedRegCost_def]
  exact le_expectedDiscountedExitCost_of_isExitDiffusion
    (isClassicalExitHJBSolution_regCommittor hN hq_c2 hq_nonneg hpde hbdy) hadm

/-- Regularized HJB verification lower bound via upstream `IsAdmissibleExitDiffusion`. -/
theorem regOptimalCost_le_of_isAdmissibleExitDiffusion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {Y v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : Ω → ℝ≥0∞}
    (hN : 0 ≤ N) (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_nonneg : ∀ x ∈ D, 0 ≤ q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hadm : IsAdmissibleExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
      (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y v τ) :
    -Real.log (regCommittor q N x₀) ≤ expectedRegCost P σ A N Y v τ := by
  rw [expectedRegCost_def]
  exact le_expectedDiscountedExitCost_of_isClassicalExitHJBSolution
    (isClassicalExitHJBSolution_regCommittor hN hq_c2 hq_nonneg hpde hbdy) hadm

/-- Regularized HJB optimality over transparent `IsExitDiffusion`s: `-log q_N⁺(x₀)` equals the
infimum of `C_{x₀}[N; v']`, attained by `v_N*`. -/
theorem regOptimalCost_eq_sInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 0 ≤ N) (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_nonneg : ∀ x ∈ D, 0 ≤ q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hadm : IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
      (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y
      (fun s ω ↦ regOptimalControl q N (Y s ω)) (firstExitTime D Y)) :
    -Real.log (regCommittor q N x₀) =
      sInf {J : ℝ | ∃ (Y' v' : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ' : Ω → ℝ≥0∞),
        IsExitDiffusion
          (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
          (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
          (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y' v' τ' ∧
        J = expectedRegCost P σ A N Y' v' τ'} := by
  have hhjb := isClassicalExitHJBSolution_regCommittor hN hq_c2 hq_nonneg hpde hbdy
  let S : Set ℝ := {J : ℝ | ∃ (Y' v' : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ' : Ω → ℝ≥0∞),
    IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
      (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y' v' τ' ∧
    J = expectedRegCost P σ A N Y' v' τ'}
  have hmem : -Real.log (regCommittor q N x₀) ∈ S :=
    ⟨Y, fun s ω ↦ regOptimalControl q N (Y s ω), firstExitTime D Y, hadm, by
      rw [expectedRegCost_def]
      exact eq_expectedDiscountedExitCost_of_isExitDiffusion hhjb hadm⟩
  have hlb : ∀ J ∈ S, -Real.log (regCommittor q N x₀) ≤ J := fun _ ⟨_, _, _, hadm', hJ⟩ ↦
    hJ ▸ regOptimalCost_le hN hq_c2 hq_nonneg hpde hbdy hadm'
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- Regularized HJB optimality via upstream `IsAdmissibleExitDiffusion`. -/
theorem regOptimalCost_eq_sInf_of_isAdmissibleExitDiffusion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 0 ≤ N) (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_nonneg : ∀ x ∈ D, 0 ≤ q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hadm : IsAdmissibleExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
      (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y
      (fun s ω ↦ regOptimalControl q N (Y s ω)) (firstExitTime D Y)) :
    -Real.log (regCommittor q N x₀) =
      sInf {J : ℝ | ∃ (Y' v' : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ' : Ω → ℝ≥0∞),
        IsAdmissibleExitDiffusion
          (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
          (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
          (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y' v' τ' ∧
        J = expectedRegCost P σ A N Y' v' τ'} := by
  simpa only [expectedRegCost_def] using
    eq_sInf_expectedDiscountedExitCost_of_isClassicalExitHJBSolution
      (isClassicalExitHJBSolution_regCommittor hN hq_c2 hq_nonneg hpde hbdy) hadm

end Step4

/-! ### Step 5: Explicit regularized optimal control formula and uniform Novikov bound -/

section Step5

/-- Explicit formula for the regularized optimal control:
`v_N*(x) = ((1 - e^{-N}) / (q(x)(1 - e^{-N}) + e^{-N})) ∇q(x)`. -/
theorem regOptimalControl_eq {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q x) (hq0 : 0 ≤ q x) (hN : 0 ≤ N) :
    regOptimalControl q N x =
      ((1 - Real.exp (-N)) / (q x * (1 - Real.exp (-N)) + Real.exp (-N))) • gradient q x := by
  have hreg_diff : DifferentiableAt ℝ (regCommittor q N) x := by
    rw [regCommittor_eq_smul_add_const]
    exact (hq.const_smul (1 - Real.exp (-N))).add (differentiableAt_const _)
  rw [regOptimalControl_apply, gradient_log hreg_diff (regCommittor_pos hq0 hN).ne',
    gradient_regCommittor N hq, smul_smul]
  congr 1
  have hden : regCommittor q N x = q x * (1 - Real.exp (-N)) + Real.exp (-N) := by
    rw [regCommittor_apply]; ring
  rw [hden, div_eq_inv_mul]

/-- Uniform pointwise control bound `‖σ(x)ᵀ v_N*(x)‖ ≤ e^N ‖σ(x)ᵀ ∇q(x)‖`. -/
theorem norm_transpose_mul_regOptimalControl_le
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q x) (hq0 : 0 ≤ q x) (hN : 0 ≤ N) :
    ‖(σ x)ᵀ.toEuclideanLin (regOptimalControl q N x)‖ ≤
      Real.exp N * ‖(σ x)ᵀ.toEuclideanLin (gradient q x)‖ := by
  rw [regOptimalControl_eq hq hq0 hN, map_smul, norm_smul, Real.norm_eq_abs]
  have hexp_pos : 0 < Real.exp (-N) := Real.exp_pos (-N)
  have hnum_nonneg : 0 ≤ 1 - Real.exp (-N) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hN))
  have hden_ge : Real.exp (-N) ≤ q x * (1 - Real.exp (-N)) + Real.exp (-N) :=
    le_add_of_nonneg_left (mul_nonneg hq0 hnum_nonneg)
  have hc_nonneg : 0 ≤ (1 - Real.exp (-N)) / (q x * (1 - Real.exp (-N)) + Real.exp (-N)) :=
    div_nonneg hnum_nonneg (lt_of_lt_of_le hexp_pos hden_ge).le
  rw [abs_of_nonneg hc_nonneg]
  have hc_le : (1 - Real.exp (-N)) / (q x * (1 - Real.exp (-N)) + Real.exp (-N)) ≤ Real.exp N := by
    calc (1 - Real.exp (-N)) / (q x * (1 - Real.exp (-N)) + Real.exp (-N))
        ≤ 1 / Real.exp (-N) := div_le_div₀ zero_le_one (by linarith) hexp_pos hden_ge
      _ = Real.exp N := by rw [one_div, Real.exp_neg, inv_inv]
  exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)

/-- Finite-horizon Novikov bound for any control whose `σᵀ v` norm is bounded by `K` on `(0, T]`. -/
theorem finiteHorizon_novikov_of_bounded_control {Ω : Type*}
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (Y v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) {T K : ℝ} (hT : 0 ≤ T) (ω : Ω)
    (hbdd : ∀ s ∈ Set.Ioc 0 T, ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ≤ K) :
    Real.exp ((1 / 2 : ℝ) *
        ∫ s in Set.Ioc 0 T, ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ^ 2) ≤
      Real.exp ((1 / 2 : ℝ) * K ^ 2 * T) := by
  by_cases hInt : IntegrableOn (fun s ↦ ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ^ 2)
      (Set.Ioc 0 T) volume
  · refine Real.exp_le_exp.mpr ?_
    have hmono : (∫ s in Set.Ioc 0 T, ‖(σ (Y s ω))ᵀ.toEuclideanLin (v s ω)‖ ^ 2) ≤
        ∫ _s in Set.Ioc 0 T, K ^ 2 :=
      setIntegral_mono_on hInt (integrableOn_const (by simp)) measurableSet_Ioc fun s hs ↦
        pow_le_pow_left₀ (norm_nonneg _) (hbdd s hs) 2
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT] at hmono
    linarith
  · rw [integral_undef hInt, mul_zero]
    exact Real.exp_le_exp.mpr (by positivity)

end Step5

end Papers.arxiv_2305_17112

end
end
