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

public import Papers.arxiv_2305_17112.OptimalControlRegularized

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.Gradient

/-!
# Theorem 3.1: Optimal Control for the Transition Path Process (`arXiv:2305.17112v1`)

Formalization of Section 3.1 (Theorem 3.1) and Appendix C Step 6 of Yuan, Shah, Bentz, and
Cameron, *Optimal control for sampling the transition path process and estimating rates*
(`arXiv:2305.17112v1`), under standard Lean axioms: `N → ∞` lower bound, Doob `h`-transform
harmonicity of `1 / q⁺`, superlevel exit-time topology and Feynman–Kac identities on
`{x ∈ D | δ < q x}`, almost-sure avoidance of `closure A`, monotone convergence attainment of
`-log q⁺(x₀)`, and Theorem 3.1.

## Main declarations

* Limit `N → ∞` lower bound: `tendsto_regOptimalControl`,
  `tendsto_transpose_mul_regOptimalControl`, `expectedRegCost_le_expectedCostENN`,
  `neg_log_committor_le_expectedCostENN`.
* Doob `h`-transform & superlevel exit topology: `tppGenerator_inv_eq`,
  `tppGenerator_inv_committor`, `firstExitTime_mono_set`, `frontier_sublevel_eq_or`,
  `iSup_firstExitTime_sublevel`, `eventually_eq_delta_of_mem_closureA`.
* Level-`δ` Feynman–Kac & Theorem 3.1: `feynmanKac_inv_committor_delta`,
  `feynmanKac_neg_log_committor_delta`, `exit_delta_prob_eq`,
  `tendsto_delta_log_delta_mul_prob`, `ae_notMem_closureA`,
  `expectedCostENN_optimalControl_eq`, `controlledHamiltonian_neg_log_eq_min_iff`,
  `theorem_3_1_optimalControl`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

variable {d r : ℕ}

/-! ### Step 6: Limit `N → ∞`, Doob `h`-transform attainment, and Theorem 3.1 -/

section Step6

/-- Pointwise convergence of the regularized optimal control `v_N*(x) → v*(x) = ∇ log q⁺(x)`
as `N → ∞` whenever `0 < q(x)`. -/
theorem tendsto_regOptimalControl {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) (hq0 : 0 < q x) :
    Tendsto (fun N : ℝ ↦ regOptimalControl q N x) atTop (𝓝 (optimalControl q x)) := by
  have hexp : Tendsto (fun N : ℝ ↦ Real.exp (-N)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hnum : Tendsto (fun N : ℝ ↦ 1 - Real.exp (-N)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun N : ℝ ↦ q x * (1 - Real.exp (-N)) + Real.exp (-N)) atTop (𝓝 (q x)) := by
    simpa using (tendsto_const_nhds.mul hnum).add hexp
  have hratio : Tendsto
      (fun N : ℝ ↦ (1 - Real.exp (-N)) / (q x * (1 - Real.exp (-N)) + Real.exp (-N)))
      atTop (𝓝 (q x)⁻¹) := by
    have hdiv : Tendsto
        (fun N : ℝ ↦ (1 - Real.exp (-N)) / (q x * (1 - Real.exp (-N)) + Real.exp (-N)))
        atTop (𝓝 (1 / q x)) :=
      (hnum.div hden hq0.ne').congr fun N ↦ Pi.div_apply _ _ N
    rwa [one_div] at hdiv
  have hlim : Tendsto
      (fun N : ℝ ↦
        ((1 - Real.exp (-N)) / (q x * (1 - Real.exp (-N)) + Real.exp (-N))) • gradient q x)
      atTop (𝓝 (optimalControl q x)) := by
    rw [optimalControl_eq_inv_smul_gradient hq hq0.ne']
    exact hratio.smul_const (gradient q x)
  exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun N hN ↦
    (regOptimalControl_eq hq hq0.le hN).symm)

/-- Pointwise convergence `σ(x)ᵀ v_N*(x) → σ(x)ᵀ v*(x)` as `N → ∞`. -/
theorem tendsto_transpose_mul_regOptimalControl
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q x) (hq0 : 0 < q x) :
    Tendsto (fun N : ℝ ↦ (σ x)ᵀ.toEuclideanLin (regOptimalControl q N x)) atTop
      (𝓝 ((σ x)ᵀ.toEuclideanLin (optimalControl q x))) :=
  (((σ x)ᵀ.toEuclideanLin.continuous_of_finiteDimensional).tendsto _).comp
    (tendsto_regOptimalControl hq hq0)

/-- Monotonicity between regularized and extended (`ℝ≥0∞`-valued) cost functionals:
for any `0 ≤ N`, `ENNReal.ofReal (C_x[N; v]) ≤ C_x[v]`. -/
theorem expectedRegCost_le_expectedCostENN {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) {N : ℝ} (hN : 0 ≤ N)
    (Y v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ≥0∞) :
    ENNReal.ofReal (expectedRegCost P σ A N Y v τ) ≤ expectedCostENN P σ A Y v τ := by
  rw [expectedRegCost_def, expectedDiscountedExitCost_def, expectedCostENN_def]
  set F : Ω → ℝ := fun ω ↦
    (∫ s in exitInterval τ ω, Real.exp (-(0 : ℝ) * s) * controlRunningCost σ (Y s ω) (v s ω)) +
    if τ ω ≠ ⊤ then
      Real.exp (-(0 : ℝ) * (τ ω).toReal) * regExitCost A N (Y (τ ω).toReal ω)
    else 0
  have hreg_nn : ∀ y, 0 ≤ regExitCost A N y := fun y ↦ by
    by_cases hA : y ∈ closure A
    · rwa [regExitCost_of_mem A N hA]
    · rw [regExitCost_of_notMem A N hA]
  by_cases hInt : Integrable F P
  · have hF_nonneg : ∀ ω : Ω, 0 ≤ F ω := fun ω ↦
      add_nonneg (integral_nonneg fun s ↦
        mul_nonneg (Real.exp_nonneg _) (controlRunningCost_nonneg σ _ _))
        (by split_ifs; exacts [mul_nonneg (Real.exp_nonneg _) (hreg_nn _), le_rfl])
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hF_nonneg)]
    refine lintegral_mono fun ω ↦ ?_
    have hrun_nonneg : 0 ≤ ∫ s in exitInterval τ ω, controlRunningCost σ (Y s ω) (v s ω) :=
      integral_nonneg fun s ↦ controlRunningCost_nonneg σ _ _
    have hterm_nonneg : 0 ≤ if τ ω ≠ ⊤ then regExitCost A N (Y (τ ω).toReal ω) else 0 := by
      split_ifs; exacts [hreg_nn _, le_rfl]
    have hF_simp : F ω = (∫ s in exitInterval τ ω, controlRunningCost σ (Y s ω) (v s ω)) +
        if τ ω ≠ ⊤ then regExitCost A N (Y (τ ω).toReal ω) else 0 := by
      simp only [F, neg_zero, zero_mul, Real.exp_zero, one_mul]
    rw [hF_simp, ENNReal.ofReal_add hrun_nonneg hterm_nonneg]
    refine add_le_add ?_ ?_
    · by_cases hInt_s : IntegrableOn (fun s ↦ controlRunningCost σ (Y s ω) (v s ω))
          (exitInterval τ ω) volume
      · exact (ofReal_integral_eq_lintegral_ofReal hInt_s
          (Filter.Eventually.of_forall fun s ↦ controlRunningCost_nonneg σ _ _)).le
      · rw [integral_undef hInt_s, ENNReal.ofReal_zero]
        exact zero_le
    · split_ifs with hfin
      · by_cases hA : Y (τ ω).toReal ω ∈ closure A
        · rw [regExitCost_of_mem A N hA, exitCostENN_of_mem A hA]; exact le_top
        · rw [regExitCost_of_notMem A N hA, exitCostENN_of_notMem A hA, ENNReal.ofReal_zero]
      · simp
  · rw [integral_undef hInt, ENNReal.ofReal_zero]
    exact zero_le

/-- Unregularized lower bound of Theorem 3.1: letting `N → ∞` yields
`ENNReal.ofReal (-log q⁺(x₀)) ≤ C_{x₀}[v]` for every diffusion admissible for all large `N`. -/
theorem neg_log_committor_le_expectedCostENN {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : Ω → ℝ≥0∞}
    (hq_pos : 0 < q x₀)
    (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_nonneg : ∀ x ∈ D, 0 ≤ q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hadm : ∀ᶠ N : ℝ in atTop,
      IsExitDiffusion
        (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
        (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
        (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y v τ) :
    ENNReal.ofReal (-Real.log (q x₀)) ≤ expectedCostENN P σ A Y v τ := by
  have hlim : Tendsto (fun N : ℝ ↦ ENNReal.ofReal (-Real.log (regCommittor q N x₀)))
      atTop (𝓝 (ENNReal.ofReal (-Real.log (q x₀)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_neg_log_regCommittor hq_pos)
  refine le_of_tendsto hlim ?_
  filter_upwards [hadm, eventually_ge_atTop (0 : ℝ)] with N hadmN hN
  calc ENNReal.ofReal (-Real.log (regCommittor q N x₀))
      ≤ ENNReal.ofReal (expectedRegCost P σ A N Y v τ) :=
        ENNReal.ofReal_le_ofReal (regOptimalCost_le hN hq_c2 hq_nonneg hpde hbdy hadmN)
    _ ≤ expectedCostENN P σ A Y v τ := expectedRegCost_le_expectedCostENN σ A hN Y v τ

/-- Exact Doob `h`-transform identity for `1 / q`:
`ℒ_AB (1 / q)(x) = -(1 / q(x)²) ℒ q(x)`. -/
theorem tppGenerator_inv_eq
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) (hq0 : q x ≠ 0) :
    tppGenerator b σ q (fun y ↦ (q y)⁻¹) x = -(q x)⁻¹ ^ 2 * itoGenerator b σ q x := by
  have hq_diff : DifferentiableAt ℝ q x := hq.differentiableAt (by norm_num)
  have hsc : -((q x) ^ 2)⁻¹ = -(q x)⁻¹ ^ 2 := by field_simp [hq0]
  have hgrad_inv : gradient (fun y ↦ (q y)⁻¹) x = (-(q x)⁻¹ ^ 2) • gradient q x := by
    have h1 := ((hasDerivAt_inv hq0).comp_hasGradientAt hq_diff.hasGradientAt).gradient
    simpa [Function.comp_def, hsc] using h1
  have hφ : ∀ᶠ t in 𝓝 (q x), HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t :=
    (eventually_ne_nhds hq0).mono fun t ht ↦ hasDerivAt_inv ht
  have hdφ : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 * (q x)⁻¹ ^ 3) (q x) := by
    convert ((hasDerivAt_pow 2 (q x)).inv (pow_ne_zero 2 hq0)).neg using 1
    field_simp [hq0]; ring
  have hhess : hessianMatrix (fun y ↦ (q y)⁻¹) x =
      (-(q x)⁻¹ ^ 2) • hessianMatrix q x +
        (2 * (q x)⁻¹ ^ 3) • Matrix.of fun i j ↦ gradient q x i * gradient q x j := by
    ext i j; rw [hessianMatrix_comp_apply hq hφ hdφ i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hsc]; ring
  have htrace : Matrix.trace (diffTensor σ x * hessianMatrix (fun y ↦ (q y)⁻¹) x) =
      -(q x)⁻¹ ^ 2 * Matrix.trace (diffTensor σ x * hessianMatrix q x) +
        2 * (q x)⁻¹ ^ 3 * ‖(σ x)ᵀ.toEuclideanLin (gradient q x)‖ ^ 2 := by
    rw [hhess, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, diffTensor_apply,
      trace_diffTensor_outer]
  have hquad : ⟪(diffTensor σ x).toEuclideanLin (gradient q x), gradient q x⟫_ℝ =
      ‖(σ x)ᵀ.toEuclideanLin (gradient q x)‖ ^ 2 := by
    rw [real_inner_comm, diffTensor_apply, inner_diffTensor_self]
  rw [tppGenerator_apply, itoGenerator_apply, itoGenerator_apply, tppDrift_apply,
    optimalControl_eq_inv_smul_gradient hq_diff hq0, hgrad_inv, htrace, inner_add_left,
    real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right, hquad]
  ring

/-- Doob `h`-transform harmonicity of `1 / q`: if `ℒ q(x) = 0` and `q(x) ≠ 0`, then
`ℒ_AB (1 / q)(x) = 0`. -/
theorem tppGenerator_inv_committor
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) (hq0 : q x ≠ 0) (hpde : itoGenerator b σ q x = 0) :
    tppGenerator b σ q (fun y ↦ (q y)⁻¹) x = 0 := by
  rw [tppGenerator_inv_eq b σ hq hq0, hpde, mul_zero]

/-- Monotonicity of `firstExitTime` with respect to domain inclusion. -/
theorem firstExitTime_mono_set {E Ω : Type*} {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂)
    (X : ℝ → Ω → E) (ω : Ω) : firstExitTime D₁ X ω ≤ firstExitTime D₂ X ω := by
  rw [firstExitTime_apply, firstExitTime_apply]
  exact sInf_le_sInf (Set.image_mono fun _ ⟨ht, hnot⟩ ↦ ⟨ht, fun h1 ↦ hnot (hsub h1)⟩)

private lemma notMem_of_firstExitTime_ne_top {E Ω : Type*} [TopologicalSpace E]
    {U : Set E} {X : ℝ → Ω → E} {ω : Ω}
    (hU : IsOpen U) (hcont : Continuous fun t ↦ X t ω)
    (hfin : firstExitTime U X ω ≠ ⊤) :
    X (firstExitTime U X ω).toReal ω ∉ U := by
  set s : ℝ := (firstExitTime U X ω).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hτ_eq : firstExitTime U X ω = ENNReal.ofReal s := (ENNReal.ofReal_toReal hfin).symm
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) s hmem
  have hge : ENNReal.ofReal (s + ε / 2) ≤ firstExitTime U X ω := by
    rw [firstExitTime_apply]
    refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨t, ⟨ht0, htnot⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    have htU : X t ω ∈ U := by
      by_cases hts : t < s
      · exact mem_of_lt_firstExitTime ht0
          (hτ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hts)
      · push Not at hts
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts)]
        linarith
    exact htnot htU
  rw [hτ_eq] at hge
  have hle : s + ε / 2 ≤ s := (ENNReal.ofReal_le_ofReal_iff hs0).1 hge
  linarith

private lemma mem_closure_of_firstExitTime_ne_top {E Ω : Type*} [TopologicalSpace E]
    {U : Set E} {X : ℝ → Ω → E} {ω : Ω}
    (hcont : Continuous fun t ↦ X t ω) (h0 : X 0 ω ∈ U)
    (hfin : firstExitTime U X ω ≠ ⊤) :
    X (firstExitTime U X ω).toReal ω ∈ closure U := by
  set s : ℝ := (firstExitTime U X ω).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hτ_eq : firstExitTime U X ω = ENNReal.ofReal s := (ENNReal.ofReal_toReal hfin).symm
  rcases eq_or_lt_of_le hs0 with hzero | hspos
  · rw [← hzero]; exact subset_closure h0
  · let tseq : ℕ → ℝ := fun k ↦ s * (1 - 1 / ((k : ℝ) + 2))
    have htseq_tendsto : Tendsto tseq atTop (𝓝 s) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          dsimp only [Function.comp_def]; push_cast; ring
      have h2 : Tendsto (fun k : ℕ ↦ s * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (s * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
      simpa [tseq] using h2
    refine mem_closure_of_tendsto (hcont.continuousAt.tendsto.comp htseq_tendsto)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_lt1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk_pos]; linarith
    have ht_nonneg : 0 ≤ tseq k := mul_nonneg hspos.le (sub_nonneg.2 hk_lt1.le)
    have ht_lt : tseq k < s := by
      have : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [div_pos zero_lt_one hk_pos]
      nlinarith
    exact mem_of_lt_firstExitTime ht_nonneg
      (hτ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hspos).2 ht_lt)

private lemma mem_frontier_of_firstExitTime_ne_top {E Ω : Type*} [TopologicalSpace E]
    {U : Set E} {X : ℝ → Ω → E} {ω : Ω}
    (hU : IsOpen U) (hcont : Continuous fun t ↦ X t ω) (h0 : X 0 ω ∈ U)
    (hfin : firstExitTime U X ω ≠ ⊤) :
    X (firstExitTime U X ω).toReal ω ∈ frontier U :=
  ⟨mem_closure_of_firstExitTime_ne_top hcont h0 hfin,
    by rw [hU.interior_eq]; exact notMem_of_firstExitTime_ne_top hU hcont hfin⟩

/-- Boundary dichotomy for the committor superlevel domain `{x ∈ D | δ < q x}`: every frontier
point satisfies either `q x = δ` (interior truncation boundary) or `q x = 1` (target boundary). -/
theorem frontier_sublevel_eq_or {D A : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hD : IsOpen D) (hq_cont : Continuous q) (hδ0 : 0 < δ)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier {y ∈ D | δ < q y}) :
    q x = δ ∨ q x = 1 := by
  have hU : IsOpen {y ∈ D | δ < q y} := hD.inter (isOpen_lt continuous_const hq_cont)
  have hge : δ ≤ q x := by
    have hsub : {y ∈ D | δ < q y} ⊆ {y | δ ≤ q y} := fun _ hy ↦ le_of_lt hy.2
    exact closure_minimal hsub (isClosed_le continuous_const hq_cont) hx.1
  by_cases hxD : x ∈ D
  · left
    have hnot : x ∉ {y ∈ D | δ < q y} := by rw [← hU.interior_eq]; exact hx.2
    exact le_antisymm (not_lt.1 fun hlt ↦ hnot ⟨hxD, hlt⟩) hge
  · right
    have hsubD : {y ∈ D | δ < q y} ⊆ D := fun _ hy ↦ hy.1
    have hxfr : x ∈ frontier D := ⟨closure_mono hsubD hx.1, by rw [hD.interior_eq]; exact hxD⟩
    by_cases hA : x ∈ closure A
    · exfalso; linarith [(hbdy x hxfr).1 hA]
    · exact (hbdy x hxfr).2 hA

/-- Monotone exhaustion of the first exit time `τ_D` by superlevel exit times `τ_{D_{δ_n}}`
for any continuous path whenever `q > 0` on the open domain `D`. -/
theorem iSup_firstExitTime_sublevel {Ω : Type*}
    {D : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {δ : ℕ → ℝ} {ω : Ω}
    (hD : IsOpen D) (hq_cont : Continuous q) (hq_pos : ∀ x ∈ D, 0 < q x)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) (hcont : Continuous fun t ↦ Y t ω) :
    (⨆ n, firstExitTime {x ∈ D | δ n < q x} Y ω) = firstExitTime D Y ω := by
  refine le_antisymm
    (iSup_le fun n ↦ firstExitTime_mono_set (D₁ := {x ∈ D | δ n < q x}) (fun _ hx ↦ hx.1) Y ω) ?_
  by_contra hlt
  push Not at hlt
  set S : ℝ≥0∞ := ⨆ n, firstExitTime {x ∈ D | δ n < q x} Y ω
  have hS_ne : S ≠ ⊤ := ne_top_of_lt hlt
  set s : ℝ := S.toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hS_eq : S = ENNReal.ofReal s := (ENNReal.ofReal_toReal hS_ne).symm
  have hIcc_in_D : ∀ t ∈ Set.Icc (0 : ℝ) s, Y t ω ∈ D := fun t ⟨ht0, hts⟩ ↦
    mem_of_lt_firstExitTime ht0 (lt_of_le_of_lt (hS_eq ▸ ENNReal.ofReal_le_ofReal hts) hlt)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hs0⟩ (hq_cont.comp hcont).continuousOn
  have hm_pos : 0 < q (Y t₀ ω) := hq_pos _ (hIcc_in_D t₀ ht₀_mem)
  obtain ⟨n, hn⟩ := (hδ_lim.eventually (gt_mem_nhds hm_pos)).exists
  set U_n : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ D | δ n < q x}
  have hU_n : IsOpen U_n := hD.inter (isOpen_lt continuous_const hq_cont)
  have hIcc_in_Un : ∀ t ∈ Set.Icc (0 : ℝ) s, Y t ω ∈ U_n := fun t ht ↦
    ⟨hIcc_in_D t ht, lt_of_lt_of_le hn (ht₀_min ht)⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (hU_n.preimage hcont) s (hIcc_in_Un s ⟨hs0, le_rfl⟩)
  have hge : ENNReal.ofReal (s + ε / 2) ≤ firstExitTime U_n Y ω := by
    rw [firstExitTime_apply]
    refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨t, ⟨ht0, htnot⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra htlt
    push Not at htlt
    have htU : Y t ω ∈ U_n := by
      by_cases hts : t ≤ s
      · exact hIcc_in_Un t ⟨ht0, hts⟩
      · push Not at hts
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts.le)]
        linarith
    exact htnot htU
  have hle : ENNReal.ofReal (s + ε / 2) ≤ ENNReal.ofReal s :=
    hge.trans (hS_eq ▸ le_iSup (fun k ↦ firstExitTime {x ∈ D | δ k < q x} Y ω) n)
  have : s + ε / 2 ≤ s := (ENNReal.ofReal_le_ofReal_iff hs0).1 hle
  linarith

/-- Any continuous path starting at `x₀ ∈ D` (with `q x₀ > 0`) that exits `D` through `closure A`
must eventually hit every small superlevel boundary `{q = δ_n}`. -/
theorem eventually_eq_delta_of_mem_closureA {Ω : Type*}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {δ : ℕ → ℝ} {ω : Ω}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hq_cont : Continuous q) (hq_pos : 0 < q x₀)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hcont : Continuous fun t ↦ Y t ω) (hY0 : Y 0 ω = x₀)
    (hfin : firstExitTime D Y ω ≠ ⊤)
    (hA : Y (firstExitTime D Y ω).toReal ω ∈ closure A) :
    ∀ᶠ n in atTop, q (Y (firstExitTime {x ∈ D | δ n < q x} Y ω).toReal ω) = δ n := by
  set T : ℝ := (firstExitTime D Y ω).toReal
  have hT_eq : firstExitTime D Y ω = ENNReal.ofReal T := (ENNReal.ofReal_toReal hfin).symm
  have hfrD : Y T ω ∈ frontier D := mem_frontier_of_firstExitTime_ne_top hD hcont (hY0 ▸ hx₀) hfin
  have hqT : q (Y T ω) = 0 := (hbdy (Y T ω) hfrD).1 hA
  have hT_pos : 0 < T := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
    have hq0 : q x₀ = 0 := by
      calc q x₀ = q (Y 0 ω) := by rw [hY0]
        _ = q (Y T ω) := by rw [h0]
        _ = 0 := hqT
    linarith
  filter_upwards [hδ_lim.eventually (gt_mem_nhds hq_pos)] with n hn
  set U_n : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ D | δ n < q x}
  have hU_n : IsOpen U_n := hD.inter (isOpen_lt continuous_const hq_cont)
  have hY0_Un : Y 0 ω ∈ U_n := ⟨hY0 ▸ hx₀, by rwa [hY0]⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp ((isOpen_lt hq_cont continuous_const).preimage hcont) T
      (show q (Y T ω) < δ n by rw [hqT]; exact hδ_pos n)
  set t₁ : ℝ := max (T / 2) (T - ε / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos hT_pos) (le_max_left _ _)
  have ht₁_lt : t₁ < T := max_lt (half_lt_self hT_pos) (by linarith)
  have hqt₁ : q (Y t₁ ω) < δ n := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht₁_lt)]
    have : T - ε / 2 ≤ t₁ := le_max_right _ _
    linarith
  have hτn_lt : firstExitTime U_n Y ω < firstExitTime D Y ω :=
    lt_of_le_of_lt (firstExitTime_le_of_notMem ht₁_pos.le fun h ↦ not_lt.2 h.2.le hqt₁)
      (hT_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht₁_lt)
  have hτn_fin : firstExitTime U_n Y ω ≠ ⊤ := ne_top_of_lt hτn_lt
  have hfrUn : Y (firstExitTime U_n Y ω).toReal ω ∈ frontier U_n :=
    mem_frontier_of_firstExitTime_ne_top hU_n hcont hY0_Un hτn_fin
  have hmemD : Y (firstExitTime U_n Y ω).toReal ω ∈ D :=
    mem_of_lt_firstExitTime ENNReal.toReal_nonneg
      (by rwa [ENNReal.ofReal_toReal hτn_fin])
  have hsub_le : U_n ⊆ {y | δ n ≤ q y} := fun _ hy ↦ le_of_lt hy.2
  have hge : δ n ≤ q (Y (firstExitTime U_n Y ω).toReal ω) :=
    closure_minimal hsub_le (isClosed_le continuous_const hq_cont) hfrUn.1
  have hnot : Y (firstExitTime U_n Y ω).toReal ω ∉ U_n := by
    have hfr2 : Y (firstExitTime U_n Y ω).toReal ω ∉ interior U_n := hfrUn.2
    rwa [hU_n.interior_eq] at hfr2
  exact le_antisymm (not_lt.1 fun hlt ↦ hnot ⟨hmemD, hlt⟩) hge

/-- Level-`δ` Feynman–Kac identity for the Doob-harmonic function `1 / q` derived directly from
`ℒ q = 0` and `IsExitDiffusion` via `feynmanKac_exitTime`. -/
theorem feynmanKac_inv_committor_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hD : IsOpen D) (hq_cont : Continuous q)
    (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_pos : ∀ x ∈ D, 0 < q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hδ0 : 0 < δ)
    (hfin : ∀ᵐ ω ∂P, firstExitTime {x ∈ D | δ < q x} Y ω ≠ ⊤)
    (hE_meas : MeasurableSet {ω | q (Y (firstExitTime {x ∈ D | δ < q x} Y ω).toReal ω) = δ})
    (hadm : IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (fun _ _ ↦ (0 : ℝ)) (fun y ↦ (q y)⁻¹) 0 {x ∈ D | δ < q x} Set.univ
      (fun y ↦ (q y)⁻¹) P x₀ Y (fun s ω ↦ optimalControl q (Y s ω))
      (firstExitTime {x ∈ D | δ < q x} Y)) :
    (q x₀)⁻¹ =
      δ⁻¹ * P.real {ω | q (Y (firstExitTime {x ∈ D | δ < q x} Y ω).toReal ω) = δ} +
        1 * (1 - P.real {ω | q (Y (firstExitTime {x ∈ D | δ < q x} Y ω).toReal ω) = δ}) := by
  set D_δ : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ D | δ < q x}
  set τ_δ : Ω → ℝ≥0∞ := firstExitTime D_δ Y
  set E_δ : Set Ω := {ω | q (Y (τ_δ ω).toReal ω) = δ}
  rw [isExitDiffusion_iff] at hadm
  obtain ⟨hX0, _, hexit_bdy, htrans, hcost_intOn, hcost_dom, hterm_int, hT_int, hito⟩ := hadm
  have hpde_inv : ∀ x ∈ D_δ,
      policyEllipticOp (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
        (fun _ _ ↦ (0 : ℝ)) 0 (optimalControl q) (fun y ↦ (q y)⁻¹) x = 0 := by
    intro x hx
    rw [policyEllipticOp_apply, ellipticHamiltonian_apply, homEllipticOp_apply]
    have hgen : tppGenerator b σ q (fun y ↦ (q y)⁻¹) x =
        ⟪b x + (diffTensor σ x).toEuclideanLin (optimalControl q x),
          gradient (fun y ↦ (q y)⁻¹) x⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace ((σ x * (σ x)ᵀ) * hessianMatrix (fun y ↦ (q y)⁻¹) x) := by
      rw [tppGenerator_apply, itoGenerator_apply, tppDrift_apply, diffTensor_apply]
    have hzero := tppGenerator_inv_committor (hq_c2 x hx.1) (hq_pos x hx.1).ne' (hpde x hx.1)
    linarith
  have hfk := feynmanKac_exitTime hX0 hpde_inv (fun _ _ ↦ rfl) hexit_bdy htrans hcost_intOn
    hcost_dom hterm_int (fun T hT ↦ (hT_int T hT).1) (fun T hT ↦ (hT_int T hT).2.1)
    (fun T hT ↦ (hT_int T hT).2.2) hito
  rw [expectedDiscountedExitCost_def] at hfk
  have hae : (fun ω ↦
      (∫ s in exitInterval τ_δ ω, Real.exp (-(0 : ℝ) * s) * (0 : ℝ)) +
        if τ_δ ω ≠ ⊤ then Real.exp (-(0 : ℝ) * (τ_δ ω).toReal) * (q (Y (τ_δ ω).toReal ω))⁻¹
        else 0) =ᵐ[P]
      fun ω ↦ E_δ.indicator (fun _ ↦ δ⁻¹) ω + E_δᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hfin, hexit_bdy] with ω hωfin hωbdy
    simp only [mul_zero, zero_mul, integral_zero, zero_add, neg_zero, Real.exp_zero, one_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd hωfin h]
    rcases frontier_sublevel_eq_or hD hq_cont hδ0 hbdy (hωbdy hωfin) with hqδ | hq1
    · have hmem : ω ∈ E_δ := hqδ
      simp [hmem, hqδ]
    · by_cases hmem : ω ∈ E_δ
      · have hδ1 : δ = 1 := hmem.symm.trans hq1
        simp [hmem, hq1, hδ1]
      · simp [hmem, hq1]
  rw [hfk, integral_congr_ae hae,
    integral_add ((integrable_const δ⁻¹).indicator hE_meas)
      ((integrable_const (1 : ℝ)).indicator hE_meas.compl),
    integral_indicator_const _ hE_meas, integral_indicator_const _ hE_meas.compl,
    smul_eq_mul, smul_eq_mul, probReal_compl_eq_one_sub hE_meas]
  ring

/-- Level-`δ` Feynman–Kac identity for `-log q` derived directly from `ℒ q = 0` and
`IsExitDiffusion` via `feynmanKac_exitTime`. -/
theorem feynmanKac_neg_log_committor_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hD : IsOpen D) (hq_cont : Continuous q)
    (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_pos : ∀ x ∈ D, 0 < q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hδ0 : 0 < δ)
    (hfin : ∀ᵐ ω ∂P, firstExitTime {x ∈ D | δ < q x} Y ω ≠ ⊤)
    (hE_meas : MeasurableSet {ω | q (Y (firstExitTime {x ∈ D | δ < q x} Y ω).toReal ω) = δ})
    (hadm : IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (fun y ↦ -Real.log (q y)) 0 {x ∈ D | δ < q x} Set.univ
      (fun y ↦ -Real.log (q y)) P x₀ Y (fun s ω ↦ optimalControl q (Y s ω))
      (firstExitTime {x ∈ D | δ < q x} Y)) :
    -Real.log (q x₀) =
      (-Real.log δ) * P.real {ω | q (Y (firstExitTime {x ∈ D | δ < q x} Y ω).toReal ω) = δ} +
        ∫ ω, (∫ s in exitInterval (firstExitTime {x ∈ D | δ < q x} Y) ω,
          controlRunningCost σ (Y s ω) (optimalControl q (Y s ω))) ∂P := by
  set D_δ : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ D | δ < q x}
  set τ_δ : Ω → ℝ≥0∞ := firstExitTime D_δ Y
  set E_δ : Set Ω := {ω | q (Y (τ_δ ω).toReal ω) = δ}
  rw [isExitDiffusion_iff] at hadm
  obtain ⟨hX0, _, hexit_bdy, htrans, hcost_intOn, hcost_dom, hterm_int, hT_int, hito⟩ := hadm
  have hpde_log : ∀ x ∈ D_δ,
      policyEllipticOp (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
        (controlRunningCost σ) 0 (optimalControl q) (fun y ↦ -Real.log (q y)) x = 0 := by
    intro x hx
    rw [policyEllipticOp_apply]
    have hH : ellipticHamiltonian (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w)
        (fun y _ ↦ σ y) (controlRunningCost σ) 0 x (optimalControl q x) (fun y ↦ -Real.log (q y)) =
        controlledHamiltonian b σ x (optimalControl q x) (fun y ↦ -Real.log (q y)) := by
      rw [controlledHamiltonian_def]
    rw [hH, controlledHamiltonian_neg_log b σ (optimalControl q x) (hq_c2 x hx.1)
      (hq_pos x hx.1).ne', sub_self, map_zero, norm_zero, hpde x hx.1]
    ring
  have hfk := feynmanKac_exitTime hX0 hpde_log (fun _ _ ↦ rfl) hexit_bdy htrans hcost_intOn
    hcost_dom hterm_int (fun T hT ↦ (hT_int T hT).1) (fun T hT ↦ (hT_int T hT).2.1)
    (fun T hT ↦ (hT_int T hT).2.2) hito
  rw [expectedDiscountedExitCost_def] at hfk
  have hrun_int : Integrable (fun ω ↦
      ∫ s in exitInterval τ_δ ω,
        controlRunningCost σ (Y s ω) (optimalControl q (Y s ω))) P := by
    refine hcost_dom.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (controlRunningCost_nonneg σ _ _)]
  have hterm_ae : (fun ω ↦
      if τ_δ ω ≠ ⊤ then Real.exp (-(0 : ℝ) * (τ_δ ω).toReal) * -Real.log (q (Y (τ_δ ω).toReal ω))
      else 0) =ᵐ[P] fun ω ↦ E_δ.indicator (fun _ ↦ -Real.log δ) ω := by
    filter_upwards [hfin, hexit_bdy] with ω hωfin hωbdy
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd hωfin h]
    rcases frontier_sublevel_eq_or hD hq_cont hδ0 hbdy (hωbdy hωfin) with hqδ | hq1
    · have hmem : ω ∈ E_δ := hqδ
      rw [Set.indicator_of_mem hmem, hqδ]
    · by_cases hmem : ω ∈ E_δ
      · have hδ1 : δ = 1 := hmem.symm.trans hq1
        rw [Set.indicator_of_mem hmem, hq1, hδ1]
      · rw [Set.indicator_of_notMem hmem, hq1, Real.log_one, neg_zero]
  have hsum_ae : (fun ω ↦
      (∫ s in exitInterval τ_δ ω,
        Real.exp (-(0 : ℝ) * s) * controlRunningCost σ (Y s ω) (optimalControl q (Y s ω))) +
      if τ_δ ω ≠ ⊤ then Real.exp (-(0 : ℝ) * (τ_δ ω).toReal) * -Real.log (q (Y (τ_δ ω).toReal ω))
      else 0) =ᵐ[P]
      fun ω ↦ (∫ s in exitInterval τ_δ ω,
        controlRunningCost σ (Y s ω) (optimalControl q (Y s ω))) +
        E_δ.indicator (fun _ ↦ -Real.log δ) ω := by
    filter_upwards [hterm_ae] with ω hω
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hω ⊢
    rw [hω]
  rw [hfk, integral_congr_ae hsum_ae,
    integral_add hrun_int ((integrable_const (-Real.log δ)).indicator hE_meas),
    integral_indicator_const _ hE_meas, smul_eq_mul]
  ring

/-- Exact hitting probability at level `{q = δ}` from the Feynman–Kac identity for `1 / q`:
`P(q(Y_{τ_δ}) = δ) = δ (1 - q(x)) / ((1 - δ) q(x))`. -/
theorem exit_delta_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ_δ : Ω → ℝ≥0∞} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 < q x)
    (hfk : (q x)⁻¹ =
      δ⁻¹ * P.real {ω | q (Y (τ_δ ω).toReal ω) = δ} +
        1 * (1 - P.real {ω | q (Y (τ_δ ω).toReal ω) = δ})) :
    P.real {ω | q (Y (τ_δ ω).toReal ω) = δ} = δ * (1 - q x) / ((1 - δ) * q x) := by
  have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.ne'
  field_simp [hδ0.ne', h1δ, hq0.ne'] at hfk ⊢
  linarith

/-- Vanishing of the boundary log-penalty term `(-log δ) · P(q(Y_{τ_δ}) = δ) → 0` as `δ → 0⁺`. -/
theorem tendsto_delta_log_delta_mul_prob {qx : ℝ} (hqx : 0 < qx) :
    Tendsto (fun δ : ℝ ↦ (-Real.log δ) * (δ * (1 - qx) / ((1 - δ) * qx)))
      (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun δ : ℝ ↦ -(Real.log δ * δ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have h1 : Tendsto (fun δ : ℝ ↦ Real.log δ * δ) (𝓝[>] 0) (𝓝 0) :=
      h0.congr' (eventually_nhdsWithin_of_forall fun δ _ ↦ by rw [Real.rpow_one])
    simpa using h1.neg
  have hrat : Tendsto (fun δ : ℝ ↦ (1 - qx) / ((1 - δ) * qx)) (𝓝[>] 0)
      (𝓝 ((1 - qx) / ((1 - 0) * qx))) := by
    have hden : Tendsto (fun δ : ℝ ↦ (1 - δ) * qx) (𝓝[>] 0) (𝓝 ((1 - 0) * qx)) :=
      ((tendsto_const_nhds.sub tendsto_id).mul_const qx).mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds.div hden (by simpa using hqx.ne')).congr fun _ ↦ rfl
  have hmul : Tendsto (fun δ : ℝ ↦ (-(Real.log δ * δ)) * ((1 - qx) / ((1 - δ) * qx)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hlog.mul hrat
  exact hmul.congr fun δ ↦ by ring

/-- Almost-sure avoidance of `closure A` by the optimally controlled transition path process:
derived directly from `ℒ q = 0`, continuous paths, and superlevel `1 / q` admissibility. -/
theorem ae_notMem_closureA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {δ : ℕ → ℝ}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hq_cont : Continuous q)
    (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_pos : ∀ x ∈ D, 0 < q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt : ∀ n, δ n < 1) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) (hY0 : Y 0 =ᵐ[P] fun _ ↦ x₀)
    (hfin_n : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, firstExitTime {x ∈ D | δ n < q x} Y ω ≠ ⊤)
    (hE_meas : ∀ᶠ n in atTop,
      MeasurableSet {ω | q (Y (firstExitTime {x ∈ D | δ n < q x} Y ω).toReal ω) = δ n})
    (hadm_inv : ∀ᶠ n in atTop, IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (fun _ _ ↦ (0 : ℝ)) (fun y ↦ (q y)⁻¹) 0 {x ∈ D | δ n < q x} Set.univ
      (fun y ↦ (q y)⁻¹) P x₀ Y (fun s ω ↦ optimalControl q (Y s ω))
      (firstExitTime {x ∈ D | δ n < q x} Y)) :
    ∀ᵐ ω ∂P, firstExitTime D Y ω ≠ ⊤ → Y (firstExitTime D Y ω).toReal ω ∉ closure A := by
  let E : ℕ → Set Ω := fun n ↦
    {ω | q (Y (firstExitTime {x ∈ D | δ n < q x} Y ω).toReal ω) = δ n}
  have hqx₀ : 0 < q x₀ := hq_pos x₀ hx₀
  have hprob_lim : Tendsto (fun n ↦ P (E n)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun n ↦ δ n * (1 - q x₀) / ((1 - δ n) * q x₀)) atTop (𝓝 0) := by
        have hden : Tendsto (fun n ↦ (1 - δ n) * q x₀) atTop (𝓝 ((1 - 0) * q x₀)) :=
          (tendsto_const_nhds.sub hδ_lim).mul_const (q x₀)
        have hdiv : Tendsto (fun n ↦ δ n * (1 - q x₀) / ((1 - δ n) * q x₀)) atTop
            (𝓝 (0 * (1 - q x₀) / ((1 - 0) * q x₀))) :=
          ((hδ_lim.mul_const (1 - q x₀)).div hden (by simpa using hqx₀.ne')).congr
            fun n ↦ Pi.div_apply _ _ n
        simpa using hdiv
      refine hratio.congr' ?_
      filter_upwards [hfin_n, hE_meas, hadm_inv] with n hfin hEm hadm
      have hfk := feynmanKac_inv_committor_delta hD hq_cont hq_c2 hq_pos hpde hbdy
        (hδ_pos n) hfin hEm hadm
      exact (exit_delta_prob_eq (hδ_pos n) (hδ_lt n) hqx₀ hfk).symm
    have henn : Tendsto (fun n ↦ ENNReal.ofReal (P.real (E n))) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    simpa [MeasureTheory.ofReal_measureReal] using henn
  have htail_null : ∀ N : ℕ, P (⋂ n ≥ N, E n) = 0 := fun N ↦
    le_antisymm (ge_of_tendsto hprob_lim <|
      (eventually_ge_atTop N).mono fun n hn ↦ measure_mono (Set.iInter₂_subset n hn)) zero_le
  have hunion_null : P (⋃ N : ℕ, ⋂ n ≥ N, E n) = 0 := measure_iUnion_null htail_null
  have hnot_union : ∀ᵐ ω ∂P, ω ∉ ⋃ N : ℕ, ⋂ n ≥ N, E n := by
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ not_not.mp hω) hunion_null
  filter_upwards [hcont, hY0, hnot_union] with ω hωc hω0 hω_not hfin hA
  have hhit := eventually_eq_delta_of_mem_closureA hD hx₀ hq_cont hqx₀ hbdy hδ_pos hδ_lim
    hωc hω0 hfin hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp hhit
  exact hω_not (Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr hN⟩)

/-- Exact attainment of the optimal cost `ENNReal.ofReal (-log q⁺(x₀))` by `v* = ∇ log q⁺`
via Feynman–Kac on superlevel domains `{x ∈ D | δ_n < q x}` and monotone convergence. -/
theorem expectedCostENN_optimalControl_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {δ : ℕ → ℝ}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hq_cont : Continuous q)
    (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_pos : ∀ x ∈ D, 0 < q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hδ_anti : Antitone δ)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt : ∀ n, δ n < 1) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) (hY0 : Y 0 =ᵐ[P] fun _ ↦ x₀)
    (hfin_n : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, firstExitTime {x ∈ D | δ n < q x} Y ω ≠ ⊤)
    (hE_meas : ∀ᶠ n in atTop,
      MeasurableSet {ω | q (Y (firstExitTime {x ∈ D | δ n < q x} Y ω).toReal ω) = δ n})
    (hadm_inv : ∀ᶠ n in atTop, IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (fun _ _ ↦ (0 : ℝ)) (fun y ↦ (q y)⁻¹) 0 {x ∈ D | δ n < q x} Set.univ
      (fun y ↦ (q y)⁻¹) P x₀ Y (fun s ω ↦ optimalControl q (Y s ω))
      (firstExitTime {x ∈ D | δ n < q x} Y))
    (hadm_log : ∀ᶠ n in atTop, IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (fun y ↦ -Real.log (q y)) 0 {x ∈ D | δ n < q x} Set.univ
      (fun y ↦ -Real.log (q y)) P x₀ Y (fun s ω ↦ optimalControl q (Y s ω))
      (firstExitTime {x ∈ D | δ n < q x} Y)) :
    expectedCostENN P σ A Y (fun s ω ↦ optimalControl q (Y s ω)) (firstExitTime D Y) =
      ENNReal.ofReal (-Real.log (q x₀)) := by
  have hqx₀ : 0 < q x₀ := hq_pos x₀ hx₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfin_n.and (hE_meas.and (hadm_inv.and hadm_log)))
  let δ' : ℕ → ℝ := fun k ↦ δ (k + N₀)
  let τ : Ω → ℝ≥0∞ := firstExitTime D Y
  let τ_n : ℕ → Ω → ℝ≥0∞ := fun k ↦ firstExitTime {x ∈ D | δ' k < q x} Y
  let f : ℝ → Ω → ℝ := fun s ω ↦ controlRunningCost σ (Y s ω) (optimalControl q (Y s ω))
  let I_n : ℕ → Ω → ℝ := fun k ω ↦ ∫ s in exitInterval (τ_n k) ω, f s ω
  have hδ'_lim : Tendsto δ' atTop (𝓝 0) := hδ_lim.comp (tendsto_add_atTop_nat N₀)
  have hf_nn : ∀ s ω, 0 ≤ f s ω := fun s ω ↦ controlRunningCost_nonneg σ _ _
  have hI_nn : ∀ k ω, 0 ≤ I_n k ω := fun k ω ↦ integral_nonneg fun s ↦ hf_nn s ω
  have hnotA := ae_notMem_closureA hD hx₀ hq_cont hq_c2 hq_pos hpde hbdy hδ_pos hδ_lt hδ_lim
    hcont hY0 hfin_n hE_meas hadm_inv
  have hmono : ∀ ω, Monotone fun k ↦ τ_n k ω := fun ω m n hmn ↦
    firstExitTime_mono_set (D₁ := {x ∈ D | δ' m < q x}) (D₂ := {x ∈ D | δ' n < q x})
      (fun _ hx ↦ ⟨hx.1, lt_of_le_of_lt (hδ_anti (Nat.add_le_add_right hmn N₀)) hx.2⟩) Y ω
  have hsup : ∀ᵐ ω ∂P, ⨆ k, τ_n k ω = τ ω := hcont.mono fun ω hωc ↦
    iSup_firstExitTime_sublevel hD hq_cont hq_pos hδ'_lim hωc
  have hIntOn_k : ∀ k, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ f s ω) (exitInterval (τ_n k) ω) volume := by
    intro k
    have hlog := isExitDiffusion_iff.1 (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.2.2
    exact hlog.2.2.2.2.1.mono fun ω hω ↦
      hω.congr_fun (fun s _ ↦ by simp [f]) (measurableSet_exitInterval _ _)
  have hIntOn_n : ∀ᵐ ω ∂P, ∀ k, IntegrableOn (fun s ↦ f s ω) (exitInterval (τ_n k) ω) volume :=
    ae_all_iff.2 hIntOn_k
  have hInt_n : ∀ k, Integrable (I_n k) P := fun k ↦ by
    have hlog := isExitDiffusion_iff.1 (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.2.2
    refine hlog.2.2.2.2.2.1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (hf_nn s ω)]
  have hfk_inv : ∀ k, (q x₀)⁻¹ =
      (δ' k)⁻¹ * P.real {ω | q (Y (τ_n k ω).toReal ω) = δ' k} +
        1 * (1 - P.real {ω | q (Y (τ_n k ω).toReal ω) = δ' k}) := fun k ↦
    feynmanKac_inv_committor_delta hD hq_cont hq_c2 hq_pos hpde hbdy (hδ_pos (k + N₀))
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1 (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.1
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.2.1
  have hfk_log : ∀ k, -Real.log (q x₀) =
      (-Real.log (δ' k)) * P.real {ω | q (Y (τ_n k ω).toReal ω) = δ' k} + ∫ ω, I_n k ω ∂P := fun k ↦
    feynmanKac_neg_log_committor_delta hD hq_cont hq_c2 hq_pos hpde hbdy (hδ_pos (k + N₀))
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1 (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.1
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.2.2
  have hsub_of_le : ∀ {ω m n}, τ_n m ω ≤ τ_n n ω →
      exitInterval (τ_n m) ω ⊆ exitInterval (τ_n n) ω := fun hle s hs ↦
    (mem_exitInterval_iff _ _ _).mpr
      ⟨((mem_exitInterval_iff _ _ _).mp hs).1,
        lt_of_lt_of_le ((mem_exitInterval_iff _ _ _).mp hs).2 hle⟩
  have hI_mono : ∀ᵐ ω ∂P, Monotone fun k ↦ ENNReal.ofReal (I_n k ω) := by
    filter_upwards [hIntOn_n] with ω hωi m n hmn
    exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set (hωi n)
      (Filter.Eventually.of_forall fun s ↦ hf_nn s ω)
      (Filter.Eventually.of_forall (hsub_of_le (hmono ω hmn))))
  have hlint_eq : (fun ω ↦ ∫⁻ s in exitInterval τ ω, ENNReal.ofReal (f s ω)) =ᵐ[P]
      fun ω ↦ ⨆ k, ENNReal.ofReal (I_n k ω) := by
    filter_upwards [hsup, hIntOn_n] with ω hωs hωi
    have hunion : exitInterval τ ω = ⋃ k, exitInterval (τ_n k) ω := by
      ext s; simp only [mem_exitInterval_iff, Set.mem_iUnion, ← hωs, lt_iSup_iff]
      exact ⟨fun ⟨hs, k, hk⟩ ↦ ⟨k, hs, hk⟩, fun ⟨k, hs, hk⟩ ↦ ⟨hs, k, hk⟩⟩
    have hdir : Directed (· ⊆ ·) (fun k ↦ exitInterval (τ_n k) ω) := fun m n ↦
      ⟨max m n, hsub_of_le (hmono ω (le_max_left m n)), hsub_of_le (hmono ω (le_max_right m n))⟩
    rw [hunion, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_congr fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hωi k)
      (Filter.Eventually.of_forall fun s ↦ hf_nn s ω)).symm
  have hseq_lim : Tendsto (fun k ↦ ∫ ω, I_n k ω ∂P) atTop (𝓝 (-Real.log (q x₀))) := by
    have hδ_gt : Tendsto δ' atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ'_lim
        (Filter.Eventually.of_forall fun k ↦ hδ_pos (k + N₀))
    have hpen : Tendsto
        (fun k ↦ (-Real.log (δ' k)) * P.real {ω | q (Y (τ_n k ω).toReal ω) = δ' k})
        atTop (𝓝 0) :=
      ((tendsto_delta_log_delta_mul_prob hqx₀).comp hδ_gt).congr fun k ↦ by
        dsimp only [Function.comp_def]
        rw [exit_delta_prob_eq (hδ_pos (k + N₀)) (hδ_lt (k + N₀)) hqx₀ (hfk_inv k)]
    have hsub := tendsto_const_nhds (x := -Real.log (q x₀)) |>.sub hpen
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by linarith [hfk_log k]
  have hsup_int : (⨆ k, ∫⁻ ω, ENNReal.ofReal (I_n k ω) ∂P) =
      ENNReal.ofReal (-Real.log (q x₀)) := by
    have heq_n : ∀ k, ∫⁻ ω, ENNReal.ofReal (I_n k ω) ∂P = ENNReal.ofReal (∫ ω, I_n k ω ∂P) :=
      fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hInt_n k)
        (Filter.Eventually.of_forall (hI_nn k))).symm
    simp_rw [heq_n]
    have hmono_int : Monotone fun k ↦ ENNReal.ofReal (∫ ω, I_n k ω ∂P) := fun m n hmn ↦ by
      dsimp only; rw [← heq_n m, ← heq_n n]
      exact lintegral_mono_ae (hI_mono.mono fun ω hω ↦ hω hmn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int)
      ((ENNReal.continuous_ofReal.tendsto _).comp hseq_lim)
  have hfull_lint : ∫⁻ ω, (∫⁻ s in exitInterval τ ω, ENNReal.ofReal (f s ω)) ∂P =
      ENNReal.ofReal (-Real.log (q x₀)) := by
    rw [lintegral_congr_ae hlint_eq,
      lintegral_iSup' (fun k ↦ (hInt_n k).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hI_mono,
      hsup_int]
  rw [expectedCostENN_def, ← hfull_lint]
  refine lintegral_congr_ae ?_
  filter_upwards [hnotA] with ω hωA
  have hterm : (if τ ω ≠ ⊤ then exitCostENN A (Y (τ ω).toReal ω) else 0) = 0 := by
    split_ifs with hfin
    · exact exitCostENN_of_notMem A (hωA hfin)
    · rfl
  rw [hterm, add_zero]

/-- Pointwise Hamiltonian minimizer characterization for `-log q`: `v` minimizes
`controlledHamiltonian b σ x · (-log q)` iff `σ(x)ᵀ v = σ(x)ᵀ ∇(log q)(x)`. -/
theorem controlledHamiltonian_neg_log_eq_min_iff
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    controlledHamiltonian b σ x v (fun y ↦ -Real.log (q y)) =
        sInf (Set.range fun w ↦ controlledHamiltonian b σ x w (fun y ↦ -Real.log (q y))) ↔
      (σ x)ᵀ.toEuclideanLin v = (σ x)ᵀ.toEuclideanLin (optimalControl q x) := by
  rw [sInf_controlledHamiltonian, controlledHamiltonian_eq_min_iff]
  have hneg : (fun y ↦ -Real.log (q y)) = -(fun y ↦ Real.log (q y)) := rfl
  rw [hneg, TauCeti.gradient_neg, map_neg, neg_neg, optimalControl_apply]

/-- **Theorem 3.1 (Optimal Control for the Transition Path Process)**:
1. The infimum of the extended cost functional `C_{x₀}[v]` over regularized-admissible controls
   together with the limit optimal control `v* = ∇ log q⁺` equals `ENNReal.ofReal (-log q⁺(x₀))`.
2. This minimum is attained by the optimal feedback control `v* = ∇ log q⁺` via Doob `h`-transform
   harmonicity of `1 / q⁺` and `δ`-truncation Feynman–Kac verification.
3. At every interior point `x ∈ D`, a control value `v` solves the unregularized HJB minimization
   equation `H(x, v, -log q⁺) = 0` iff `σ(x)ᵀ v = σ(x)ᵀ ∇ log q⁺(x)`. -/
theorem theorem_3_1_optimalControl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {δ : ℕ → ℝ}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hq_cont : Continuous q)
    (hq_c2 : ∀ x ∈ D, ContDiffAt ℝ 2 q x) (hq_pos : ∀ x ∈ D, 0 < q x)
    (hpde : ∀ x ∈ D, itoGenerator b σ q x = 0)
    (hbdy : ∀ x ∈ frontier D, (x ∈ closure A → q x = 0) ∧ (x ∉ closure A → q x = 1))
    (hδ_anti : Antitone δ)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt : ∀ n, δ n < 1) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) (hY0 : Y 0 =ᵐ[P] fun _ ↦ x₀)
    (hfin_n : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, firstExitTime {x ∈ D | δ n < q x} Y ω ≠ ⊤)
    (hE_meas : ∀ᶠ n in atTop,
      MeasurableSet {ω | q (Y (firstExitTime {x ∈ D | δ n < q x} Y ω).toReal ω) = δ n})
    (hadm_inv : ∀ᶠ n in atTop, IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (fun _ _ ↦ (0 : ℝ)) (fun y ↦ (q y)⁻¹) 0 {x ∈ D | δ n < q x} Set.univ
      (fun y ↦ (q y)⁻¹) P x₀ Y (fun s ω ↦ optimalControl q (Y s ω))
      (firstExitTime {x ∈ D | δ n < q x} Y))
    (hadm_log : ∀ᶠ n in atTop, IsExitDiffusion
      (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
      (controlRunningCost σ) (fun y ↦ -Real.log (q y)) 0 {x ∈ D | δ n < q x} Set.univ
      (fun y ↦ -Real.log (q y)) P x₀ Y (fun s ω ↦ optimalControl q (Y s ω))
      (firstExitTime {x ∈ D | δ n < q x} Y)) :
    sInf {J : ℝ≥0∞ |
        (∃ (Y' v' : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ' : Ω → ℝ≥0∞),
          (∀ᶠ N : ℝ in atTop,
            IsExitDiffusion
              (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w) (fun y _ ↦ σ y)
              (controlRunningCost σ) (regExitCost A N) 0 D Set.univ
              (fun y ↦ -Real.log (regCommittor q N y)) P x₀ Y' v' τ') ∧
          J = expectedCostENN P σ A Y' v' τ') ∨
        J = expectedCostENN P σ A Y (fun s ω ↦ optimalControl q (Y s ω)) (firstExitTime D Y)} =
      ENNReal.ofReal (-Real.log (q x₀)) ∧
    expectedCostENN P σ A Y (fun s ω ↦ optimalControl q (Y s ω)) (firstExitTime D Y) =
      ENNReal.ofReal (-Real.log (q x₀)) ∧
    (∀ x ∈ D, ∀ v : EuclideanSpace ℝ (Fin d),
      controlledHamiltonian b σ x v (fun y ↦ -Real.log (q y)) = 0 ↔
        (σ x)ᵀ.toEuclideanLin v = (σ x)ᵀ.toEuclideanLin (optimalControl q x)) := by
  have hattain :
      expectedCostENN P σ A Y (fun s ω ↦ optimalControl q (Y s ω)) (firstExitTime D Y) =
        ENNReal.ofReal (-Real.log (q x₀)) :=
    expectedCostENN_optimalControl_eq σ hD hx₀ hq_cont hq_c2 hq_pos hpde hbdy hδ_anti
      hδ_pos hδ_lt hδ_lim hcont hY0 hfin_n hE_meas hadm_inv hadm_log
  refine ⟨?_, hattain, ?_⟩
  · refine le_antisymm (sInf_le (Or.inr hattain.symm)) (le_sInf fun J hJ ↦ ?_)
    rcases hJ with ⟨Y', v', τ', hadm', rfl⟩ | rfl
    · exact neg_log_committor_le_expectedCostENN (hq_pos x₀ hx₀) hq_c2
        (fun x hx ↦ (hq_pos x hx).le) hpde hbdy hadm'
    · exact hattain.ge
  · intro x hx v
    rw [controlledHamiltonian_neg_log b σ v (hq_c2 x hx) (hq_pos x hx).ne', hpde x hx,
      mul_zero, sub_zero]
    constructor
    · intro h
      have hzero : (σ x)ᵀ.toEuclideanLin (v - optimalControl q x) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      rw [map_sub] at hzero
      exact sub_eq_zero.mp hzero
    · intro h; rw [map_sub, h, sub_self, norm_zero]; ring

end Step6

end Papers.arxiv_2305_17112

end
end
