module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Stochastic Resource Allocation via Dual Tail Waterfilling", arXiv:2312.01251 (v2),
   https://arxiv.org/abs/2312.01251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01251.CoupledVaRSubproblem

/-!
# Stochastic Dual Descent, Algorithm 1, and Dual Surrogate Refutations

This module formalizes Section III-C and Algorithm 1 of Gokberk Yaylali and Dionysios S.
Kalogerias, *Stochastic Resource Allocation via Dual Tail Waterfilling* (`arXiv:2312.01251v2`):

1. **Stochastic dual subgradients and projected dual updates**:
   - `dualSubgradientLambda`, `dualSubgradientMu`, `dualUpdateLambda`, `dualUpdateMu`,
     `dualUpdateLambda_nonneg`, `dualUpdateMu_nonneg`.
   - Expectation unbiasedness (`integral_dualSubgradientLambda_eq`,
     `integral_dualSubgradientLambda_joint_eq`, `integral_dualSubgradientMu_eq`).
   - **Algorithm 1 (`\label{alg:dual_tail_waterfilling}`)**: `dtwStep`, `dtwStep_t_nonneg`,
     `dtwStep_p_nonneg`, `dtwStep_lam_nonneg`, `dtwStep_μ_nonneg`.
2. **Refutations of Eq. (31) and Eq. (33) & repaired subgradient theorem**:
   - `dtwDualSurrogateObj` formalizes Eq. (31) (`\label{eqn:dual_descent_prob_formulation}`)
     using closed-form Theorem 2 `optimalVaR` and Theorem 1 `optimalPolicyFormula`, bounded
     above by `dualFunction` (`dtwDualSurrogateObj_le_dualFunction`).
   - `repaired_dualFunction_subgradient_of_isMaxOn` proves the repaired convex subgradient
     theorem when `tStar` maximizes the true separable `t`-subproblem.
   - Under all standing hypotheses (`standingHypotheses_dtw_nonvacuous`),
     `dtwDualSurrogateObj_lt_zero_lt_dualOptimalValue_example` and
     `not_dtwDualSurrogate_inf_eq_dualOptimalValue` refute `sInf (range dtwDualSurrogateObj) =
     dualOptimalValue`; `not_integral_dualSubgradient_subgradient_dtwDualSurrogate` and
     `not_integral_dualSubgradient_subgradient_dualFunction` refute Eq. (33)
     (`\label{eqn:dual_subgradient}`) against both `dtwDualSurrogateObj` and `dualFunction`.
3. Shared Rayleigh Slater CV@R positivity helper `rayleigh_slater_cvarRewardAux_pos`.

## Formalization notes

See `Papers/arxiv-2312.01251/README.md` (`## Refuted Key Results` and `## Formalization Notes`,
Item 4) for Eqs. (31) and (33) (`main.tex:374-398`) downstream consequences of Theorem 2
on `dtwDualSurrogateObj` and `dualFunction` subgradients.
-/

public section

namespace Papers.arxiv_2312_01251

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Section III-C & Algorithm 1: Dual Descent and Dual Tail Waterfilling -/

/-- Per-terminal stochastic dual subgradient component $g_{\lambda_i}$ with respect to
$\lambda_i$ (`\label{eqn:dual_subgradient}`). -/
@[expose] noncomputable def dualSubgradientLambda {n : ℕ}
    (σ α hObs tStar xStar lam : Fin n → ℝ) (μ : ℝ) (i : Fin n) : ℝ :=
  tStar i - (α i)⁻¹ * max (tStar i -
    instRate (σ i) (hObs i) (optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i))) 0 -
    xStar i

lemma dualSubgradientLambda_def {n : ℕ} (σ α hObs tStar xStar lam : Fin n → ℝ) (μ : ℝ) :
    dualSubgradientLambda σ α hObs tStar xStar lam μ = fun i ↦
      tStar i - (α i)⁻¹ * max (tStar i -
        instRate (σ i) (hObs i)
          (optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i))) 0 - xStar i := rfl

@[simp, grind =]
lemma dualSubgradientLambda_apply {n : ℕ} (σ α hObs tStar xStar lam : Fin n → ℝ)
    (μ : ℝ) (i : Fin n) :
    dualSubgradientLambda σ α hObs tStar xStar lam μ i =
      tStar i - (α i)⁻¹ * max (tStar i -
        instRate (σ i) (hObs i)
          (optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i))) 0 - xStar i := rfl

/-- Stochastic dual subgradient component $g_\mu$ with respect to the total power multiplier
$\mu$ (`\label{eqn:dual_subgradient}`). -/
@[expose] noncomputable def dualSubgradientMu {n : ℕ} (σ α hObs tStar lam : Fin n → ℝ)
    (P0 μ : ℝ) : ℝ :=
  P0 - ∑ i : Fin n, optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i)

lemma dualSubgradientMu_def {n : ℕ} (σ α hObs tStar lam : Fin n → ℝ) (P0 μ : ℝ) :
    dualSubgradientMu σ α hObs tStar lam P0 μ =
      P0 - ∑ i : Fin n, optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i) := rfl

@[simp, grind =]
lemma dualSubgradientMu_apply {n : ℕ} (σ α hObs tStar lam : Fin n → ℝ) (P0 μ : ℝ) :
    dualSubgradientMu σ α hObs tStar lam P0 μ =
      P0 - ∑ i : Fin n, optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i) := rfl

/-- Projected stochastic subgradient update for the dual multiplier vector
$\boldsymbol{\lambda}$ (`\label{eqn:dual_update}`). -/
@[expose] noncomputable def dualUpdateLambda {n : ℕ} (ε : ℝ) (lam gLam : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  max (lam i - ε * gLam i) 0

lemma dualUpdateLambda_def {n : ℕ} (ε : ℝ) (lam gLam : Fin n → ℝ) :
    dualUpdateLambda ε lam gLam = fun i ↦ max (lam i - ε * gLam i) 0 := rfl

@[simp, grind =]
lemma dualUpdateLambda_apply {n : ℕ} (ε : ℝ) (lam gLam : Fin n → ℝ) (i : Fin n) :
    dualUpdateLambda ε lam gLam i = max (lam i - ε * gLam i) 0 := rfl

/-- The projected dual multiplier update `dualUpdateLambda` preserves nonnegativity. -/
theorem dualUpdateLambda_nonneg {n : ℕ} (ε : ℝ) (lam gLam : Fin n → ℝ) (i : Fin n) :
    0 ≤ dualUpdateLambda ε lam gLam i := le_max_right _ _

/-- Projected stochastic subgradient update for the power dual multiplier $\mu$
(`\label{eqn:dual_update}`). -/
@[expose] noncomputable def dualUpdateMu (ε μ gMu : ℝ) : ℝ := max (μ - ε * gMu) 0

lemma dualUpdateMu_def (ε μ gMu : ℝ) : dualUpdateMu ε μ gMu = max (μ - ε * gMu) 0 := rfl

@[simp, grind =]
lemma dualUpdateMu_apply (ε μ gMu : ℝ) : dualUpdateMu ε μ gMu = max (μ - ε * gMu) 0 := rfl

/-- The projected dual multiplier update `dualUpdateMu` preserves nonnegativity. -/
theorem dualUpdateMu_nonneg (ε μ gMu : ℝ) : 0 ≤ dualUpdateMu ε μ gMu := le_max_right _ _

/-- **Unbiasedness of `dualSubgradientLambda` (marginal form)**: its expectation over
$h_i \sim \mu_{\mathrm{Fading}, i}$ equals the exact primal CV@R constraint slack at
terminal $i$. -/
theorem integral_dualSubgradientLambda_eq {n : ℕ} (μFading : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μFading i)] (σ α tStar xStar lam : Fin n → ℝ) (μ : ℝ) (i : Fin n)
    (hr_int : Integrable
      (fun h ↦ instRate (σ i) h (optimalPolicyFormula (σ i) h (α i) (lam i) μ (tStar i)))
      (μFading i)) :
    ∫ h, dualSubgradientLambda σ α (fun _ ↦ h) tStar xStar lam μ i ∂(μFading i) =
      cvarRewardAux (μFading i) (α i)
        (fun h ↦ instRate (σ i) h (optimalPolicyFormula (σ i) h (α i) (lam i) μ (tStar i)))
        (tStar i) - xStar i := by
  have hmax_int : Integrable (fun h ↦ max (tStar i -
      instRate (σ i) h (optimalPolicyFormula (σ i) h (α i) (lam i) μ (tStar i))) 0)
      (μFading i) :=
    ((integrable_const (tStar i)).sub hr_int).sup (integrable_zero ℝ ℝ (μFading i))
  have h1 : Integrable (fun h ↦ tStar i - (α i)⁻¹ * max (tStar i -
      instRate (σ i) h (optimalPolicyFormula (σ i) h (α i) (lam i) μ (tStar i))) 0)
      (μFading i) :=
    (integrable_const (tStar i)).sub (hmax_int.const_mul (α i)⁻¹)
  simp_rw [dualSubgradientLambda_apply]
  rw [integral_sub h1 (integrable_const (xStar i)),
    integral_sub (integrable_const (tStar i)) (hmax_int.const_mul (α i)⁻¹),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_const_mul,
    cvarRewardAux_apply]

/-- **Unbiasedness of `dualSubgradientLambda` (joint-measure form)**: its expectation under the
joint probability law `μH : Measure (Fin n → ℝ)` equals the exact primal CV@R constraint slack at
terminal $i$. -/
theorem integral_dualSubgradientLambda_joint_eq {n : ℕ} (μH : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μH] {σ : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (α tStar xStar lam : Fin n → ℝ) (μ : ℝ) (i : Fin n) :
    ∫ h, dualSubgradientLambda σ α h tStar xStar lam μ i ∂μH =
      cvarRewardAux μH (α i)
        (fun h ↦ instRate (σ i) (h i)
          (optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i))) (tStar i) - xStar i := by
  have hr_int := integrable_instRate_optimalPolicyFormula μH hσ α lam μ tStar i
  have hmax_int : Integrable (fun h ↦ max (tStar i -
      instRate (σ i) (h i)
        (optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i))) 0) μH :=
    ((integrable_const (tStar i)).sub hr_int).sup (integrable_zero _ ℝ μH)
  have h1 : Integrable (fun h ↦ tStar i - (α i)⁻¹ * max (tStar i -
      instRate (σ i) (h i)
        (optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i))) 0) μH :=
    (integrable_const (tStar i)).sub (hmax_int.const_mul (α i)⁻¹)
  simp_rw [dualSubgradientLambda_apply]
  rw [integral_sub h1 (integrable_const (xStar i)),
    integral_sub (integrable_const (tStar i)) (hmax_int.const_mul (α i)⁻¹),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_const_mul,
    cvarRewardAux_apply]

/-- **Unbiasedness of `dualSubgradientMu`**: on any probability space $(\Omega, P)$ with observed
fading vector $H : \Omega \to \mathrm{Fin}\, n \to \mathbb{R}$, the expectation of
`dualSubgradientMu` equals the exact total power budget slack. -/
theorem integral_dualSubgradientMu_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (H : Ω → Fin n → ℝ) (σ α tStar lam : Fin n → ℝ) (P0 μ : ℝ)
    (hp_int : ∀ i : Fin n, Integrable
      (fun ω ↦ optimalPolicyFormula (σ i) (H ω i) (α i) (lam i) μ (tStar i)) P) :
    ∫ ω, dualSubgradientMu σ α (H ω) tStar lam P0 μ ∂P =
      P0 - ∑ i : Fin n, ∫ ω, optimalPolicyFormula (σ i) (H ω i) (α i) (lam i) μ (tStar i) ∂P := by
  simp_rw [dualSubgradientMu_apply]
  have hsum : ∀ s : Finset (Fin n),
      Integrable
        (fun ω ↦ ∑ i ∈ s, optimalPolicyFormula (σ i) (H ω i) (α i) (lam i) μ (tStar i)) P ∧
      ∫ ω, (∑ i ∈ s, optimalPolicyFormula (σ i) (H ω i) (α i) (lam i) μ (tStar i)) ∂P =
        ∑ i ∈ s, ∫ ω, optimalPolicyFormula (σ i) (H ω i) (α i) (lam i) μ (tStar i) ∂P := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact ⟨(hp_int a).add ih.1, by rw [integral_add (hp_int a) ih.1, ih.2]⟩
  rw [integral_sub (integrable_const P0) (hsum Finset.univ).1, integral_const, probReal_univ,
    one_smul, (hsum Finset.univ).2]

/-- Complete primal-dual iteration operator of **Algorithm 1: Dual Tail Waterfilling (DTW)**
(`\label{alg:dual_tail_waterfilling}`), mapping parameters, dual multipliers $(\boldsymbol{\lambda},
\mu)$, and observed fading realization $\boldsymbol{h}^{(n)}$ to
$(\boldsymbol{t}^*, \boldsymbol{p}^*, \boldsymbol{x}^*, \boldsymbol{\lambda}^{(n)}, \mu^{(n)})$.
-/
@[expose] noncomputable def dtwStep {n : ℕ} (σ α q : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (lam : Fin n → ℝ) (μ : ℝ) (hObs : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
  let tStar : Fin n → ℝ := fun i ↦ optimalVaRFromQuantile (σ i) (α i) (lam i) μ (q i)
  let pStar : Fin n → ℝ := fun i ↦ optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i)
  let xNext : Fin n → ℝ := xStar lam
  let gLam : Fin n → ℝ := dualSubgradientLambda σ α hObs tStar xNext lam μ
  let gMu : ℝ := dualSubgradientMu σ α hObs tStar lam P0 μ
  (tStar, pStar, xNext, dualUpdateLambda ε lam gLam, dualUpdateMu ε μ gMu)

lemma dtwStep_def {n : ℕ} (σ α q : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (lam : Fin n → ℝ) (μ : ℝ) (hObs : Fin n → ℝ) :
    dtwStep σ α q P0 xStar ε lam μ hObs =
      let tStar : Fin n → ℝ := fun i ↦ optimalVaRFromQuantile (σ i) (α i) (lam i) μ (q i)
      let pStar : Fin n → ℝ := fun i ↦
        optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i)
      let xNext : Fin n → ℝ := xStar lam
      let gLam : Fin n → ℝ := dualSubgradientLambda σ α hObs tStar xNext lam μ
      let gMu : ℝ := dualSubgradientMu σ α hObs tStar lam P0 μ
      (tStar, pStar, xNext, dualUpdateLambda ε lam gLam, dualUpdateMu ε μ gMu) := rfl

@[simp, grind =]
lemma dtwStep_apply {n : ℕ} (σ α q : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (lam : Fin n → ℝ) (μ : ℝ) (hObs : Fin n → ℝ) :
    dtwStep σ α q P0 xStar ε lam μ hObs =
      let tStar : Fin n → ℝ := fun i ↦ optimalVaRFromQuantile (σ i) (α i) (lam i) μ (q i)
      let pStar : Fin n → ℝ := fun i ↦
        optimalPolicyFormula (σ i) (hObs i) (α i) (lam i) μ (tStar i)
      let xNext : Fin n → ℝ := xStar lam
      let gLam : Fin n → ℝ := dualSubgradientLambda σ α hObs tStar xNext lam μ
      let gMu : ℝ := dualSubgradientMu σ α hObs tStar lam P0 μ
      (tStar, pStar, xNext, dualUpdateLambda ε lam gLam, dualUpdateMu ε μ gMu) := rfl

/-- Algorithm 1 produces nonnegative Value-at-Risk thresholds $\boldsymbol{t}^* \succeq 0$. -/
theorem dtwStep_t_nonneg {n : ℕ} (σ α q : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (lam : Fin n → ℝ) (μ : ℝ)
    (hObs : Fin n → ℝ) (i : Fin n) :
    0 ≤ (dtwStep σ α q P0 xStar ε lam μ hObs).1 i :=
  optimalVaRFromQuantile_nonneg (σ i) (α i) (lam i) μ (q i)

/-- Algorithm 1 produces nonnegative power allocations $\boldsymbol{p}^* \succeq 0$. -/
theorem dtwStep_p_nonneg {n : ℕ} (σ α q : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (lam : Fin n → ℝ) (μ : ℝ)
    (hObs : Fin n → ℝ) (i : Fin n) :
    0 ≤ (dtwStep σ α q P0 xStar ε lam μ hObs).2.1 i :=
  optimalPolicyFormula_nonneg _ _ _ _ _ _

/-- Algorithm 1 produces nonnegative rate dual multipliers
$\boldsymbol{\lambda}^{(n)} \succeq 0$. -/
theorem dtwStep_lam_nonneg {n : ℕ} (σ α q : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (lam : Fin n → ℝ) (μ : ℝ)
    (hObs : Fin n → ℝ) (i : Fin n) :
    0 ≤ (dtwStep σ α q P0 xStar ε lam μ hObs).2.2.2.1 i :=
  dualUpdateLambda_nonneg _ _ _ i

/-- Algorithm 1 produces a nonnegative power dual multiplier $\mu^{(n)} \ge 0$. -/
theorem dtwStep_μ_nonneg {n : ℕ} (σ α q : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (lam : Fin n → ℝ) (μ : ℝ) (hObs : Fin n → ℝ) :
    0 ≤ (dtwStep σ α q P0 xStar ε lam μ hObs).2.2.2.2 :=
  dualUpdateMu_nonneg _ _ _

/-! ### 2. Refutations of Eq. (31) and Eq. (33) & Repaired Subgradient Theorem -/

/-- Dual surrogate objective from Eq. (31) (`\label{eqn:dual_descent_prob_formulation}`,
`main.tex:377-380`) obtained by substituting Theorem 2's closed-form `optimalVaR`, Theorem 1's
`optimalPolicyFormula`, and a rate selection `xStar lam` into the Lagrangian. -/
@[expose] noncomputable def dtwDualSurrogateObj {n : ℕ} (μH : Measure (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (lam : Fin n → ℝ) (μ : ℝ) : ℝ :=
  let tStar : Fin n → ℝ := fun i ↦
    optimalVaR (μH.map (fun h : Fin n → ℝ ↦ h i)) (σ i) (α i) (lam i) μ
  let pStar : (Fin n → ℝ) → (Fin n → ℝ) := fun h i ↦
    optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i)
  lagrangian μH f0 σ α P0 (xStar lam) pStar tStar lam μ

lemma dtwDualSurrogateObj_def {n : ℕ} (μH : Measure (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (lam : Fin n → ℝ) (μ : ℝ) :
    dtwDualSurrogateObj μH f0 σ α P0 xStar lam μ =
      let tStar : Fin n → ℝ := fun i ↦
        optimalVaR (μH.map (fun h : Fin n → ℝ ↦ h i)) (σ i) (α i) (lam i) μ
      let pStar : (Fin n → ℝ) → (Fin n → ℝ) := fun h i ↦
        optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i)
      lagrangian μH f0 σ α P0 (xStar lam) pStar tStar lam μ := rfl

@[simp, grind =]
lemma dtwDualSurrogateObj_apply {n : ℕ} (μH : Measure (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
    (xStar : (Fin n → ℝ) → (Fin n → ℝ)) (lam : Fin n → ℝ) (μ : ℝ) :
    dtwDualSurrogateObj μH f0 σ α P0 xStar lam μ =
      let tStar : Fin n → ℝ := fun i ↦
        optimalVaR (μH.map (fun h : Fin n → ℝ ↦ h i)) (σ i) (α i) (lam i) μ
      let pStar : (Fin n → ℝ) → (Fin n → ℝ) := fun h i ↦
        optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i)
      lagrangian μH f0 σ α P0 (xStar lam) pStar tStar lam μ := rfl

/-- Whenever `(lam, μ) ∈ dualDomain`, `xStar lam ∈ X`, $\sigma_i \ne 0$, $\alpha_i > 0$, and
$\mu > 0$, `dtwDualSurrogateObj` is bounded above by the true dual function `dualFunction`. -/
theorem dtwDualSurrogateObj_le_dualFunction {n : ℕ} (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {X : Set (Fin n → ℝ)} (f0 : (Fin n → ℝ) → ℝ) {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (hα : ∀ i, 0 < α i) (P0 : ℝ) (xStar : (Fin n → ℝ) → (Fin n → ℝ))
    {lam : Fin n → ℝ} {μ : ℝ} (hdom : (lam, μ) ∈ dualDomain μH X f0 σ α P0)
    (hμ : 0 < μ) (hx : xStar lam ∈ X) :
    dtwDualSurrogateObj μH f0 σ α P0 xStar lam μ ≤ dualFunction μH X f0 σ α P0 lam μ := by
  rw [dtwDualSurrogateObj_apply, dualFunction_apply]
  refine le_csSup hdom.2.2 ⟨xStar lam, _, _, hx,
    (fun _ _ ↦ optimalPolicyFormula_nonneg _ _ _ _ _ _),
    integrable_optimalPolicyFormula μH σ hα hdom.1 hμ _,
    integrable_instRate_optimalPolicyFormula μH hσ α lam μ _, rfl⟩

/-- **Repaired convex subgradient theorem for `dualFunction`**: whenever `(lam, μ) ∈ dualDomain`
with $\mu > 0$, `xStar` maximizes the risk-ergodic rate subproblem, and `tStar i` maximizes the
true $i$-th Eq. (10) separable threshold subproblem, `(xStar, pStar, tStar)` attains `dualFunction`
and the expected slack vector $(g_\lambda, g_\mu)$ is a genuine convex subgradient of
`dualFunction` on `dualDomain`. -/
theorem repaired_dualFunction_subgradient_of_isMaxOn {n : ℕ} (μH : Measure (Fin n → ℝ))
    [IsFiniteMeasure μH] {X : Set (Fin n → ℝ)} {f0 : (Fin n → ℝ) → ℝ}
    {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (hα : ∀ i, 0 < α i) (P0 : ℝ)
    {lam : Fin n → ℝ} {μ : ℝ} (hdom : (lam, μ) ∈ dualDomain μH X f0 σ α P0) (hμ : 0 < μ)
    {xStar tStar : Fin n → ℝ} (hxStar : IsOptimalRiskErgodicRate X f0 lam xStar)
    (htStar : ∀ i : Fin n, IsMaxOn (fun ti : ℝ ↦ lam i * ti + ∫ h : Fin n → ℝ,
      sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH)
      Set.univ (tStar i)) :
    let pStar : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun h i ↦ optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i)
    let gLam : Fin n → ℝ := fun i ↦
      cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (pStar h i)) (tStar i) - xStar i
    let gMu : ℝ := P0 - ∑ i : Fin n, ∫ h, pStar h i ∂μH
    dualFunction μH X f0 σ α P0 lam μ =
      lagrangian μH f0 σ α P0 xStar pStar tStar lam μ ∧
    ∀ {lam' : Fin n → ℝ} {μ' : ℝ}, (lam', μ') ∈ dualDomain μH X f0 σ α P0 →
      dualFunction μH X f0 σ α P0 lam μ +
        (∑ i : Fin n, (lam' i - lam i) * gLam i) + (μ' - μ) * gMu ≤
        dualFunction μH X f0 σ α P0 lam' μ' := by
  dsimp only
  set pStar : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun h i ↦ optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (tStar i)
  have hx_sup : sSup ((fun x ↦ f0 x - ∑ i : Fin n, lam i * x i) '' X) =
      f0 xStar - ∑ i : Fin n, lam i * xStar i := by
    refine IsGreatest.csSup_eq ⟨⟨xStar, hxStar.1, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hxStar.2 x hx
  have ht_sup : ∀ i : Fin n,
      sSup (Set.range (fun ti : ℝ ↦ lam i * ti + ∫ h : Fin n → ℝ,
        sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH)) =
        lam i * tStar i + ∫ h : Fin n → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (tStar i) '' Set.Ici 0) ∂μH := by
    intro i
    refine IsGreatest.csSup_eq ⟨⟨tStar i, rfl⟩, ?_⟩
    rintro _ ⟨ti, rfl⟩
    exact htStar i (Set.mem_univ ti)
  have hdual_eq : dualFunction μH X f0 σ α P0 lam μ =
      lagrangian μH f0 σ α P0 xStar pStar tStar lam μ := by
    rw [dualFunction_eq_add_sSup_subproblems μH ⟨xStar, hxStar.1⟩ f0 hσ hα hdom, hx_sup]
    simp_rw [ht_sup]
    rw [← separableDualObjective_apply]
    exact (lagrangian_optimalPolicyFormula_eq_separableDualObjective μH f0 hσ hα P0 xStar
      tStar hdom.1 hμ).symm
  refine ⟨hdual_eq, ?_⟩
  intro lam' μ' hdom'
  have hp_nn : ∀ h i, 0 ≤ pStar h i := fun h i ↦ optimalPolicyFormula_nonneg _ _ _ _ _ _
  have hp_int := integrable_optimalPolicyFormula μH σ hα hdom.1 hμ tStar
  have hr_int := integrable_instRate_optimalPolicyFormula μH hσ α lam μ tStar
  have hle_dual : lagrangian μH f0 σ α P0 xStar pStar tStar lam' μ' ≤
      dualFunction μH X f0 σ α P0 lam' μ' := by
    rw [dualFunction_apply]
    exact le_csSup hdom'.2.2 ⟨xStar, pStar, tStar, hxStar.1, hp_nn, hp_int, hr_int, rfl⟩
  have haff : lagrangian μH f0 σ α P0 xStar pStar tStar lam' μ' =
      lagrangian μH f0 σ α P0 xStar pStar tStar lam μ +
        (∑ i : Fin n, (lam' i - lam i) *
          (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (pStar h i)) (tStar i) -
            xStar i)) +
        (μ' - μ) * (P0 - ∑ i : Fin n, ∫ h, pStar h i ∂μH) := by
    rw [lagrangian_apply, lagrangian_apply, l1Norm_expectation_eq_sum_integral_of_nonneg μH hp_nn]
    have hsum :
        (∑ i : Fin n, lam' i *
          (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (pStar h i)) (tStar i) -
            xStar i)) =
        ∑ i : Fin n,
          (lam i * (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (pStar h i)) (tStar i) -
            xStar i) +
          (lam' i - lam i) *
          (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (pStar h i)) (tStar i) -
            xStar i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Finset.sum_add_distrib]
    ring
  rw [hdual_eq]
  linarith

private lemma rayleigh_single_coupled_upper_bound :
    let α0 : ℝ := 1 - Real.exp (-1 / 2)
    let w0 : ℝ := 10 / 9 * α0
    let μR := ProbabilityTheory.rayleighMeasure 1
    let t0 : ℝ := optimalVaR μR 1 α0 w0 1
    w0 * coupledVarSubproblemObj μR 1 α0 w0 1 t0 < -5 / 1000 := by
  dsimp only
  set α0 : ℝ := 1 - Real.exp (-1 / 2)
  set w0 : ℝ := 10 / 9 * α0
  set μR : Measure ℝ := ProbabilityTheory.rayleighMeasure 1
  have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hα_pos : 0 < α0 := by dsimp [α0]; linarith
  have hw_pos : 0 < w0 := by dsimp [w0]; positivity
  have hcoup_le := coupledVarSubproblemObj_rayleigh_upper_bound.2
  have hmul_w : w0 * coupledVarSubproblemObj μR 1 α0 w0 1 (optimalVaR μR 1 α0 w0 1) ≤
      (-313 / 30780) * Real.exp (-1 / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcoup_le hw_pos.le
    have h2 : w0 * (α0⁻¹ * ((-313 / 34200) * Real.exp (-1 / 2))) =
        (-313 / 30780) * Real.exp (-1 / 2) := by
      dsimp [w0]; have : α0 ≠ 0 := hα_pos.ne'; field_simp; ring
    dsimp only [μR, w0, α0] at h1 h2 ⊢
    linarith
  have hexp_neg_half_ge : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  linarith

/-- Strict lower-tail CV@R reward positivity witness on `ProbabilityTheory.rayleighMeasure 1`
used to construct strict Slater points in Section III-C and Section IV. -/
theorem rayleigh_slater_cvarRewardAux_pos {σ α P_const : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hP_pos : 0 < P_const)
    (hsmall : 1 - Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) < α) :
    let μR := ProbabilityTheory.rayleighMeasure 1
    let tHat : ℝ := Real.log (1 + P_const * (1 / 4 : ℝ) ^ 2 / σ ^ 2)
    0 < cvarRewardAux μR α (fun h ↦ instRate σ h P_const) tHat := by
  dsimp only
  set μR : Measure ℝ := ProbabilityTheory.rayleighMeasure 1
  let _ : IsProbabilityMeasure μR := ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  set tHat : ℝ := Real.log (1 + P_const * (1 / 4 : ℝ) ^ 2 / σ ^ 2)
  have harg : 0 < P_const * (1 / 4 : ℝ) ^ 2 / σ ^ 2 := by positivity
  have ht_pos : 0 < tHat := Real.log_pos (by linarith)
  have hae : ∀ᵐ h ∂μR, 0 ≤ h := by
    rw [ae_iff]
    have hset : {h : ℝ | ¬ 0 ≤ h} = Set.Iio 0 := by ext h; simp
    rw [hset]
    exact measure_mono_null Set.Iio_subset_Iic_self (ProbabilityTheory.rayleighMeasure_Iic_zero 1)
  have hmeas_max : Measurable (fun h ↦ max (tHat - instRate σ h P_const) 0) := by
    simp_rw [instRate_apply]; fun_prop
  have hint_max : Integrable (fun h ↦ max (tHat - instRate σ h P_const) 0) μR := by
    refine Integrable.of_mem_Icc 0 tHat hmeas_max.aemeasurable (ae_of_all _ fun h ↦ ?_)
    exact ⟨le_max_right _ _,
      max_le (by linarith [instRate_nonneg σ h hP_pos.le]) ht_pos.le⟩
  have hind_int : Integrable ((Set.Iic (1 / 4 : ℝ)).indicator fun _ ↦ tHat) μR :=
    (integrable_const tHat).indicator measurableSet_Iic
  have hmono : (fun h ↦ max (tHat - instRate σ h P_const) 0) ≤ᵐ[μR]
      ((Set.Iic (1 / 4 : ℝ)).indicator fun _ ↦ tHat) := by
    filter_upwards [hae] with h hh
    by_cases hmem : h ∈ Set.Iic (1 / 4 : ℝ)
    · rw [Set.indicator_of_mem hmem]
      exact max_le (by linarith [instRate_nonneg σ h hP_pos.le]) ht_pos.le
    · rw [Set.indicator_of_notMem hmem]
      have hgt : (1 / 4 : ℝ) < h := not_le.mp hmem
      have hsq : (1 / 4 : ℝ) ^ 2 ≤ h ^ 2 := by nlinarith
      have hr_ge : tHat ≤ instRate σ h P_const := by
        rw [instRate_apply]
        refine Real.log_le_log (by positivity) ?_
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hP_pos.le) (sq_nonneg σ)
        linarith
      rw [max_eq_right (sub_nonpos.mpr hr_ge)]
  have hint_le := integral_mono_ae hint_max hind_int hmono
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm, ← cdf_eq_real,
    ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg (by norm_num)] at hint_le
  rw [cvarRewardAux_apply]
  have h1 : α⁻¹ * ∫ h, max (tHat - instRate σ h P_const) 0 ∂μR ≤
      α⁻¹ * (tHat * (1 - Real.exp (-(1 / 4 : ℝ) ^ 2 / 2))) :=
    mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hα.1.le)
  have hfrac : α⁻¹ * (1 - Real.exp (-(1 / 4 : ℝ) ^ 2 / 2)) < 1 := by
    rw [inv_mul_lt_one₀ hα.1]
    exact hsmall
  nlinarith

private noncomputable def dtwCα0 : ℝ := 1 - Real.exp (-1 / 2)
private noncomputable def dtwCW : Fin 1 → ℝ := fun _ ↦ 10 / 9 * dtwCα0
private noncomputable def dtwCα : Fin 1 → ℝ := fun _ ↦ dtwCα0
private def dtwCσ : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def dtwCP0 : ℝ := 1 / 1000
private noncomputable def dtwCMuR : Measure ℝ := ProbabilityTheory.rayleighMeasure 1
private noncomputable def dtwCMuH : Measure (Fin 1 → ℝ) := Measure.pi (fun _ ↦ dtwCMuR)

private lemma dtw_counter_alpha0_mem : dtwCα0 ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [dtwCα0]
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)),
    sub_lt_self _ (Real.exp_pos (-1 / 2 : ℝ))⟩

private lemma dtw_counter_w_nonneg : ∀ i : Fin 1, 0 ≤ dtwCW i := fun _ ↦ by
  dsimp only [dtwCW]
  have := dtw_counter_alpha0_mem.1; positivity

private lemma dtw_counter_prob_pi : IsProbabilityMeasure dtwCMuH := by
  dsimp only [dtwCMuH, dtwCMuR]
  let _ : IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  exact inferInstance

private lemma isProbabilityMeasure_dtwCMuR : IsProbabilityMeasure dtwCMuR := by
  dsimp only [dtwCMuR]
  exact ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos

private lemma map_eval_dtwCMuH (i : Fin 1) :
    dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i) = dtwCMuR := by
  have : IsProbabilityMeasure dtwCMuR := isProbabilityMeasure_dtwCMuR
  dsimp only [dtwCMuH]
  exact map_eval_pi_fading _ i

private lemma dtw_counter_rayleigh_pi_props :
    (∀ i : Fin 1, (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i)) (Set.Iio 0) = 0) ∧
    (∀ i : Fin 1, Continuous (cdf (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i)))) ∧
    (∀ i : Fin 1, StrictMonoOn (cdf (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i))) (Set.Ici 0)) ∧
    (∀ i : Fin 1, 0 < (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i)).quantile (dtwCα i)) := by
  dsimp only [dtwCMuH, dtwCMuR, dtwCα]
  let _ : IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  have hα_mem := dtw_counter_alpha0_mem
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [map_eval_pi_fading]
    exact measure_mono_null Set.Iio_subset_Iic_self (ProbabilityTheory.rayleighMeasure_Iic_zero 1)
  · rw [map_eval_pi_fading]; exact ProbabilityTheory.continuous_cdf_rayleighMeasure one_pos
  · rw [map_eval_pi_fading]
    intro x hx y hy _
    rw [ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg hx,
      ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg hy]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.out]
    linarith [Real.exp_lt_exp.mpr (by linarith : -y ^ 2 / 2 < -x ^ 2 / 2)]
  · rw [map_eval_pi_fading, quantile_rayleighMeasure_eq one_pos hα_mem]
    have hlog : 0 < -Real.log (1 - dtwCα0) :=
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hα_mem.2) (by linarith [hα_mem.1]))
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) one_pos) (Real.rpow_pos_of_pos hlog _)

/-- **Standing-hypotheses non-vacuity for the Section III-C Dual Descent refutations**:
exhibits a joint probability fading measure `μH` (1-terminal Rayleigh law), positive noise/budget
parameters, Slater strict feasibility `HasPrimalSlaterCVaR`, a dual pair `(w, 1) ∈ dualDomain`,
positive primal optimal value, and Slater strong duality $P^* = D^*$. -/
theorem standingHypotheses_dtw_nonvacuous :
    let α0 : ℝ := 1 - Real.exp (-1 / 2)
    let w : Fin 1 → ℝ := fun _ ↦ 10 / 9 * α0
    let α : Fin 1 → ℝ := fun _ ↦ α0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let P0 : ℝ := 1 / 1000
    let μH : Measure (Fin 1 → ℝ) := Measure.pi (fun _ ↦ ProbabilityTheory.rayleighMeasure 1)
    ∃ (_ : IsProbabilityMeasure μH),
      HasPrimalSlaterCVaR μH Set.univ σ α P0 ∧
      (w, (1 : ℝ)) ∈ dualDomain μH Set.univ (fun x ↦ ∑ i, w i * x i) σ α P0 ∧
      0 < primalOptimalValueCVaR μH Set.univ (fun x ↦ ∑ i, w i * x i) σ α P0 ∧
      primalOptimalValueCVaR μH Set.univ (fun x ↦ ∑ i, w i * x i) σ α P0 =
        dualOptimalValue μH Set.univ (fun x ↦ ∑ i, w i * x i) σ α P0 := by
  dsimp only
  set α0 : ℝ := 1 - Real.exp (-1 / 2)
  set w : Fin 1 → ℝ := fun _ ↦ 10 / 9 * α0
  set α : Fin 1 → ℝ := fun _ ↦ α0
  set σ : Fin 1 → ℝ := fun _ ↦ 1
  set P0 : ℝ := 1 / 1000
  let μR := ProbabilityTheory.rayleighMeasure 1
  have hprobR : IsProbabilityMeasure μR :=
    ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  set μH : Measure (Fin 1 → ℝ) := Measure.pi (fun _ ↦ μR)
  have hprobH : IsProbabilityMeasure μH := by infer_instance
  have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hα_pos : 0 < α0 := by dsimp [α0]; linarith
  have hα_lt : α0 < 1 := by dsimp [α0]; linarith [Real.exp_pos (-1 / 2 : ℝ)]
  have hα_mem : α0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  have hw_nn : ∀ i : Fin 1, 0 ≤ w i := fun _ ↦ by dsimp [w]; positivity
  have hdom : (w, (1 : ℝ)) ∈ dualDomain μH Set.univ (fun x ↦ ∑ i, w i * x i) σ α P0 := by
    refine ⟨hw_nn, zero_le_one, ?_⟩
    have hbdd_t := bddAbove_t_subproblem_of_mem_Ioo μH (σ := 1) (α := α0) (lam := 10 / 9 * α0)
      (μ := 1) one_ne_zero hα_mem (hw_nn 0) one_pos 0
    rcases hbdd_t with ⟨M, hM⟩
    refine ⟨1 * P0 + M, ?_⟩
    rintro _ ⟨x, p, t, _, hp_nn, hp_int, hr_int, rfl⟩
    have hsep := lagrangian_le_separableDualObjective_of_nonneg μH (fun x ↦ ∑ i, w i * x i)
      (fun _ ↦ one_ne_zero) (fun _ ↦ hα_mem.1) P0 x hp_nn hp_int hr_int t hw_nn zero_le_one
    rw [separableDualObjective_apply] at hsep
    simp only [Fin.sum_univ_one] at hsep ⊢
    have hM0 : w 0 * t 0 + ∫ h : Fin 1 → ℝ,
        sSup (policySubproblemObj (σ 0) (h 0) (α 0) (w 0) 1 (t 0) '' Set.Ici 0) ∂μH ≤ M :=
      hM ⟨t 0, rfl⟩
    dsimp [σ, α] at hsep hM0 ⊢
    linarith
  have hpHat_int : Integrable (fun _ : Fin 1 → ℝ ↦ (1 / 2000 : ℝ)) μH := integrable_const _
  have hrHat_int : ∀ i : Fin 1,
      Integrable (fun h : Fin 1 → ℝ ↦ instRate (σ i) (h i) (1 / 2000 : ℝ)) μH := by
    intro i
    have hsq_int : Integrable (fun h : Fin 1 → ℝ ↦ (h i) ^ 2) μH := by
      have hmeas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
      have himg : Integrable (fun x : ℝ ↦ x ^ 2) (μH.map (fun h : Fin 1 → ℝ ↦ h i)) := by
        rw [map_eval_pi_fading]; exact ProbabilityTheory.integrable_pow_rayleighMeasure 1 2
      exact (integrable_map_measure hmeas.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp himg
    have hmeas : Measurable (fun h : Fin 1 → ℝ ↦ instRate (σ i) (h i) (1 / 2000 : ℝ)) := by
      simp_rw [instRate_apply]; fun_prop
    refine (hsq_int.const_mul (1 / 2000 : ℝ)).mono hmeas.aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    have hnn : 0 ≤ instRate (σ i) (h i) (1 / 2000 : ℝ) :=
      instRate_nonneg _ _ (by norm_num)
    have hle : instRate (σ i) (h i) (1 / 2000 : ℝ) ≤ (1 / 2000 : ℝ) * (h i) ^ 2 := by
      rw [instRate_apply]
      have hpos : 0 < 1 + (1 / 2000 : ℝ) * (h i) ^ 2 / (σ i) ^ 2 := by
        dsimp [σ]; positivity
      have := Real.log_le_sub_one_of_pos hpos
      dsimp [σ] at this ⊢; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    exact hle
  set t0Hat : ℝ := Real.log (1 + (1 / 2000 : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2)
  have hsmall : 1 - Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) < α0 := by
    dsimp [α0]
    have hlt : Real.exp (-1 / 2) < Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hcvar_pos : 0 < cvarRewardAux μR α0 (fun h ↦ instRate 1 h (1 / 2000 : ℝ)) t0Hat :=
    rayleigh_slater_cvarRewardAux_pos one_pos hα_mem (by norm_num) hsmall
  have hcvar_joint : ∀ i : Fin 1,
      cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (1 / 2000 : ℝ)) t0Hat =
        cvarRewardAux μR α0 (fun u ↦ instRate 1 u (1 / 2000 : ℝ)) t0Hat := by
    intro i
    have hmeas : Measurable (fun u : ℝ ↦ instRate 1 u (1 / 2000 : ℝ)) := by
      simp_rw [instRate_apply]; fun_prop
    have hm : cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (1 / 2000 : ℝ)) t0Hat =
        cvarRewardAux (μH.map (fun h : Fin 1 → ℝ ↦ h i)) (α i)
          (fun u ↦ instRate (σ i) u (1 / 2000 : ℝ)) t0Hat :=
      cvarRewardAux_coord_eq_map μH i (α i) hmeas.aestronglyMeasurable t0Hat
    rw [hm, map_eval_pi_fading]
  set rStrict : ℝ := (1 / 2) * cvarRewardAux μR α0 (fun u ↦ instRate 1 u (1 / 2000 : ℝ)) t0Hat
  have hrStrict_pos : 0 < rStrict := by positivity
  have hrStrict_lt : ∀ i : Fin 1,
      rStrict < -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (1 / 2000 : ℝ)) := by
    intro i
    rw [← cvarReward_eq_neg_cvarCost]
    refine lt_of_lt_of_le (show rStrict <
        cvarRewardAux μR α0 (fun u ↦ instRate 1 u (1 / 2000 : ℝ)) t0Hat by
      dsimp only [rStrict]; linarith [hcvar_pos]) ?_
    rw [← hcvar_joint i]
    exact cvarRewardAux_le_cvarReward (hrHat_int i) ⟨hα_mem.1, hα_mem.2.le⟩ t0Hat
  have hpow_lt : (∑ i : Fin 1, |∫ _ : Fin 1 → ℝ, (1 / 2000 : ℝ) ∂μH|) < P0 := by
    simp only [Fin.sum_univ_one, integral_const, probReal_univ, one_smul]
    dsimp [P0]; norm_num
  have hsl : HasPrimalSlaterCVaR μH Set.univ σ α P0 :=
    ⟨fun _ ↦ rStrict, fun _ _ ↦ 1 / 2000, Set.mem_univ _, fun _ _ ↦ by norm_num,
      fun _ ↦ hpHat_int, hrHat_int, hrStrict_lt, hpow_lt⟩
  have hfeas_strict : IsPrimalFeasibleCVaR μH Set.univ σ α P0 (fun _ ↦ rStrict)
      (fun _ _ ↦ 1 / 2000) :=
    ⟨Set.mem_univ _, fun _ _ ↦ by norm_num, fun _ ↦ hpHat_int, hrHat_int,
      fun i ↦ (hrStrict_lt i).le, hpow_lt.le⟩
  have hbdd : BddAbove {v : ℝ | ∃ (x : Fin 1 → ℝ) (p : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      IsPrimalFeasibleCVaR μH Set.univ σ α P0 x p ∧ v = ∑ i, w i * x i} := by
    refine ⟨dualFunction μH Set.univ (fun x ↦ ∑ i, w i * x i) σ α P0 w 1, ?_⟩
    rintro _ ⟨x, p, hfeas, rfl⟩
    obtain ⟨t, ht⟩ := (isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit μH Set.univ σ
      (fun _ ↦ hα_mem) P0 x p).1 hfeas
    exact weak_duality_primal_le_dual ht hdom
  have hpos_val : 0 < primalOptimalValueCVaR μH Set.univ (fun x ↦ ∑ i, w i * x i) σ α P0 := by
    rw [primalOptimalValueCVaR_apply]
    have hw0_pos : 0 < w 0 := by dsimp [w]; positivity
    have hsum_pos : 0 < ∑ i : Fin 1, w i * rStrict := by
      rw [Fin.sum_univ_one]; exact mul_pos hw0_pos hrStrict_pos
    exact lt_of_lt_of_le hsum_pos (le_csSup hbdd ⟨_, _, hfeas_strict, rfl⟩)
  have hf0_conc : ConcaveOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ ∑ i, w i * x i) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_one]
    linarith
  have hstrong := primalOptimalValueCVaR_eq_dualOptimalValue_of_slater μH convex_univ hf0_conc
    σ (fun _ ↦ hα_mem) P0 hsl hbdd
  exact ⟨hprobH, hsl, hdom, hpos_val, hstrong⟩

private lemma dtw_counter_dualDomain_mem {X : Set (Fin 1 → ℝ)} {f0 : (Fin 1 → ℝ) → ℝ}
    {C : ℝ} (hf0_bdd : ∀ x ∈ X, f0 x - dtwCW 0 * x 0 ≤ C) {μ : ℝ} (hμ : 0 < μ) :
    (dtwCW, μ) ∈ dualDomain dtwCMuH X f0 dtwCσ dtwCα dtwCP0 := by
  have : IsProbabilityMeasure dtwCMuH := dtw_counter_prob_pi
  have hσ_ne : ∀ i : Fin 1, dtwCσ i ≠ 0 := fun _ ↦ by dsimp only [dtwCσ]; exact one_ne_zero
  have hα_pos : ∀ i : Fin 1, 0 < dtwCα i := fun _ ↦ by
    dsimp only [dtwCα]; exact dtw_counter_alpha0_mem.1
  refine ⟨dtw_counter_w_nonneg, hμ.le, ?_⟩
  have hbdd_t := bddAbove_t_subproblem_of_mem_Ioo dtwCMuH (σ := dtwCσ 0) (α := dtwCα 0)
    (lam := dtwCW 0) (μ := μ) (hσ_ne 0) dtw_counter_alpha0_mem
    (dtw_counter_w_nonneg 0) hμ 0
  rcases hbdd_t with ⟨M, hM⟩
  refine ⟨μ * dtwCP0 + C + M, ?_⟩
  rintro _ ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩
  have hsep := lagrangian_le_separableDualObjective_of_nonneg dtwCMuH f0 hσ_ne hα_pos dtwCP0
    x hp_nn hp_int hr_int t dtw_counter_w_nonneg hμ.le
  rw [separableDualObjective_apply] at hsep
  simp only [Fin.sum_univ_one] at hsep
  have hM0 : dtwCW 0 * t 0 + ∫ h : Fin 1 → ℝ,
      sSup (policySubproblemObj (dtwCσ 0) (h 0) (dtwCα 0) (dtwCW 0) μ (t 0) ''
        Set.Ici 0) ∂dtwCMuH ≤ M :=
    hM ⟨t 0, rfl⟩
  have hfx := hf0_bdd x hx
  exact hsep.trans (by linarith)

private lemma dtw_counter_linear_utility_props :
    ConcaveOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ ∑ i, dtwCW i * x i) ∧
    BddAbove {v : ℝ | ∃ x p, IsPrimalFeasibleCVaR dtwCMuH Set.univ dtwCσ dtwCα dtwCP0 x p ∧
      v = ∑ i, dtwCW i * x i} ∧
    (∀ lam : Fin 1 → ℝ, ∀ μ : ℝ,
      (lam, μ) ∈ dualDomain dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i)
        dtwCσ dtwCα dtwCP0 →
      IsOptimalRiskErgodicRate Set.univ (fun x ↦ ∑ i, dtwCW i * x i) lam (fun _ ↦ 0)) := by
  have : IsProbabilityMeasure dtwCMuH := dtw_counter_prob_pi
  obtain ⟨_, _, hdom2, _, _⟩ := standingHypotheses_dtw_nonvacuous
  change (dtwCW, (1 : ℝ)) ∈ dualDomain dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i)
    dtwCσ dtwCα dtwCP0 at hdom2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_one]
    linarith
  · refine ⟨dualFunction dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i)
        dtwCσ dtwCα dtwCP0 dtwCW 1, ?_⟩
    rintro _ ⟨x, p, hfeas, rfl⟩
    obtain ⟨t, ht⟩ := (isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit dtwCMuH Set.univ
      dtwCσ (fun _ ↦ dtw_counter_alpha0_mem) dtwCP0 x p).1 hfeas
    exact weak_duality_primal_le_dual ht hdom2
  · intro lam μ hlam_dom
    have hsub_bdd := bddAbove_x_subproblem_of_mem_dualDomain dtwCMuH hlam_dom
    have hlam_eq : lam = dtwCW := by
      by_contra hne
      rcases hsub_bdd with ⟨M, hM⟩
      have hne' : ∃ i : Fin 1, dtwCW i - lam i ≠ 0 := by
        by_contra! hzero
        exact hne (funext fun i ↦ by linarith [hzero i])
      rcases hne' with ⟨i₀, hi₀⟩
      let x := Function.update (0 : Fin 1 → ℝ) i₀ ((|M| + 1) / (dtwCW i₀ - lam i₀))
      have hmem := hM ⟨x, Set.mem_univ x, rfl⟩
      have heq : (∑ i : Fin 1, dtwCW i * x i) - ∑ i : Fin 1, lam i * x i = |M| + 1 := by
        have : (∑ i : Fin 1, dtwCW i * x i) - ∑ i : Fin 1, lam i * x i =
            ∑ i : Fin 1, (dtwCW i - lam i) * x i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [this, Finset.sum_eq_single i₀]
        · rw [show x i₀ = (|M| + 1) / (dtwCW i₀ - lam i₀) from Function.update_self _ _ _,
            mul_div_cancel₀ _ hi₀]
        · intro j _ hj; rw [show x j = 0 from Function.update_of_ne hj _ _, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
      linarith [le_abs_self M]
    subst hlam_eq
    refine ⟨Set.mem_univ _, fun x _ ↦ ?_⟩
    simp

/-- **Concrete counterexample showing Eq. (31) `dtwDualSurrogateObj` drops strictly below
zero (and strictly below `dualOptimalValue > 0`)**:
on the 1-terminal Rayleigh network of `standingHypotheses_dtw_nonvacuous`,
`dtwDualSurrogateObj ... w 1 < 0 < dualOptimalValue`. -/
theorem dtwDualSurrogateObj_lt_zero_lt_dualOptimalValue_example :
    let α0 : ℝ := 1 - Real.exp (-1 / 2)
    let w : Fin 1 → ℝ := fun _ ↦ 10 / 9 * α0
    let α : Fin 1 → ℝ := fun _ ↦ α0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let P0 : ℝ := 1 / 1000
    let μH : Measure (Fin 1 → ℝ) := Measure.pi (fun _ ↦ ProbabilityTheory.rayleighMeasure 1)
    let f0 : (Fin 1 → ℝ) → ℝ := fun x ↦ ∑ i, w i * x i
    dtwDualSurrogateObj μH f0 σ α P0 (fun _ _ ↦ 0) w 1 < 0 ∧
      0 < dualOptimalValue μH Set.univ f0 σ α P0 := by
  dsimp only
  have : IsProbabilityMeasure dtwCMuH := dtw_counter_prob_pi
  have : IsProbabilityMeasure dtwCMuR := isProbabilityMeasure_dtwCMuR
  obtain ⟨_, _, _, hpos_P, hstrong⟩ := standingHypotheses_dtw_nonvacuous
  change 0 < primalOptimalValueCVaR dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα
    dtwCP0 at hpos_P
  change primalOptimalValueCVaR dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα
    dtwCP0 = dualOptimalValue dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα
    dtwCP0 at hstrong
  refine ⟨?_, ?_⟩
  · change dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
        (fun _ _ ↦ 0) dtwCW 1 < 0
    rw [dtwDualSurrogateObj_apply, lagrangian_apply]
    simp only [Fin.sum_univ_one]
    have hσ0 : dtwCσ 0 = 1 := rfl
    have hα0 : dtwCα 0 = dtwCα0 := rfl
    have hP0 : dtwCP0 = 1 / 1000 := rfl
    rw [hσ0, hα0]
    set t0 : ℝ := optimalVaR (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h 0)) 1 dtwCα0 (dtwCW 0) 1
    have ht0_eq : t0 = optimalVaR dtwCMuR 1 dtwCα0 (dtwCW 0) 1 := by
      dsimp only [t0]; rw [map_eval_dtwCMuH]
    have hmeas_p : Measurable (fun u : ℝ ↦ optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 t0) := by
      simp_rw [optimalPolicyFormula_apply, waterfillingPower_apply, quantileCapPower_apply]
      fun_prop
    have hmeas_r : Measurable
        (fun u : ℝ ↦ instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 t0)) := by
      simp_rw [instRate_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
        quantileCapPower_apply]; fun_prop
    have hp_int_eq :
        |∫ h, optimalPolicyFormula 1 (h 0) dtwCα0 (dtwCW 0) 1 t0 ∂dtwCMuH| =
          ∫ u, optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 t0 ∂dtwCMuR := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ optimalPolicyFormula_nonneg _ _ _ _ _ _),
        integral_coord_eq_integral_map dtwCMuH 0 hmeas_p.aestronglyMeasurable,
        map_eval_dtwCMuH]
    have hr_cvar_eq :
        cvarRewardAux dtwCMuH dtwCα0
            (fun h ↦ instRate 1 (h 0) (optimalPolicyFormula 1 (h 0) dtwCα0 (dtwCW 0) 1 t0)) t0 =
          cvarRewardAux dtwCMuR dtwCα0
            (fun u ↦ instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 t0)) t0 := by
      rw [cvarRewardAux_coord_eq_map dtwCMuH 0 dtwCα0 hmeas_r.aestronglyMeasurable t0,
        map_eval_dtwCMuH]
    have hcoup :
        1 * (dtwCP0 - |∫ h, optimalPolicyFormula 1 (h 0) dtwCα0 (dtwCW 0) 1 t0 ∂dtwCMuH|) +
            dtwCW 0 * (cvarRewardAux dtwCMuH dtwCα0
              (fun h ↦ instRate 1 (h 0)
                (optimalPolicyFormula 1 (h 0) dtwCα0 (dtwCW 0) 1 t0)) t0 - 0) =
          dtwCP0 + dtwCW 0 * coupledVarSubproblemObj dtwCMuR 1 dtwCα0 (dtwCW 0) 1 t0 := by
      rw [hp_int_eq, hr_cvar_eq, coupledVarSubproblemObj_apply, cvarRewardAux_apply]
      have hw0_ne : dtwCW 0 ≠ 0 := by
        dsimp only [dtwCW]; have := dtw_counter_alpha0_mem.1; positivity
      field_simp; ring
    have hbound := rayleigh_single_coupled_upper_bound
    change dtwCW 0 * coupledVarSubproblemObj dtwCMuR 1 dtwCα0 (dtwCW 0) 1
        (optimalVaR dtwCMuR 1 dtwCα0 (dtwCW 0) 1) < -5 / 1000 at hbound
    simp only [mul_zero, zero_add]
    rw [hcoup, ht0_eq, hP0]
    linarith
  · change 0 < dualOptimalValue dtwCMuH Set.univ
      (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
    linarith

/-- **Universal disproof of Eq. (31) (`\label{eqn:dual_descent_prob_formulation}`,
`main.tex:374-381`)**: substituting `optimalVaR` and `optimalPolicyFormula` into the Lagrangian
does NOT in general yield a dual formulation whose infimum over `(lam, μ) ∈ dualDomain` equals
`dualOptimalValue`. -/
theorem not_dtwDualSurrogate_inf_eq_dualOptimalValue :
    ¬ (∀ {n : ℕ} (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
      (X : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
      (xStar : (Fin n → ℝ) → (Fin n → ℝ)),
      Convex ℝ X → X.Nonempty → ConcaveOn ℝ X f0 →
      (∀ i, (μH.map (fun h : Fin n → ℝ ↦ h i)) (Set.Iio 0) = 0) →
      (∀ i, Continuous (cdf (μH.map (fun h : Fin n → ℝ ↦ h i)))) →
      (∀ i, StrictMonoOn (cdf (μH.map (fun h : Fin n → ℝ ↦ h i))) (Set.Ici 0)) →
      (∀ i, 0 < σ i) → (∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) →
      (∀ i, 0 < (μH.map (fun h : Fin n → ℝ ↦ h i)).quantile (α i)) →
      HasPrimalSlaterCVaR μH X σ α P0 →
      BddAbove {v : ℝ | ∃ x p, IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x} →
      (∀ lam : Fin n → ℝ, ∀ μ : ℝ, (lam, μ) ∈ dualDomain μH X f0 σ α P0 →
        IsOptimalRiskErgodicRate X f0 lam (xStar lam)) →
      sInf {v : ℝ | ∃ Λ ∈ dualDomain μH X f0 σ α P0,
        v = dtwDualSurrogateObj μH f0 σ α P0 xStar Λ.1 Λ.2} =
        dualOptimalValue μH X f0 σ α P0) := by
  intro hall
  have : IsProbabilityMeasure dtwCMuH := dtw_counter_prob_pi
  obtain ⟨_, hsl, hdom, _, _⟩ := standingHypotheses_dtw_nonvacuous
  change HasPrimalSlaterCVaR dtwCMuH Set.univ dtwCσ dtwCα dtwCP0 at hsl
  change (dtwCW, (1 : ℝ)) ∈ dualDomain dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i)
    dtwCσ dtwCα dtwCP0 at hdom
  obtain ⟨hsupp, hcont, hstrict, hq⟩ := dtw_counter_rayleigh_pi_props
  obtain ⟨hf0_conc, hbdd, hxopt⟩ := dtw_counter_linear_utility_props
  have hσ_pos : ∀ i : Fin 1, 0 < dtwCσ i := fun _ ↦ by dsimp only [dtwCσ]; exact one_pos
  have heq := hall dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
    (fun _ _ ↦ 0) convex_univ Set.univ_nonempty hf0_conc hsupp hcont hstrict hσ_pos
    (fun _ ↦ dtw_counter_alpha0_mem) hq hsl hbdd hxopt
  obtain ⟨hdtw_neg, hdual_pos⟩ := dtwDualSurrogateObj_lt_zero_lt_dualOptimalValue_example
  set S : Set ℝ := {v : ℝ | ∃ Λ ∈ dualDomain dtwCMuH Set.univ
      (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0,
    v = dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
      (fun _ _ ↦ 0) Λ.1 Λ.2}
  change dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
      (fun _ _ ↦ 0) dtwCW 1 < 0 at hdtw_neg
  change 0 < dualOptimalValue dtwCMuH Set.univ
      (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0 at hdual_pos
  change sInf S = dualOptimalValue dtwCMuH Set.univ
      (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0 at heq
  by_cases hS_bdd : BddBelow S
  · have hle : sInf S ≤ dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα
        dtwCP0 (fun _ _ ↦ 0) dtwCW 1 :=
      csInf_le hS_bdd ⟨(dtwCW, 1), hdom, rfl⟩
    linarith
  · have hzero : sInf S = 0 := Real.sInf_of_not_bddBelow hS_bdd
    linarith

/-- **Universal disproof of Eq. (33) (`\label{eqn:dual_subgradient}`, `main.tex:389-398`)
against `dtwDualSurrogateObj`**: the expected dual subgradient of Eq. (33) is NOT in general a
convex subgradient of the DTW surrogate objective `\eqref{eqn:dual_descent_prob_formulation}`. -/
theorem not_integral_dualSubgradient_subgradient_dtwDualSurrogate :
    ¬ (∀ {n : ℕ} (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
      (X : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
      (xStar : (Fin n → ℝ) → (Fin n → ℝ)),
      Convex ℝ X → X.Nonempty → ConcaveOn ℝ X f0 →
      (∀ i, (μH.map (fun h : Fin n → ℝ ↦ h i)) (Set.Iio 0) = 0) →
      (∀ i, Continuous (cdf (μH.map (fun h : Fin n → ℝ ↦ h i)))) →
      (∀ i, StrictMonoOn (cdf (μH.map (fun h : Fin n → ℝ ↦ h i))) (Set.Ici 0)) →
      (∀ i, 0 < σ i) → (∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) →
      (∀ i, 0 < (μH.map (fun h : Fin n → ℝ ↦ h i)).quantile (α i)) →
      HasPrimalSlaterCVaR μH X σ α P0 →
      BddAbove {v : ℝ | ∃ x p, IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x} →
      (∀ lam : Fin n → ℝ, ∀ μ : ℝ, (lam, μ) ∈ dualDomain μH X f0 σ α P0 →
        IsOptimalRiskErgodicRate X f0 lam (xStar lam)) →
      ∀ {lam₁ lam₂ : Fin n → ℝ} {μ₁ μ₂ : ℝ},
        (lam₁, μ₁) ∈ dualDomain μH X f0 σ α P0 → 0 < μ₁ → (∀ i, 0 < lam₁ i) →
        (lam₂, μ₂) ∈ dualDomain μH X f0 σ α P0 → 0 < μ₂ → (∀ i, 0 < lam₂ i) →
        let tStar₁ : Fin n → ℝ := fun i ↦
          optimalVaR (μH.map (fun h : Fin n → ℝ ↦ h i)) (σ i) (α i) (lam₁ i) μ₁
        let gLam := fun i ↦ ∫ h, dualSubgradientLambda σ α h tStar₁ (xStar lam₁) lam₁ μ₁ i ∂μH
        let gMu := ∫ h, dualSubgradientMu σ α h tStar₁ lam₁ P0 μ₁ ∂μH
        dtwDualSurrogateObj μH f0 σ α P0 xStar lam₁ μ₁ +
            (∑ i : Fin n, (lam₂ i - lam₁ i) * gLam i) + (μ₂ - μ₁) * gMu ≤
          dtwDualSurrogateObj μH f0 σ α P0 xStar lam₂ μ₂) := by
  intro hall
  have : IsProbabilityMeasure dtwCMuH := dtw_counter_prob_pi
  have : IsProbabilityMeasure dtwCMuR := isProbabilityMeasure_dtwCMuR
  obtain ⟨_, hsl, hdom2, _, _⟩ := standingHypotheses_dtw_nonvacuous
  change HasPrimalSlaterCVaR dtwCMuH Set.univ dtwCσ dtwCα dtwCP0 at hsl
  change (dtwCW, (1 : ℝ)) ∈ dualDomain dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i)
    dtwCσ dtwCα dtwCP0 at hdom2
  obtain ⟨hsupp, hcont, hstrict, hq⟩ := dtw_counter_rayleigh_pi_props
  obtain ⟨hf0_conc, hbdd, hxopt⟩ := dtw_counter_linear_utility_props
  have hσ_ne : ∀ i : Fin 1, dtwCσ i ≠ 0 := fun _ ↦ by dsimp only [dtwCσ]; exact one_ne_zero
  have hσ_pos : ∀ i : Fin 1, 0 < dtwCσ i := fun _ ↦ by dsimp only [dtwCσ]; exact one_pos
  have hw_pos : ∀ i : Fin 1, 0 < dtwCW i := fun _ ↦ by
    dsimp only [dtwCW]; exact mul_pos (by norm_num) dtw_counter_alpha0_mem.1
  have hdom1 : (dtwCW, (10 / 9 : ℝ)) ∈ dualDomain dtwCMuH Set.univ
      (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0 :=
    dtw_counter_dualDomain_mem (C := 0) (fun x _ ↦ by simp) (by norm_num)
  have hineq := hall dtwCMuH Set.univ (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
    (fun _ _ ↦ 0) convex_univ Set.univ_nonempty hf0_conc hsupp hcont hstrict hσ_pos
    (fun _ ↦ dtw_counter_alpha0_mem) hq hsl hbdd hxopt hdom1 (by norm_num) hw_pos
    hdom2 one_pos hw_pos
  dsimp only at hineq
  set tStar1 : Fin 1 → ℝ := fun i ↦
    optimalVaR (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i)) (dtwCσ i) (dtwCα i) (dtwCW i) (10 / 9)
  have htStar1 : tStar1 = 0 := by
    ext i
    dsimp only [tStar1]
    rw [map_eval_dtwCMuH]
    dsimp only [dtwCMuR, dtwCσ, dtwCα, dtwCW]
    rw [optimalVaR_rayleighMeasure_eq one_pos dtw_counter_alpha0_mem]
    have hlog1α : Real.log (1 - dtwCα0) = -1 / 2 := by
      have : 1 - dtwCα0 = Real.exp (-1 / 2) := by dsimp only [dtwCα0]; ring
      rw [this, Real.log_exp]
    have hval : -2 * (1 : ℝ) ^ 2 *
        ((10 / 9 * dtwCα0) / ((10 / 9 : ℝ) * dtwCα0 * (1 : ℝ) ^ 2)) *
        Real.log (1 - dtwCα0) = 1 := by
      have h1 : dtwCα0 ≠ 0 := dtw_counter_alpha0_mem.1.ne'
      rw [hlog1α]
      field_simp
    rw [hval, Real.log_one, max_self, Pi.zero_apply]
  have hp0 : ∀ (h : Fin 1 → ℝ) (i : Fin 1),
      optimalPolicyFormula (dtwCσ i) (h i) (dtwCα i) (dtwCW i) (10 / 9) (tStar1 i) = 0 :=
    fun h i ↦ by
      rw [congrFun htStar1 i]
      exact optimalPolicyFormula_of_t_nonpos _ _ _ _ _ le_rfl
  have ht0 : ∀ i : Fin 1, tStar1 i = 0 := fun i ↦ congrFun htStar1 i
  have hdtw1 : dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
      (fun _ _ ↦ 0) dtwCW (10 / 9) = (10 / 9 : ℝ) * dtwCP0 := by
    rw [dtwDualSurrogateObj_apply, lagrangian_apply]
    dsimp only
    change ∑ i : Fin 1, dtwCW i * 0 + (10 / 9 : ℝ) * (dtwCP0 - ∑ i : Fin 1, |∫ h,
        optimalPolicyFormula (dtwCσ i) (h i) (dtwCα i) (dtwCW i) (10 / 9) (tStar1 i) ∂dtwCMuH|) +
      ∑ i : Fin 1, dtwCW i * (cvarRewardAux dtwCMuH (dtwCα i) (fun h ↦ instRate (dtwCσ i) (h i)
        (optimalPolicyFormula (dtwCσ i) (h i) (dtwCα i) (dtwCW i) (10 / 9) (tStar1 i)))
        (tStar1 i) - 0) = _
    simp_rw [hp0, ht0, instRate_zero_power, cvarRewardAux_apply]
    simp
  have hgMu1 : ∫ h, dualSubgradientMu dtwCσ dtwCα h tStar1 dtwCW dtwCP0 (10 / 9) ∂dtwCMuH =
      dtwCP0 := by
    rw [integral_dualSubgradientMu_eq dtwCMuH (fun h ↦ h) dtwCσ dtwCα tStar1 dtwCW dtwCP0
      (10 / 9) (integrable_optimalPolicyFormula dtwCMuH dtwCσ (fun _ ↦ dtw_counter_alpha0_mem.1)
        dtw_counter_w_nonneg (by norm_num) tStar1)]
    simp_rw [hp0]; simp
  have hsum_zero : ∑ i : Fin 1, (dtwCW i - dtwCW i) *
      ∫ h, dualSubgradientLambda dtwCσ dtwCα h tStar1 (fun _ ↦ 0) dtwCW (10 / 9) i ∂dtwCMuH =
      0 := by
    simp
  change dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
      (fun _ _ ↦ 0) dtwCW (10 / 9) +
    (∑ i : Fin 1, (dtwCW i - dtwCW i) *
      ∫ h, dualSubgradientLambda dtwCσ dtwCα h tStar1 (fun _ ↦ 0) dtwCW (10 / 9) i ∂dtwCMuH) +
    (1 - 10 / 9) *
      ∫ h, dualSubgradientMu dtwCσ dtwCα h tStar1 dtwCW dtwCP0 (10 / 9) ∂dtwCMuH ≤
    dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
      (fun _ _ ↦ 0) dtwCW 1 at hineq
  rw [hdtw1, hgMu1, hsum_zero] at hineq
  have hdtw2_neg := dtwDualSurrogateObj_lt_zero_lt_dualOptimalValue_example.1
  change dtwDualSurrogateObj dtwCMuH (fun x ↦ ∑ i, dtwCW i * x i) dtwCσ dtwCα dtwCP0
    (fun _ _ ↦ 0) dtwCW 1 < 0 at hdtw2_neg
  have hP0_pos : 0 < dtwCP0 := by dsimp only [dtwCP0]; norm_num
  linarith

/-- **Universal disproof of Eq. (33) (`\label{eqn:dual_subgradient}`, `main.tex:389-398`)
against `dualFunction`**: even on a compact convex rate set $\mathcal{X} = \{(0)\}$ with constant
concave utility, strict Slater feasibility, bounded primal value, exact risk-ergodic rate
optimality, and strictly positive multipliers $(\lambda_1, \mu_1), (\lambda_2, \mu_2) \succ 0$,
the expected slack vector evaluated at Theorem 2's `optimalVaR` is NOT in general a convex
subgradient of `dualFunction`. -/
theorem not_integral_dualSubgradient_subgradient_dualFunction :
    ¬ (∀ {n : ℕ} (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
      (X : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
      (xStar : (Fin n → ℝ) → (Fin n → ℝ)),
      Convex ℝ X → X.Nonempty → ConcaveOn ℝ X f0 →
      (∀ i, (μH.map (fun h : Fin n → ℝ ↦ h i)) (Set.Iio 0) = 0) →
      (∀ i, Continuous (cdf (μH.map (fun h : Fin n → ℝ ↦ h i)))) →
      (∀ i, StrictMonoOn (cdf (μH.map (fun h : Fin n → ℝ ↦ h i))) (Set.Ici 0)) →
      (∀ i, 0 < σ i) → (∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) →
      (∀ i, 0 < (μH.map (fun h : Fin n → ℝ ↦ h i)).quantile (α i)) →
      HasPrimalSlaterCVaR μH X σ α P0 →
      BddAbove {v : ℝ | ∃ x p, IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x} →
      (∀ lam : Fin n → ℝ, ∀ μ : ℝ, (lam, μ) ∈ dualDomain μH X f0 σ α P0 →
        IsOptimalRiskErgodicRate X f0 lam (xStar lam)) →
      ∀ {lam₁ lam₂ : Fin n → ℝ} {μ₁ μ₂ : ℝ},
        (lam₁, μ₁) ∈ dualDomain μH X f0 σ α P0 → 0 < μ₁ → (∀ i, 0 < lam₁ i) →
        (lam₂, μ₂) ∈ dualDomain μH X f0 σ α P0 → 0 < μ₂ → (∀ i, 0 < lam₂ i) →
        let tStar₁ : Fin n → ℝ := fun i ↦
          optimalVaR (μH.map (fun h : Fin n → ℝ ↦ h i)) (σ i) (α i) (lam₁ i) μ₁
        let gLam := fun i ↦ ∫ h, dualSubgradientLambda σ α h tStar₁ (xStar lam₁) lam₁ μ₁ i ∂μH
        let gMu := ∫ h, dualSubgradientMu σ α h tStar₁ lam₁ P0 μ₁ ∂μH
        dualFunction μH X f0 σ α P0 lam₁ μ₁ +
            (∑ i : Fin n, (lam₂ i - lam₁ i) * gLam i) + (μ₂ - μ₁) * gMu ≤
          dualFunction μH X f0 σ α P0 lam₂ μ₂) := by
  intro hall
  have : IsProbabilityMeasure dtwCMuR := isProbabilityMeasure_dtwCMuR
  have : IsProbabilityMeasure dtwCMuH := dtw_counter_prob_pi
  obtain ⟨hsupp, hcont, hstrict, hq⟩ := dtw_counter_rayleigh_pi_props
  let X : Set (Fin 1 → ℝ) := {0}
  let f0 : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
  let lam₂ : Fin 1 → ℝ := fun _ ↦ 1 / 10000
  let μ₂ : ℝ := 1 / 1000
  have hσ_ne : ∀ i : Fin 1, dtwCσ i ≠ 0 := fun _ ↦ by dsimp only [dtwCσ]; exact one_ne_zero
  have hσ_pos : ∀ i : Fin 1, 0 < dtwCσ i := fun _ ↦ by dsimp only [dtwCσ]; exact one_pos
  have hα_pos : ∀ i : Fin 1, 0 < dtwCα i := fun _ ↦ dtw_counter_alpha0_mem.1
  have hw_pos : ∀ i : Fin 1, 0 < dtwCW i := fun _ ↦ by
    dsimp only [dtwCW]; exact mul_pos (by norm_num) dtw_counter_alpha0_mem.1
  have hlam₂_pos : ∀ i : Fin 1, 0 < lam₂ i := fun _ ↦ by dsimp [lam₂]; norm_num
  have hμ₂_pos : 0 < μ₂ := by dsimp [μ₂]; norm_num
  have hα0_ge : (1 / 3 : ℝ) ≤ dtwCα0 := by
    have hexp_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have hexp_le : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hexp_ge]
    dsimp only [dtwCα0]; linarith
  have hα0_le : dtwCα0 ≤ 1 / 2 := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    dsimp only [dtwCα0]; linarith
  have hdom1 : (dtwCW, (1 : ℝ)) ∈ dualDomain dtwCMuH X f0 dtwCσ dtwCα dtwCP0 :=
    dtw_counter_dualDomain_mem (C := 0)
      (fun x hx ↦ by rw [Set.mem_singleton_iff] at hx; subst hx; simp [f0]) one_pos
  have hsl : HasPrimalSlaterCVaR dtwCMuH X dtwCσ dtwCα dtwCP0 := by
    have hpHat_int : Integrable (fun _ : Fin 1 → ℝ ↦ (1 / 2000 : ℝ)) dtwCMuH :=
      integrable_const _
    have hrHat_int : ∀ i : Fin 1,
        Integrable (fun h : Fin 1 → ℝ ↦ instRate (dtwCσ i) (h i) (1 / 2000 : ℝ)) dtwCMuH := by
      intro i
      have hsq_int : Integrable (fun h : Fin 1 → ℝ ↦ (h i) ^ 2) dtwCMuH := by
        have hmeas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
        have himg : Integrable (fun x : ℝ ↦ x ^ 2)
            (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i)) := by
          rw [map_eval_dtwCMuH]; exact ProbabilityTheory.integrable_pow_rayleighMeasure 1 2
        exact (integrable_map_measure hmeas.aestronglyMeasurable
          (measurable_pi_apply i).aemeasurable).mp himg
      have hmeas : Measurable (fun h : Fin 1 → ℝ ↦
          instRate (dtwCσ i) (h i) (1 / 2000 : ℝ)) := by
        simp_rw [instRate_apply]; fun_prop
      refine (hsq_int.const_mul (1 / 2000 : ℝ)).mono hmeas.aestronglyMeasurable
        (ae_of_all _ fun h ↦ ?_)
      have hnn : 0 ≤ instRate (dtwCσ i) (h i) (1 / 2000 : ℝ) :=
        instRate_nonneg _ _ (by norm_num)
      have hle : instRate (dtwCσ i) (h i) (1 / 2000 : ℝ) ≤ (1 / 2000 : ℝ) * (h i) ^ 2 := by
        rw [instRate_apply]
        have hpos : 0 < 1 + (1 / 2000 : ℝ) * (h i) ^ 2 / (dtwCσ i) ^ 2 := by
          dsimp [dtwCσ]; positivity
        have := Real.log_le_sub_one_of_pos hpos
        dsimp [dtwCσ] at this ⊢; linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
        abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
      exact hle
    set t0Hat : ℝ := Real.log (1 + (1 / 2000 : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2)
    have hsmall : 1 - Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) < dtwCα0 := by
      dsimp only [dtwCα0]
      have hlt : Real.exp (-1 / 2) < Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hcvar_pos :
        0 < cvarRewardAux dtwCMuR dtwCα0 (fun h ↦ instRate 1 h (1 / 2000 : ℝ)) t0Hat :=
      rayleigh_slater_cvarRewardAux_pos one_pos dtw_counter_alpha0_mem (by norm_num) hsmall
    have hrate_strict : ∀ i : Fin 1,
        (0 : Fin 1 → ℝ) i < -cvarCost dtwCMuH (dtwCα i)
          (fun h ↦ -instRate (dtwCσ i) (h i) (1 / 2000 : ℝ)) := by
      intro i
      rw [← cvarReward_eq_neg_cvarCost, Pi.zero_apply]
      have hmeas : Measurable (fun u : ℝ ↦ instRate 1 u (1 / 2000 : ℝ)) := by
        simp_rw [instRate_apply]; fun_prop
      have hcvar_joint :
          cvarRewardAux dtwCMuH (dtwCα i) (fun h ↦ instRate (dtwCσ i) (h i) (1 / 2000 : ℝ))
              t0Hat =
            cvarRewardAux dtwCMuR dtwCα0 (fun u ↦ instRate 1 u (1 / 2000 : ℝ)) t0Hat := by
        have hm : cvarRewardAux dtwCMuH (dtwCα i)
              (fun h ↦ instRate (dtwCσ i) (h i) (1 / 2000 : ℝ)) t0Hat =
            cvarRewardAux (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i)) (dtwCα i)
              (fun u ↦ instRate (dtwCσ i) u (1 / 2000 : ℝ)) t0Hat :=
          cvarRewardAux_coord_eq_map dtwCMuH i (dtwCα i) hmeas.aestronglyMeasurable t0Hat
        rw [hm, map_eval_dtwCMuH]; rfl
      refine lt_of_lt_of_le hcvar_pos ?_
      rw [← hcvar_joint]
      exact cvarRewardAux_le_cvarReward (hrHat_int i)
        ⟨dtw_counter_alpha0_mem.1, dtw_counter_alpha0_mem.2.le⟩ t0Hat
    have hpow_lt : (∑ i : Fin 1, |∫ _ : Fin 1 → ℝ, (1 / 2000 : ℝ) ∂dtwCMuH|) < dtwCP0 := by
      simp only [Fin.sum_univ_one, integral_const, probReal_univ, one_smul]
      dsimp [dtwCP0]; norm_num
    exact ⟨0, fun _ _ ↦ 1 / 2000, Set.mem_singleton _, fun _ _ ↦ by norm_num,
      fun _ ↦ hpHat_int, hrHat_int, hrate_strict, hpow_lt⟩
  have hbdd : BddAbove {v : ℝ | ∃ x p,
      IsPrimalFeasibleCVaR dtwCMuH X dtwCσ dtwCα dtwCP0 x p ∧ v = f0 x} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; simp [f0]⟩
  set R : ℝ := Real.log (1 + lam₂ 0 / (μ₂ * dtwCα0) * (2 : ℝ) ^ 2 / 1 ^ 2)
  have hR_le : R ≤ 6 / 5 := by
    have hpos : 0 < 1 + lam₂ 0 / (μ₂ * dtwCα0) * (2 : ℝ) ^ 2 / 1 ^ 2 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    have hdiv_le : lam₂ 0 / (μ₂ * dtwCα0) * (2 : ℝ) ^ 2 / 1 ^ 2 ≤ 6 / 5 := by
      have hm_ge : μ₂ * (1 / 3 : ℝ) ≤ μ₂ * dtwCα0 :=
        mul_le_mul_of_nonneg_left hα0_ge hμ₂_pos.le
      have hdiv1 : lam₂ 0 / (μ₂ * dtwCα0) ≤ lam₂ 0 / (μ₂ * (1 / 3 : ℝ)) :=
        div_le_div_of_nonneg_left (hlam₂_pos 0).le (by positivity) hm_ge
      have hdiv2 : lam₂ 0 / (μ₂ * (1 / 3 : ℝ)) * (2 : ℝ) ^ 2 / 1 ^ 2 = 6 / 5 := by
        dsimp [lam₂, μ₂]; norm_num
      linarith [mul_le_mul_of_nonneg_right hdiv1 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2 / 1 ^ 2)]
    dsimp [R]; linarith
  have hB_bound : ∀ ti : ℝ,
      lam₂ 0 * ti + ∫ h : Fin 1 → ℝ,
        sSup (policySubproblemObj (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti ''
          Set.Ici 0) ∂dtwCMuH ≤ 6 / 50000 := by
    intro ti
    let B : Set (Fin 1 → ℝ) := {h : Fin 1 → ℝ | 0 ≤ h 0 ∧ h 0 ≤ 2}
    have hB_meas : MeasurableSet B := measurableSet_Icc.preimage (measurable_pi_apply 0)
    have hB_real : (2 / 3 : ℝ) ≤ dtwCMuH.real B := by
      have hpre : B = (fun h : Fin 1 → ℝ ↦ h 0) ⁻¹' Set.Icc 0 2 := rfl
      rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc,
        map_eval_dtwCMuH]
      have hunion : Set.Iic (2 : ℝ) = Set.Icc 0 2 ∪ Set.Iio 0 := by
        ext u
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc, Set.mem_Iio]
        constructor <;> intro hu
        · by_cases h0 : 0 ≤ u
          · exact Or.inl ⟨h0, hu⟩
          · exact Or.inr (not_le.mp h0)
        · rcases hu with ⟨_, hu⟩ | hu
          · exact hu
          · linarith
      have hnull : dtwCMuR (Set.Iio 0) = 0 :=
        measure_mono_null Set.Iio_subset_Iic_self (ProbabilityTheory.rayleighMeasure_Iic_zero 1)
      have hmeas_eq : dtwCMuR (Set.Icc 0 2) = dtwCMuR (Set.Iic 2) := by
        refine le_antisymm (measure_mono Set.Icc_subset_Iic_self) ?_
        rw [hunion]
        exact (measure_union_le _ _).trans (by rw [hnull, add_zero])
      rw [hmeas_eq, ← measureReal_def, ← cdf_eq_real]
      dsimp only [dtwCMuR]
      rw [ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg (by norm_num)]
      have hexp2_ge : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      have hexp2_le : Real.exp (-2 ^ 2 / 2 : ℝ) ≤ 1 / 3 := by
        rw [show (-2 ^ 2 / 2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg]
        linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3) hexp2_ge]
      linarith
    have hint_lhs : Integrable (fun h : Fin 1 → ℝ ↦
        sSup (policySubproblemObj (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti ''
          Set.Ici 0)) dtwCMuH :=
      integrable_sSup_policySubproblemObj dtwCMuH hσ_ne hα_pos
        (fun i ↦ (hlam₂_pos i).le) hμ₂_pos.le (fun _ ↦ ti) 0
    have hind_int : Integrable (B.indicator fun _ ↦
        -(lam₂ 0 / dtwCα0 * max (ti - R) 0)) dtwCMuH :=
      (integrable_const _).indicator hB_meas
    have hpt : ∀ h : Fin 1 → ℝ,
        sSup (policySubproblemObj (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti '' Set.Ici 0) ≤
          B.indicator (fun _ ↦ -(lam₂ 0 / dtwCα0 * max (ti - R) 0)) h := by
      intro h
      rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all (hσ_ne 0) (hα_pos 0)
        (hlam₂_pos 0).le hμ₂_pos (h 0) ti, policySubproblemObj_apply]
      by_cases hmem : h ∈ B
      · rw [Set.indicator_of_mem hmem]
        have hsq : (h 0) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          have : 0 ≤ h 0 := hmem.1; have : h 0 ≤ 2 := hmem.2; nlinarith
        have hp_le := optimalPolicyFormula_le_div (σ := dtwCσ 0) (h := h 0)
          (hα_pos 0) (hlam₂_pos 0).le hμ₂_pos ti
        have hr_le : instRate (dtwCσ 0) (h 0)
            (optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti) ≤ R := by
          rw [instRate_apply]
          have harg_pos : 0 < 1 + optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti *
              (h 0) ^ 2 / (dtwCσ 0) ^ 2 := by
            have := optimalPolicyFormula_nonneg (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti
            positivity
          refine Real.log_le_log harg_pos ?_
          have h1 : optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti * (h 0) ^ 2 ≤
              lam₂ 0 / (μ₂ * dtwCα0) * (2 : ℝ) ^ 2 :=
            mul_le_mul hp_le hsq (sq_nonneg _) (by positivity)
          have hσ1 : dtwCσ 0 = 1 := rfl
          rw [hσ1, one_pow, div_one, div_one]
          exact add_le_add_right h1 1
        have hmax_ge : max (ti - R) 0 ≤ max (ti - instRate (dtwCσ 0) (h 0)
            (optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti)) 0 :=
          max_le_max (sub_le_sub_left hr_le ti) le_rfl
        have hmul1 : lam₂ 0 / dtwCα0 * max (ti - R) 0 ≤ lam₂ 0 / (dtwCα 0) * max (ti -
            instRate (dtwCσ 0) (h 0)
              (optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti)) 0 :=
          mul_le_mul_of_nonneg_left hmax_ge
            (div_nonneg (hlam₂_pos 0).le dtw_counter_alpha0_mem.1.le)
        have hmul2 : 0 ≤ μ₂ * optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti :=
          mul_nonneg hμ₂_pos.le (optimalPolicyFormula_nonneg _ _ _ _ _ _)
        exact (sub_le_sub (neg_le_neg hmul1) hmul2).trans_eq (sub_zero _)
      · rw [Set.indicator_of_notMem hmem]
        have h1 : 0 ≤ lam₂ 0 / dtwCα 0 * max (ti - instRate (dtwCσ 0) (h 0)
            (optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti)) 0 :=
          mul_nonneg (div_nonneg (hlam₂_pos 0).le (hα_pos 0).le) (le_max_right _ _)
        have h2 : 0 ≤ μ₂ * optimalPolicyFormula (dtwCσ 0) (h 0) (dtwCα 0) (lam₂ 0) μ₂ ti :=
          mul_nonneg hμ₂_pos.le (optimalPolicyFormula_nonneg _ _ _ _ _ _)
        exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr h1) h2)
    have hint_le := integral_mono hint_lhs hind_int hpt
    rw [integral_indicator_const _ hB_meas, smul_eq_mul] at hint_le
    have hq_le : dtwCMuH.real B * -(lam₂ 0 / dtwCα0 * max (ti - R) 0) ≤
        (2 / 3 : ℝ) * -(lam₂ 0 / dtwCα0 * max (ti - R) 0) := by
      have hneg : -(lam₂ 0 / dtwCα0 * max (ti - R) 0) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (div_nonneg (hlam₂_pos 0).le dtw_counter_alpha0_mem.1.le)
          (le_max_right _ _))
      linarith [mul_le_mul_of_nonpos_right hB_real hneg]
    have hfin : lam₂ 0 * ti + (2 / 3 : ℝ) * -(lam₂ 0 / dtwCα0 * max (ti - R) 0) ≤ lam₂ 0 * R := by
      rcases le_or_gt ti R with hti | hti
      · rw [max_eq_right (sub_nonpos.mpr hti)]; nlinarith [hlam₂_pos 0]
      · rw [max_eq_left (sub_nonneg.mpr hti.le)]
        have hq_div : (1 : ℝ) < (2 / 3 : ℝ) / dtwCα0 :=
          (one_lt_div dtw_counter_alpha0_mem.1).mpr (by linarith)
        have hmul_pos : 0 < lam₂ 0 * (ti - R) := mul_pos (hlam₂_pos 0) (sub_pos.mpr hti)
        have hid : lam₂ 0 * ti + (2 / 3 : ℝ) * -(lam₂ 0 / dtwCα0 * (ti - R)) =
            lam₂ 0 * R + lam₂ 0 * (ti - R) * (1 - (2 / 3 : ℝ) / dtwCα0) := by
          have : dtwCα0 ≠ 0 := dtw_counter_alpha0_mem.1.ne'; field_simp; ring
        rw [hid]; nlinarith
    have hR_mul : lam₂ 0 * R ≤ 6 / 50000 := by
      have : lam₂ 0 * (6 / 5 : ℝ) = 6 / 50000 := by dsimp [lam₂]; norm_num
      linarith [mul_le_mul_of_nonneg_left hR_le (hlam₂_pos 0).le]
    linarith
  have hlag2_bdd : ∀ v ∈ {v : ℝ | ∃ (x : Fin 1 → ℝ) (p : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (t : Fin 1 → ℝ), x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) dtwCMuH) ∧
      (∀ i, Integrable (fun h ↦ instRate (dtwCσ i) (h i) (p h i)) dtwCMuH) ∧
      v = lagrangian dtwCMuH f0 dtwCσ dtwCα dtwCP0 x p t lam₂ μ₂},
      v ≤ μ₂ * dtwCP0 + 6 / 50000 := by
    rintro _ ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    have hsep := lagrangian_le_separableDualObjective_of_nonneg dtwCMuH f0 hσ_ne hα_pos dtwCP0 x
      hp_nn hp_int hr_int t (fun i ↦ (hlam₂_pos i).le) hμ₂_pos.le
    simp_rw [separableDualObjective_apply, Fin.sum_univ_one] at hsep
    subst hx
    have hzero : f0 0 - lam₂ 0 * (0 : Fin 1 → ℝ) 0 = 0 := by simp [f0]
    rw [hzero, add_zero] at hsep
    exact hsep.trans (add_le_add_right (hB_bound (t 0)) (μ₂ * dtwCP0))
  have hdom2 : (lam₂, μ₂) ∈ dualDomain dtwCMuH X f0 dtwCσ dtwCα dtwCP0 :=
    ⟨fun i ↦ (hlam₂_pos i).le, hμ₂_pos.le, ⟨μ₂ * dtwCP0 + 6 / 50000, hlag2_bdd⟩⟩
  have hdual2_le : dualFunction dtwCMuH X f0 dtwCσ dtwCα dtwCP0 lam₂ μ₂ ≤
      μ₂ * dtwCP0 + 6 / 50000 := by
    rw [dualFunction_apply]
    exact csSup_le ⟨μ₂ * dtwCP0, 0, fun _ _ ↦ 0, fun _ ↦ 0, Set.mem_singleton _, fun _ _ ↦ le_rfl,
      fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp, by simp [lagrangian_apply, f0]⟩ hlag2_bdd
  have hdual1_ge : dtwCP0 ≤ dualFunction dtwCMuH X f0 dtwCσ dtwCα dtwCP0 dtwCW 1 := by
    rw [dualFunction_apply]
    exact le_csSup hdom1.2.2 ⟨0, fun _ _ ↦ 0, fun _ ↦ 0, Set.mem_singleton _, fun _ _ ↦ le_rfl,
      fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp, by simp [lagrangian_apply, f0]⟩
  have hxopt : ∀ lam : Fin 1 → ℝ, ∀ μ : ℝ,
      (lam, μ) ∈ dualDomain dtwCMuH X f0 dtwCσ dtwCα dtwCP0 →
      IsOptimalRiskErgodicRate X f0 lam (fun _ ↦ 0) := by
    intro lam _ _
    refine ⟨Set.mem_singleton _, fun x hx ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hx; subst hx; exact le_rfl
  have hineq := hall dtwCMuH X f0 dtwCσ dtwCα dtwCP0 (fun _ _ ↦ 0) (convex_singleton _)
    ⟨0, Set.mem_singleton _⟩ (concaveOn_const 0 (convex_singleton _)) hsupp hcont hstrict
    hσ_pos (fun _ ↦ dtw_counter_alpha0_mem) hq hsl hbdd hxopt hdom1 one_pos hw_pos
    hdom2 hμ₂_pos hlam₂_pos
  dsimp only at hineq
  set tStar1 : Fin 1 → ℝ := fun i ↦
    optimalVaR (dtwCMuH.map (fun h : Fin 1 → ℝ ↦ h i)) (dtwCσ i) (dtwCα i) (dtwCW i) 1
  have hσ0 : dtwCσ 0 = 1 := rfl
  have hα0 : dtwCα 0 = dtwCα0 := rfl
  have ht0_eq : tStar1 0 = optimalVaR dtwCMuR 1 dtwCα0 (dtwCW 0) 1 := by
    dsimp only [tStar1]; rw [map_eval_dtwCMuH, hσ0, hα0]
  have ht0_eq_log : tStar1 0 = Real.log (10 / 9) := by
    rw [ht0_eq]; dsimp only [dtwCMuR, dtwCW]
    rw [optimalVaR_rayleighMeasure_eq one_pos dtw_counter_alpha0_mem]
    have hlog1α : Real.log (1 - dtwCα0) = -1 / 2 := by
      have : 1 - dtwCα0 = Real.exp (-1 / 2) := by dsimp only [dtwCα0]; ring
      rw [this, Real.log_exp]
    have hval : -2 * (1 : ℝ) ^ 2 * ((10 / 9 * dtwCα0) / (1 * dtwCα0 * (1 : ℝ) ^ 2)) *
        Real.log (1 - dtwCα0) = 10 / 9 := by
      have : dtwCα0 ≠ 0 := dtw_counter_alpha0_mem.1.ne'; rw [hlog1α]; field_simp
    rw [hval]
    exact max_eq_left (Real.log_nonneg (by norm_num))
  have ht0_nonneg : 0 ≤ tStar1 0 := by rw [ht0_eq_log]; exact Real.log_nonneg (by norm_num)
  have ht0_le : tStar1 0 ≤ 1 / 9 := by
    rw [ht0_eq_log]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
    linarith
  have hgLam :
      ∫ h, dualSubgradientLambda dtwCσ dtwCα h tStar1 (fun _ ↦ 0) dtwCW 1 0 ∂dtwCMuH =
        cvarRewardAux dtwCMuR dtwCα0
          (fun u ↦ instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0)))
          (tStar1 0) := by
    rw [integral_dualSubgradientLambda_joint_eq dtwCMuH hσ_ne dtwCα tStar1 (fun _ ↦ 0) dtwCW 1 0,
      hσ0, hα0, sub_zero]
    have hmeas_r : Measurable
        (fun u : ℝ ↦ instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))) := by
      simp_rw [instRate_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
        quantileCapPower_apply]; fun_prop
    rw [cvarRewardAux_coord_eq_map dtwCMuH 0 dtwCα0 hmeas_r.aestronglyMeasurable (tStar1 0),
      map_eval_dtwCMuH]
  have hgMu :
      ∫ h, dualSubgradientMu dtwCσ dtwCα h tStar1 dtwCW dtwCP0 1 ∂dtwCMuH =
        dtwCP0 - ∫ u, optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0) ∂dtwCMuR := by
    rw [integral_dualSubgradientMu_eq dtwCMuH (fun h ↦ h) dtwCσ dtwCα tStar1 dtwCW dtwCP0 1
      (integrable_optimalPolicyFormula dtwCMuH dtwCσ (fun _ ↦ dtw_counter_alpha0_mem.1)
        dtw_counter_w_nonneg one_pos tStar1),
      Fin.sum_univ_one, hσ0, hα0]
    have hmeas_p :
        Measurable (fun u : ℝ ↦ optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0)) := by
      simp_rw [optimalPolicyFormula_apply, waterfillingPower_apply, quantileCapPower_apply]
      fun_prop
    rw [integral_coord_eq_integral_map dtwCMuH 0 hmeas_p.aestronglyMeasurable, map_eval_dtwCMuH]
  have hgLam_ge : (-1 / 3 : ℝ) ≤
      cvarRewardAux dtwCMuR dtwCα0
        (fun u ↦ instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0)))
        (tStar1 0) := by
    rw [cvarRewardAux_apply]
    have hmeas_max : Measurable (fun u : ℝ ↦ max (tStar1 0 -
        instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))) 0) := by
      simp_rw [instRate_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
        quantileCapPower_apply]; fun_prop
    have hint_max : Integrable (fun u : ℝ ↦ max (tStar1 0 -
        instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))) 0) dtwCMuR := by
      refine Integrable.of_mem_Icc 0 (tStar1 0) hmeas_max.aemeasurable (ae_of_all _ fun u ↦ ?_)
      have hr := instRate_nonneg 1 u (optimalPolicyFormula_nonneg 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))
      exact ⟨le_max_right _ _, max_le (by linarith) ht0_nonneg⟩
    have hint_le : ∫ u, max (tStar1 0 -
        instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))) 0 ∂dtwCMuR ≤
        tStar1 0 := by
      have hle := integral_mono hint_max (integrable_const (tStar1 0)) fun u ↦ by
        have hr :=
          instRate_nonneg 1 u (optimalPolicyFormula_nonneg 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))
        exact max_le (by linarith) ht0_nonneg
      simpa using hle
    have hinv_le : dtwCα0⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ dtw_counter_alpha0_mem.1 (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hI_nn : 0 ≤ ∫ u, max (tStar1 0 -
        instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))) 0 ∂dtwCMuR :=
      integral_nonneg fun _ ↦ le_max_right _ _
    have hmul_le : dtwCα0⁻¹ * ∫ u, max (tStar1 0 -
        instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0))) 0 ∂dtwCMuR ≤
        3 * (1 / 9 : ℝ) :=
      mul_le_mul hinv_le (hint_le.trans ht0_le) hI_nn (by norm_num)
    linarith
  have hp_le : ∫ u, optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0) ∂dtwCMuR ≤ 10 / 9 := by
    have hmeas_p :
        Measurable (fun u : ℝ ↦ optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0)) := by
      simp_rw [optimalPolicyFormula_apply, waterfillingPower_apply, quantileCapPower_apply]
      fun_prop
    have hint_p :
        Integrable (fun u ↦ optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0)) dtwCMuR := by
      refine Integrable.of_mem_Icc 0 (10 / 9) hmeas_p.aemeasurable (ae_of_all _ fun u ↦ ?_)
      refine ⟨optimalPolicyFormula_nonneg _ _ _ _ _ _, ?_⟩
      have h1 := optimalPolicyFormula_le_div dtw_counter_alpha0_mem.1 (dtw_counter_w_nonneg 0)
        one_pos (tStar1 0) (σ := 1) (h := u)
      have hdiv : dtwCW 0 / (1 * dtwCα0) = 10 / 9 := by
        dsimp only [dtwCW]; have : dtwCα0 ≠ 0 := dtw_counter_alpha0_mem.1.ne'; field_simp
      linarith
    have hle := integral_mono hint_p (integrable_const (10 / 9 : ℝ)) fun u ↦ by
      have h1 := optimalPolicyFormula_le_div dtw_counter_alpha0_mem.1 (dtw_counter_w_nonneg 0)
        one_pos (tStar1 0) (σ := 1) (h := u)
      have hdiv : dtwCW 0 / (1 * dtwCα0) = 10 / 9 := by
        dsimp only [dtwCW]; have : dtwCα0 ≠ 0 := dtw_counter_alpha0_mem.1.ne'; field_simp
      linarith
    simpa using hle
  rw [Fin.sum_univ_one, hgLam, hgMu] at hineq
  have hident :
      dtwCP0 + (lam₂ 0 - dtwCW 0) * cvarRewardAux dtwCMuR dtwCα0
          (fun u ↦ instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0)))
          (tStar1 0) +
        (μ₂ - 1) * (dtwCP0 - ∫ u, optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0) ∂dtwCMuR) =
      μ₂ * dtwCP0 -
        dtwCW 0 * coupledVarSubproblemObj dtwCMuR 1 dtwCα0 (dtwCW 0) 1 (tStar1 0) +
        lam₂ 0 * cvarRewardAux dtwCMuR dtwCα0
          (fun u ↦ instRate 1 u (optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0)))
          (tStar1 0) -
        μ₂ * ∫ u, optimalPolicyFormula 1 u dtwCα0 (dtwCW 0) 1 (tStar1 0) ∂dtwCMuR := by
    rw [coupledVarSubproblemObj_apply, cvarRewardAux_apply]
    have hw0_ne : dtwCW 0 ≠ 0 := (hw_pos 0).ne'
    field_simp; ring
  have hbound := rayleigh_single_coupled_upper_bound
  change dtwCW 0 * coupledVarSubproblemObj dtwCMuR 1 dtwCα0 (dtwCW 0) 1
      (optimalVaR dtwCMuR 1 dtwCα0 (dtwCW 0) 1) < -5 / 1000 at hbound
  rw [← ht0_eq] at hbound
  have hlam2_val : lam₂ 0 = 1 / 10000 := rfl
  have hμ2_val : μ₂ = 1 / 1000 := rfl
  rw [hlam2_val] at hident hineq
  rw [hμ2_val] at hident hineq hdual2_le
  linarith

end Papers.arxiv_2312_01251
