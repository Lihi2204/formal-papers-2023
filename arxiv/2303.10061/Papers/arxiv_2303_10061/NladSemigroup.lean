module

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import Papers.arxiv_2303_10061.NladDiffusionEquation
public import Papers.arxiv_2303_10061.NladOperators
public import Papers.arxiv_2303_10061.SchrodingerTwoSlit
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Three-Level NLAD Semigroup, Well-Posedness, and Numerical Benchmarks

This module formalizes Theorem 3.1 (`\label{Eq3.8}`–`\label{Eq3.10}`) and the Section 4 benchmark
parameters and space-time dilated densities from Glenn Webb, *"The nonlocal advection diffusion
equation and the two-slit experiment in quantum mechanics"* (`arXiv:2303.10061v1`):

1. **Three-level NLAD advection operator and exponential factorization**:
   $$B_{\mathrm{nlad}} = B_0 + B_1 + B_2, \qquad
     \exp(t B_{\mathrm{nlad}}) = \exp(t B_0)\exp(t B_1)\exp(t B_2).$$
2. **Theorem 3.1 (NLAD Semigroup, Uniqueness, Positivity, and Probability Conservation)**:
   $$T(t)\omega_0 = T_\alpha(t)\exp(t B_0)\exp(t B_1)\exp(t B_2)\omega_0, \quad t \ge 0,$$
   is a strongly continuous semigroup on $X = L^1(-\infty, \infty)$ with infinitesimal generator
   $A_\alpha + B_0 + B_1 + B_2$, furnishing the unique mild (generalized) solution of the abstract
   Cauchy problem and preserving almost-everywhere nonnegativity and total integral
   $\int_{-\infty}^\infty (T(t)\omega_0)(x)\,dx = 1$.
3. **Section 4 Phase 1 / Phase 2 simulations and benchmark parameters**:
   - Concrete parameters $\alpha = 1 / \pi^3$, $s = 1$, $b = 1/10$, $\beta_0 = 1 / (8 b^2)$,
     $\beta_1 = \pi / (2 b \cdot 15^2)$, $\beta_2 = \pi / (2 b \cdot 25^2)$, and the symmetric
     two-slit rectangular initial probability density `nladTwoSlitInitialL1 s b` built directly
     from `twoSlitStepDensity s b` (matching `freeSchrodingerDensity1D (twoSlitStepWave s b) · 0`).
   - Phase 1 times $t \in \{0.1/\pi, 0.25/\pi, 0.5/\pi, 1/\pi\}$ and Phase 2 space-time dilated
     densities $\hat{\omega}(x, t_c) = \frac{1}{c}\omega(x/c, t_c)$ at $t_c = c / \pi$
     ($c \in \{2, 3, 4, 6\}$).

## Main declarations

* `Papers.«arxiv-2303.10061».nladAdvectionOp`,
  `Papers.«arxiv-2303.10061».exp_smul_nladAdvectionOp`: three-level bounded advection operator and
  its exponential factorization.
* `Papers.«arxiv-2303.10061».nladSemigroup`,
  `Papers.«arxiv-2303.10061».nladSemigroup_apply_eq_comp_exp`,
  `Papers.«arxiv-2303.10061».nladSemigroup_generator`,
  `Papers.«arxiv-2303.10061».mem_domain_nladSemigroup`,
  `Papers.«arxiv-2303.10061».generator_nladSemigroup_ae_eq`,
  `Papers.«arxiv-2303.10061».generator_nladSemigroup_ae_eq_integral_advection`,
  `Papers.«arxiv-2303.10061».nladSemigroup_mem_domain_of_pos`,
  `Papers.«arxiv-2303.10061».hasDerivAt_nladSemigroup_of_pos`,
  `Papers.«arxiv-2303.10061».isMildSolution_nladSemigroup`,
  `Papers.«arxiv-2303.10061».eq_nladSemigroup_of_isMildSolution`,
  `Papers.«arxiv-2303.10061».integral_nladSemigroup`,
  `Papers.«arxiv-2303.10061».ae_nonneg_nladSemigroup`,
  `Papers.«arxiv-2303.10061».nladSemigroup_nonneg_and_integral_eq_one`,
  `Papers.«arxiv-2303.10061».nladSemigroup_theorem_3_1`: Theorem 3.1 and PDE generator link.
* `Papers.«arxiv-2303.10061».nladDilatedDensity`,
  `Papers.«arxiv-2303.10061».integral_nladDilatedDensity`,
  `Papers.«arxiv-2303.10061».ae_nonneg_nladDilatedDensity`: Phase 2 space-time dilated densities.
* `Papers.«arxiv-2303.10061».nladBenchmarkAlpha`, `Papers.«arxiv-2303.10061».nladBenchmarkS`,
  `Papers.«arxiv-2303.10061».nladBenchmarkB`, `Papers.«arxiv-2303.10061».nladBenchmarkBeta0`,
  `Papers.«arxiv-2303.10061».nladBenchmarkBeta1`, `Papers.«arxiv-2303.10061».nladBenchmarkBeta2`,
  `Papers.«arxiv-2303.10061».nladTwoSlitInitialL1`,
  `Papers.«arxiv-2303.10061».coeFn_nladTwoSlitInitialL1_eq_freeSchrodingerDensity1D_zero`,
  `Papers.«arxiv-2303.10061».integral_nladDiffusionKernelUnnormalized_twoSlit_ne_one`,
  `Papers.«arxiv-2303.10061».nladBenchmark_phase1_wellPosed`,
  `Papers.«arxiv-2303.10061».nladBenchmark_phase2_wellPosed`: Section 4 benchmark parameters and
  joint Phase 1 / Phase 2 probability-preserving instantiations.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 3.1, `\label{Eq3.5}`, `\label{Eq3.7}`:
    `integral_nladDiffusionKernelUnnormalized_twoSlit_ne_one`.
  - Section 3.1, Theorem 3.1 (`\label{Eq3.4}`, `\label{Eq3.8}`, `\label{Eq3.9}`, `\label{Eq3.10}`):
    `nladAdvectionOp`, `exp_smul_nladAdvectionOp`, `nladSemigroup`,
    `nladSemigroup_apply_eq_comp_exp`, `nladSemigroup_generator`,
    `mem_domain_nladSemigroup`, `generator_nladSemigroup_ae_eq`,
    `generator_nladSemigroup_ae_eq_integral_advection`, `nladSemigroup_mem_domain_of_pos`,
    `hasDerivAt_nladSemigroup_of_pos`, `isMildSolution_nladSemigroup`,
    `eq_nladSemigroup_of_isMildSolution`, `integral_nladSemigroup`, `ae_nonneg_nladSemigroup`,
    `nladSemigroup_nonneg_and_integral_eq_one`, `nladSemigroup_theorem_3_1`.
  - Section 4 (`\label{s:numerical}`, `\label{Fig4}`–`\label{Fig11}`):
    `nladDilatedDensity`, `integrable_nladDilatedDensity`, `integral_nladDilatedDensity`,
    `ae_nonneg_nladDilatedDensity`, `nladBenchmarkAlpha`, `nladBenchmarkS`, `nladBenchmarkB`,
    `nladBenchmarkBeta0`, `nladBenchmarkBeta1`, `nladBenchmarkBeta2`,
    `memLp_twoSlitStepDensity`, `nladTwoSlitInitialL1`, `coeFn_nladTwoSlitInitialL1`,
    `coeFn_nladTwoSlitInitialL1_eq_freeSchrodingerDensity1D_zero`,
    `nladBenchmark_nonneg_and_integral_eq_one`, `nladBenchmark_phase1_wellPosed`,
    `nladBenchmark_phase2_wellPosed`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2303_10061

/-! ### 1. Three-Level NLAD Bounded Advection Operator and Semigroup (Theorem 3.1) -/

/-- The three-level NLAD bounded advection-difference operator `B_0 + B_1 + B_2` on `L¹(ℝ)`. -/
def nladAdvectionOp (s b β₀ β₁ β₂ : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladDiffOp0 β₀ s + nladDiffOp1 β₁ s b + nladDiffOp2 β₂ s b

/-- Unfolding of `nladAdvectionOp`. -/
theorem nladAdvectionOp_def (s b β₀ β₁ β₂ : ℝ) :
    nladAdvectionOp s b β₀ β₁ β₂ =
      nladDiffOp0 β₀ s + nladDiffOp1 β₁ s b + nladDiffOp2 β₂ s b := by
  rw [nladAdvectionOp]

/-- Pointwise evaluation of `nladAdvectionOp`. -/
@[simp, grind =]
theorem nladAdvectionOp_apply (s b β₀ β₁ β₂ : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladAdvectionOp s b β₀ β₁ β₂ f =
      nladDiffOp β₀ s f + nladDiffOp β₁ (3 * s / (2 * b)) f +
        nladDiffOp β₂ (5 * s / (2 * b)) f := by
  rw [nladAdvectionOp, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply,
    nladDiffOp0_apply, nladDiffOp1_apply, nladDiffOp2_apply]

/-- The diffusion semigroup `nladDiffusionSemigroup α` commutes with `nladAdvectionOp`. -/
theorem nladDiffusionSemigroup_commutesWith_nladAdvectionOp (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ) :
    (nladDiffusionSemigroup α).toStronglyContinuousSemigroup.CommutesWith
      (nladAdvectionOp s b β₀ β₁ β₂) := by
  rw [StronglyContinuousSemigroup.commutesWith_iff]
  intro t
  have h0 := (StronglyContinuousSemigroup.commutesWith_iff _ _).mp
    (nladDiffusionSemigroup_commutesWith_nladDiffOp α β₀ s) t
  have h1 := (StronglyContinuousSemigroup.commutesWith_iff _ _).mp
    (nladDiffusionSemigroup_commutesWith_nladDiffOp α β₁ (3 * s / (2 * b))) t
  have h2 := (StronglyContinuousSemigroup.commutesWith_iff _ _).mp
    (nladDiffusionSemigroup_commutesWith_nladDiffOp α β₂ (5 * s / (2 * b))) t
  ext f : 1
  have h0f := DFunLike.congr_fun h0 f
  have h1f := DFunLike.congr_fun h1 f
  have h2f := DFunLike.congr_fun h2 f
  simp only [ContinuousLinearMap.comp_apply] at h0f h1f h2f ⊢
  rw [nladAdvectionOp_apply, nladAdvectionOp_apply, map_add, map_add, h0f, h1f, h2f]

/-- Exponential factorization of the three-level NLAD advection operator:
`exp (t • (B_0 + B_1 + B_2)) = exp (t • B_0) ∘L exp (t • B_1) ∘L exp (t • B_2)`. -/
theorem exp_smul_nladAdvectionOp (t s b β₀ β₁ β₂ : ℝ) :
    NormedSpace.exp (t • nladAdvectionOp s b β₀ β₁ β₂) =
      NormedSpace.exp (t • nladDiffOp β₀ s) ∘L
        (NormedSpace.exp (t • nladDiffOp β₁ (3 * s / (2 * b))) ∘L
          NormedSpace.exp (t • nladDiffOp β₂ (5 * s / (2 * b)))) := by
  let +nondep : NormedAlgebra ℚ (Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ)) :=
    .restrictScalars ℚ ℝ _
  have h01 : Commute (t • nladDiffOp β₀ s) (t • nladDiffOp β₁ (3 * s / (2 * b))) :=
    ((commute_nladDiffOp β₀ s β₁ (3 * s / (2 * b))).smul_left t).smul_right t
  have h02 : Commute (t • nladDiffOp β₀ s) (t • nladDiffOp β₂ (5 * s / (2 * b))) :=
    ((commute_nladDiffOp β₀ s β₂ (5 * s / (2 * b))).smul_left t).smul_right t
  have h12 : Commute (t • nladDiffOp β₁ (3 * s / (2 * b)))
      (t • nladDiffOp β₂ (5 * s / (2 * b))) :=
    ((commute_nladDiffOp β₁ (3 * s / (2 * b)) β₂ (5 * s / (2 * b))).smul_left t).smul_right t
  rw [nladAdvectionOp_def, nladDiffOp0_def, nladDiffOp1_def, nladDiffOp2_def,
    smul_add, smul_add, NormedSpace.exp_add_of_commute (h02.add_left h12),
    NormedSpace.exp_add_of_commute h01, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- The strongly continuous NLAD semigroup `T(t)` on `L¹(ℝ)`, constructed as the commuting
bounded perturbation of `nladDiffusionSemigroup α` by `nladAdvectionOp s b β₀ β₁ β₂`. -/
def nladSemigroup (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ) :
    StronglyContinuousSemigroup (Lp ℝ 1 (volume : Measure ℝ)) :=
  (nladDiffusionSemigroup α).toStronglyContinuousSemigroup.commPerturb
    (nladAdvectionOp s b β₀ β₁ β₂)
    (nladDiffusionSemigroup_commutesWith_nladAdvectionOp α s b β₀ β₁ β₂)

/-- Unfolding of `nladSemigroup`. -/
theorem nladSemigroup_def (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ) :
    nladSemigroup α s b β₀ β₁ β₂ =
      (nladDiffusionSemigroup α).toStronglyContinuousSemigroup.commPerturb
        (nladAdvectionOp s b β₀ β₁ β₂)
        (nladDiffusionSemigroup_commutesWith_nladAdvectionOp α s b β₀ β₁ β₂) := by
  rw [nladSemigroup]

/-- Operator of `nladSemigroup` at nonnegative time `t`. -/
@[simp, grind =]
theorem nladSemigroup_apply (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ) (t : ℝ≥0) :
    nladSemigroup α s b β₀ β₁ β₂ t =
      nladDiffusionSemigroup α t ∘L
        NormedSpace.exp ((t : ℝ) • nladAdvectionOp s b β₀ β₁ β₂) := by
  rw [nladSemigroup, StronglyContinuousSemigroup.commPerturb_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    StronglyContinuousSemigroup.ofBounded_apply]

/-- Product factorization of the NLAD semigroup orbit:
`T(t) ω₀ = T_α(t) (exp (t • B_0) (exp (t • B_1) (exp (t • B_2) ω₀)))`. -/
theorem nladSemigroup_apply_eq_comp_exp (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ)
    (t : ℝ≥0) (ω₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    nladSemigroup α s b β₀ β₁ β₂ t ω₀ =
      nladDiffusionSemigroup α t
        (NormedSpace.exp ((t : ℝ) • nladDiffOp β₀ s)
          (NormedSpace.exp ((t : ℝ) • nladDiffOp β₁ (3 * s / (2 * b)))
            (NormedSpace.exp ((t : ℝ) • nladDiffOp β₂ (5 * s / (2 * b))) ω₀))) := by
  rw [nladSemigroup_apply, exp_smul_nladAdvectionOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- Infinitesimal generator of `nladSemigroup α s b β₀ β₁ β₂` on `L¹(ℝ)`. -/
@[simp]
theorem nladSemigroup_generator (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ) :
    (nladSemigroup α s b β₀ β₁ β₂).generator =
      (nladAdvectionOp s b β₀ β₁ β₂).toLinearMap +ᵥ
        (nladDiffusionSemigroup α).toStronglyContinuousSemigroup.generator := by
  rw [nladSemigroup_def, StronglyContinuousSemigroup.commPerturb_generator]

/-- For every initial density `ω₀ ∈ L¹(ℝ)`, the NLAD semigroup orbit
`t ↦ (nladSemigroup α s b β₀ β₁ β₂).realOperator t ω₀` is a mild (generalized) solution of the
abstract Cauchy problem for `(nladSemigroup α s b β₀ β₁ β₂).generator` on `[0, ∞)`. -/
theorem isMildSolution_nladSemigroup (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ)
    (ω₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    IsMildSolution (nladSemigroup α s b β₀ β₁ β₂).generator ω₀
      (fun t : ℝ ↦ (nladSemigroup α s b β₀ β₁ β₂).realOperator t ω₀) :=
  (nladSemigroup α s b β₀ β₁ β₂).isMildSolution_realOperator ω₀

/-- Uniqueness of the generalized (mild) solution of the NLAD Cauchy problem: any mild solution
`u` with initial data `ω₀ ∈ L¹(ℝ)` agrees with `nladSemigroup α s b β₀ β₁ β₂` at every time
`t ≥ 0`. -/
theorem eq_nladSemigroup_of_isMildSolution (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ)
    {ω₀ : Lp ℝ 1 (volume : Measure ℝ)} {u : ℝ → Lp ℝ 1 (volume : Measure ℝ)}
    (hu : IsMildSolution (nladSemigroup α s b β₀ β₁ β₂).generator ω₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = nladSemigroup α s b β₀ β₁ β₂ t.toNNReal ω₀ := by
  rw [hu.eq_realOperator ht, StronglyContinuousSemigroup.realOperator_def]

/-- Mass conservation for the NLAD semigroup `nladSemigroup` at all times `t ≥ 0`. -/
theorem integral_nladSemigroup (α : ℝ≥0) (s b β₀ β₁ β₂ : ℝ)
    (t : ℝ≥0) (ω₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x : ℝ, (nladSemigroup α s b β₀ β₁ β₂ t ω₀) x = ∫ x : ℝ, ω₀ x := by
  rw [nladSemigroup_apply_eq_comp_exp, integral_nladDiffusionSemigroup,
    integral_exp_smul_nladDiffOp, integral_exp_smul_nladDiffOp, integral_exp_smul_nladDiffOp]

/-- Positivity preservation for the NLAD semigroup `nladSemigroup` when `0 ≤ β₀`, `0 ≤ β₁`, and
`0 ≤ β₂`. -/
theorem ae_nonneg_nladSemigroup (α : ℝ≥0) (s b : ℝ) {β₀ β₁ β₂ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (t : ℝ≥0)
    {ω₀ : Lp ℝ 1 (volume : Measure ℝ)} (hω₀ : 0 ≤ᵐ[volume] ω₀) :
    0 ≤ᵐ[volume] nladSemigroup α s b β₀ β₁ β₂ t ω₀ := by
  rw [nladSemigroup_apply_eq_comp_exp]
  exact ae_nonneg_nladDiffusionSemigroup α t
    (ae_nonneg_exp_smul_nladDiffOp t.coe_nonneg hβ₀ s
      (ae_nonneg_exp_smul_nladDiffOp t.coe_nonneg hβ₁ (3 * s / (2 * b))
        (ae_nonneg_exp_smul_nladDiffOp t.coe_nonneg hβ₂ (5 * s / (2 * b)) hω₀)))

/-- Positivity and probability conservation for the three-level NLAD semigroup: if
`0 ≤ β₀`, `0 ≤ β₁`, `0 ≤ β₂`, and `ω₀ ∈ L¹(ℝ)` is an almost everywhere nonnegative probability
density (`0 ≤ᵐ[volume] ω₀` and `∫ x : ℝ, ω₀ x = 1`), then at every time `t : ℝ≥0`,
`nladSemigroup α s b β₀ β₁ β₂ t ω₀` is almost everywhere nonnegative and has unit total
integral. -/
theorem nladSemigroup_nonneg_and_integral_eq_one
    (α : ℝ≥0) (s b : ℝ) {β₀ β₁ β₂ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    {ω₀ : Lp ℝ 1 (volume : Measure ℝ)}
    (hω₀_nonneg : 0 ≤ᵐ[volume] ω₀)
    (hω₀_int : ∫ x : ℝ, ω₀ x = 1) (t : ℝ≥0) :
    (0 ≤ᵐ[volume] nladSemigroup α s b β₀ β₁ β₂ t ω₀) ∧
      (∫ x : ℝ, (nladSemigroup α s b β₀ β₁ β₂ t ω₀) x = 1) :=
  ⟨ae_nonneg_nladSemigroup α s b hβ₀ hβ₁ hβ₂ t hω₀_nonneg,
    (integral_nladSemigroup α s b β₀ β₁ β₂ t ω₀).trans hω₀_int⟩

/-- Every `C²` compactly supported function `φ : ℝ → ℝ` lies in the generator domain of
`nladSemigroup α s b β₀ β₁ β₂` for `0 < α`. -/
theorem mem_domain_nladSemigroup {α : ℝ≥0} (hα : 0 < α) (s b β₀ β₁ β₂ : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : f =ᵐ[volume] φ) :
    f ∈ (nladSemigroup α s b β₀ β₁ β₂).domain := by
  rw [nladSemigroup_def, StronglyContinuousSemigroup.mem_commPerturb_domain_iff]
  exact mem_domain_nladDiffusionSemigroup hα hφ hc hf

private theorem coeFn_nladDiffOp_of_ae_eq (β h : ℝ) {φ : ℝ → ℝ}
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : f =ᵐ[volume] φ) :
    nladDiffOp β h f =ᵐ[volume] fun x : ℝ ↦ β * (φ (x + h) - 2 * φ x + φ (x - h)) := by
  have hadd : (fun x : ℝ ↦ f (x + h)) =ᵐ[volume] fun x : ℝ ↦ φ (x + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hf
  have hsub : (fun x : ℝ ↦ f (x - h)) =ᵐ[volume] fun x : ℝ ↦ φ (x - h) :=
    (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [coeFn_nladDiffOp β h f, hf, hadd, hsub] with x hdiff h0 h1 h2
  rw [hdiff, h0, h1, h2]

/-- On any `C²` compactly supported function `φ : ℝ → ℝ` with `L¹` representative `f`, the
generator of `nladSemigroup α s b β₀ β₁ β₂` agrees almost everywhere with the explicit
diffusion-plus-three-level-second-difference operator. -/
theorem generator_nladSemigroup_ae_eq {α : ℝ≥0} (hα : 0 < α) (s b β₀ β₁ β₂ : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : f =ᵐ[volume] φ) :
    (nladSemigroup α s b β₀ β₁ β₂).generator
        ⟨f, by
          rw [StronglyContinuousSemigroup.generator_domain]
          exact mem_domain_nladSemigroup hα s b β₀ β₁ β₂ hφ hc hf⟩ =ᵐ[volume]
      fun x : ℝ ↦ (α : ℝ) * deriv (deriv φ) x +
        β₀ * (φ (x + s) - 2 * φ x + φ (x - s)) +
        β₁ * (φ (x + 3 * s / (2 * b)) - 2 * φ x + φ (x - 3 * s / (2 * b))) +
        β₂ * (φ (x + 5 * s / (2 * b)) - 2 * φ x + φ (x - 5 * s / (2 * b))) := by
  have hdom : f ∈ (nladDiffusionSemigroup α).toStronglyContinuousSemigroup.domain :=
    mem_domain_nladDiffusionSemigroup hα hφ hc hf
  have hcont_d2 : Continuous (deriv (deriv φ)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      hφ.continuous_iteratedDeriv 2 le_rfl
  have hcont2 : Continuous (fun x : ℝ ↦ (α : ℝ) * deriv (deriv φ) x) :=
    continuous_const.mul hcont_d2
  have hc2 : HasCompactSupport (fun x : ℝ ↦ (α : ℝ) * deriv (deriv φ) x) :=
    (hc.deriv.deriv).mul_left
  have hg_mem : MemLp (fun x : ℝ ↦ (α : ℝ) * deriv (deriv φ) x) 1 volume :=
    hcont2.memLp_of_hasCompactSupport hc2
  set g : Lp ℝ 1 (volume : Measure ℝ) := hg_mem.toLp _
  have hg_ae : g =ᵐ[volume] fun x : ℝ ↦ (α : ℝ) * deriv (deriv φ) x := hg_mem.coeFn_toLp
  have hgen_diff :
      (nladDiffusionSemigroup α).toStronglyContinuousSemigroup.generator
        ⟨f, by rw [StronglyContinuousSemigroup.generator_domain]; exact hdom⟩ = g :=
    generator_nladDiffusionSemigroup hα hφ hc hf hg_ae
  have hgen_nlad :
      (nladSemigroup α s b β₀ β₁ β₂).generator
        ⟨f, by
          rw [StronglyContinuousSemigroup.generator_domain]
          exact mem_domain_nladSemigroup hα s b β₀ β₁ β₂ hφ hc hf⟩ =
        g + nladAdvectionOp s b β₀ β₁ β₂ f := by
    rw [(LinearPMap.ext_iff.mp (nladSemigroup_generator α s b β₀ β₁ β₂)).2 (x := f)
      (hg := by
        rw [LinearPMap.vadd_domain, StronglyContinuousSemigroup.generator_domain]
        exact hdom),
      LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe, hgen_diff, add_comm]
  rw [hgen_nlad, nladAdvectionOp_apply]
  filter_upwards [Lp.coeFn_add g
      (nladDiffOp β₀ s f + nladDiffOp β₁ (3 * s / (2 * b)) f +
        nladDiffOp β₂ (5 * s / (2 * b)) f),
    Lp.coeFn_add (nladDiffOp β₀ s f + nladDiffOp β₁ (3 * s / (2 * b)) f)
      (nladDiffOp β₂ (5 * s / (2 * b)) f),
    Lp.coeFn_add (nladDiffOp β₀ s f) (nladDiffOp β₁ (3 * s / (2 * b)) f),
    hg_ae,
    coeFn_nladDiffOp_of_ae_eq β₀ s hf,
    coeFn_nladDiffOp_of_ae_eq β₁ (3 * s / (2 * b)) hf,
    coeFn_nladDiffOp_of_ae_eq β₂ (5 * s / (2 * b)) hf] with
    x hadd1 hadd2 hadd3 hgx hd0 hd1 hd2
  rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hadd3, Pi.add_apply, hgx, hd0, hd1, hd2]
  ring

/-- On any `C²` compactly supported function `φ : ℝ → ℝ` with `L¹` representative `f`, for
`0 < α`, `0 < s`, and `0 < b`, the generator of `nladSemigroup α s b β₀ β₁ β₂` agrees almost
everywhere with the diffusion plus three-level nonlocal advection integral derivative operator. -/
theorem generator_nladSemigroup_ae_eq_integral_advection {α : ℝ≥0} (hα : 0 < α)
    {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (β₀ β₁ β₂ : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : f =ᵐ[volume] φ) :
    (nladSemigroup α s b β₀ β₁ β₂).generator
        ⟨f, by
          rw [StronglyContinuousSemigroup.generator_domain]
          exact mem_domain_nladSemigroup hα s b β₀ β₁ β₂ hφ hc hf⟩ =ᵐ[volume]
      fun x : ℝ ↦ (α : ℝ) * deriv (deriv φ) x +
        deriv (fun z : ℝ ↦ nonlocalAdvectionIntegral β₀ s φ z +
          nonlocalAdvectionIntegral β₁ (3 * s / (2 * b)) φ z +
          nonlocalAdvectionIntegral β₂ (5 * s / (2 * b)) φ z) x := by
  refine (generator_nladSemigroup_ae_eq hα s b β₀ β₁ β₂ hφ hc hf).trans
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [(hasDerivAt_nonlocalAdvectionIntegral_threeLevel hφ.continuous β₀ β₁ β₂ hs hb x).deriv]
  ring

/-- For `0 < α`, `0 < t`, and every `ω₀ ∈ L¹(ℝ)`, the NLAD semigroup state at time `t` belongs to
the generator domain of `nladSemigroup α s b β₀ β₁ β₂`. -/
theorem nladSemigroup_mem_domain_of_pos {α : ℝ≥0} (hα : 0 < α) (s b β₀ β₁ β₂ : ℝ)
    {t : ℝ} (ht : 0 < t) (ω₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    (nladSemigroup α s b β₀ β₁ β₂).realOperator t ω₀ ∈
      (nladSemigroup α s b β₀ β₁ β₂).domain := by
  rw [nladSemigroup_def, StronglyContinuousSemigroup.mem_commPerturb_domain_iff,
    StronglyContinuousSemigroup.commPerturb_realOperator_of_nonneg _ _ _ ht.le,
    ContinuousLinearMap.comp_apply]
  exact nladDiffusionSemigroup_mem_domain_of_pos hα ht
    (NormedSpace.exp (t • nladAdvectionOp s b β₀ β₁ β₂) ω₀)

/-- For `0 < α`, `0 < t`, and every `ω₀ ∈ L¹(ℝ)`, the NLAD semigroup orbit `r ↦ T(r) ω₀` is
strongly differentiable in `L¹(ℝ)` at `t` with derivative equal to the NLAD generator applied to
`T(t) ω₀`. -/
theorem hasDerivAt_nladSemigroup_of_pos {α : ℝ≥0} (hα : 0 < α) (s b β₀ β₁ β₂ : ℝ)
    {t : ℝ} (ht : 0 < t) (ω₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    HasDerivAt
      (fun r : ℝ ↦ (nladSemigroup α s b β₀ β₁ β₂).realOperator r ω₀)
      ((nladSemigroup α s b β₀ β₁ β₂).generator
        ⟨(nladSemigroup α s b β₀ β₁ β₂).realOperator t ω₀, by
          rw [StronglyContinuousSemigroup.generator_domain]
          exact nladSemigroup_mem_domain_of_pos hα s b β₀ β₁ β₂ ht ω₀⟩) t := by
  set S := nladSemigroup α s b β₀ β₁ β₂
  have ht2 : 0 < t / 2 := half_pos ht
  have hx₀ : S.realOperator (t / 2) ω₀ ∈ S.domain :=
    nladSemigroup_mem_domain_of_pos hα s b β₀ β₁ β₂ ht2 ω₀
  have hwithin := S.realOperator_hasDerivWithinAt_Ici ⟨S.realOperator (t / 2) ω₀, hx₀⟩ ht2.le
  have hderiv_half : HasDerivAt
      (fun v : ℝ ↦ S.realOperator v (S.realOperator (t / 2) ω₀))
      (S.generator ⟨S.realOperator (t / 2) (S.realOperator (t / 2) ω₀), by
        rw [S.generator_domain]
        exact S.realOperator_mem_domain hx₀⟩) (t / 2) :=
    hwithin.hasDerivAt (Ici_mem_nhds ht2)
  have hcomp : HasDerivAt
      (fun r : ℝ ↦ S.realOperator (r - t / 2) (S.realOperator (t / 2) ω₀))
      (S.generator ⟨S.realOperator (t / 2) (S.realOperator (t / 2) ω₀), by
        rw [S.generator_domain]
        exact S.realOperator_mem_domain hx₀⟩) t := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - t / 2) 1 t := (hasDerivAt_id t).sub_const (t / 2)
    have h0 : HasDerivAt
        (fun v : ℝ ↦ S.realOperator v (S.realOperator (t / 2) ω₀))
        (S.generator ⟨S.realOperator (t / 2) (S.realOperator (t / 2) ω₀), by
          rw [S.generator_domain]
          exact S.realOperator_mem_domain hx₀⟩) (t - t / 2) := by
      simpa only [sub_half] using hderiv_half
    simpa only [Function.comp_def, one_smul] using h0.scomp t hsub
  have hcongr : (fun r : ℝ ↦ S.realOperator (r - t / 2) (S.realOperator (t / 2) ω₀)) =ᶠ[𝓝 t]
      fun r : ℝ ↦ S.realOperator r ω₀ := by
    filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with r hr
    have hr' : 0 ≤ r - t / 2 := sub_nonneg.mpr (le_of_lt hr)
    rw [← S.realOperator_add_apply (r - t / 2) (t / 2) hr' ht2.le ω₀, sub_add_cancel]
  have hval : S.realOperator (t / 2) (S.realOperator (t / 2) ω₀) = S.realOperator t ω₀ := by
    rw [← S.realOperator_add_apply (t / 2) (t / 2) ht2.le ht2.le ω₀, add_halves]
  have hgen_eq : S.generator ⟨S.realOperator (t / 2) (S.realOperator (t / 2) ω₀), by
        rw [S.generator_domain]; exact S.realOperator_mem_domain hx₀⟩ =
      S.generator ⟨S.realOperator t ω₀, by
        rw [S.generator_domain]
        exact nladSemigroup_mem_domain_of_pos hα s b β₀ β₁ β₂ ht ω₀⟩ :=
    congrArg S.generator (Subtype.ext hval)
  rw [hgen_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq hcongr.symm

/-- Unified statement of the three-level NLAD semigroup well-posedness theorem for positive
parameters `α, s, b, β₀, β₁, β₂ > 0`: product factorization, explicit PDE generator identification
on `C_c²(ℝ)` in nonlocal advection-integral form, existence and uniqueness of mild (generalized)
solutions in `L¹(ℝ)`, and preservation of almost everywhere nonnegativity and unit total mass. -/
theorem nladSemigroup_theorem_3_1
    {α : ℝ≥0} {s b β₀ β₁ β₂ : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hb : 0 < b)
    (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (∀ (t : ℝ≥0) (ω₀ : Lp ℝ 1 (volume : Measure ℝ)),
      nladSemigroup α s b β₀ β₁ β₂ t ω₀ =
        nladDiffusionSemigroup α t
          (NormedSpace.exp ((t : ℝ) • nladDiffOp β₀ s)
            (NormedSpace.exp ((t : ℝ) • nladDiffOp β₁ (3 * s / (2 * b)))
              (NormedSpace.exp ((t : ℝ) • nladDiffOp β₂ (5 * s / (2 * b))) ω₀)))) ∧
      (∀ (φ : ℝ → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∀ (f : Lp ℝ 1 (volume : Measure ℝ)), f =ᵐ[volume] φ →
          ∃ hf : f ∈ (nladSemigroup α s b β₀ β₁ β₂).generator.domain,
            (nladSemigroup α s b β₀ β₁ β₂).generator ⟨f, hf⟩ =ᵐ[volume]
              fun x : ℝ ↦ (α : ℝ) * deriv (deriv φ) x +
                deriv (fun z : ℝ ↦ nonlocalAdvectionIntegral β₀ s φ z +
                  nonlocalAdvectionIntegral β₁ (3 * s / (2 * b)) φ z +
                  nonlocalAdvectionIntegral β₂ (5 * s / (2 * b)) φ z) x) ∧
      (∀ (ω₀ : Lp ℝ 1 (volume : Measure ℝ)),
        IsMildSolution (nladSemigroup α s b β₀ β₁ β₂).generator ω₀
            (fun t : ℝ ↦ (nladSemigroup α s b β₀ β₁ β₂).realOperator t ω₀) ∧
          ∀ (u : ℝ → Lp ℝ 1 (volume : Measure ℝ)),
            IsMildSolution (nladSemigroup α s b β₀ β₁ β₂).generator ω₀ u →
              ∀ (t : ℝ), 0 ≤ t → u t = nladSemigroup α s b β₀ β₁ β₂ t.toNNReal ω₀) ∧
      (∀ (ω₀ : Lp ℝ 1 (volume : Measure ℝ)),
        0 ≤ᵐ[volume] ω₀ → (∫ x : ℝ, ω₀ x = 1) →
          ∀ (t : ℝ≥0),
            (0 ≤ᵐ[volume] nladSemigroup α s b β₀ β₁ β₂ t ω₀) ∧
              (∫ x : ℝ, (nladSemigroup α s b β₀ β₁ β₂ t ω₀) x = 1)) := by
  refine ⟨fun t ω₀ ↦ nladSemigroup_apply_eq_comp_exp α s b β₀ β₁ β₂ t ω₀,
    fun φ hφ hc f hf ↦ ⟨by
        rw [StronglyContinuousSemigroup.generator_domain]
        exact mem_domain_nladSemigroup hα s b β₀ β₁ β₂ hφ hc hf,
      generator_nladSemigroup_ae_eq_integral_advection hα hs hb β₀ β₁ β₂ hφ hc hf⟩,
    fun ω₀ ↦ ⟨isMildSolution_nladSemigroup α s b β₀ β₁ β₂ ω₀,
      fun u hu t ht ↦ eq_nladSemigroup_of_isMildSolution α s b β₀ β₁ β₂ hu ht⟩,
    fun ω₀ hω₀_nonneg hω₀_int t ↦
      nladSemigroup_nonneg_and_integral_eq_one α s b hβ₀.le hβ₁.le hβ₂.le
        hω₀_nonneg hω₀_int t⟩

/-! ### 2. Second-Phase Space-Time Dilated Densities and Benchmark Parameters -/

/-- The second-phase space-time dilated spatial density
`nladDilatedDensity c ω x = (1 / c) * ω (x / c)`. -/
def nladDilatedDensity (c : ℝ) (ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / c) * ω (x / c)

/-- Function-level unfolding of `nladDilatedDensity`. -/
theorem nladDilatedDensity_def (c : ℝ) (ω : ℝ → ℝ) :
    nladDilatedDensity c ω = fun x ↦ (1 / c) * ω (x / c) := by
  funext x; rw [nladDilatedDensity]

/-- Pointwise evaluation of `nladDilatedDensity`. -/
@[simp, grind =]
theorem nladDilatedDensity_apply (c : ℝ) (ω : ℝ → ℝ) (x : ℝ) :
    nladDilatedDensity c ω x = (1 / c) * ω (x / c) := by
  rw [nladDilatedDensity]

/-- For `c ≠ 0` and an integrable density `ω : ℝ → ℝ`, the dilated density
`nladDilatedDensity c ω` is integrable on `ℝ`. -/
theorem integrable_nladDilatedDensity {c : ℝ} (hc : c ≠ 0) {ω : ℝ → ℝ}
    (hω : Integrable ω volume) :
    Integrable (nladDilatedDensity c ω) volume := by
  have heq : nladDilatedDensity c ω = fun x : ℝ ↦ (1 / c) * ω (c⁻¹ * x) := by
    funext x
    rw [nladDilatedDensity_apply, div_eq_inv_mul x c]
  rw [heq]
  exact (hω.comp_mul_left' (inv_ne_zero hc)).const_mul (1 / c)

/-- For `0 < c`, the space-time dilated density `nladDilatedDensity c ω` preserves the total
integral over `ℝ`: `∫ x : ℝ, nladDilatedDensity c ω x = ∫ x : ℝ, ω x`. -/
theorem integral_nladDilatedDensity {c : ℝ} (hc : 0 < c) (ω : ℝ → ℝ) :
    ∫ x : ℝ, nladDilatedDensity c ω x = ∫ x : ℝ, ω x := by
  rw [nladDilatedDensity_def, integral_const_mul, Measure.integral_comp_div ω c,
    abs_of_pos hc, smul_eq_mul, ← mul_assoc, one_div_mul_cancel hc.ne', one_mul]

/-- For `0 < c`, if `ω : ℝ → ℝ` is integrable and almost everywhere nonnegative, then
`nladDilatedDensity c ω` is almost everywhere nonnegative. -/
theorem ae_nonneg_nladDilatedDensity {c : ℝ} (hc : 0 < c) {ω : ℝ → ℝ}
    (hω_int : Integrable ω volume) (hω_nonneg : 0 ≤ᵐ[volume] ω) :
    0 ≤ᵐ[volume] nladDilatedDensity c ω := by
  have hnorm_ω : ∫ x : ℝ, ‖ω x‖ = ∫ x : ℝ, ω x :=
    integral_congr_ae (hω_nonneg.mono fun x hx ↦ Real.norm_of_nonneg hx)
  have hnorm_dil : (fun x : ℝ ↦ ‖nladDilatedDensity c ω x‖) =
      nladDilatedDensity c (fun x : ℝ ↦ ‖ω x‖) := by
    funext x
    rw [nladDilatedDensity_apply, nladDilatedDensity_apply, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / c)]
  have hint_dil := integrable_nladDilatedDensity hc.ne' hω_int
  have hsub : ∫ x : ℝ, (‖nladDilatedDensity c ω x‖ - nladDilatedDensity c ω x) = 0 := by
    rw [integral_sub hint_dil.norm hint_dil, hnorm_dil,
      integral_nladDilatedDensity hc (fun x : ℝ ↦ ‖ω x‖),
      integral_nladDilatedDensity hc ω, hnorm_ω, sub_self]
  have hnonneg : 0 ≤ᵐ[volume] fun x : ℝ ↦
      ‖nladDilatedDensity c ω x‖ - nladDilatedDensity c ω x :=
    Eventually.of_forall fun x ↦
      sub_nonneg.mpr ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_dil.norm.sub hint_dil)).mp hsub
  refine hae.mono fun x hx ↦ ?_
  rw [← sub_eq_zero.mp hx]
  exact norm_nonneg _

/-- Benchmark diffusion parameter `α = 1 / π³` from the numerical simulations. -/
def nladBenchmarkAlpha : ℝ≥0 :=
  ⟨1 / Real.pi ^ 3, by positivity⟩

/-- Unfolding of `nladBenchmarkAlpha`. -/
theorem nladBenchmarkAlpha_def :
    nladBenchmarkAlpha = ⟨1 / Real.pi ^ 3, by positivity⟩ := by
  rw [nladBenchmarkAlpha]

/-- Coercion of `nladBenchmarkAlpha` to `ℝ`. -/
@[simp, grind =]
theorem coe_nladBenchmarkAlpha :
    (nladBenchmarkAlpha : ℝ) = 1 / Real.pi ^ 3 := by
  rw [nladBenchmarkAlpha]; rfl

/-- Benchmark slit half-separation `s = 1`. -/
def nladBenchmarkS : ℝ := 1

/-- Unfolding of `nladBenchmarkS`. -/
@[simp, grind =]
theorem nladBenchmarkS_def : nladBenchmarkS = 1 := by
  rw [nladBenchmarkS]

/-- Benchmark slit half-width `b = 1 / 10`. -/
def nladBenchmarkB : ℝ := 1 / 10

/-- Unfolding of `nladBenchmarkB`. -/
@[simp, grind =]
theorem nladBenchmarkB_def : nladBenchmarkB = 1 / 10 := by
  rw [nladBenchmarkB]

/-- Benchmark first-level advection rate `β₀ = 1 / (8 * b²)`. -/
def nladBenchmarkBeta0 : ℝ := 1 / (8 * nladBenchmarkB ^ 2)

/-- Unfolding of `nladBenchmarkBeta0`. -/
@[simp, grind =]
theorem nladBenchmarkBeta0_def :
    nladBenchmarkBeta0 = 1 / (8 * nladBenchmarkB ^ 2) := by
  rw [nladBenchmarkBeta0]

/-- Benchmark second-level advection rate `β₁ = π / (2 * b * 15²)`. -/
def nladBenchmarkBeta1 : ℝ := Real.pi / (2 * nladBenchmarkB * 15 ^ 2)

/-- Unfolding of `nladBenchmarkBeta1`. -/
@[simp, grind =]
theorem nladBenchmarkBeta1_def :
    nladBenchmarkBeta1 = Real.pi / (2 * nladBenchmarkB * 15 ^ 2) := by
  rw [nladBenchmarkBeta1]

/-- Benchmark third-level advection rate `β₂ = π / (2 * b * 25²)`. -/
def nladBenchmarkBeta2 : ℝ := Real.pi / (2 * nladBenchmarkB * 25 ^ 2)

/-- Unfolding of `nladBenchmarkBeta2`. -/
@[simp, grind =]
theorem nladBenchmarkBeta2_def :
    nladBenchmarkBeta2 = Real.pi / (2 * nladBenchmarkB * 25 ^ 2) := by
  rw [nladBenchmarkBeta2]

/-- The symmetric two-slit step probability density `twoSlitStepDensity s b` belongs to `L¹(ℝ)`. -/
theorem memLp_twoSlitStepDensity (s b : ℝ) :
    MemLp (twoSlitStepDensity s b) 1 volume :=
  memLp_one_iff_integrable.mpr (integrable_twoSlitStepDensity s b)

/-- The symmetric two-slit rectangular initial probability density `twoSlitStepDensity s b` as an
element of `L¹(ℝ)`, shared between the Schrödinger and NLAD two-slit models. -/
def nladTwoSlitInitialL1 (s b : ℝ) : Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_twoSlitStepDensity s b).toLp (twoSlitStepDensity s b)

/-- Unfolding of `nladTwoSlitInitialL1`. -/
theorem nladTwoSlitInitialL1_def (s b : ℝ) :
    nladTwoSlitInitialL1 s b =
      (memLp_twoSlitStepDensity s b).toLp (twoSlitStepDensity s b) := by
  rw [nladTwoSlitInitialL1]

/-- Almost everywhere representative of `nladTwoSlitInitialL1 s b` as `twoSlitStepDensity s b`. -/
theorem coeFn_nladTwoSlitInitialL1 (s b : ℝ) :
    nladTwoSlitInitialL1 s b =ᵐ[volume] twoSlitStepDensity s b :=
  (memLp_twoSlitStepDensity s b).coeFn_toLp

/-- For `0 < b` and `b < s`, the `L¹(ℝ)` NLAD initial probability density `nladTwoSlitInitialL1 s b`
agrees almost everywhere with the initial Schrödinger probability density
`x ↦ freeSchrodingerDensity1D (twoSlitStepWave s b) x 0`. -/
theorem coeFn_nladTwoSlitInitialL1_eq_freeSchrodingerDensity1D_zero {s b : ℝ}
    (hb : 0 < b) (hbs : b < s) :
    nladTwoSlitInitialL1 s b =ᵐ[volume]
      fun x : ℝ ↦ freeSchrodingerDensity1D (twoSlitStepWave s b) x 0 :=
  (coeFn_nladTwoSlitInitialL1 s b).trans
    (Eventually.of_forall fun x ↦ (freeSchrodingerDensity1D_twoSlitStepWave_zero hb hbs x).symm)

/-- For `0 ≤ b`, `nladTwoSlitInitialL1 s b` is almost everywhere nonnegative. -/
theorem ae_nonneg_nladTwoSlitInitialL1 (s : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ᵐ[volume] nladTwoSlitInitialL1 s b :=
  (coeFn_nladTwoSlitInitialL1 s b).mono fun x hx ↦
    (twoSlitStepDensity_nonneg hb s x).trans_eq hx.symm

/-- For `0 < b`, `nladTwoSlitInitialL1 s b` has unit total integral over `ℝ`. -/
@[simp]
theorem integral_nladTwoSlitInitialL1 (s : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, (nladTwoSlitInitialL1 s b) x = 1 :=
  (integral_congr_ae (coeFn_nladTwoSlitInitialL1 s b)).trans
    (integral_twoSlitStepDensity_eq_one hb s)

/-- On the unit-normalized nonnegative two-slit initial probability density
`nladTwoSlitInitialL1 nladBenchmarkS nladBenchmarkB` (`s = 1`, `b = 1/10`), the literal
unnormalized diffusion kernel `nladDiffusionKernelUnnormalized` fails to preserve unit total
probability mass for every `0 < σ` and `0 < t`. -/
theorem integral_nladDiffusionKernelUnnormalized_twoSlit_ne_one {σ : ℝ≥0} {t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    let ω₀ := nladTwoSlitInitialL1 nladBenchmarkS nladBenchmarkB
    (0 ≤ᵐ[volume] ω₀) ∧ (∫ x : ℝ, ω₀ x = 1) ∧
      (∫ x : ℝ, ∫ y : ℝ, nladDiffusionKernelUnnormalized σ t x y * ω₀ y) ≠ 1 := by
  intro ω₀
  have hb : 0 < nladBenchmarkB := by rw [nladBenchmarkB_def]; positivity
  have hω₀_nonneg : 0 ≤ᵐ[volume] ω₀ := ae_nonneg_nladTwoSlitInitialL1 nladBenchmarkS hb.le
  have hω₀_int : ∫ x : ℝ, ω₀ x = 1 := integral_nladTwoSlitInitialL1 nladBenchmarkS hb
  exact ⟨hω₀_nonneg, hω₀_int,
    integral_nladDiffusionKernelUnnormalized_mul_ne_one hσ ht hω₀_int⟩

/-- Joint intended-domain witness for the two-slit NLAD benchmark parameters
`α = 1 / π³`, `s = 1`, `b = 1 / 10`, `β₀ = 1 / (8 * b²)`, `β₁ = π / (2 * b * 15²)`,
`β₂ = π / (2 * b * 25²)` and the two-slit rectangular initial probability density: all positivity
and unit-mass hypotheses hold simultaneously, and both the evolved `L¹(ℝ)` density
`nladSemigroup` and its space-time dilation `nladDilatedDensity c` for any `0 < c` are
almost everywhere nonnegative with total integral `1` at every time `t : ℝ≥0`. -/
theorem nladBenchmark_nonneg_and_integral_eq_one (t : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    let ω₀ := nladTwoSlitInitialL1 nladBenchmarkS nladBenchmarkB
    let ωt := nladSemigroup nladBenchmarkAlpha nladBenchmarkS nladBenchmarkB
      nladBenchmarkBeta0 nladBenchmarkBeta1 nladBenchmarkBeta2 t ω₀
    0 < nladBenchmarkAlpha ∧ 0 < nladBenchmarkS ∧ 0 < nladBenchmarkB ∧
      0 < nladBenchmarkBeta0 ∧ 0 < nladBenchmarkBeta1 ∧ 0 < nladBenchmarkBeta2 ∧
      (0 ≤ᵐ[volume] ω₀) ∧ (∫ x : ℝ, ω₀ x = 1) ∧
      (0 ≤ᵐ[volume] ωt) ∧ (∫ x : ℝ, ωt x = 1) ∧
      (0 ≤ᵐ[volume] nladDilatedDensity c ωt) ∧
      (∫ x : ℝ, nladDilatedDensity c ωt x = 1) := by
  intro ω₀ ωt
  have hα : 0 < nladBenchmarkAlpha := by
    rw [← NNReal.coe_pos, coe_nladBenchmarkAlpha]; positivity
  have hs : 0 < nladBenchmarkS := by rw [nladBenchmarkS_def]; positivity
  have hb : 0 < nladBenchmarkB := by rw [nladBenchmarkB_def]; positivity
  have hβ₀ : 0 < nladBenchmarkBeta0 := by rw [nladBenchmarkBeta0_def]; positivity
  have hβ₁ : 0 < nladBenchmarkBeta1 := by rw [nladBenchmarkBeta1_def]; positivity
  have hβ₂ : 0 < nladBenchmarkBeta2 := by rw [nladBenchmarkBeta2_def]; positivity
  have hω₀_nonneg : 0 ≤ᵐ[volume] ω₀ := ae_nonneg_nladTwoSlitInitialL1 nladBenchmarkS hb.le
  have hω₀_int : ∫ x : ℝ, ω₀ x = 1 := integral_nladTwoSlitInitialL1 nladBenchmarkS hb
  have hmain := nladSemigroup_nonneg_and_integral_eq_one nladBenchmarkAlpha nladBenchmarkS
    nladBenchmarkB hβ₀.le hβ₁.le hβ₂.le hω₀_nonneg hω₀_int t
  refine ⟨hα, hs, hb, hβ₀, hβ₁, hβ₂, hω₀_nonneg, hω₀_int, hmain.1, hmain.2,
    ae_nonneg_nladDilatedDensity hc (L1.integrable_coeFn ωt) hmain.1,
    (integral_nladDilatedDensity hc ωt).trans hmain.2⟩

/-- Phase 1 NLAD benchmark evaluation times (`t = q / π` for `q ∈ {1/10, 1/4, 1/2, 1}`) yield
almost-everywhere nonnegative probability densities of unit total mass. -/
theorem nladBenchmark_phase1_wellPosed (q : ℝ) (hq : q ∈ ({1 / 10, 1 / 4, 1 / 2, 1} : Set ℝ)) :
    let t : ℝ≥0 := ⟨q / Real.pi, by
      rcases hq with rfl | rfl | rfl | rfl <;> positivity⟩
    let ω₀ := nladTwoSlitInitialL1 nladBenchmarkS nladBenchmarkB
    let ωt := nladSemigroup nladBenchmarkAlpha nladBenchmarkS nladBenchmarkB
      nladBenchmarkBeta0 nladBenchmarkBeta1 nladBenchmarkBeta2 t ω₀
    (0 ≤ᵐ[volume] ωt) ∧ (∫ x : ℝ, ωt x = 1) := by
  intro t ω₀ ωt
  have h := nladBenchmark_nonneg_and_integral_eq_one t one_pos
  exact ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- Phase 2 NLAD benchmark evaluation times (`t_c = c / π` for `c ∈ {2, 3, 4, 6}`) yield
almost-everywhere nonnegative space-time dilated densities `nladDilatedDensity c` with unit total
probability mass. -/
theorem nladBenchmark_phase2_wellPosed (c : ℝ) (hc : c ∈ ({2, 3, 4, 6} : Set ℝ)) :
    let hc_pos : 0 < c := by rcases hc with rfl | rfl | rfl | rfl <;> positivity
    let t : ℝ≥0 := ⟨c / Real.pi, by positivity⟩
    let ω₀ := nladTwoSlitInitialL1 nladBenchmarkS nladBenchmarkB
    let ωt := nladSemigroup nladBenchmarkAlpha nladBenchmarkS nladBenchmarkB
      nladBenchmarkBeta0 nladBenchmarkBeta1 nladBenchmarkBeta2 t ω₀
    (0 ≤ᵐ[volume] nladDilatedDensity c ωt) ∧
      (∫ x : ℝ, nladDilatedDensity c ωt x = 1) := by
  intro hc_pos t ω₀ ωt
  have h := nladBenchmark_nonneg_and_integral_eq_one t hc_pos
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2303_10061
