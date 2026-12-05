module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Langevin Fokker-Planck PDE, Discretization, Interpolation, Observables, and Extensions

Formalization of Sections 1, 3, and 3.1 of Tang and Ying (*Solving high-dimensional Fokker-Planck
equation with functional hierarchical tensor*, `arXiv:2312.07455`) under standard Lean axioms,
built on `PaperLib.Probability.ReversibleDiffusion.Basic`:
- Langevin Fokker-Planck PDE (`IsFokkerPlanckSolution`, `fokkerPlanckRHS`, `langevinFlux`), Gibbs
  equilibria, `langevinGenerator`, $L^2$ adjoint duality, and the OU witness `ouGaussianDensity`.
- Euler-Maruyama discretization (`eulerMaruyamaStep`, `eulerMaruyamaGridPath`, mean, covariance).
- Snapshot interpolation `interpolateSnapshots`, observable $L^2$ contraction
  (`L2_inner_orthonormal_expansion`, `integral_productBasis_contraction`),
  sequential conditional chain rule (`prefixMarginal`, `seqConditionalDensity`), and Section 3.1
  generalized Itô and nonlinear Wasserstein Fokker-Planck extensions. -/

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_07455

/-! ### 1. Euclidean Differential Identities and Global Divergence Theorem -/

section EuclideanHelpers
variable {d : ℕ}
private lemma eucPartial_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucPartial i (fun y ↦ u y - v y) x = eucPartial i u x - eucPartial i v x := by
  change fderiv ℝ (u - v) x (EuclideanSpace.single i 1) = _
  rw [(hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv]; simp [eucPartial_apply]
private lemma eucPartial_const_mul {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    eucPartial i (fun y ↦ c * u y) x = c * eucPartial i u x := by
  rw [eucPartial_mul i (differentiableAt_const c) hu,
    show eucPartial i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 by simp [eucPartial_apply],
    zero_mul, zero_add]
private lemma eucPartial_finsetSum {ι : Type*} (s : Finset ι) {u : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hu : ∀ k ∈ s, DifferentiableAt ℝ (u k) x) :
    eucPartial i (fun y ↦ ∑ k ∈ s, u k y) x = ∑ k ∈ s, eucPartial i (u k) x := by
  rw [eucPartial_apply, (HasFDerivAt.fun_sum fun k hk ↦ (hu k hk).hasFDerivAt).fderiv, sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (eucPartial_apply i (u k) x).symm
private lemma eucGrad_add {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucGrad (fun y ↦ u y + v y) x = eucGrad u x + eucGrad v x := by
  apply ext_inner_right ℝ; intro w; rw [inner_eucGrad]; change fderiv ℝ (u + v) x w = _
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]; simp [inner_add_left, inner_eucGrad]
private lemma eucGrad_const_mul {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (c : ℝ) (hu : DifferentiableAt ℝ u x) : eucGrad (fun y ↦ c * u y) x = c • eucGrad u x := by
  apply ext_inner_right ℝ; intro w; rw [inner_eucGrad, (hu.hasFDerivAt.const_mul c).fderiv]
  simp [inner_smul_left, inner_eucGrad]
private lemma eucDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    eucDiv (fun y ↦ F y + G y) x = eucDiv F x + eucDiv G x := by
  rw [eucDiv_apply, eucDiv_apply, eucDiv_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr
    rfl fun i _ ↦ by simpa [PiLp.add_apply] using eucPartial_add i (hF i) (hG i)
private lemma eucDiv_sub {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    eucDiv (fun y ↦ F y - G y) x = eucDiv F x - eucDiv G x := by
  rw [eucDiv_apply, eucDiv_apply, eucDiv_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr
    rfl fun i _ ↦ by simpa [PiLp.sub_apply] using eucPartial_sub i (hF i) (hG i)
private lemma eucDiv_const_smul {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    eucDiv (fun y ↦ c • F y) x = c * eucDiv F x := by
  rw [eucDiv_apply, eucDiv_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using eucPartial_const_mul i c (hF i)
private lemma eucDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  rw [eucDiv_apply]; exact Finset.sum_eq_zero fun i _ ↦ by simp [eucPartial_apply]
private lemma eucHessian_const_mul {u : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ) (hu : ContDiff ℝ 2 u)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ c * u y) x = c * eucHessian i j u x := by
  have hpj : eucPartial j (fun y ↦ c * u y) = fun y ↦ c * eucPartial j u y := funext fun y ↦
    eucPartial_const_mul j c ((hu.contDiffAt (x := y)).differentiableAt (by norm_num))
  rw [eucHessian_apply, hpj, eucPartial_const_mul i c
    (((contDiff_one_eucPartial hu j).contDiffAt (x := x)).differentiableAt one_ne_zero),
    ← eucHessian_apply]
private lemma differentiableAt_eucPartial {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : DifferentiableAt ℝ (eucPartial i u) x :=
  ((contDiff_one_eucPartial hu i).contDiffAt (x := x)).differentiableAt one_ne_zero
private lemma differentiableAt_eucGrad_coord {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦ eucGrad u y i) x := by
  rw [show (fun y ↦ eucGrad u y i) = eucPartial i u from funext fun y ↦ eucGrad_coord u y i]
  exact differentiableAt_eucPartial hu i x
private lemma differentiableAt_smul_eucGrad_coord {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : ContDiff ℝ 2 v)
    (i : Fin d) : DifferentiableAt ℝ (fun y ↦ (u y • eucGrad v y) i) x := by
  rw [show (fun y ↦ (u y • eucGrad v y) i) = fun y ↦ u y * eucPartial i v y from
    funext fun y ↦ by simp [PiLp.smul_apply, eucGrad_coord]]
  exact hu.mul (differentiableAt_eucPartial hv i x)
private lemma integrable_fun_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma hasDerivAt_eucLine {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ x, DifferentiableAt ℝ g x) (i : Fin d) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x₀ + s • EuclideanSpace.single i 1))
      (eucPartial i g (x₀ + t • EuclideanSpace.single i 1)) t := by
  let L : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x₀ + s • EuclideanSpace.single i 1
  have hL : HasDerivAt L (EuclideanSpace.single i (1 : ℝ)) t := by
    simpa [L] using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x₀
  simpa [L, Function.comp_def, eucPartial_apply] using (hg (L t)).hasFDerivAt.comp_hasDerivAt t hL

/-- On $\mathbb{R}^d$, the integral of a globally integrable coordinate partial derivative of an
integrable differentiable function vanishes. -/
theorem integral_eucPartial_eq_zero {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : ∀ x, DifferentiableAt ℝ g x) (hg_int : Integrable g) (i : Fin d)
    (hgi_int : Integrable (eucPartial i g)) : ∫ x, eucPartial i g x = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
    have he : MeasurePreserving e volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
    have hinv : ∀ (t : ℝ) (y : Fin n → ℝ),
        e.symm (t, y) = WithLp.toLp 2 (i.insertNth 0 y) + t • EuclideanSpace.single i 1 := by
      intro t y; apply (WithLp.equiv 2 (Fin (n + 1) → ℝ)).injective; ext j
      simp only [e, MeasurableEquiv.trans_symm, MeasurableEquiv.symm_symm,
        MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.coe_toLp, WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp [Fin.succAbove_ne]
    have hg_p : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (e.symm p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
      rw [← Measure.volume_eq_prod]
      exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int
    have hgi_p : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ eucPartial i g (e.symm p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
      rw [← Measure.volume_eq_prod]
      exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hgi_int
    rw [← he.symm.integral_comp', Measure.volume_eq_prod, integral_prod_symm _ hgi_p]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg_p.prod_left_ae, hgi_p.prod_left_ae] with y hy_g hy_gi
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun t ↦ by
      simpa only [hinv] using hasDerivAt_eucLine hg_diff i (WithLp.toLp 2 (i.insertNth 0 y)) t)
      hy_gi hy_g
/-- **Global divergence theorem on $\mathbb{R}^d$**: if every component $F_i$ and partial
$\partial_i F_i$ is globally integrable and differentiable, then $\int \mathrm{div}\,F = 0$. -/
theorem integral_eucDiv_eq_zero {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_diff : ∀ i : Fin d, ∀ x, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hF_int : ∀ i : Fin d, Integrable (fun x ↦ F x i))
    (hF_div_int : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i (fun y ↦ F y i) x)) :
    ∫ x, eucDiv F x = 0 := by
  rw [show (fun x ↦ eucDiv F x) = fun x ↦ ∑ i : Fin d, eucPartial i (fun y ↦ F y i) x from
      funext fun x ↦ eucDiv_apply F x, integral_finsetSum _ fun i _ ↦ hF_div_int i]
  exact Finset.sum_eq_zero fun i _ ↦ integral_eucPartial_eq_zero (hF_diff i) (hF_int i) i
    (hF_div_int i)

end EuclideanHelpers

/-! ### 2. Langevin Fokker-Planck PDE, Flux, Gibbs Equilibrium, and Generator Duality -/

section LangevinFokkerPlanck
variable {d : ℕ}

/-- Langevin probability flux $J_{\mathrm{neg}}(x) = p(x)\,\nabla V(x) + \beta^{-1}\nabla p(x)$. -/
def langevinFlux (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  p x • eucGrad V x + β⁻¹ • eucGrad p x
/-- Definitional unfolding of `langevinFlux`. -/
theorem langevinFlux_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinFlux V β p = fun x ↦ p x • eucGrad V x + β⁻¹ • eucGrad p x := rfl
/-- Pointwise evaluation of `langevinFlux`. -/
@[simp, grind =] theorem langevinFlux_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinFlux V β p x = p x • eucGrad V x + β⁻¹ • eucGrad p x := rfl
private lemma differentiableAt_langevinFlux_coord {V p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : ContDiff ℝ 2 V) (hp : ContDiff ℝ 2 p)
    (β : ℝ) (i : Fin d) : DifferentiableAt ℝ (fun y ↦ langevinFlux V β p y i) x := by
  have hp_diff := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun y ↦ (β⁻¹ • eucGrad p y) i) x := by
    rw [show (fun y ↦ (β⁻¹ • eucGrad p y) i) = fun y ↦ β⁻¹ * eucPartial i p y from
      funext fun y ↦ by simp [PiLp.smul_apply, eucGrad_coord]]
    exact (differentiableAt_eucPartial hp i x).const_mul β⁻¹
  simpa [langevinFlux_apply, PiLp.add_apply] using
    (differentiableAt_smul_eucGrad_coord hp_diff hV i).fun_add h2
/-- Spatial Langevin Fokker-Planck operator
$\mathcal{L}^* p(x) = \nabla \cdot (p \nabla V)(x) + \beta^{-1} \Delta p(x)$. -/
def fokkerPlanckRHS (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ p y • eucGrad V y) x + β⁻¹ * eucLaplacian p x
/-- Definitional unfolding of `fokkerPlanckRHS`. -/
theorem fokkerPlanckRHS_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : fokkerPlanckRHS V β p =
      fun x ↦ eucDiv (fun y ↦ p y • eucGrad V y) x + β⁻¹ * eucLaplacian p x := rfl
/-- Pointwise evaluation of `fokkerPlanckRHS`. -/
@[simp, grind =] theorem fokkerPlanckRHS_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckRHS V β p x = eucDiv (fun y ↦ p y • eucGrad V y) x + β⁻¹ * eucLaplacian p x := rfl
/-- Classical solution predicate for $\partial_t p = \nabla \cdot (p \nabla V) + \beta^{-1}\Delta p$
on $[0, T] \times \mathbb{R}^d$. -/
def IsFokkerPlanckSolution (V : EuclideanSpace ℝ (Fin d) → ℝ) (β T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < β ∧ 0 ≤ T ∧ (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (p t)) ∧
    (∀ t ∈ Icc 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ p s x) t) ∧
    (∀ t ∈ Icc 0 T, ∀ x, deriv (fun s ↦ p s x) t = fokkerPlanckRHS V β (p t) x)
/-- Definitional unfolding of `IsFokkerPlanckSolution`. -/
theorem isFokkerPlanckSolution_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFokkerPlanckSolution V β T p = (0 < β ∧ 0 ≤ T ∧ (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (p t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ p s x) t) ∧
      (∀ t ∈ Icc 0 T, ∀ x, deriv (fun s ↦ p s x) t = fokkerPlanckRHS V β (p t) x)) := rfl
/-- Characterization of `IsFokkerPlanckSolution`. -/
@[simp, grind =] theorem isFokkerPlanckSolution_iff {V : EuclideanSpace ℝ (Fin d) → ℝ} {β T : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFokkerPlanckSolution V β T p ↔ 0 < β ∧ 0 ≤ T ∧ (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (p t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ p s x) t) ∧
      (∀ t ∈ Icc 0 T, ∀ x, deriv (fun s ↦ p s x) t = fokkerPlanckRHS V β (p t) x) := Iff.rfl
/-- Divergence-of-flux form: `fokkerPlanckRHS V β p x = eucDiv (langevinFlux V β p) x`. -/
theorem fokkerPlanckRHS_eq_eucDiv_langevinFlux {V p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (hp : ContDiff ℝ 2 p) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckRHS V β p x = eucDiv (langevinFlux V β p) x := by
  have hp_diff := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [langevinFlux_def, eucDiv_add (differentiableAt_smul_eucGrad_coord hp_diff hV)
      (fun i ↦ (differentiableAt_eucGrad_coord hp i x).const_smul _),
    eucDiv_const_smul β⁻¹ (fun i ↦ differentiableAt_eucGrad_coord hp i x),
    ← eucLaplacian_eq_eucDiv_eucGrad, fokkerPlanckRHS_apply]
/-- Product-rule expansion:
$\mathcal{L}^* p = \langle \nabla p, \nabla V \rangle + p\,\Delta V + \beta^{-1}\,\Delta p$. -/
theorem fokkerPlanckRHS_eq_inner_add_laplacian {V p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : ContDiff ℝ 2 V) (hp : DifferentiableAt ℝ p x) (β : ℝ) :
    fokkerPlanckRHS V β p x =
      ⟪eucGrad p x, eucGrad V x⟫ + p x * eucLaplacian V x + β⁻¹ * eucLaplacian p x := by
  rw [fokkerPlanckRHS_apply, eucDiv_smul hp (fun i ↦ differentiableAt_eucGrad_coord hV i x),
    ← eucLaplacian_eq_eucDiv_eucGrad]
/-- Scalar homogeneity of `fokkerPlanckRHS`. -/
theorem fokkerPlanckRHS_const_mul {V p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (hp : ContDiff ℝ 2 p) (β c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckRHS V β (fun y ↦ c * p y) x = c * fokkerPlanckRHS V β p x := by
  have hflux : langevinFlux V β (fun y ↦ c * p y) = fun y ↦ c • langevinFlux V β p y := by
    ext y i; have hp_diff := (hp.contDiffAt (x := y)).differentiableAt (by norm_num)
    rw [langevinFlux_apply, eucGrad_const_mul c hp_diff, langevinFlux_apply]
    simp [PiLp.smul_apply, PiLp.add_apply]; ring
  rw [fokkerPlanckRHS_eq_eucDiv_langevinFlux hV (contDiff_const.mul hp) β x,
    fokkerPlanckRHS_eq_eucDiv_langevinFlux hV hp β x, hflux,
    eucDiv_const_smul c (differentiableAt_langevinFlux_coord hV hp β)]
/-- Unnormalized Gibbs-Boltzmann weight $\exp(-\beta V(x))$. -/
def gibbsUnnormalizedDensity (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-β * V x)
/-- Definitional unfolding of `gibbsUnnormalizedDensity`. -/
theorem gibbsUnnormalizedDensity_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    gibbsUnnormalizedDensity V β = fun x ↦ Real.exp (-β * V x) := rfl
/-- Pointwise evaluation of `gibbsUnnormalizedDensity`. -/
@[simp, grind =] theorem gibbsUnnormalizedDensity_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gibbsUnnormalizedDensity V β x = Real.exp (-β * V x) := rfl
/-- Strict positivity of `gibbsUnnormalizedDensity`. -/
theorem gibbsUnnormalizedDensity_pos (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gibbsUnnormalizedDensity V β x := Real.exp_pos _
/-- Smoothness of `gibbsUnnormalizedDensity` when `V` is $C^2$. -/
theorem contDiff_gibbsUnnormalizedDensity {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (β : ℝ) : ContDiff ℝ 2 (gibbsUnnormalizedDensity V β) :=
  Real.contDiff_exp.comp (contDiff_const.mul hV)
private lemma eucGrad_gibbsUnnormalizedDensity {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) (β : ℝ) :
    eucGrad (gibbsUnnormalizedDensity V β) x = (-β * Real.exp (-β * V x)) • eucGrad V x := by
  have hφ : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (-β * Real.exp (-β * V x)) (V x) := by
    simpa [mul_comm] using ((hasDerivAt_id (V x)).const_mul (-β)).exp
  rw [gibbsUnnormalizedDensity_def, eucGrad_comp_scalar hφ.differentiableAt hV, hφ.deriv]
/-- Normalized Gibbs-Boltzmann probability density $\exp(-\beta V(x)) / \int \exp(-\beta V)$. -/
def gibbsDensity (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gibbsUnnormalizedDensity V β x / ∫ y, gibbsUnnormalizedDensity V β y
/-- Definitional unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : gibbsDensity V β =
    fun x ↦ gibbsUnnormalizedDensity V β x / ∫ y, gibbsUnnormalizedDensity V β y := rfl
/-- Pointwise evaluation of `gibbsDensity`. -/
@[simp, grind =] theorem gibbsDensity_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gibbsDensity V β x =
      gibbsUnnormalizedDensity V β x / ∫ y, gibbsUnnormalizedDensity V β y := rfl
/-- Positivity of the Gibbs normalizing partition function. -/
theorem gibbsPartition_pos {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : Continuous V) (β : ℝ)
    (hint : Integrable (gibbsUnnormalizedDensity V β)) :
    0 < ∫ y, gibbsUnnormalizedDensity V β y :=
  integral_pos_of_continuous_pos (Real.continuous_exp.comp (continuous_const.mul hV_cont))
    (gibbsUnnormalizedDensity_pos V β) hint
/-- Strict positivity of `gibbsDensity`. -/
theorem gibbsDensity_pos {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : Continuous V) (β : ℝ)
    (hint : Integrable (gibbsUnnormalizedDensity V β)) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gibbsDensity V β x :=
  div_pos (gibbsUnnormalizedDensity_pos V β x) (gibbsPartition_pos hV_cont β hint)
/-- Integrability of `gibbsDensity`. -/
theorem integrable_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    (hint : Integrable (gibbsUnnormalizedDensity V β)) : Integrable (gibbsDensity V β) :=
  hint.div_const _
/-- Unit normalization $\int_{\mathbb{R}^d} p_{\mathrm{Gibbs}}(x)\,dx = 1$. -/
theorem integral_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : Continuous V) (β : ℝ)
    (hint : Integrable (gibbsUnnormalizedDensity V β)) : ∫ x, gibbsDensity V β x = 1 := by
  rw [gibbsDensity_def, integral_div, div_self (gibbsPartition_pos hV_cont β hint).ne']
/-- Connection between `gibbsDensity` and `ProbabilityTheory.lebesgueDensityMeasure`. -/
theorem lebesgueDensityMeasure_gibbsUnnormalizedDensity
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    lebesgueDensityMeasure (gibbsUnnormalizedDensity V β) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity V β x)) := by
  rw [lebesgueDensityMeasure_def]; congr 1; ext x; rw [gibbsDensity_apply, div_eq_inv_mul]
/-- Exact zero-flux detailed balance for the Gibbs-Boltzmann equilibrium. -/
theorem langevinFlux_gibbsUnnormalizedDensity {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) {β : ℝ} (hβ : 0 < β) :
    langevinFlux V β (gibbsUnnormalizedDensity V β) x = 0 := by
  rw [langevinFlux_apply, eucGrad_gibbsUnnormalizedDensity hV β, gibbsUnnormalizedDensity_apply,
    smul_smul, ← add_smul, show Real.exp (-β * V x) + β⁻¹ * (-β * Real.exp (-β * V x)) = 0 by
      field_simp [hβ.ne']; ring, zero_smul]
/-- Stationarity of the unnormalized Gibbs weight under `fokkerPlanckRHS`. -/
theorem fokkerPlanckRHS_gibbsUnnormalizedDensity {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckRHS V β (gibbsUnnormalizedDensity V β) x = 0 := by
  rw [fokkerPlanckRHS_eq_eucDiv_langevinFlux hV (contDiff_gibbsUnnormalizedDensity hV β) β x,
    show langevinFlux V β (gibbsUnnormalizedDensity V β) = fun _ ↦ 0 from funext fun y ↦
      langevinFlux_gibbsUnnormalizedDensity
        ((hV.contDiffAt (x := y)).differentiableAt (by norm_num)) hβ, eucDiv_zero]
/-- Stationarity of the normalized Gibbs density under `fokkerPlanckRHS`. -/
theorem fokkerPlanckRHS_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckRHS V β (gibbsDensity V β) x = 0 := by
  have hgd : gibbsDensity V β =
      fun y ↦ (∫ z, gibbsUnnormalizedDensity V β z)⁻¹ * gibbsUnnormalizedDensity V β y :=
    funext fun y ↦ by rw [gibbsDensity_apply, div_eq_inv_mul]
  rw [hgd, fokkerPlanckRHS_const_mul hV (contDiff_gibbsUnnormalizedDensity hV β) β _ x,
    fokkerPlanckRHS_gibbsUnnormalizedDensity hV hβ x, mul_zero]
/-- The time-independent Gibbs density solves `IsFokkerPlanckSolution V β T`. -/
theorem isFokkerPlanckSolution_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) :
    IsFokkerPlanckSolution V β T (fun _ x ↦ gibbsDensity V β x) :=
  ⟨hβ, hT, fun _ _ ↦ (contDiff_gibbsUnnormalizedDensity hV β).div_const _,
    fun _ _ _ ↦ differentiableAt_const _,
    fun _ _ x ↦ by rw [deriv_const, fokkerPlanckRHS_gibbsDensity hV hβ x]⟩
/-- Backward Kolmogorov / Langevin generator
$\mathcal{L}\varphi(x) = -\langle \nabla V(x), \nabla \varphi(x) \rangle + \beta^{-1}
\Delta \varphi(x)$. -/
def langevinGenerator (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪eucGrad V x, eucGrad φ x⟫ + β⁻¹ * eucLaplacian φ x
/-- Definitional unfolding of `langevinGenerator`. -/
theorem langevinGenerator_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinGenerator V β φ = fun x ↦ -⟪eucGrad V x, eucGrad φ x⟫ + β⁻¹ * eucLaplacian φ x := rfl
/-- Pointwise evaluation of `langevinGenerator`. -/
@[simp, grind =] theorem langevinGenerator_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinGenerator V β φ x = -⟪eucGrad V x, eucGrad φ x⟫ + β⁻¹ * eucLaplacian φ x := rfl
/-- Equivalence between `langevinGenerator` and `ProbabilityTheory.divFormGenerator`. -/
theorem langevinGenerator_eq_divFormGenerator {V φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) {β : ℝ} (hβ : 0 < β) :
    divFormGenerator (gibbsUnnormalizedDensity V β) (fun _ ↦ β⁻¹) φ x =
      langevinGenerator V β φ x := by
  have hdrift : divFormDrift (gibbsUnnormalizedDensity V β) (fun _ ↦ β⁻¹) x = -eucGrad V x := by
    rw [divFormDrift_apply, eucGrad_gibbsUnnormalizedDensity hV β, eucGrad_const, add_zero,
      smul_smul, gibbsUnnormalizedDensity_apply,
      show β⁻¹ / Real.exp (-β * V x) * (-β * Real.exp (-β * V x)) = -1 by
        have hexp := (Real.exp_pos (-β * V x)).ne'; field_simp [hβ.ne', hexp], neg_one_smul]
  rw [divFormGenerator_apply, hdrift, inner_neg_left, langevinGenerator_apply]
/-- Pointwise divergence identity for formal $L^2$ duality between `langevinGenerator` and
`fokkerPlanckRHS`. -/
theorem langevinGenerator_adjoint_pointwise {V p φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    p x * langevinGenerator V β φ x - φ x * fokkerPlanckRHS V β p x =
      eucDiv (fun y ↦ (β⁻¹ * p y) • eucGrad φ y - φ y • langevinFlux V β p y) x := by
  have hp_d := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hφ_d := (hφ.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hflux_d := differentiableAt_langevinFlux_coord hV hp β (x := x)
  have hterm2 : ∀ i, DifferentiableAt ℝ (fun y ↦ (φ y • langevinFlux V β p y) i) x := fun i ↦ by
    rw [show (fun y ↦ (φ y • langevinFlux V β p y) i) = fun y ↦ φ y * langevinFlux V β p y i from
      funext fun y ↦ (by simp [PiLp.smul_apply]; ring)]; exact hφ_d.fun_mul (hflux_d i)
  rw [eucDiv_sub (differentiableAt_smul_eucGrad_coord (hp_d.const_mul β⁻¹) hφ) hterm2,
    eucDiv_smul (hp_d.const_mul β⁻¹) (fun i ↦ differentiableAt_eucGrad_coord hφ i x),
    eucDiv_smul hφ_d hflux_d, eucGrad_const_mul β⁻¹ hp_d, ← eucLaplacian_eq_eucDiv_eucGrad,
    ← fokkerPlanckRHS_eq_eucDiv_langevinFlux hV hp β x, langevinFlux_apply, langevinGenerator_apply,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_right,
    real_inner_comm (eucGrad φ x) (eucGrad p x), real_inner_comm (eucGrad φ x) (eucGrad V x)]
  simp only [RCLike.conj_to_real]; ring
/-- Integrated $L^2(\mathbb{R}^d)$ adjoint identity $\int p\,\mathcal{L}\varphi =
\int \varphi\,\mathcal{L}^* p$. -/
theorem integral_mul_langevinGenerator_eq {V p φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ) (β : ℝ)
    (hL : Integrable (fun x ↦ p x * langevinGenerator V β φ x))
    (hR : Integrable (fun x ↦ φ x * fokkerPlanckRHS V β p x))
    (hF_int : ∀ i : Fin d, Integrable (fun x ↦
      ((β⁻¹ * p x) • eucGrad φ x - φ x • langevinFlux V β p x) i))
    (hF_div_int : ∀ i : Fin d, Integrable (fun x ↦
      eucPartial i (fun y ↦ ((β⁻¹ * p y) • eucGrad φ y - φ y • langevinFlux V β p y) i) x)) :
    ∫ x, p x * langevinGenerator V β φ x = ∫ x, φ x * fokkerPlanckRHS V β p x := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (β⁻¹ * p y) • eucGrad φ y - φ y • langevinFlux V β p y
  have hF_d : ∀ i x, DifferentiableAt ℝ (fun y ↦ F y i) x := fun i x ↦ by
    have hp_d := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
    have hφ_d := (hφ.contDiffAt (x := x)).differentiableAt (by norm_num)
    rw [show (fun y ↦ F y i) = fun y ↦ (β⁻¹ * p y) * eucGrad φ y i -
        φ y * langevinFlux V β p y i from funext fun y ↦ (by
      simp [F, PiLp.sub_apply, PiLp.smul_apply]; ring)]
    exact ((hp_d.const_mul β⁻¹).fun_mul (differentiableAt_eucGrad_coord hφ i x)).fun_sub
      (hφ_d.fun_mul (differentiableAt_langevinFlux_coord hV hp β i))
  rw [← sub_eq_zero, ← integral_sub hL hR, show (fun x ↦ p x * langevinGenerator V β φ x -
      φ x * fokkerPlanckRHS V β p x) = eucDiv F from
    funext (langevinGenerator_adjoint_pointwise hV hp hφ β)]
  exact integral_eucDiv_eq_zero hF_d hF_int hF_div_int

end LangevinFokkerPlanck

/-! ### 3. Ornstein-Uhlenbeck Time-Dependent Gaussian Solution Witness -/

section OrnsteinUhlenbeck
variable {d : ℕ}

/-- Harmonic Ornstein-Uhlenbeck confining potential $V(x) = \frac{1}{2}\|x\|^2$. -/
def ouQuadraticPotential (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
/-- Definitional unfolding of `ouQuadraticPotential`. -/
theorem ouQuadraticPotential_def :
    (ouQuadraticPotential (d := d)) = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl
/-- Pointwise evaluation of `ouQuadraticPotential`. -/
@[simp, grind =] theorem ouQuadraticPotential_apply (x : EuclideanSpace ℝ (Fin d)) :
    ouQuadraticPotential x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl
/-- Smoothness of `ouQuadraticPotential`. -/
theorem contDiff_ouQuadraticPotential (n : WithTop ℕ∞) :
    ContDiff ℝ n (ouQuadraticPotential (d := d)) := contDiff_const.mul (contDiff_norm_sq ℝ)
private lemma eucGrad_norm_sq (y : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
  apply ext_inner_right ℝ; intro w
  rw [inner_eucGrad, fderiv_norm_sq_apply, real_inner_smul_left]; simp [innerSL_apply_apply]
/-- Gradient $\nabla(\frac{1}{2}\|x\|^2) = x$. -/
theorem eucGrad_ouQuadraticPotential (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad ouQuadraticPotential x = x := by
  rw [ouQuadraticPotential_def,
    eucGrad_const_mul (1 / 2 : ℝ) ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x),
    eucGrad_norm_sq, smul_smul]; norm_num

/-- Laplacian $\Delta(\frac{1}{2}\|x\|^2) = d$. -/
theorem eucLaplacian_ouQuadraticPotential (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian ouQuadraticPotential x = d := by
  rw [eucLaplacian_eq_eucDiv_eucGrad, eucDiv_apply]
  have hpart : ∀ i : Fin d, eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦
      eucGrad ouQuadraticPotential y i) x = 1 := fun i ↦ by
    let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ eucGrad ouQuadraticPotential y i) = proj from
        funext fun y ↦ by rw [eucGrad_ouQuadraticPotential]; rfl,
      eucPartial_apply, proj.fderiv]; simp [proj, PiLp.proj_apply]
  simp_rw [hpart]; simp
/-- Time-dependent variance $v(t) = \beta^{-1} + (v_0 - \beta^{-1}) e^{-2t}$. -/
def ouVariance (β v₀ t : ℝ) : ℝ := β⁻¹ + (v₀ - β⁻¹) * Real.exp (-2 * t)
/-- Definitional unfolding of `ouVariance`. -/
theorem ouVariance_def (β v₀ t : ℝ) :
    ouVariance β v₀ t = β⁻¹ + (v₀ - β⁻¹) * Real.exp (-2 * t) := rfl
/-- Pointwise evaluation of `ouVariance`. -/
@[simp, grind =] theorem ouVariance_apply (β v₀ t : ℝ) :
    ouVariance β v₀ t = β⁻¹ + (v₀ - β⁻¹) * Real.exp (-2 * t) := rfl
/-- Strict positivity of `ouVariance` whenever `0 < β` and `β⁻¹ ≤ v₀`. -/
theorem ouVariance_pos {β v₀ : ℝ} (hβ : 0 < β) (hv₀ : β⁻¹ ≤ v₀) (t : ℝ) :
    0 < ouVariance β v₀ t := by
  rw [ouVariance_apply]
  linarith [inv_pos.mpr hβ, mul_nonneg (sub_nonneg.mpr hv₀) (Real.exp_pos (-2 * t)).le]
private lemma hasDerivAt_ouVariance (β v₀ t : ℝ) :
    HasDerivAt (ouVariance β v₀) (-2 * (ouVariance β v₀ t - β⁻¹)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  convert (hexp.const_mul (v₀ - β⁻¹)).const_add β⁻¹ using 1
  · ext x; rw [ouVariance_apply]
  · rw [ouVariance_apply]; ring
/-- Normalized isotropic Ornstein-Uhlenbeck Gaussian density. -/
def ouGaussianDensity (β v₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * ouVariance β v₀ t) ^ (-(d : ℝ) / 2) *
    Real.exp (-‖x‖ ^ 2 / (2 * ouVariance β v₀ t))
/-- Definitional unfolding of `ouGaussianDensity`. -/
theorem ouGaussianDensity_def (β v₀ t : ℝ) : (ouGaussianDensity (d := d) β v₀ t) = fun x ↦
    (2 * Real.pi * ouVariance β v₀ t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * ouVariance β v₀ t)) := rfl
/-- Pointwise evaluation of `ouGaussianDensity`. -/
@[simp, grind =] theorem ouGaussianDensity_apply (β v₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ouGaussianDensity β v₀ t x = (2 * Real.pi * ouVariance β v₀ t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * ouVariance β v₀ t)) := rfl
/-- Strict positivity of `ouGaussianDensity`. -/
theorem ouGaussianDensity_pos {β v₀ : ℝ} (hβ : 0 < β) (hv₀ : β⁻¹ ≤ v₀)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 < ouGaussianDensity β v₀ t x :=
  mul_pos (Real.rpow_pos_of_pos
    (mul_pos (mul_pos two_pos Real.pi_pos) (ouVariance_pos hβ hv₀ t)) _) (Real.exp_pos _)
/-- Spatial smoothness of `ouGaussianDensity`. -/
theorem contDiff_ouGaussianDensity (β v₀ t : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (ouGaussianDensity (d := d) β v₀ t) :=
  contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const _))
private lemma ouExp_eq_prod (v : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2 / (2 * v))) =
      fun x ↦ (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(2 * v)⁻¹ * y i ^ 2))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) := by
  ext x; rw [EuclideanSpace.real_norm_sq_eq, neg_div, div_eq_inv_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by congr 1; simp
/-- Integrability of `ouGaussianDensity` on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_ouGaussianDensity {β v₀ : ℝ} (hβ : 0 < β) (hv₀ : β⁻¹ ≤ v₀) (t : ℝ) :
    Integrable (ouGaussianDensity (d := d) β v₀ t) := by
  have hb : 0 < (2 * ouVariance β v₀ t)⁻¹ := inv_pos.mpr (mul_pos two_pos (ouVariance_pos hβ hv₀ t))
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [ouGaussianDensity_def]; refine Integrable.const_mul ?_ _; rw [ouExp_eq_prod]
  exact (he.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
    (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hb)
/-- Unit normalization $\int_{\mathbb{R}^d} p(t, x)\,dx = 1$ for `ouGaussianDensity`. -/
theorem integral_ouGaussianDensity_eq_one {β v₀ : ℝ} (hβ : 0 < β) (hv₀ : β⁻¹ ≤ v₀) (t : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ouGaussianDensity β v₀ t x = 1 := by
  have h2πv : 0 < 2 * Real.pi * ouVariance β v₀ t :=
    mul_pos (mul_pos two_pos Real.pi_pos) (ouVariance_pos hβ hv₀ t)
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let f : (Fin d → ℝ) → ℝ := fun y ↦ ∏ i : Fin d, Real.exp (-(2 * ouVariance β v₀ t)⁻¹ * y i ^ 2)
  have hgauss : ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-‖x‖ ^ 2 / (2 * ouVariance β v₀ t)) =
      (2 * Real.pi * ouVariance β v₀ t) ^ ((d : ℝ) / 2) := by
    rw [ouExp_eq_prod, he.integral_comp' (g := f)]; dsimp only [f]
    rw [integral_fintype_prod_volume_eq_pow (f := fun s : ℝ ↦ Real.exp
          (-(2 * ouVariance β v₀ t)⁻¹ * s ^ 2)), integral_gaussian ((2 * ouVariance β v₀ t)⁻¹),
      show Real.sqrt (Real.pi / (2 * ouVariance β v₀ t)⁻¹) =
        (2 * Real.pi * ouVariance β v₀ t) ^ (1 / 2 : ℝ) by
          rw [div_inv_eq_mul, Real.sqrt_eq_rpow]; congr 1; ring,
      ← Real.rpow_natCast, ← Real.rpow_mul h2πv.le, Fintype.card_fin]; congr 1; ring
  rw [ouGaussianDensity_def, integral_const_mul, hgauss, ← Real.rpow_add h2πv,
    show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
private lemma eucGrad_ouGaussianDensity {β v₀ t : ℝ} (hv : 0 < ouVariance β v₀ t)
    (y : EuclideanSpace ℝ (Fin d)) : eucGrad (ouGaussianDensity β v₀ t) y =
      (-(ouVariance β v₀ t)⁻¹ * ouGaussianDensity β v₀ t y) • y := by
  set v := ouVariance β v₀ t
  rw [show (ouGaussianDensity (d := d) β v₀ t) = fun z : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * v)⁻¹ * ‖z‖ ^ 2) from
    funext fun z ↦ by rw [ouGaussianDensity_apply]; congr 2; ring]
  have hg_d := (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero y
  have hφ : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * v)⁻¹ * s))
      (-(2 * v)⁻¹ * Real.exp (-(2 * v)⁻¹ * ‖y‖ ^ 2)) (‖y‖ ^ 2) := by
    simpa [mul_comm] using ((hasDerivAt_id (‖y‖ ^ 2)).const_mul (-(2 * v)⁻¹)).exp
  rw [eucGrad_const_mul _ (hg_d.const_mul (-(2 * v)⁻¹)).exp,
    eucGrad_comp_scalar hφ.differentiableAt hg_d, hφ.deriv, eucGrad_norm_sq, smul_smul, smul_smul]
  dsimp only; congr 1; field_simp [hv.ne']
private lemma eucLaplacian_ouGaussianDensity {β v₀ t : ℝ} (hv : 0 < ouVariance β v₀ t)
    (x : EuclideanSpace ℝ (Fin d)) : eucLaplacian (ouGaussianDensity β v₀ t) x =
      (‖x‖ ^ 2 / (ouVariance β v₀ t) ^ 2 - (d : ℝ) / ouVariance β v₀ t) *
        ouGaussianDensity β v₀ t x := by
  have hp_d := ((contDiff_ouGaussianDensity β v₀ t 2).contDiffAt (x := x)).differentiableAt
    (by norm_num)
  have hdiv_id : eucDiv (fun y : EuclideanSpace ℝ (Fin d) ↦ y) x = d := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ y) = eucGrad (ouQuadraticPotential (d := d)) from
        funext fun y ↦ (eucGrad_ouQuadraticPotential y).symm,
      ← eucLaplacian_eq_eucDiv_eucGrad, eucLaplacian_ouQuadraticPotential]
  rw [eucLaplacian_eq_eucDiv_eucGrad, show eucGrad (ouGaussianDensity β v₀ t) =
      fun y ↦ (-(ouVariance β v₀ t)⁻¹ * ouGaussianDensity β v₀ t y) • y from
        funext (eucGrad_ouGaussianDensity hv),
    eucDiv_smul (hp_d.const_mul _) fun i ↦ (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt,
    eucGrad_const_mul (-(ouVariance β v₀ t)⁻¹) hp_d, eucGrad_ouGaussianDensity hv x, hdiv_id,
    inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]; field_simp [hv.ne']; ring
/-- The Ornstein-Uhlenbeck Gaussian density solves
`IsFokkerPlanckSolution ouQuadraticPotential β T (ouGaussianDensity β v₀)`. -/
theorem isFokkerPlanckSolution_ouGaussianDensity {β v₀ T : ℝ} (hβ : 0 < β) (hv₀ : β⁻¹ ≤ v₀)
    (hT : 0 ≤ T) :
    IsFokkerPlanckSolution (d := d) ouQuadraticPotential β T (ouGaussianDensity β v₀) := by
  refine ⟨hβ, hT, fun t _ ↦ contDiff_ouGaussianDensity β v₀ t 2, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
  · have hv_d := (hasDerivAt_ouVariance β v₀ t).differentiableAt
    have h2πv := (mul_pos (mul_pos two_pos Real.pi_pos) (ouVariance_pos hβ hv₀ t)).ne'
    exact ((hv_d.const_mul (2 * Real.pi)).rpow_const (Or.inl h2πv)).mul (((differentiableAt_const
      _).div (hv_d.const_mul 2) (mul_pos two_pos (ouVariance_pos hβ hv₀ t)).ne').exp)
  · set v := ouVariance β v₀ t with hv_eq; have hv_pos : 0 < v := ouVariance_pos hβ hv₀ t
    have h2πv : 0 < 2 * Real.pi * v := mul_pos (mul_pos two_pos Real.pi_pos) hv_pos
    have hv_der := hasDerivAt_ouVariance β v₀ t
    have hpow : HasDerivAt (fun s ↦ (2 * Real.pi * ouVariance β v₀ s) ^ (-(d : ℝ) / 2))
        ((-(d : ℝ) / 2) * (2 * Real.pi * v) ^ (-(d : ℝ) / 2 - 1) *
          (2 * Real.pi * (-2 * (v - β⁻¹)))) t := by
      convert (hv_der.const_mul (2 * Real.pi)).rpow_const (Or.inl h2πv.ne') using 1; ring
    have hexp : HasDerivAt (fun s ↦ -‖x‖ ^ 2 / (2 * ouVariance β v₀ s))
        ((‖x‖ ^ 2 / (2 * v ^ 2)) * (-2 * (v - β⁻¹))) t := by
      convert (hv_der.inv hv_pos.ne').const_mul (-‖x‖ ^ 2 / 2) using 1
      · ext s; simp only [Pi.inv_apply]; rw [div_eq_mul_inv, mul_inv]; ring
      · ring
    have htime : deriv (fun s ↦ ouGaussianDensity β v₀ s x) t =
        (1 - β⁻¹ / v) * ((d : ℝ) - ‖x‖ ^ 2 / v) * ouGaussianDensity β v₀ t x := by
      rw [show (fun s ↦ ouGaussianDensity β v₀ s x) = fun s ↦ (2 * Real.pi * ouVariance β v₀ s) ^
            (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * ouVariance β v₀ s)) from rfl,
        (hpow.fun_mul hexp.exp).deriv, ouGaussianDensity_apply,
        show (2 * Real.pi * v) ^ (-(d : ℝ) / 2 - 1) = (2 * Real.pi * v) ^ (-(d : ℝ) / 2) *
          (2 * Real.pi * v)⁻¹ by rw [sub_eq_add_neg, Real.rpow_add h2πv, Real.rpow_neg_one],
        ← hv_eq]; field_simp [hv_pos.ne', h2πv.ne']; ring
    rw [htime, fokkerPlanckRHS_eq_inner_add_laplacian (contDiff_ouQuadraticPotential 2)
        ((contDiff_ouGaussianDensity β v₀ t 2).contDiffAt (x := x) |>.differentiableAt
          (by norm_num)) β,
      eucGrad_ouQuadraticPotential, eucLaplacian_ouQuadraticPotential,
      eucGrad_ouGaussianDensity hv_pos x, eucLaplacian_ouGaussianDensity hv_pos x,
      inner_smul_left, real_inner_self_eq_norm_sq, ← hv_eq]
    simp only [RCLike.conj_to_real]; field_simp [hv_pos.ne']; ring

end OrnsteinUhlenbeck

/-! ### 4. Euler-Maruyama SDE Discretization -/

section EulerMaruyama
variable {d : ℕ}

/-- One Euler-Maruyama discretization step for the overdamped Langevin SDE. -/
def eulerMaruyamaStep (V : EuclideanSpace ℝ (Fin d) → ℝ) (β dt : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - dt • eucGrad V x + Real.sqrt (2 * β⁻¹ * dt) • ξ
/-- Definitional unfolding of `eulerMaruyamaStep`. -/
theorem eulerMaruyamaStep_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β dt : ℝ) :
    eulerMaruyamaStep V β dt =
      fun x ξ ↦ x - dt • eucGrad V x + Real.sqrt (2 * β⁻¹ * dt) • ξ := rfl
/-- Pointwise evaluation of `eulerMaruyamaStep`. -/
@[simp, grind =] theorem eulerMaruyamaStep_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β dt : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep V β dt x ξ = x - dt • eucGrad V x + Real.sqrt (2 * β⁻¹ * dt) • ξ := rfl
/-- Recursive Euler-Maruyama trajectory with step sizes `dt : ℕ → ℝ`. -/
def eulerMaruyamaStepSeq (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (dt : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => eulerMaruyamaStep V β (dt k) (eulerMaruyamaStepSeq V β dt x₀ ξ k) (ξ k)
@[simp] theorem eulerMaruyamaStepSeq_zero (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (dt : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStepSeq V β dt x₀ ξ 0 = x₀ := rfl
@[simp] theorem eulerMaruyamaStepSeq_succ (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (dt : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    eulerMaruyamaStepSeq V β dt x₀ ξ (k + 1) =
      eulerMaruyamaStep V β (dt k) (eulerMaruyamaStepSeq V β dt x₀ ξ k) (ξ k) := rfl
/-- Finite-grid Euler-Maruyama trajectory over `tGrid : Fin (K + 1) → ℝ`. -/
def eulerMaruyamaGridPath {K : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (tGrid : Fin (K + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ξ : Fin K → EuclideanSpace ℝ (Fin d)) (j : Fin (K + 1)) : EuclideanSpace ℝ (Fin d) :=
  eulerMaruyamaStepSeq V β (fun k ↦ if h : k < K then
      tGrid ⟨k + 1, Nat.succ_lt_succ h⟩ - tGrid ⟨k, Nat.lt_succ_of_lt h⟩ else 0)
    x₀ (fun k ↦ if h : k < K then ξ ⟨k, h⟩ else 0) j.1
@[simp] theorem eulerMaruyamaGridPath_zero {K : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (tGrid : Fin (K + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ξ : Fin K → EuclideanSpace ℝ (Fin d)) : eulerMaruyamaGridPath V β tGrid x₀ ξ 0 = x₀ := rfl
@[simp] theorem eulerMaruyamaGridPath_succ {K : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (tGrid : Fin (K + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ξ : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    eulerMaruyamaGridPath V β tGrid x₀ ξ k.succ =
      eulerMaruyamaStep V β (tGrid k.succ - tGrid k.castSucc)
        (eulerMaruyamaGridPath V β tGrid x₀ ξ k.castSucc) (ξ k) := by
  simp only [eulerMaruyamaGridPath, Fin.val_succ, Fin.val_castSucc, eulerMaruyamaStepSeq_succ,
    k.isLt, ↓reduceDIte]; rfl
/-- Exact one-step conditional mean of Euler-Maruyama under zero-mean integrable noise `ξ`. -/
theorem integral_eulerMaruyamaStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ_int : Integrable ξ μ)
    (hξ_mean : ∫ ω, ξ ω ∂μ = 0) (V : EuclideanSpace ℝ (Fin d) → ℝ) (β dt : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, eulerMaruyamaStep V β dt x (ξ ω) ∂μ = x - dt • eucGrad V x := by
  simp only [eulerMaruyamaStep_def]
  have hsmul : Integrable (fun ω ↦ Real.sqrt (2 * β⁻¹ * dt) • ξ ω) μ :=
    (Real.sqrt (2 * β⁻¹ * dt) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp hξ_int
  rw [integral_add (integrable_const _) hsmul, integral_const, probReal_univ, one_smul,
    integral_smul, hξ_mean, smul_zero, add_zero]
/-- Exact one-step conditional mean under `stdGaussian`. -/
theorem integral_eulerMaruyamaStep_stdGaussian (V : EuclideanSpace ℝ (Fin d) → ℝ) (β dt : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, eulerMaruyamaStep V β dt x ξ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      x - dt • eucGrad V x :=
  integral_eulerMaruyamaStep IsGaussian.integrable_id integral_id_stdGaussian V β dt x
/-- One-step covariance scaling of directional projections of `eulerMaruyamaStep`. -/
theorem covariance_inner_eulerMaruyamaStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ_Lp : MemLp ξ 2 μ)
    (hξ_cov : ∀ u v : EuclideanSpace ℝ (Fin d),
      cov[fun ω ↦ ⟪u, ξ ω⟫, fun ω ↦ ⟪v, ξ ω⟫; μ] = ⟪u, v⟫)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {β dt : ℝ} (hβ : 0 < β) (hdt : 0 ≤ dt)
    (x u v : EuclideanSpace ℝ (Fin d)) : cov[fun ω ↦ ⟪u, eulerMaruyamaStep V β dt x (ξ ω)⟫,
      fun ω ↦ ⟪v, eulerMaruyamaStep V β dt x (ξ ω)⟫; μ] = (2 * β⁻¹ * dt) * ⟪u, v⟫ := by
  set c := Real.sqrt (2 * β⁻¹ * dt)
  have hlin : ∀ w : EuclideanSpace ℝ (Fin d), (fun ω ↦ ⟪w, eulerMaruyamaStep V β dt x (ξ ω)⟫) =
      fun ω ↦ ⟪w, x - dt • eucGrad V x⟫ + c * ⟪w, ξ ω⟫ := fun w ↦ by
    ext ω; simp [eulerMaruyamaStep_apply, inner_add_right, real_inner_smul_right, c]
  have hint : ∀ w : EuclideanSpace ℝ (Fin d), Integrable (fun ω ↦ c * ⟪w, ξ ω⟫) μ := fun w ↦
    ((hξ_Lp.const_inner w).integrable one_le_two).const_mul c
  rw [hlin u, hlin v, covariance_const_add_left (hint u), covariance_const_add_right (hint v),
    covariance_const_mul_left, covariance_const_mul_right, hξ_cov u v, ← mul_assoc, ← sq,
    Real.sq_sqrt (by positivity)]
/-- Exact covariance bilinear form of the one-step Euler-Maruyama pushforward of `stdGaussian`. -/
theorem covarianceBilin_map_eulerMaruyamaStep (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {β dt : ℝ} (hβ : 0 < β) (hdt : 0 ≤ dt) (x u v : EuclideanSpace ℝ (Fin d)) :
    covarianceBilin ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (eulerMaruyamaStep V β dt x)) u v = (2 * β⁻¹ * dt) * ⟪u, v⟫ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Real.sqrt (2 * β⁻¹ * dt) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hLadj : L.adjoint = L := by
    apply ContinuousLinearMap.ext; intro y; apply ext_inner_right ℝ; intro z
    rw [L.adjoint_inner_left]; simp [L, real_inner_smul_left, real_inner_smul_right]
  rw [show eulerMaruyamaStep V β dt x = (fun y ↦ (x - dt • eucGrad V x) + y) ∘ L from
      funext fun ξ ↦ by simp [L, eulerMaruyamaStep_apply],
    ← Measure.map_map (measurable_const_add _) L.continuous.measurable,
    covarianceBilin_map_const_add, covarianceBilin_map IsGaussian.memLp_two_id L,
    covarianceBilin_stdGaussian, innerSL_apply_apply, hLadj]
  simp only [L, FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq,
    real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

end EulerMaruyama

/-! ### 5. Snapshot Time-Interpolation Workflow -/
section SnapshotInterpolation
variable {d K : ℕ}

/-- Piecewise-linear temporal interpolation of density snapshots `pSnap` over `tGrid`. -/
def interpolateSnapshots (tGrid : Fin (K + 1) → ℝ)
    (pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t ≤ tGrid 0 then pSnap 0 x else if tGrid (Fin.last K) ≤ t then pSnap (Fin.last K) x
  else if h : ∃ j : Fin K, tGrid j.castSucc ≤ t ∧ t < tGrid j.succ then
    let j := Fin.find (fun k : Fin K ↦ tGrid k.castSucc ≤ t ∧ t < tGrid k.succ) h
    let θ := (t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)
    (1 - θ) * pSnap j.castSucc x + θ * pSnap j.succ x else pSnap 0 x
/-- Definitional unfolding of `interpolateSnapshots`. -/
theorem interpolateSnapshots_def (tGrid : Fin (K + 1) → ℝ)
    (pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)) :
    interpolateSnapshots tGrid pSnap = fun t x ↦
      if t ≤ tGrid 0 then pSnap 0 x else if tGrid (Fin.last K) ≤ t then pSnap (Fin.last K) x
      else if h : ∃ j : Fin K, tGrid j.castSucc ≤ t ∧ t < tGrid j.succ then
        let j := Fin.find (fun k : Fin K ↦ tGrid k.castSucc ≤ t ∧ t < tGrid k.succ) h
        let θ := (t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)
        (1 - θ) * pSnap j.castSucc x + θ * pSnap j.succ x else pSnap 0 x := rfl
private lemma exists_snapshot_interval (tGrid : Fin (K + 1) → ℝ) {t : ℝ} (ht0 : tGrid 0 ≤ t)
    (htK : t < tGrid (Fin.last K)) : ∃ j : Fin K, tGrid j.castSucc ≤ t ∧ t < tGrid j.succ := by
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ tGrid i ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht0⟩⟩
  let m := S.max' hS; have hm_mem : tGrid m ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hm_lt : m.1 < K := by
    by_contra hge
    exact not_lt_of_ge ((Fin.ext (le_antisymm (Nat.le_of_lt_succ m.isLt)
      (not_lt.mp hge)) : m = Fin.last K) ▸ hm_mem) htK
  let j : Fin K := ⟨m.1, hm_lt⟩
  have hnot : j.succ ∉ S := fun hm ↦ not_lt_of_ge (S.le_max' j.succ hm) (Nat.lt_succ_self m.1)
  exact ⟨j, hm_mem, by
    rw [Finset.mem_filter] at hnot; exact lt_of_not_ge (fun hle ↦ hnot ⟨Finset.mem_univ _, hle⟩)⟩
private lemma find_snapshot_interval_eq {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    {t : ℝ} {j : Fin K} (hj : tGrid j.castSucc ≤ t ∧ t < tGrid j.succ)
    (h : ∃ k : Fin K, tGrid k.castSucc ≤ t ∧ t < tGrid k.succ) :
    Fin.find (fun k : Fin K ↦ tGrid k.castSucc ≤ t ∧ t < tGrid k.succ) h = j := by
  rw [Fin.find_eq_iff]; refine ⟨hj, fun i hij hti ↦ ?_⟩
  exact not_lt_of_ge ((hmono (show i.succ ≤ j.castSucc from hij)).trans hj.1) hti.2
/-- Explicit linear interpolation formula on `[t_j, t_{j+1})` whenever `tGrid 0 < t`. -/
theorem interpolateSnapshots_of_mem_Ico_gt {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    (pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)) {j : Fin K} {t : ℝ}
    (ht0 : tGrid 0 < t) (ht1 : tGrid j.castSucc ≤ t) (ht2 : t < tGrid j.succ)
    (x : EuclideanSpace ℝ (Fin d)) : interpolateSnapshots tGrid pSnap t x =
      (1 - (t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)) * pSnap j.castSucc x +
        ((t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)) * pSnap j.succ x := by
  have htK : t < tGrid (Fin.last K) := lt_of_lt_of_le ht2 (hmono (Fin.le_last j.succ))
  have h : ∃ k : Fin K, tGrid k.castSucc ≤ t ∧ t < tGrid k.succ := ⟨j, ht1, ht2⟩
  rw [interpolateSnapshots_def]; dsimp only; simp only [not_le.mpr ht0, ↓reduceIte,
    not_le.mpr htK, h, ↓reduceDIte, find_snapshot_interval_eq hmono ⟨ht1, ht2⟩ h]
/-- Explicit linear interpolation formula on any open grid interval `(t_j, t_{j+1})`. -/
theorem interpolateSnapshots_of_mem_Ioo {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    (pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)) {j : Fin K} {t : ℝ}
    (ht1 : tGrid j.castSucc < t) (ht2 : t < tGrid j.succ) (x : EuclideanSpace ℝ (Fin d)) :
    interpolateSnapshots tGrid pSnap t x =
      (1 - (t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)) * pSnap j.castSucc x +
        ((t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)) * pSnap j.succ x :=
  interpolateSnapshots_of_mem_Ico_gt hmono pSnap
    (lt_of_le_of_lt (hmono (Fin.zero_le _)) ht1) ht1.le ht2 x
/-- Exact agreement of `interpolateSnapshots` at every grid node `tGrid j` when `tGrid` is
strictly increasing. -/
theorem interpolateSnapshots_grid_node {tGrid : Fin (K + 1) → ℝ} (hstrict : StrictMono tGrid)
    (pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)) (j : Fin (K + 1))
    (x : EuclideanSpace ℝ (Fin d)) : interpolateSnapshots tGrid pSnap (tGrid j) x = pSnap j x := by
  rw [interpolateSnapshots_def]; dsimp only; by_cases hj0 : j = 0
  · subst hj0; simp only [le_refl, ↓reduceIte]
  · have h0_lt : tGrid 0 < tGrid j := hstrict (Fin.pos_of_ne_zero hj0)
    by_cases hjK : j = Fin.last K
    · subst hjK; simp only [not_le.mpr h0_lt, ↓reduceIte, le_refl]
    · have hj_lt_K : j.1 < K :=
        lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun heq ↦ hjK (Fin.ext heq))
      have hjK_lt : tGrid j < tGrid (Fin.last K) := hstrict (Fin.lt_def.mpr hj_lt_K)
      let k : Fin K := ⟨j.1, hj_lt_K⟩; have hk_cast : k.castSucc = j := Fin.ext rfl
      have hkt : tGrid k.castSucc ≤ tGrid j ∧ tGrid j < tGrid k.succ :=
        ⟨le_of_eq (congrArg tGrid hk_cast), hstrict (by simp [Fin.lt_def, k])⟩
      have h : ∃ i : Fin K, tGrid i.castSucc ≤ tGrid j ∧ tGrid j < tGrid i.succ := ⟨k, hkt⟩
      simp only [not_le.mpr h0_lt, ↓reduceIte, not_le.mpr hjK_lt, h, ↓reduceDIte,
        find_snapshot_interval_eq hstrict.monotone hkt h, hk_cast, sub_self, zero_div, sub_zero,
        one_mul, zero_mul, add_zero]
/-- Every value of `interpolateSnapshots` is a convex combination of two grid snapshots. -/
theorem interpolateSnapshots_convex_form {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    (pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)) (t : ℝ) :
    ∃ (i k : Fin (K + 1)) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      ∀ x, interpolateSnapshots tGrid pSnap t x = (1 - θ) * pSnap i x + θ * pSnap k x := by
  by_cases hle0 : t ≤ tGrid 0
  · refine ⟨0, 0, 0, le_rfl, zero_le_one, fun x ↦ ?_⟩
    rw [interpolateSnapshots_def]; dsimp only; simp only [hle0, ↓reduceIte]; ring
  · by_cases hgeK : tGrid (Fin.last K) ≤ t
    · refine ⟨Fin.last K, Fin.last K, 1, zero_le_one, le_rfl, fun x ↦ ?_⟩
      rw [interpolateSnapshots_def]; dsimp only; simp only [hle0, ↓reduceIte, hgeK]; ring
    · have h := exists_snapshot_interval tGrid (lt_of_not_ge hle0).le (lt_of_not_ge hgeK)
      let j := Fin.find (fun k : Fin K ↦ tGrid k.castSucc ≤ t ∧ t < tGrid k.succ) h
      have hj := Fin.find_spec h
      let θ := (t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)
      have hdenom : 0 < tGrid j.succ - tGrid j.castSucc := sub_pos.mpr (lt_of_le_of_lt hj.1 hj.2)
      refine ⟨j.castSucc, j.succ, θ, div_nonneg (sub_nonneg.mpr hj.1) hdenom.le,
        (div_le_one hdenom).mpr (by linarith [hj.2]), fun x ↦ ?_⟩
      rw [interpolateSnapshots_def]; dsimp only
      simp only [hle0, ↓reduceIte, hgeK, h, ↓reduceDIte, find_snapshot_interval_eq hmono hj]; rfl
/-- Nonnegativity preservation under `interpolateSnapshots`. -/
theorem interpolateSnapshots_nonneg {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    {pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)} (hp_nonneg : ∀ j x, 0 ≤ pSnap j x)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ interpolateSnapshots tGrid pSnap t x := by
  obtain ⟨i, k, θ, hθ0, hθ1, hform⟩ := interpolateSnapshots_convex_form hmono pSnap t
  rw [hform x]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hp_nonneg i x))
    (mul_nonneg hθ0 (hp_nonneg k x))
/-- Integrability preservation under `interpolateSnapshots`. -/
theorem interpolateSnapshots_integrable {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    {pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)} (hp_int : ∀ j, Integrable (pSnap j))
    (t : ℝ) : Integrable (interpolateSnapshots tGrid pSnap t) := by
  obtain ⟨i, k, θ, _, _, hform⟩ := interpolateSnapshots_convex_form hmono pSnap t
  rw [show interpolateSnapshots tGrid pSnap t =
      fun x ↦ (1 - θ) * pSnap i x + θ * pSnap k x from funext hform]
  exact ((hp_int i).const_mul _).add ((hp_int k).const_mul _)
/-- Probability normalization preservation under `interpolateSnapshots`. -/
theorem interpolateSnapshots_integral_eq_one {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    {pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hp_int : ∀ j, Integrable (pSnap j)) (hp_one : ∀ j, ∫ x, pSnap j x = 1) (t : ℝ) :
    ∫ x, interpolateSnapshots tGrid pSnap t x = 1 := by
  obtain ⟨i, k, θ, _, _, hform⟩ := interpolateSnapshots_convex_form hmono pSnap t
  rw [show interpolateSnapshots tGrid pSnap t =
      fun x ↦ (1 - θ) * pSnap i x + θ * pSnap k x from funext hform,
    integral_add ((hp_int i).const_mul _) ((hp_int k).const_mul _),
    integral_const_mul, integral_const_mul, hp_one i, hp_one k]; ring
/-- Linearity of observable expectation under snapshot interpolation on `(t_j, t_{j+1})`. -/
theorem interpolateSnapshots_expectation_eq {tGrid : Fin (K + 1) → ℝ} (hmono : Monotone tGrid)
    {pSnap : Fin (K + 1) → (EuclideanSpace ℝ (Fin d) → ℝ)} {O : EuclideanSpace ℝ (Fin d) → ℝ}
    (hO_int : ∀ k, Integrable (fun x ↦ O x * pSnap k x)) {j : Fin K} {t : ℝ}
    (ht1 : tGrid j.castSucc < t) (ht2 : t < tGrid j.succ) :
    ∫ x, O x * interpolateSnapshots tGrid pSnap t x =
      (1 - (t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)) *
          (∫ x, O x * pSnap j.castSucc x) +
        ((t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)) *
          (∫ x, O x * pSnap j.succ x) := by
  set θ := (t - tGrid j.castSucc) / (tGrid j.succ - tGrid j.castSucc)
  rw [show (fun x ↦ O x * interpolateSnapshots tGrid pSnap t x) =
      fun x ↦ (1 - θ) * (O x * pSnap j.castSucc x) + θ * (O x * pSnap j.succ x) from
      funext fun x ↦ by rw [interpolateSnapshots_of_mem_Ioo hmono pSnap ht1 ht2 x]; ring,
    integral_add ((hO_int j.castSucc).const_mul _) ((hO_int j.succ).const_mul _),
    integral_const_mul, integral_const_mul]

end SnapshotInterpolation

/-! ### 6. Application I: Observable Estimation and Product-Basis Contraction -/

section ObservableEstimation

/-- Identification of $\int O(x)\,p(x)\,d\mu$ with $\langle O, p \rangle_{L^2(\mu)}$. -/
theorem expectation_eq_L2_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {O p : X → ℝ} (hO : MemLp O 2 μ) (hp : MemLp p 2 μ) :
    Integrable (fun x ↦ O x * p x) μ ∧ ∫ x, O x * p x ∂μ = ⟪hO.toLp O, hp.toLp p⟫ := by
  have hint : Integrable (fun x ↦ O x * p x) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hO.toLp O) (hp.toLp p)).congr ?_
    filter_upwards [hO.coeFn_toLp, hp.coeFn_toLp] with x hx hy; rw [hx, hy]; simp [mul_comm]
  refine ⟨hint, ?_⟩; rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hO.coeFn_toLp, hp.coeFn_toLp] with x hx hy; rw [hx, hy]; simp [mul_comm]
/-- Inner product of two finite expansions in an orthonormal family equals contraction. -/
theorem L2_inner_orthonormal_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) {Φ : ι → E} (hΦ : Orthonormal ℝ Φ) (o c : ι → ℝ) :
    ⟪∑ i ∈ s, o i • Φ i, ∑ i ∈ s, c i • Φ i⟫ = ∑ i ∈ s, o i * c i := by
  simpa using hΦ.inner_sum o c s
/-- Pointwise observable-density contraction over any finite $L^2(\mu)$-orthonormal family. -/
theorem integral_orthonormal_expansion {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {Φ : ι → X → ℝ}
    (hΦ_mem : ∀ i ∈ s, MemLp (Φ i) 2 μ)
    (hΦ_orth : ∀ i ∈ s, ∀ j ∈ s, ∫ x, Φ i x * Φ j x ∂μ = if i = j then 1 else 0)
    (o c : ι → ℝ) {O p : X → ℝ} (hO : ∀ x, O x = ∑ i ∈ s, o i * Φ i x)
    (hp : ∀ x, p x = ∑ i ∈ s, c i * Φ i x) :
    Integrable (fun x ↦ O x * p x) μ ∧ ∫ x, O x * p x ∂μ = ∑ i ∈ s, o i * c i := by
  have hprod : (fun x ↦ O x * p x) =
      fun x ↦ ∑ i ∈ s, ∑ j ∈ s, (o i * c j) * (Φ i x * Φ j x) := by
    ext x; rw [hO x, hp x, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hmem : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x ↦ (o i * c j) * (Φ i x * Φ j x)) μ :=
    fun i hi j hj ↦ (expectation_eq_L2_inner (hΦ_mem i hi) (hΦ_mem j hj)).1.const_mul _
  have hint : Integrable (fun x ↦ O x * p x) μ := by
    rw [hprod]; exact integrable_fun_sum s fun i hi ↦ integrable_fun_sum s fun j hj ↦ hmem i hi j hj
  refine ⟨hint, ?_⟩
  rw [hprod, integral_finsetSum _ fun i hi ↦ integrable_fun_sum s fun j hj ↦ hmem i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hmem i hi j hj]
  trans ∑ j ∈ s, (o i * c j) * (if i = j then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [integral_const_mul, hΦ_orth i hi j hj]
  · simp [hi]
/-- Orthonormality of univariate product basis functions $\Phi_\alpha(x) = \prod_k \psi_k(\alpha_k,
x_k)$ with respect to $\mu_0^{\otimes d}$. -/
theorem integral_productBasis_inner {d : ℕ} {μ₀ : Measure ℝ} [SigmaFinite μ₀]
    (ψ : Fin d → ℕ → ℝ → ℝ)
    (hψ_orth : ∀ k m n, ∫ t, ψ k m t * ψ k n t ∂μ₀ = if m = n then 1 else 0) (α γ : Fin d → ℕ) :
    ∫ x : Fin d → ℝ, (∏ k : Fin d, ψ k (α k) (x k)) * (∏ k : Fin d, ψ k (γ k) (x k))
        ∂(Measure.pi fun _ : Fin d ↦ μ₀) = if α = γ then 1 else 0 := by
  rw [show (fun x : Fin d → ℝ ↦ (∏ k : Fin d, ψ k (α k) (x k)) *
        (∏ k : Fin d, ψ k (γ k) (x k))) = fun x ↦ ∏ k : Fin d, (ψ k (α k) (x k) *
      ψ k (γ k) (x k)) from funext fun x ↦ Finset.prod_mul_distrib.symm,
    integral_fin_nat_prod_eq_prod (μ := fun _ : Fin d ↦ μ₀) (fun k t ↦ ψ k (α k) t * ψ k (γ k) t)]
  simp_rw [hψ_orth]; by_cases h : α = γ
  · subst h; simp
  · simp only [h, ↓reduceIte]; apply Finset.prod_eq_zero_iff.mpr; by_contra hne; push Not at hne
    exact h (funext fun k ↦ by
      by_contra hkn; have := hne k (Finset.mem_univ k); simp [hkn] at this)
/-- Square-integrability of tensor-product basis functions on $\mathbb{R}^d$. -/
theorem memLp_productBasis {d : ℕ} (ψ : Fin d → ℕ → ℝ → ℝ)
    (hψ_mem : ∀ k m, MemLp (ψ k m) 2 (volume : Measure ℝ)) (α : Fin d → ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, ψ k (α k) (x k)) 2 volume := by
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hm : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ ∏ k : Fin d, ψ k (α k) (y k))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦
      (hψ_mem k (α k)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) k)
  have hprod_mem : MemLp (fun y : Fin d → ℝ ↦ ∏ k : Fin d, ψ k (α k) (y k)) 2
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    rw [memLp_two_iff_integrable_sq hm, show (fun y : Fin d → ℝ ↦ (∏ k : Fin d,
        ψ k (α k) (y k)) ^ 2) = fun y ↦ ∏ k : Fin d, (ψ k (α k) (y k)) ^ 2 from
      funext fun y ↦ by simp [Finset.prod_pow]]
    exact Integrable.fintype_prod fun k ↦ (hψ_mem k (α k)).integrable_sq
  exact hprod_mem.comp_measurePreserving he
private lemma integral_productBasis_euclidean {d : ℕ} (ψ : Fin d → ℕ → ℝ → ℝ)
    (hψ_orth : ∀ k m n, ∫ t, ψ k m t * ψ k n t = if m = n then 1 else 0) (α γ : Fin d → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (∏ k : Fin d, ψ k (α k) (x k)) * (∏ k : Fin d, ψ k (γ k) (x k)) =
      if α = γ then 1 else 0 := by
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (∏ k : Fin d, ψ k (α k) (x k)) *
        (∏ k : Fin d, ψ k (γ k) (x k))) = fun x ↦ (fun y : Fin d → ℝ ↦
      (∏ k : Fin d, ψ k (α k) (y k)) * (∏ k : Fin d, ψ k (γ k) (y k)))
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) from rfl, he.integral_comp' (g := fun y ↦
    (∏ k : Fin d, ψ k (α k) (y k)) * (∏ k : Fin d, ψ k (γ k) (y k)))]
  exact integral_productBasis_inner ψ hψ_orth α γ
/-- $L^2(\mathbb{R}^d)$ orthonormality of univariate tensor-product basis functions. -/
theorem orthonormal_productBasis {d : ℕ} (ψ : Fin d → ℕ → ℝ → ℝ)
    (hψ_mem : ∀ k m, MemLp (ψ k m) 2 (volume : Measure ℝ))
    (hψ_orth : ∀ k m n, ∫ t, ψ k m t * ψ k n t = if m = n then 1 else 0) :
    Orthonormal ℝ (fun α : Fin d → ℕ ↦ (memLp_productBasis ψ hψ_mem α).toLp _) := by
  rw [orthonormal_iff_ite]; intro α γ
  rw [← (expectation_eq_L2_inner (memLp_productBasis ψ hψ_mem α)
      (memLp_productBasis ψ hψ_mem γ)).2]
  exact integral_productBasis_euclidean ψ hψ_orth α γ
/-- Contraction of tensor-product observable and density expansions over $\mathbb{R}^d$. -/
theorem integral_productBasis_contraction {d : ℕ} (S : Finset (Fin d → ℕ))
    (ψ : Fin d → ℕ → ℝ → ℝ) (hψ_mem : ∀ k m, MemLp (ψ k m) 2 (volume : Measure ℝ))
    (hψ_orth : ∀ k m n, ∫ t, ψ k m t * ψ k n t = if m = n then 1 else 0)
    (o c : (Fin d → ℕ) → ℝ) {O p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hO : ∀ x, O x = ∑ α ∈ S, o α * ∏ k : Fin d, ψ k (α k) (x k))
    (hp : ∀ x, p x = ∑ α ∈ S, c α * ∏ k : Fin d, ψ k (α k) (x k)) :
    Integrable (fun x ↦ O x * p x) ∧ ∫ x, O x * p x = ∑ α ∈ S, o α * c α :=
  integral_orthonormal_expansion S (fun α _ ↦ memLp_productBasis ψ hψ_mem α)
    (fun α _ γ _ ↦ integral_productBasis_euclidean ψ hψ_orth α γ) o c hO hp

end ObservableEstimation

/-! ### 7. Application II: Prefix Marginals, Sequential Conditionals, and Chain Rule -/
section SequentialConditioning

/-- Concatenate a prefix `a : Fin k → ℝ` and suffix `b : Fin (d - k) → ℝ` into `Fin d → ℝ`. -/
def combinePrefixSuffix {d k : ℕ} (hk : k ≤ d)
    (a : Fin k → ℝ) (b : Fin (d - k) → ℝ) : Fin d → ℝ :=
  fun i ↦ if h : i.1 < k then a ⟨i.1, h⟩ else b ⟨i.1 - k, by omega⟩
/-- Marginal density on the first `k` coordinates by integrating out the remaining `d - k`. -/
def prefixMarginal {d : ℕ} (p : (Fin d → ℝ) → ℝ) (k : ℕ) (hk : k ≤ d) (a : Fin k → ℝ) : ℝ :=
  ∫ b : Fin (d - k) → ℝ, p (combinePrefixSuffix hk a b)
/-- Definitional unfolding of `prefixMarginal`. -/
theorem prefixMarginal_def {d : ℕ} (p : (Fin d → ℝ) → ℝ) (k : ℕ) (hk : k ≤ d) (a : Fin k → ℝ) :
    prefixMarginal p k hk a = ∫ b : Fin (d - k) → ℝ, p (combinePrefixSuffix hk a b) := rfl
/-- One-step sequential conditional density $p(x_k \mid x_{<k}) = p(x_{\le k}) / p(x_{<k})$. -/
def seqConditionalDensity {d : ℕ} (p : (Fin d → ℝ) → ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (a : Fin k → ℝ) (x_k : ℝ) : ℝ :=
  prefixMarginal p (k + 1) hk (Fin.snoc a x_k) / prefixMarginal p k (Nat.le_of_succ_le hk) a
/-- Definitional unfolding of `seqConditionalDensity`. -/
theorem seqConditionalDensity_def {d : ℕ} (p : (Fin d → ℝ) → ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (a : Fin k → ℝ) (x_k : ℝ) : seqConditionalDensity p k hk a x_k =
      prefixMarginal p (k + 1) hk (Fin.snoc a x_k) /
        prefixMarginal p k (Nat.le_of_succ_le hk) a := rfl
/-- Zero-coordinate marginal equals total integral $\int p$. -/
theorem prefixMarginal_zero {d : ℕ} (p : (Fin d → ℝ) → ℝ) (a : Fin 0 → ℝ) :
    prefixMarginal p 0 (Nat.zero_le d) a = ∫ x : Fin d → ℝ, p x := by
  rw [prefixMarginal_def, show (fun b : Fin (d - 0) → ℝ ↦
      p (combinePrefixSuffix (Nat.zero_le d) a b)) = p from
    funext fun b ↦ congrArg p (funext fun i ↦ by simp [combinePrefixSuffix])]
/-- Full-coordinate prefix marginal recovers `p` pointwise. -/
theorem prefixMarginal_self {d : ℕ} (p : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    prefixMarginal p d (le_refl d) x = p x := by
  rw [prefixMarginal_def, show (fun b : Fin (d - d) → ℝ ↦
      p (combinePrefixSuffix (le_refl d) x b)) = fun _ ↦ p x from
    funext fun b ↦ congrArg p (funext fun i ↦ by simp [combinePrefixSuffix, i.isLt])]
  have _ : IsEmpty (Fin (d - d)) := ⟨fun i ↦ by have := i.isLt; omega⟩
  rw [integral_const, smul_eq_mul, Measure.real_def]
  change ((Measure.pi fun _ : Fin (d - d) ↦ (volume : Measure ℝ)) univ).toReal * p x = p x
  rw [Measure.pi_empty_univ]; simp
/-- Nonvanishing of `prefixMarginal` implies integrability of its suffix slice. -/
theorem integrable_slice_of_prefixMarginal_ne_zero {d k : ℕ} {p : (Fin d → ℝ) → ℝ}
    {hk : k ≤ d} {a : Fin k → ℝ} (hne : prefixMarginal p k hk a ≠ 0) :
    Integrable (fun b : Fin (d - k) → ℝ ↦ p (combinePrefixSuffix hk a b)) := by
  by_contra hnot; exact hne (integral_undef hnot)
/-- Disintegration / marginal consistency for `prefixMarginal`. -/
theorem integral_prefixMarginal_snoc {d k : ℕ} {p : (Fin d → ℝ) → ℝ} {hk : k + 1 ≤ d}
    {a : Fin k → ℝ} (hint : Integrable (fun b : Fin (d - k) → ℝ ↦
      p (combinePrefixSuffix (Nat.le_of_succ_le hk) a b))) :
    Integrable (fun x_k : ℝ ↦ prefixMarginal p (k + 1) hk (Fin.snoc a x_k)) ∧
      ∫ x_k : ℝ, prefixMarginal p (k + 1) hk (Fin.snoc a x_k) =
        prefixMarginal p k (Nat.le_of_succ_le hk) a := by
  let m := d - (k + 1); have hm : m + 1 = d - k := by omega
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin (d - k) ↦ ℝ) (finCongr hm)
  let e := e₁.symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  have he : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (d - k) ↦ ℝ) (finCongr hm)).symm.trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  have hcomb : ∀ (x_k : ℝ) (b' : Fin m → ℝ),
      combinePrefixSuffix (Nat.le_of_succ_le hk) a (e.symm (x_k, b')) =
        combinePrefixSuffix hk (Fin.snoc a x_k) b' := by
    intro x_k b'; ext i
    change (if h : i.1 < k then a ⟨i.1, h⟩ else
      (e₁ ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (x_k, b'))) ⟨i.1 - k, by omega⟩) = _
    have he1 : e₁ ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (x_k, b')) =
        Equiv.piCongrLeft (fun _ : Fin (d - k) ↦ ℝ) (finCongr hm) (Fin.cons x_k b') := by
      dsimp [e₁]; rw [MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      congr 1; ext j; cases j using Fin.cases <;> simp
    rw [he1]; by_cases hlt : i.1 < k
    · simp [combinePrefixSuffix, hlt, Nat.lt_succ_of_lt hlt, Fin.snoc]
    · by_cases heq : i.1 = k
      · have h0 : (⟨i.1 - k, by omega⟩ : Fin (d - k)) = finCongr hm 0 := by ext; simp [heq]
        simp only [hlt, ↓reduceDIte]; rw [h0, Equiv.piCongrLeft_apply_apply, Fin.cons_zero]
        simp [combinePrefixSuffix, heq, Fin.snoc]
      · have hgt : ¬ i.1 < k + 1 := by omega
        let idx : Fin m := ⟨i.1 - (k + 1), by omega⟩
        have hsuc : (⟨i.1 - k, by omega⟩ : Fin (d - k)) = finCongr hm (Fin.succ idx) := by
          ext; simp [idx]; omega
        simp only [hlt, ↓reduceDIte]; rw [hsuc, Equiv.piCongrLeft_apply_apply, Fin.cons_succ]
        simp [combinePrefixSuffix, hgt, idx]
  have hprod_int : Integrable (fun q : ℝ × (Fin m → ℝ) ↦
      p (combinePrefixSuffix hk (Fin.snoc a q.1) q.2))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    rw [show (fun q : ℝ × (Fin m → ℝ) ↦ p (combinePrefixSuffix hk (Fin.snoc a q.1) q.2)) =
        fun q ↦ p (combinePrefixSuffix (Nat.le_of_succ_le hk) a (e.symm q)) from
      funext fun q ↦ by rw [hcomb q.1 q.2], ← Measure.volume_eq_prod]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  refine ⟨hprod_int.integral_prod_left, ?_⟩
  rw [prefixMarginal_def, ← he.symm.integral_comp', Measure.volume_eq_prod,
    show (fun q : ℝ × (Fin m → ℝ) ↦ p (combinePrefixSuffix (Nat.le_of_succ_le hk) a (e.symm q))) =
      fun q ↦ p (combinePrefixSuffix hk (Fin.snoc a q.1) q.2) from
      funext fun q ↦ congrArg p (hcomb q.1 q.2), integral_prod _ hprod_int]; rfl
/-- Nonnegativity of sequential conditional densities. -/
theorem seqConditionalDensity_nonneg {d k : ℕ} {p : (Fin d → ℝ) → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hk : k + 1 ≤ d) (a : Fin k → ℝ) (x_k : ℝ) : 0 ≤ seqConditionalDensity p k hk a x_k :=
  div_nonneg (integral_nonneg fun _ ↦ hp_nonneg _) (integral_nonneg fun _ ↦ hp_nonneg _)
/-- Every sequential conditional density integrates to `1` over `x_k : ℝ`. -/
theorem integral_seqConditionalDensity_eq_one {d k : ℕ} {p : (Fin d → ℝ) → ℝ} (hk : k + 1 ≤ d)
    {a : Fin k → ℝ} (hne : prefixMarginal p k (Nat.le_of_succ_le hk) a ≠ 0) :
    ∫ x_k : ℝ, seqConditionalDensity p k hk a x_k = 1 := by
  have hint := integrable_slice_of_prefixMarginal_ne_zero hne
  simp only [seqConditionalDensity_def, integral_div]
  rw [(integral_prefixMarginal_snoc hint).2, div_self hne]
/-- Telescoping partial product of sequential conditionals recovers the `m`-coordinate marginal. -/
theorem prod_seqConditionalDensity_partial_eq {d : ℕ} (p : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ∀ m (hm : m ≤ d), (∀ (k : ℕ) (hk : k < m),
      prefixMarginal p k (by omega) (fun i : Fin k ↦ x ⟨i.1, by omega⟩) ≠ 0) →
    prefixMarginal p 0 (Nat.zero_le d) ![] * ∏ k : Fin m, seqConditionalDensity p k.1 (by omega)
        (fun i : Fin k.1 ↦ x ⟨i.1, by omega⟩) (x ⟨k.1, by omega⟩) =
      prefixMarginal p m hm (fun i : Fin m ↦ x ⟨i.1, by omega⟩)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; congr 1; ext i; exact Fin.elim0 i
  | m + 1, hm, hpos => by
    have ih := prod_seqConditionalDensity_partial_eq p x m (Nat.le_of_succ_le hm)
      fun k hk ↦ hpos k (Nat.lt_succ_of_lt hk)
    rw [Fin.prod_univ_castSucc, ← mul_assoc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, seqConditionalDensity_def, mul_div_cancel₀ _ (hpos m (Nat.lt_succ_self m))]
    congr 1; ext i; by_cases hi : i.1 < m
    · simp [Fin.snoc, hi]
    · have him : i.1 = m := by omega
      simp [Fin.snoc, him]
/-- **Sequential conditioning chain rule**: for $\int p = 1$ with nonvanishing prefix marginals,
$\prod_{k=0}^{d-1} p(x_k \mid x_{<k}) = p(x)$. -/
theorem prod_seqConditionalDensity_eq {d : ℕ} {p : (Fin d → ℝ) → ℝ}
    (hp_one : ∫ y : Fin d → ℝ, p y = 1) {x : Fin d → ℝ}
    (hpos : ∀ (k : ℕ) (hk : k < d),
      prefixMarginal p k hk.le (fun i : Fin k ↦ x ⟨i.1, by omega⟩) ≠ 0) :
    ∏ k : Fin d, seqConditionalDensity p k.1 k.isLt
      (fun i : Fin k.1 ↦ x ⟨i.1, by omega⟩) (x k) = p x := by
  have h := prod_seqConditionalDensity_partial_eq p x d (le_refl d) hpos
  rw [prefixMarginal_zero, hp_one, one_mul, show (fun i : Fin d ↦ x ⟨i.1, i.isLt⟩) = x from rfl,
    prefixMarginal_self] at h; exact h

end SequentialConditioning

/-! ### 8. Section 3.1 Extensions: Generalized and Nonlinear Fokker-Planck Equations -/
section GeneralizedAndNonlinearFokkerPlanck
variable {d : ℕ}

/-- Generalized Itô Fokker-Planck operator for $\mathrm{d}X_t = -f(X_t)\,\mathrm{d}t +
\sigma(X_t)\,\mathrm{d}B_t$. -/
def generalFokkerPlanckRHS (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ p y • f y) x + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    eucHessian i j (fun y ↦ (∑ k : Fin d, σ y i k * σ y j k) * p y) x
/-- Definitional unfolding of `generalFokkerPlanckRHS`. -/
theorem generalFokkerPlanckRHS_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    generalFokkerPlanckRHS f σ p = fun x ↦ eucDiv (fun y ↦ p y • f y) x +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        eucHessian i j (fun y ↦ (∑ k : Fin d, σ y i k * σ y j k) * p y) x := rfl
/-- Backward generator $\mathcal{L}\varphi = -\langle f, \nabla\varphi \rangle +
\frac{1}{2}\sum_{i,j,k}\sigma_{ik}\sigma_{jk}\partial_{x_i x_j}\varphi$ for general Itô SDEs. -/
def generalItoGenerator (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪f x, eucGrad φ x⟫ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    (∑ k : Fin d, σ x i k * σ x j k) * eucHessian i j φ x
/-- Definitional unfolding of `generalItoGenerator`. -/
theorem generalItoGenerator_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    generalItoGenerator f σ φ = fun x ↦ -⟪f x, eucGrad φ x⟫ + (1 / 2 : ℝ) *
      ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ x i k * σ x j k) * eucHessian i j φ x := rfl
/-- Unscaled diffusion operator omitting the Itô $\frac{1}{2}$ factor (as written in Section 3.1
of `arXiv:2312.07455`). -/
def unscaledGeneralFokkerPlanckRHS (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ p y • f y) x + ∑ i : Fin d, ∑ j : Fin d,
    eucHessian i j (fun y ↦ (∑ k : Fin d, σ y i k * σ y j k) * p y) x
private lemma differentiableAt_generalAdjointFlux_coord
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {p φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ∀ i : Fin d, ∀ x, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hσ_diff : ∀ i j k : Fin d, ContDiff ℝ 2 (fun y ↦ σ y i k * σ y j k))
    (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦ (-(φ y * p y) • f y + (1 / 2 : ℝ) • WithLp.toLp 2 (fun r : Fin d ↦
      ∑ j : Fin d, ((∑ k : Fin d, σ y r k * σ y j k) * p y * eucPartial j φ y -
        φ y * eucPartial j (fun z ↦ (∑ k : Fin d, σ z r k * σ z j k) * p z) y))) i) x := by
  have hp_d := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hφ_d := (hφ.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hD : ∀ j, ContDiff ℝ 2 (fun y ↦ ∑ k : Fin d, σ y i k * σ y j k) :=
    fun j ↦ ContDiff.sum fun k _ ↦ hσ_diff i j k
  rw [show (fun y ↦ (-(φ y * p y) • f y + (1 / 2 : ℝ) • WithLp.toLp 2 (fun r : Fin d ↦
      ∑ j : Fin d, ((∑ k : Fin d, σ y r k * σ y j k) * p y * eucPartial j φ y -
        φ y * eucPartial j (fun z ↦ (∑ k : Fin d, σ z r k * σ z j k) * p z) y))) i) =
      fun y ↦ -(φ y * p y) * f y i + (1 / 2 : ℝ) * ∑ j : Fin d, ((∑ k : Fin d, σ y i k * σ y j k) *
        p y * eucPartial j φ y - φ y * eucPartial j (fun z ↦ (∑ k : Fin d, σ z i k * σ z j k) *
          p z) y) from funext fun y ↦ by simp [PiLp.add_apply, PiLp.smul_apply]]
  exact ((hφ_d.mul hp_d).neg.mul (hf_diff i x)).add ((DifferentiableAt.fun_sum
    (u := Finset.univ) fun j _ ↦ ((((hD j).contDiffAt (x := x)).differentiableAt
      (by norm_num)).mul hp_d |>.mul (differentiableAt_eucPartial hφ j x)).sub
      (hφ_d.mul (differentiableAt_eucPartial ((hD j).mul hp) j x))).const_mul _)
/-- Pointwise $L^2$ adjoint divergence identity for `generalItoGenerator` and
`generalFokkerPlanckRHS`. -/
theorem generalItoGenerator_adjoint_pointwise
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {p φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ∀ i : Fin d, ∀ x, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hσ_diff : ∀ i j k : Fin d, ContDiff ℝ 2 (fun y ↦ σ y i k * σ y j k))
    (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) :
    p x * generalItoGenerator f σ φ x - φ x * generalFokkerPlanckRHS f σ p x =
      eucDiv (fun y ↦ -(φ y * p y) • f y + (1 / 2 : ℝ) • WithLp.toLp 2 (fun i : Fin d ↦
        ∑ j : Fin d, ((∑ k : Fin d, σ y i k * σ y j k) * p y * eucPartial j φ y -
          φ y * eucPartial j (fun z ↦ (∑ k : Fin d, σ z i k * σ z j k) * p z) y))) x := by
  let D : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j y ↦ ∑ k, σ y i k * σ y j k
  have hDp_cd : ∀ i j, ContDiff ℝ 2 (fun y ↦ D i j y * p y) :=
    fun i j ↦ (ContDiff.sum fun k _ ↦ hσ_diff i j k).mul hp
  have hp_d := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hφ_d := (hφ.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hDp_d : ∀ i j, DifferentiableAt ℝ (fun z ↦ D i j z * p z) x :=
    fun i j ↦ ((hDp_cd i j).contDiffAt (x := x)).differentiableAt (by norm_num)
  let A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ -(φ y * p y) • f y
  let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ WithLp.toLp 2 fun i ↦
    ∑ j, (D i j y * p y * eucPartial j φ y - φ y * eucPartial j (fun z ↦ D i j z * p z) y)
  have hA_d : ∀ i, DifferentiableAt ℝ (fun y ↦ A y i) x := fun i ↦ by
    rw [show (fun y ↦ A y i) = fun y ↦ -(φ y * p y) * f y i from
      funext fun y ↦ by simp [A, PiLp.smul_apply]]; exact (hφ_d.mul hp_d).neg.mul (hf_diff i x)
  have hB_d : ∀ i, DifferentiableAt ℝ (fun y ↦ B y i) x := fun i ↦ DifferentiableAt.fun_sum
    (u := Finset.univ) fun j _ ↦ ((hDp_d i j).mul (differentiableAt_eucPartial hφ j x)).sub
      (hφ_d.mul (differentiableAt_eucPartial (hDp_cd i j) j x))
  have hdrift : eucDiv A x = -p x * ⟪f x, eucGrad φ x⟫ - φ x * eucDiv (fun y ↦ p y • f y) x := by
    have hpf : ∀ i, DifferentiableAt ℝ (fun y ↦ (p y • f y) i) x := fun i ↦ by
      rw [show (fun y ↦ (p y • f y) i) = fun y ↦ p y * f y i from
        funext fun y ↦ by simp [PiLp.smul_apply]]; exact hp_d.mul (hf_diff i x)
    rw [show A = fun y ↦ (-φ y) • (p y • f y) from funext fun y ↦ by ext i; simp [A]; ring,
      eucDiv_smul (u := fun y ↦ -φ y) hφ_d.neg hpf,
      show eucGrad (fun y ↦ -φ y) x = -eucGrad φ x by
        rw [show (fun y ↦ -φ y) = fun y ↦ (-1 : ℝ) * φ y from funext fun y ↦ by ring,
          eucGrad_const_mul (-1) hφ_d, neg_one_smul],
      inner_neg_left, inner_smul_right, real_inner_comm (eucGrad φ x) (f x)]; ring
  have hdiff : eucDiv B x = p x * ∑ i : Fin d, ∑ j : Fin d, D i j x * eucHessian i j φ x -
      φ x * ∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun z ↦ D i j z * p z) x := by
    have hterm : ∀ i : Fin d, eucPartial i (fun y ↦ B y i) x = ∑ j : Fin d,
        ((eucPartial i (fun z ↦ D i j z * p z) x * eucPartial j φ x + D i j x * p x *
          eucHessian i j φ x) - (eucPartial i φ x * eucPartial j (fun z ↦ D i j z * p z) x +
          φ x * eucHessian i j (fun z ↦ D i j z * p z) x)) := fun i ↦ by
      rw [eucPartial_finsetSum Finset.univ i (u := fun j y ↦ D i j y * p y * eucPartial j φ y -
          φ y * eucPartial j (fun z ↦ D i j z * p z) y) fun j _ ↦
        ((hDp_d i j).mul (differentiableAt_eucPartial hφ j x)).sub
          (hφ_d.mul (differentiableAt_eucPartial (hDp_cd i j) j x))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eucPartial_sub i (u := fun y ↦ D i j y * p y * eucPartial j φ y)
          (v := fun y ↦ φ y * eucPartial j (fun z ↦ D i j z * p z) y)
          ((hDp_d i j).mul (differentiableAt_eucPartial hφ j x))
          (hφ_d.mul (differentiableAt_eucPartial (hDp_cd i j) j x)),
        eucPartial_mul i (hDp_d i j) (differentiableAt_eucPartial hφ j x),
        eucPartial_mul i hφ_d (differentiableAt_eucPartial (hDp_cd i j) j x),
        eucHessian_apply, eucHessian_apply]
    rw [eucDiv_apply]; simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcancel : (∑ i : Fin d, ∑ j : Fin d, eucPartial i (fun z ↦ D i j z * p z) x *
          eucPartial j φ x) =
        ∑ i : Fin d, ∑ j : Fin d, eucPartial i φ x * eucPartial j (fun z ↦ D i j z * p z) x := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun z ↦ D i j z * p z) = fun z ↦ D j i z * p z from
        funext fun z ↦ by simp [D, mul_comm], mul_comm]
    rw [hcancel, Finset.mul_sum, Finset.mul_sum,
      show (∑ i : Fin d, ∑ j : Fin d, D i j x * p x * eucHessian i j φ x) =
        ∑ i : Fin d, p x * ∑ j : Fin d, D i j x * eucHessian i j φ x from Finset.sum_congr rfl
        fun i _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      show (∑ i : Fin d, ∑ j : Fin d, φ x * eucHessian i j (fun z ↦ D i j z * p z) x) =
        ∑ i : Fin d, φ x * ∑ j : Fin d, eucHessian i j (fun z ↦ D i j z * p z) x from
        Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]]; ring
  rw [eucDiv_add hA_d (fun i ↦ (hB_d i).const_smul _), eucDiv_const_smul _ hB_d,
    hdrift, hdiff, generalItoGenerator, generalFokkerPlanckRHS]; dsimp only [D]; ring
/-- Integrated $L^2(\mathbb{R}^d)$ adjoint identity for `generalItoGenerator` and
`generalFokkerPlanckRHS`. -/
theorem integral_mul_generalItoGenerator_eq
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {p φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ∀ i : Fin d, ∀ x, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hσ_diff : ∀ i j k : Fin d, ContDiff ℝ 2 (fun y ↦ σ y i k * σ y j k))
    (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ)
    (hL : Integrable (fun x ↦ p x * generalItoGenerator f σ φ x))
    (hR : Integrable (fun x ↦ φ x * generalFokkerPlanckRHS f σ p x))
    (hF_int : ∀ i : Fin d, Integrable (fun x ↦ (-(φ x * p x) • f x + (1 / 2 : ℝ) •
      WithLp.toLp 2 (fun r : Fin d ↦ ∑ j : Fin d, ((∑ k : Fin d, σ x r k * σ x j k) * p x *
        eucPartial j φ x - φ x * eucPartial j (fun z ↦
          (∑ k : Fin d, σ z r k * σ z j k) * p z) x))) i))
    (hF_div_int : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i (fun y ↦ (-(φ y * p y) • f y +
      (1 / 2 : ℝ) • WithLp.toLp 2 (fun r : Fin d ↦ ∑ j : Fin d, ((∑ k : Fin d, σ y r k * σ y j k) *
        p y * eucPartial j φ y - φ y * eucPartial j (fun z ↦
          (∑ k : Fin d, σ z r k * σ z j k) * p z) y))) i) x)) :
    ∫ x, p x * generalItoGenerator f σ φ x = ∫ x, φ x * generalFokkerPlanckRHS f σ p x := by
  rw [← sub_eq_zero, ← integral_sub hL hR,
    show (fun x ↦ p x * generalItoGenerator f σ φ x - φ x * generalFokkerPlanckRHS f σ p x) =
      eucDiv _ from funext (generalItoGenerator_adjoint_pointwise hf_diff hσ_diff hp hφ)]
  exact integral_eucDiv_eq_zero
    (differentiableAt_generalAdjointFlux_coord hf_diff hσ_diff hp hφ) hF_int hF_div_int
private lemma langevin_diffusion_coeff {β : ℝ} (hβ : 0 < β) (i j : Fin d) :
    (∑ k : Fin d, (if i = k then Real.sqrt (2 * β⁻¹) else 0) *
        (if j = k then Real.sqrt (2 * β⁻¹) else 0)) = if i = j then 2 * β⁻¹ else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, Real.mul_self_sqrt (by positivity : 0 ≤ 2 * β⁻¹)]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1 h2
    · exact (hij (h1.trans h2.symm)).elim
    all_goals simp
/-- `generalFokkerPlanckRHS` specializes to `fokkerPlanckRHS` when
$\sigma = \sqrt{2\beta^{-1}}I_d$. -/
theorem generalFokkerPlanckRHS_langevin (V : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ} (hβ : 0 < β)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 2 p) (x : EuclideanSpace ℝ (Fin d)) :
    generalFokkerPlanckRHS (eucGrad V) (fun _ i k ↦ if i = k then Real.sqrt (2 * β⁻¹) else 0) p x =
      fokkerPlanckRHS V β p x := by
  rw [generalFokkerPlanckRHS, fokkerPlanckRHS_apply]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦
      (∑ k : Fin d, (if i = k then Real.sqrt (2 * β⁻¹) else 0) *
        (if j = k then Real.sqrt (2 * β⁻¹) else 0)) * p y) x) = 2 * β⁻¹ * eucLaplacian p x := by
    simp_rw [langevin_diffusion_coeff hβ,
      fun i j ↦ eucHessian_const_mul (if i = j then 2 * β⁻¹ else 0) hp i j x]
    simp [eucLaplacian_apply, Finset.mul_sum]
  rw [hsum]; ring
/-- `generalItoGenerator` specializes to `langevinGenerator` for isotropic Langevin diffusion. -/
theorem generalItoGenerator_langevin (V : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ} (hβ : 0 < β)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    generalItoGenerator (eucGrad V) (fun _ i k ↦ if i = k then Real.sqrt (2 * β⁻¹) else 0) φ x =
      langevinGenerator V β φ x := by
  rw [generalItoGenerator, langevinGenerator_apply]; simp_rw [langevin_diffusion_coeff hβ]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    ← eucLaplacian_apply]; ring
/-- On the isotropic Langevin SDE, `unscaledGeneralFokkerPlanckRHS` doubles the diffusivity. -/
theorem unscaledGeneralFokkerPlanckRHS_langevin (V : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ}
    (hβ : 0 < β) {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 2 p)
    (x : EuclideanSpace ℝ (Fin d)) : unscaledGeneralFokkerPlanckRHS (eucGrad V)
      (fun _ i k ↦ if i = k then Real.sqrt (2 * β⁻¹) else 0) p x =
      fokkerPlanckRHS V β p x + β⁻¹ * eucLaplacian p x := by
  have hgen := generalFokkerPlanckRHS_langevin V hβ hp x
  rw [generalFokkerPlanckRHS, fokkerPlanckRHS_apply] at hgen
  rw [unscaledGeneralFokkerPlanckRHS, fokkerPlanckRHS_apply]; linarith
/-- Witness showing the unscaled Section 3.1 operator fails stationarity on the isotropic OU Gibbs
weight whenever `0 < d`, whereas `fokkerPlanckRHS` and `generalFokkerPlanckRHS` vanish. -/
theorem unscaledGeneralFokkerPlanckRHS_ouGibbs_ne_zero (hd : 0 < d) :
    let V : EuclideanSpace ℝ (Fin d) → ℝ := ouQuadraticPotential
    let σ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun _ i k ↦ if i = k then Real.sqrt 2 else 0
    let p : EuclideanSpace ℝ (Fin d) → ℝ := gibbsUnnormalizedDensity V 1
    fokkerPlanckRHS V 1 p 0 = 0 ∧ generalFokkerPlanckRHS (eucGrad V) σ p 0 = 0 ∧
      unscaledGeneralFokkerPlanckRHS (eucGrad V) σ p 0 = -(d : ℝ) ∧
      unscaledGeneralFokkerPlanckRHS (eucGrad V) σ p 0 ≠ 0 := by
  intro V σ p; have hV := contDiff_ouQuadraticPotential (d := d) 2
  have hp := contDiff_gibbsUnnormalizedDensity hV 1
  have hfp := fokkerPlanckRHS_gibbsUnnormalizedDensity hV one_pos 0
  have hσ_eq : σ = fun _ i k ↦ if i = k then Real.sqrt (2 * (1 : ℝ)⁻¹) else 0 := by simp [σ]
  have hgen : generalFokkerPlanckRHS (eucGrad V) σ p 0 = 0 := by
    rw [hσ_eq, generalFokkerPlanckRHS_langevin V one_pos hp 0, hfp]
  have hlap : eucLaplacian p 0 = -(d : ℝ) := by
    have hgrad_p : eucGrad p = fun y ↦ (-p y) • y := funext fun y ↦ by
      rw [show p = gibbsUnnormalizedDensity V 1 from rfl,
        eucGrad_gibbsUnnormalizedDensity ((hV.contDiffAt (x := y)).differentiableAt (by norm_num))
          1, eucGrad_ouQuadraticPotential]
      simp [V, gibbsUnnormalizedDensity_apply, ouQuadraticPotential_apply]
    have hdiv_id : eucDiv (fun y : EuclideanSpace ℝ (Fin d) ↦ y) 0 = d := by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ y) = eucGrad (ouQuadraticPotential (d := d)) from
          funext fun y ↦ (eucGrad_ouQuadraticPotential y).symm,
        ← eucLaplacian_eq_eucDiv_eucGrad, eucLaplacian_ouQuadraticPotential]
    rw [eucLaplacian_eq_eucDiv_eucGrad, hgrad_p,
      eucDiv_smul (u := fun y ↦ -p y) ((hp.contDiffAt (x := 0)).differentiableAt (by norm_num)).neg
        fun i ↦ (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt, hdiv_id]; simp [p, V]
  have hunsc : unscaledGeneralFokkerPlanckRHS (eucGrad V) σ p 0 = -(d : ℝ) := by
    rw [hσ_eq, unscaledGeneralFokkerPlanckRHS_langevin V one_pos hp 0, hfp, inv_one, one_mul,
      zero_add, hlap]
  refine ⟨hfp, hgen, hunsc, ?_⟩; rw [hunsc]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')
/-- Differential Boltzmann entropy $\int_{\mathbb{R}^d} p(x)\,\ln p(x)\,dx$. -/
def boltzmannEntropy (p : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x, p x * Real.log (p x)
/-- Helmholtz / Wasserstein free energy $F(p) = E(p) + \beta^{-1} \int p(x)\,\ln p(x)\,dx$. -/
def freeEnergy (E : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := E p + β⁻¹ * boltzmannEntropy p
/-- Linear potential energy $E_V(p) = \int V(x)\,p(x)\,dx$. -/
def linearEnergy (V p : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x, V x * p x
/-- Nonlinear Fokker-Planck operator
$\partial_t p = \nabla \cdot (p \nabla \frac{\delta E}{\delta p}) + \beta^{-1} \Delta p$. -/
def nonlinearFokkerPlanckRHS (dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ p y • eucGrad (dE p) y) x + β⁻¹ * eucLaplacian p x
/-- Definitional unfolding of `nonlinearFokkerPlanckRHS`. -/
theorem nonlinearFokkerPlanckRHS_def
    (dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : nonlinearFokkerPlanckRHS dE β p =
      fun x ↦ eucDiv (fun y ↦ p y • eucGrad (dE p) y) x + β⁻¹ * eucLaplacian p x := rfl
/-- First Gateaux variation of `linearEnergy V` along `p + ε h` equals $\int V(x)\,h(x)\,dx$. -/
theorem hasDerivAt_linearEnergy {V p h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Integrable (fun x ↦ V x * p x)) (hh : Integrable (fun x ↦ V x * h x)) :
    HasDerivAt (fun ε : ℝ ↦ linearEnergy V (fun x ↦ p x + ε * h x)) (∫ x, V x * h x) 0 := by
  have heq : (fun ε : ℝ ↦ linearEnergy V (fun x ↦ p x + ε * h x)) =
      fun ε ↦ (∫ x, V x * p x) + ε * (∫ x, V x * h x) := funext fun ε ↦ by
    rw [linearEnergy, show (fun x ↦ V x * (p x + ε * h x)) =
      fun x ↦ V x * p x + ε * (V x * h x) from funext fun x ↦ by ring,
      integral_add hp (hh.const_mul ε), integral_const_mul]
  rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (∫ x, V x * p x)
/-- Specialization of `nonlinearFokkerPlanckRHS` to linear energy recovers `fokkerPlanckRHS`. -/
theorem nonlinearFokkerPlanckRHS_eq_fokkerPlanckRHS
    {dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {V p : EuclideanSpace ℝ (Fin d) → ℝ} (hdE : dE p = V) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearFokkerPlanckRHS dE β p x = fokkerPlanckRHS V β p x := by
  rw [nonlinearFokkerPlanckRHS, hdE, fokkerPlanckRHS_apply]
/-- Chemical-potential flux identity:
$p \nabla(\frac{\delta E}{\delta p} + \beta^{-1}\ln p) = p\nabla\frac{\delta E}{\delta p} +
\beta^{-1}\nabla p$. -/
theorem chemicalPotential_flux_eq_langevinFlux
    {dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p x)
    (hp_diff : DifferentiableAt ℝ p x) (hdE_diff : DifferentiableAt ℝ (dE p) x) (β : ℝ) :
    p x • eucGrad (fun y ↦ dE p y + β⁻¹ * Real.log (p y)) x = langevinFlux (dE p) β p x := by
  have hlog_d : DifferentiableAt ℝ (fun y ↦ Real.log (p y)) x :=
    (Real.differentiableAt_log hp_pos.ne').comp x hp_diff
  have hgrad_log : eucGrad (fun y ↦ Real.log (p y)) x = (p x)⁻¹ • eucGrad p x := by
    rw [eucGrad_comp_scalar (Real.differentiableAt_log hp_pos.ne') hp_diff, Real.deriv_log]
  rw [eucGrad_add hdE_diff (hlog_d.const_mul β⁻¹), eucGrad_const_mul β⁻¹ hlog_d, hgrad_log,
    smul_add, smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hp_pos.ne', one_mul,
    langevinFlux_apply]
/-- Wasserstein gradient-flow form of the nonlinear Fokker-Planck operator. -/
theorem nonlinearFokkerPlanckRHS_eq_wassersteinGradientFlow
    {dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hdE : ContDiff ℝ 2 (dE p)) (hp : ContDiff ℝ 2 p)
    (hp_pos : ∀ y, 0 < p y) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearFokkerPlanckRHS dE β p x =
      eucDiv (fun y ↦ p y • eucGrad (fun z ↦ dE p z + β⁻¹ * Real.log (p z)) y) x := by
  rw [show (fun y ↦ p y • eucGrad (fun z ↦ dE p z + β⁻¹ * Real.log (p z)) y) =
      langevinFlux (dE p) β p from funext fun y ↦ chemicalPotential_flux_eq_langevinFlux (hp_pos y)
        ((hp.contDiffAt (x := y)).differentiableAt (by norm_num))
        ((hdE.contDiffAt (x := y)).differentiableAt (by norm_num)) β,
    ← fokkerPlanckRHS_eq_eucDiv_langevinFlux hdE hp β x, nonlinearFokkerPlanckRHS,
    fokkerPlanckRHS_apply]
private lemma differentiableAt_freeEnergyFlux_coord
    {dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hdE : ContDiff ℝ 2 (dE p)) (hp : ContDiff ℝ 2 p)
    (hp_pos : ∀ y, 0 < p y) (β : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦
      ((dE p y + β⁻¹ * (Real.log (p y) + 1)) • langevinFlux (dE p) β p y) i) x := by
  have hdE_d := (hdE.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hp_d := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hμ₁ : DifferentiableAt ℝ (fun y ↦ dE p y + β⁻¹ * (Real.log (p y) + 1)) x := hdE_d.add
    ((((Real.differentiableAt_log (hp_pos x).ne').comp x hp_d).add
      (differentiableAt_const _)).const_mul β⁻¹)
  rw [show (fun y ↦ ((dE p y + β⁻¹ * (Real.log (p y) + 1)) • langevinFlux (dE p) β p y) i) =
      fun y ↦ (dE p y + β⁻¹ * (Real.log (p y) + 1)) * langevinFlux (dE p) β p y i from
    funext fun y ↦ (by simp [PiLp.smul_apply]; ring)]
  exact hμ₁.fun_mul (differentiableAt_langevinFlux_coord hdE hp β i)
/-- Pointwise free-energy dissipation identity along the nonlinear Fokker-Planck flow. -/
theorem freeEnergy_dissipation_pointwise
    {dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hdE : ContDiff ℝ 2 (dE p)) (hp : ContDiff ℝ 2 p)
    (hp_pos : ∀ y, 0 < p y) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (dE p x + β⁻¹ * (Real.log (p x) + 1)) * nonlinearFokkerPlanckRHS dE β p x =
      eucDiv (fun y ↦ (dE p y + β⁻¹ * (Real.log (p y) + 1)) • langevinFlux (dE p) β p y) x -
        p x * ‖eucGrad (fun z ↦ dE p z + β⁻¹ * Real.log (p z)) x‖ ^ 2 := by
  let μ := fun z : EuclideanSpace ℝ (Fin d) ↦ dE p z + β⁻¹ * Real.log (p z)
  let μ₁ := fun z : EuclideanSpace ℝ (Fin d) ↦ dE p z + β⁻¹ * (Real.log (p z) + 1)
  have hμ₁_eq : μ₁ = fun z ↦ μ z + β⁻¹ := funext fun z ↦ by dsimp [μ, μ₁]; ring
  have hdE_d := (hdE.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hp_d := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hμ_d : DifferentiableAt ℝ μ x :=
    hdE_d.add (((Real.differentiableAt_log (hp_pos x).ne').comp x hp_d).const_mul β⁻¹)
  have hμ₁_d : DifferentiableAt ℝ μ₁ x := by rw [hμ₁_eq]; exact hμ_d.add (differentiableAt_const _)
  rw [show (fun y ↦ (dE p y + β⁻¹ * (Real.log (p y) + 1)) • langevinFlux (dE p) β p y) =
      fun y ↦ μ₁ y • langevinFlux (dE p) β p y from rfl,
    eucDiv_smul hμ₁_d (differentiableAt_langevinFlux_coord hdE hp β),
    show eucGrad μ₁ x = eucGrad μ x by
      rw [hμ₁_eq, eucGrad_add hμ_d (differentiableAt_const β⁻¹), eucGrad_const, add_zero],
    ← chemicalPotential_flux_eq_langevinFlux (hp_pos x) hp_d hdE_d β,
    ← fokkerPlanckRHS_eq_eucDiv_langevinFlux hdE hp β x, inner_smul_right,
    real_inner_self_eq_norm_sq]
  dsimp [μ, μ₁, nonlinearFokkerPlanckRHS, fokkerPlanckRHS_apply]; ring
/-- Integrated free-energy dissipation identity for `nonlinearFokkerPlanckRHS`. -/
theorem freeEnergy_dissipation_integral_eq
    {dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hdE : ContDiff ℝ 2 (dE p)) (hp : ContDiff ℝ 2 p)
    (hp_pos : ∀ y, 0 < p y) (β : ℝ) (hL : Integrable (fun x ↦
      (dE p x + β⁻¹ * (Real.log (p x) + 1)) * nonlinearFokkerPlanckRHS dE β p x))
    (hR : Integrable (fun x ↦ p x * ‖eucGrad (fun z ↦ dE p z + β⁻¹ * Real.log (p z)) x‖ ^ 2))
    (hF_int : ∀ i : Fin d, Integrable (fun x ↦
      ((dE p x + β⁻¹ * (Real.log (p x) + 1)) • langevinFlux (dE p) β p x) i))
    (hF_div_int : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i (fun y ↦
      ((dE p y + β⁻¹ * (Real.log (p y) + 1)) • langevinFlux (dE p) β p y) i) x)) :
    ∫ x, (dE p x + β⁻¹ * (Real.log (p x) + 1)) * nonlinearFokkerPlanckRHS dE β p x =
      - ∫ x, p x * ‖eucGrad (fun z ↦ dE p z + β⁻¹ * Real.log (p z)) x‖ ^ 2 := by
  rw [← add_eq_zero_iff_eq_neg, ← integral_add hL hR,
    show (fun x ↦ (dE p x + β⁻¹ * (Real.log (p x) + 1)) * nonlinearFokkerPlanckRHS dE β p x +
        p x * ‖eucGrad (fun z ↦ dE p z + β⁻¹ * Real.log (p z)) x‖ ^ 2) =
      eucDiv (fun y ↦ (dE p y + β⁻¹ * (Real.log (p y) + 1)) • langevinFlux (dE p) β p y) from
      funext fun x ↦ by linarith [freeEnergy_dissipation_pointwise hdE hp hp_pos β x]]
  exact integral_eucDiv_eq_zero (differentiableAt_freeEnergyFlux_coord hdE hp hp_pos β)
    hF_int hF_div_int
/-- Nonpositivity of free-energy dissipation along the nonlinear Fokker-Planck flow. -/
theorem freeEnergy_dissipation_integral_nonpos
    {dE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hdE : ContDiff ℝ 2 (dE p)) (hp : ContDiff ℝ 2 p)
    (hp_pos : ∀ y, 0 < p y) (β : ℝ) (hL : Integrable (fun x ↦
      (dE p x + β⁻¹ * (Real.log (p x) + 1)) * nonlinearFokkerPlanckRHS dE β p x))
    (hR : Integrable (fun x ↦ p x * ‖eucGrad (fun z ↦ dE p z + β⁻¹ * Real.log (p z)) x‖ ^ 2))
    (hF_int : ∀ i : Fin d, Integrable (fun x ↦
      ((dE p x + β⁻¹ * (Real.log (p x) + 1)) • langevinFlux (dE p) β p x) i))
    (hF_div_int : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i (fun y ↦
      ((dE p y + β⁻¹ * (Real.log (p y) + 1)) • langevinFlux (dE p) β p y) i) x)) :
    ∫ x, (dE p x + β⁻¹ * (Real.log (p x) + 1)) * nonlinearFokkerPlanckRHS dE β p x ≤ 0 := by
  rw [freeEnergy_dissipation_integral_eq hdE hp hp_pos β hL hR hF_int hF_div_int, neg_nonpos]
  exact integral_nonneg fun x ↦ mul_nonneg (hp_pos x).le (sq_nonneg _)

end GeneralizedAndNonlinearFokkerPlanck

end Papers.arxiv_2312_07455
end
