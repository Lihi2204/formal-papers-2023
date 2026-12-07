module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2308_15349.LieGroupOperators

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Global Lie–Poisson Neural Networks (G-LPNets): Nonlinear Poisson Modules and Rigid-Body Flows

Formalization of Section 6 (`Main_Elsarticle.tex` lines 1460–1566, Eqs. 71–77) of Eldred,
Gay-Balmaz, Huraka, and Putkaradze, *Lie-Poisson Neural Networks (LPNets): Data-Based Computing of
Hamiltonian Systems with Symmetries* (`arXiv:2308.15349v1`), under standard Lean axioms.

## Main declarations

- `glpHamiltonian`, `grad_glpHamiltonian`, `noncanonicalHamiltonianVec_glpHamiltonian`: nonlinear
  scalar-function test Hamiltonians and Eq. (71).
- `glpRateTransform`, `dotProduct_glpRateTransform`, `glpRateTransform_add_time`,
  `bijective_glpRateTransform`, `hasDerivAt_glpRateTransform`, `isPoissonMap_glpRateTransform`,
  `glpRateTransform_conserves_casimir`,
  `lieDualCoordCLE_glpRateTransform_mem_rightCoadjointOrbit`: nonlinear rate Lie–Poisson modules
  (Eq. 72), group law, ODE flow, nonlinear Poisson congruence,
  Casimir conservation, and coadjoint-orbit preservation.
- `glpSigmoidRate`, `glpSoftplusProfile`, `hasDerivAt_glpSoftplusProfile`, `glpSigmoidModule`,
  `glpComposedMap`, `glpMSELoss`, `contDiff_glpSigmoidModule`, `contDiff_glpComposedMap`,
  `contDiff_glpMSELoss`, `bijective_glpComposedMap`, `isPoissonMap_glpComposedMap`,
  `glpComposedMap_conserves_casimir`,
  `lieDualCoordCLE_glpComposedMap_mem_rightCoadjointOrbit`, `glpMSELoss_nonneg`,
  `glpMSELoss_eq_zero_iff`: sigmoid G-LPNet modules (Eq. 73), deep compositions, smooth MSE loss
  (Eqs. 74–75), and Casimir gauge invariance (`glpSigmoidModule_eq_self_of_mem_span_casimir_grad`,
  `noncanonicalHamiltonianVec_add_casimir`).
- `so3GLPAngle`, `so3GLPModule`, `so3CycleAxis`, `so3GLPNet6`, `so3GLPNet6Trajectory`,
  `so3NegBasis`, `plusLiePoissonMatrix_so3NegBasis`, `so3GLPModule_eq_glpSigmoidModule`,
  `isPoissonMap_so3GLPModule`, `isPoissonMap_so3GLPNet6`, `isPoissonMap_so3GLPNet6Trajectory`,
  `bijective_so3GLPNet6`, `so3GLPNet6Trajectory_dotProduct_self`, `so3OffAxisSigmoidRotation`,
  `not_isPoissonMap_so3OffAxisSigmoidRotation`: 6-module (18-parameter) rigid-body G-LPNets across
  all Casimir spheres (Eqs. 76–77) and sharpness of Footnote 8 axis alignment.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 1460–1566):
  Section 6, Footnote 8 (`Main_Elsarticle.tex:1494`), and Eq. (77)
  (`Main_Elsarticle.tex:1540-1543`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15349

open PaperLib PaperLib.Dynamics Dynamics Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma partialDeriv_coord_ite {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with hij; · subst hij; exact partialDeriv_coord_self i x
  · exact partialDeriv_coord_of_ne hij x

private lemma exp_smul_mulVec_eq_self_of_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {μ₀ : Fin n → ℝ} (hM : M *ᵥ μ₀ = 0) (τ : ℝ) :
    NormedSpace.exp (τ • M) *ᵥ μ₀ = μ₀ := by
  have hd (s : ℝ) (i : Fin n) :
      HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • M) *ᵥ μ₀) i) 0 s := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasDerivAt_exp_smul_entry M s i j).mul_const (μ₀ j)).congr_deriv ?_
    change ((NormedSpace.exp (s • M) * M) *ᵥ μ₀) i = 0
    rw [← Matrix.mulVec_mulVec, hM, Matrix.mulVec_zero, Pi.zero_apply]
  ext i
  exact (is_const_of_deriv_eq_zero (fun s ↦ (hd s i).differentiableAt)
    (fun s ↦ (hd s i).deriv) τ 0).trans (by simp)

private lemma differentiable_and_coordJacobianMatrix_exp_smul_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {τ : (Fin n → ℝ) → ℝ} (hτ : Differentiable ℝ τ) :
    Differentiable ℝ (fun μ ↦ NormedSpace.exp (τ μ • M) *ᵥ μ) ∧
      ∀ μ₀ : Fin n → ℝ, coordJacobianMatrix (fun μ ↦ NormedSpace.exp (τ μ • M) *ᵥ μ) μ₀ =
        NormedSpace.exp (τ μ₀ • M) * (1 + Matrix.vecMulVec (M *ᵥ μ₀) (grad τ μ₀)) := by
  let e : Fin n → Fin n → ℝ → ℝ := fun i k s ↦ NormedSpace.exp (s • M) i k
  have he_deriv (i k : Fin n) (s : ℝ) : HasDerivAt (e i k) ((NormedSpace.exp (s • M) * M) i k) s :=
    hasDerivAt_exp_smul_entry M s i k
  have he_diff (i k : Fin n) : Differentiable ℝ (e i k) := fun s ↦ (he_deriv i k s).differentiableAt
  refine ⟨differentiable_pi.mpr fun i ↦ ?_, fun μ₀ ↦ ?_⟩
  · simpa only [Matrix.mulVec, dotProduct, Function.comp_apply, e] using
      Differentiable.fun_sum fun k _ ↦ ((he_diff i k).comp hτ).fun_mul (differentiable_apply k)
  · let E := NormedSpace.exp (τ μ₀ • M)
    ext i j; rw [coordJacobianMatrix_apply]
    change partialDeriv j (fun μ : Fin n → ℝ ↦ ∑ k : Fin n, ((e i k ∘ τ) μ) * μ k) μ₀ = _
    rw [partialDeriv_finset_sum Finset.univ (f := fun k (μ : Fin n → ℝ) ↦ ((e i k ∘ τ) μ) * μ k) j
      fun k _ ↦ ((he_diff i k (τ μ₀)).comp μ₀ (hτ μ₀)).mul (differentiableAt_apply k μ₀)]
    have hterm (k : Fin n) :
        partialDeriv j (fun μ : Fin n → ℝ ↦ ((e i k ∘ τ) μ) * μ k) μ₀ =
          (E * M) i k * μ₀ k * grad τ μ₀ j + E i k * (if j = k then 1 else 0) := by
      rw [partialDeriv_mul j ((he_diff i k (τ μ₀)).comp μ₀ (hτ μ₀)) (differentiableAt_apply k μ₀),
        partialDeriv_comp_real j (he_diff i k (τ μ₀)) (hτ μ₀), (he_deriv i k (τ μ₀)).deriv,
        partialDeriv_coord_ite, ← grad_apply]
      dsimp only [e, E, Function.comp_apply]; ring
    simp only [hterm, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    have hEM : (∑ k : Fin n, (E * M) i k * μ₀ k) = ∑ k : Fin n, E i k * (M *ᵥ μ₀) k := by
      change ((E * M) *ᵥ μ₀) i = (E *ᵥ (M *ᵥ μ₀)) i; rw [Matrix.mulVec_mulVec]
    rw [hEM, Finset.sum_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply]; dsimp only [E]
    rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contDiff_exp_linear_mulVec {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} (Lmap : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) {fτ : P → ℝ}
    {fα fμ : P → Fin n → ℝ} (hτ : ContDiff ℝ ∞ fτ) (hα : ContDiff ℝ ∞ fα)
    (hμ : ContDiff ℝ ∞ fμ) :
    ContDiff ℝ ∞ (fun p : P ↦ NormedSpace.exp (fτ p • Lmap (fα p)) *ᵥ fμ p) := by
  have hentry (i k : Fin n) :
      ContDiff ℝ ∞ (fun p : P ↦ NormedSpace.exp (fτ p • Lmap (fα p)) i k) := by
    open scoped Matrix.Norms.Operator in
    let Lclm : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ := Lmap.toContinuousLinearMap
    have hA : ContDiff ℝ ∞ (fun p : P ↦ fτ p • Lclm (fα p)) := hτ.smul (Lclm.contDiff.comp hα)
    have hE : ContDiff ℝ ∞ (fun p : P ↦ NormedSpace.exp (fτ p • Lclm (fα p))) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix (Fin n) (Fin n) ℝ) (k := ∞)).comp hA
    let proj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact proj.contDiff.comp hE
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ ∞ (fun p : P ↦ ∑ k : Fin n, NormedSpace.exp (fτ p • Lmap (fα p)) i k * fμ p k)
  exact ContDiff.sum fun k _ ↦
    (hentry i k).mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).comp hμ)

/-! ### 1. Nonlinear Scalar-Function Test Hamiltonians & Time-Scaled Lie–Poisson Flows -/

section NonlinearRateModules
variable {n : ℕ}

/-- Nonlinear scalar-function test Hamiltonian `H̃(μ) = φ(H_α(μ)) = φ(α ⬝ᵥ μ)` on `Fin n → ℝ`. -/
def glpHamiltonian (φ : ℝ → ℝ) (α μ : Fin n → ℝ) : ℝ := φ (lpLinearHamiltonian α μ)

theorem glpHamiltonian_def (φ : ℝ → ℝ) (α : Fin n → ℝ) :
    glpHamiltonian φ α = fun μ ↦ φ (lpLinearHamiltonian α μ) := by rfl

@[simp, grind =] theorem glpHamiltonian_apply (φ : ℝ → ℝ) (α μ : Fin n → ℝ) :
    glpHamiltonian φ α μ = φ (α ⬝ᵥ μ) := by rw [glpHamiltonian, lpLinearHamiltonian_apply]

/-- Smoothness (`ContDiff ℝ k`) of `glpHamiltonian φ α` whenever `φ` is `C^k`. -/
theorem contDiff_glpHamiltonian {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ)
    (α : Fin n → ℝ) : ContDiff ℝ k (glpHamiltonian φ α) :=
  hφ.comp (contDiff_lpLinearHamiltonian α)

/-- Differentiability of `glpHamiltonian φ α` whenever `φ` is differentiable. -/
theorem differentiable_glpHamiltonian {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (α : Fin n → ℝ) :
    Differentiable ℝ (glpHamiltonian φ α) :=
  hφ.comp (differentiable_lpLinearHamiltonian α)

/-- Chain-rule coordinate gradient `∇(glpHamiltonian φ α)(μ) = φ'(α ⬝ᵥ μ) • α`. -/
theorem grad_glpHamiltonian {φ : ℝ → ℝ} (α μ : Fin n → ℝ)
    (hφ : DifferentiableAt ℝ φ (α ⬝ᵥ μ)) :
    grad (glpHamiltonian φ α) μ = deriv φ (α ⬝ᵥ μ) • α := by
  ext i; rw [grad_apply, Pi.smul_apply, smul_eq_mul, glpHamiltonian_def]
  have hφ' : DifferentiableAt ℝ φ (lpLinearHamiltonian α μ) := by rwa [lpLinearHamiltonian_apply]
  change partialDeriv i (φ ∘ lpLinearHamiltonian α) μ = deriv φ (α ⬝ᵥ μ) * α i
  rw [partialDeriv_comp_real i hφ' (differentiable_lpLinearHamiltonian α μ),
    lpLinearHamiltonian_apply, ← grad_apply, grad_lpLinearHamiltonian]

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The Lie–Poisson Hamiltonian vector field of `glpHamiltonian φ α` equals
`φ'(α ⬝ᵥ μ) • (𝕄(α) *ᵥ μ)` and `φ'(α ⬝ᵥ μ) • (ℕ(μ) *ᵥ α)`. -/
theorem noncanonicalHamiltonianVec_glpHamiltonian (b : Module.Basis (Fin n) ℝ L) {φ : ℝ → ℝ}
    (α μ : Fin n → ℝ) (hφ : DifferentiableAt ℝ φ (α ⬝ᵥ μ)) :
    noncanonicalHamiltonianVec (plusLiePoissonMatrix b) (glpHamiltonian φ α) μ =
        deriv φ (α ⬝ᵥ μ) • (lpGeneratorMatrix b α *ᵥ μ) ∧
      deriv φ (α ⬝ᵥ μ) • (lpGeneratorMatrix b α *ᵥ μ) =
        deriv φ (α ⬝ᵥ μ) • (lpDualOperatorMatrix b μ *ᵥ α) := by
  refine ⟨?_, congrArg (deriv φ (α ⬝ᵥ μ) • ·)
    (lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix b α μ)⟩
  rw [noncanonicalHamiltonianVec_def, grad_glpHamiltonian α μ hφ, Matrix.mulVec_smul,
    ← lpDualOperatorMatrix_def, ← lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix]

/-- Nonlinear state-dependent rate Lie–Poisson transformation
`T̃(α, t) μ₀ = T(q(α ⬝ᵥ μ₀) * t, α) μ₀ = exp(q(α ⬝ᵥ μ₀) t 𝕄(α)) μ₀`. -/
def glpRateTransform (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (α : Fin n → ℝ) (t : ℝ)
    (μ₀ : Fin n → ℝ) : Fin n → ℝ :=
  lpTransform b (q (α ⬝ᵥ μ₀) * t) α μ₀

theorem glpRateTransform_def (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (α : Fin n → ℝ) (t : ℝ) :
    glpRateTransform b q α t = fun μ₀ ↦ lpTransform b (q (α ⬝ᵥ μ₀) * t) α μ₀ := by rfl

@[simp, grind =] theorem glpRateTransform_apply (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ)
    (α : Fin n → ℝ) (t : ℝ) (μ₀ : Fin n → ℝ) :
    glpRateTransform b q α t μ₀ = lpTransform b (q (α ⬝ᵥ μ₀) * t) α μ₀ := by rfl

/-- Explicit matrix-exponential form of `glpRateTransform`. -/
theorem glpRateTransform_eq_exp (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (α : Fin n → ℝ)
    (t : ℝ) (μ₀ : Fin n → ℝ) :
    glpRateTransform b q α t μ₀ =
      NormedSpace.exp ((q (α ⬝ᵥ μ₀) * t) • lpGeneratorMatrix b α) *ᵥ μ₀ := by
  rw [glpRateTransform_apply, lpTransform_apply]

/-- Conservation of `α ⬝ᵥ μ₀` under `glpRateTransform`, keeping `q (α ⬝ᵥ μ)` invariant. -/
theorem dotProduct_glpRateTransform (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (α : Fin n → ℝ)
    (t : ℝ) (μ₀ : Fin n → ℝ) :
    α ⬝ᵥ glpRateTransform b q α t μ₀ = α ⬝ᵥ μ₀ := by simp

/-- Conservation of `glpHamiltonian φ α` for every scalar profile `φ` and rate `q`. -/
theorem glpHamiltonian_glpRateTransform (b : Module.Basis (Fin n) ℝ L) (φ q : ℝ → ℝ)
    (α : Fin n → ℝ) (t : ℝ) (μ₀ : Fin n → ℝ) :
    glpHamiltonian φ α (glpRateTransform b q α t μ₀) = glpHamiltonian φ α μ₀ := by simp

/-- Identity at zero time `t = 0` for `glpRateTransform`. -/
theorem glpRateTransform_zero_time (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (α μ₀ : Fin n → ℝ) :
    glpRateTransform b q α 0 μ₀ = μ₀ := by simp

/-- Identity at zero axis `α = 0` for `glpRateTransform`. -/
theorem glpRateTransform_zero_alpha (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (t : ℝ)
    (μ₀ : Fin n → ℝ) : glpRateTransform b q 0 t μ₀ = μ₀ := by simp

/-- Exact nonlinear one-parameter group law `T̃(s) (T̃(t) μ₀) = T̃(s + t) μ₀`. -/
theorem glpRateTransform_add_time (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (α : Fin n → ℝ)
    (s t : ℝ) (μ₀ : Fin n → ℝ) :
    glpRateTransform b q α s (glpRateTransform b q α t μ₀) =
      glpRateTransform b q α (s + t) μ₀ := by
  rw [glpRateTransform_apply, dotProduct_glpRateTransform, glpRateTransform_apply,
    lpTransform_add_time, ← mul_add, glpRateTransform_apply]

/-- Exact time-reversal inverse `glpRateTransform b q α (-t)` for `glpRateTransform b q α t`. -/
theorem glpRateTransform_neg_time_apply (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ)
    (α : Fin n → ℝ) (t : ℝ) (μ₀ : Fin n → ℝ) :
    glpRateTransform b q α (-t) (glpRateTransform b q α t μ₀) = μ₀ := by
  rw [glpRateTransform_add_time, neg_add_cancel, glpRateTransform_zero_time]

/-- Global bijectivity of `glpRateTransform b q α t` on `Fin n → ℝ` for any scalar rate `q`. -/
theorem bijective_glpRateTransform (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ) (α : Fin n → ℝ)
    (t : ℝ) : Bijective (glpRateTransform b q α t) :=
  Function.bijective_iff_has_inverse.mpr ⟨glpRateTransform b q α (-t),
    glpRateTransform_neg_time_apply b q α t,
    fun μ₀ ↦ by simpa using glpRateTransform_neg_time_apply b q α (-t) μ₀⟩

/-- Time derivative of `s ↦ glpRateTransform b q α s μ₀` for an arbitrary scalar rate `q`. -/
theorem hasDerivAt_glpRateTransform_rate (b : Module.Basis (Fin n) ℝ L) (q : ℝ → ℝ)
    (α μ₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ glpRateTransform b q α s μ₀)
      (q (α ⬝ᵥ μ₀) • (lpGeneratorMatrix b α *ᵥ glpRateTransform b q α t μ₀)) t := by
  have hg : HasDerivAt (fun s : ℝ ↦ q (α ⬝ᵥ μ₀) * s) (q (α ⬝ᵥ μ₀)) t :=
    ((hasDerivAt_id' t).const_mul (q (α ⬝ᵥ μ₀))).congr_deriv (mul_one _)
  exact (hasDerivAt_lpTransform b α μ₀ (q (α ⬝ᵥ μ₀) * t)).scomp t hg

/-- **Exact Nonlinear G-LPNets ODE Trajectory Theorem**: when `Differentiable ℝ φ`,
`s ↦ glpRateTransform b (deriv φ) α s μ₀` solves the Lie–Poisson ODE of `glpHamiltonian φ α` for
all `t : ℝ` and conserves `glpHamiltonian φ α`. -/
theorem hasDerivAt_glpRateTransform (b : Module.Basis (Fin n) ℝ L) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (α μ₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ glpRateTransform b (deriv φ) α s μ₀)
        (noncanonicalHamiltonianVec (plusLiePoissonMatrix b) (glpHamiltonian φ α)
          (glpRateTransform b (deriv φ) α t μ₀)) t ∧
      glpHamiltonian φ α (glpRateTransform b (deriv φ) α t μ₀) = glpHamiltonian φ α μ₀ := by
  refine ⟨(hasDerivAt_glpRateTransform_rate b (deriv φ) α μ₀ t).congr_deriv ?_,
    glpHamiltonian_glpRateTransform b φ (deriv φ) α t μ₀⟩
  let μt := glpRateTransform b (deriv φ) α t μ₀
  rw [(noncanonicalHamiltonianVec_glpHamiltonian b α μt (hφ (α ⬝ᵥ μt))).1]
  change deriv φ (α ⬝ᵥ μ₀) • (lpGeneratorMatrix b α *ᵥ μt) =
    deriv φ (α ⬝ᵥ μt) • (lpGeneratorMatrix b α *ᵥ μt)
  rw [dotProduct_glpRateTransform]

private lemma rankOne_liePoisson_congruence (b : Module.Basis (Fin n) ℝ L) (c : ℝ)
    (α μ₀ : Fin n → ℝ) :
    let u := lpGeneratorMatrix b α *ᵥ μ₀
    let P := (1 : Matrix (Fin n) (Fin n) ℝ) + c • Matrix.vecMulVec u α
    P * plusLiePoissonMatrix b μ₀ * Pᵀ = plusLiePoissonMatrix b μ₀ := by
  intro u P
  let B := plusLiePoissonMatrix b μ₀
  let U := Matrix.vecMulVec u α
  have hBα : B *ᵥ α = u := by
    dsimp [B, u]
    rw [← lpDualOperatorMatrix_def, ← lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix]
  have hBskew : Bᵀ = -B := isSkewSymmetricOperatorField_plusLiePoissonMatrix b μ₀
  have hαu : α ⬝ᵥ u = 0 := dotProduct_lpGeneratorMatrix_mulVec b α μ₀
  have hUB : U * B = -Matrix.vecMulVec u u := by
    ext i j
    have hcol : (∑ k : Fin n, α k * B k j) = -u j := by
      calc (∑ k : Fin n, α k * B k j)
          = ∑ k : Fin n, Bᵀ j k * α k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = (Bᵀ *ᵥ α) j := rfl
        _ = -u j := by rw [hBskew, Matrix.neg_mulVec, hBα, Pi.neg_apply]
    calc (U * B) i j = u i * ∑ k : Fin n, α k * B k j := by
          simp only [U, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      _ = -(u i * u j) := by rw [hcol, mul_neg]
      _ = (-Matrix.vecMulVec u u) i j := rfl
  have hBUT : B * Uᵀ = Matrix.vecMulVec u u := by
    ext i j
    calc (B * Uᵀ) i j = ∑ k : Fin n, (B i k * α k) * u j := by
          simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (B *ᵥ α) i * u j := (Finset.sum_mul _ _ _).symm
      _ = Matrix.vecMulVec u u i j := by rw [hBα]; rfl
  have hUBUT : U * B * Uᵀ = 0 := by
    rw [hUB]; ext i j
    calc (-Matrix.vecMulVec u u * Uᵀ) i j
        = -((u i * u j) * ∑ k : Fin n, α k * u k) := by
          simp only [U, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
            Matrix.vecMulVec_apply, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [show (∑ k : Fin n, α k * u k) = α ⬝ᵥ u from rfl, hαu, mul_zero, neg_zero]
      _ = (0 : Matrix (Fin n) (Fin n) ℝ) i j := rfl
  have hPT : Pᵀ = 1 + c • Uᵀ := by
    dsimp [P]; rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  change (1 + c • U) * B * Pᵀ = B; rw [hPT]
  calc (1 + c • U) * B * (1 + c • Uᵀ)
      = B + c • (U * B + B * Uᵀ) + (c * c) • (U * B * Uᵀ) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, Matrix.mul_assoc]
        abel
    _ = B := by rw [hUBUT, hUB, hBUT, neg_add_cancel, smul_zero, smul_zero, add_zero, add_zero]

private lemma differentiable_and_coordJacobianMatrix_glpRateTransform
    (b : Module.Basis (Fin n) ℝ L) {q : ℝ → ℝ} (hq : Differentiable ℝ q) (α : Fin n → ℝ)
    (t : ℝ) :
    Differentiable ℝ (glpRateTransform b q α t) ∧
      ∀ μ₀ : Fin n → ℝ, coordJacobianMatrix (glpRateTransform b q α t) μ₀ =
        NormedSpace.exp ((q (α ⬝ᵥ μ₀) * t) • lpGeneratorMatrix b α) *
          (1 + (deriv q (α ⬝ᵥ μ₀) * t) • Matrix.vecMulVec (lpGeneratorMatrix b α *ᵥ μ₀) α) := by
  let τ : (Fin n → ℝ) → ℝ := fun μ ↦ t * glpHamiltonian q α μ
  have hτ_eq : ∀ μ, q (α ⬝ᵥ μ) * t = τ μ := fun μ ↦ by simp [τ, mul_comm]
  have hτ : Differentiable ℝ τ := (differentiable_glpHamiltonian hq α).const_mul t
  have hfn : glpRateTransform b q α t =
      fun μ ↦ NormedSpace.exp (τ μ • lpGeneratorMatrix b α) *ᵥ μ :=
    funext fun μ ↦ by rw [glpRateTransform_eq_exp, hτ_eq]
  obtain ⟨hd, hJ⟩ := differentiable_and_coordJacobianMatrix_exp_smul_mulVec
    (lpGeneratorMatrix b α) hτ
  refine ⟨hfn ▸ hd, fun μ₀ ↦ ?_⟩
  rw [hfn, hJ μ₀, ← hτ_eq μ₀]
  have hgradτ : grad τ μ₀ = (deriv q (α ⬝ᵥ μ₀) * t) • α := by
    dsimp [τ]; rw [grad_const_smul, grad_glpHamiltonian α μ₀ (hq (α ⬝ᵥ μ₀)), smul_smul, mul_comm]
  have hvec : Matrix.vecMulVec (lpGeneratorMatrix b α *ᵥ μ₀) (grad τ μ₀) =
      (deriv q (α ⬝ᵥ μ₀) * t) • Matrix.vecMulVec (lpGeneratorMatrix b α *ᵥ μ₀) α := by
    rw [hgradτ]; ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm]
  rw [hvec]

/-- **Main Nonlinear G-LPNets Poisson Theorem**: for every differentiable scalar rate `q : ℝ → ℝ`,
`glpRateTransform b q α t` is an exact coordinate Poisson map for both `plusLiePoissonMatrix b` and
`minusLiePoissonMatrix b`. -/
theorem isPoissonMap_glpRateTransform (b : Module.Basis (Fin n) ℝ L) {q : ℝ → ℝ}
    (hq : Differentiable ℝ q) (α : Fin n → ℝ) (t : ℝ) :
    IsPoissonMap (plusLiePoissonMatrix b) (plusLiePoissonMatrix b) (glpRateTransform b q α t) ∧
      IsPoissonMap (minusLiePoissonMatrix b) (minusLiePoissonMatrix b)
        (glpRateTransform b q α t) := by
  obtain ⟨hd, hJ⟩ := differentiable_and_coordJacobianMatrix_glpRateTransform b hq α t
  have hplus : ∀ μ₀ : Fin n → ℝ,
      coordJacobianMatrix (glpRateTransform b q α t) μ₀ * plusLiePoissonMatrix b μ₀ *
        (coordJacobianMatrix (glpRateTransform b q α t) μ₀)ᵀ =
        plusLiePoissonMatrix b (glpRateTransform b q α t μ₀) := fun μ₀ ↦ by
    let E := NormedSpace.exp ((q (α ⬝ᵥ μ₀) * t) • lpGeneratorMatrix b α)
    let P := (1 : Matrix (Fin n) (Fin n) ℝ) +
      (deriv q (α ⬝ᵥ μ₀) * t) • Matrix.vecMulVec (lpGeneratorMatrix b α *ᵥ μ₀) α
    rw [hJ μ₀, glpRateTransform_eq_exp]
    change (E * P) * plusLiePoissonMatrix b μ₀ * (E * P)ᵀ = plusLiePoissonMatrix b (E *ᵥ μ₀)
    calc (E * P) * plusLiePoissonMatrix b μ₀ * (E * P)ᵀ
        = E * (P * plusLiePoissonMatrix b μ₀ * Pᵀ) * Eᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = E * plusLiePoissonMatrix b μ₀ * Eᵀ := by
          rw [rankOne_liePoisson_congruence b (deriv q (α ⬝ᵥ μ₀) * t) α μ₀]
      _ = plusLiePoissonMatrix b (E *ᵥ μ₀) :=
          exp_lpGeneratorMatrix_congr_plusLiePoissonMatrix b (q (α ⬝ᵥ μ₀) * t) α μ₀
  have hminus : ∀ ν, minusLiePoissonMatrix b ν = -plusLiePoissonMatrix b ν := fun ν ↦ by
    ext i j; rw [minusLiePoissonMatrix_apply, Matrix.neg_apply, plusLiePoissonMatrix_apply]
  refine ⟨(isPoissonMap_iff_coordJacobianMatrix hd).mpr hplus,
    (isPoissonMap_iff_coordJacobianMatrix hd).mpr fun μ₀ ↦ ?_⟩
  rw [hminus, hminus, Matrix.mul_neg, Matrix.neg_mul, hplus μ₀]

/-- **Nonlinear G-LPNets Casimir Conservation**: every differentiable Casimir invariant `C` of
`plusLiePoissonMatrix b` is conserved identically by `glpRateTransform b q α t`. -/
theorem glpRateTransform_conserves_casimir (b : Module.Basis (Fin n) ℝ L)
    {C : (Fin n → ℝ) → ℝ} (hC : IsCasimirInvariant (plusLiePoissonMatrix b) C)
    (hCd : Differentiable ℝ C) (q : ℝ → ℝ) (α : Fin n → ℝ) (t : ℝ) (μ₀ : Fin n → ℝ) :
    C (glpRateTransform b q α t μ₀) = C μ₀ :=
  lpTransform_conserves_casimir b hC hCd (q (α ⬝ᵥ μ₀) * t) α μ₀

/-- **Nonlinear G-LPNets Coadjoint-Orbit Preservation**: on any finite-dimensional real Lie group
`G`, `glpRateTransform b q α t` acts pointwise by `rightCoadjoint` and preserves every coadjoint
orbit `rightCoadjointOrbit`. -/
theorem lieDualCoordCLE_glpRateTransform_mem_rightCoadjointOrbit
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [T2Space G]
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (q : ℝ → ℝ) (α : Fin n → ℝ) (t : ℝ)
    (μ₀ : Fin n → ℝ) :
    lieDualCoordCLE b (glpRateTransform b q α t μ₀) =
        rightCoadjoint (mulInvariantExp (I := I) (G := G)
          ((-(q (α ⬝ᵥ μ₀) * t)) • ∑ c : Fin n, α c • b c)) (lieDualCoordCLE b μ₀) ∧
      lieDualCoordCLE b (glpRateTransform b q α t μ₀) ∈
        rightCoadjointOrbit (lieDualCoordCLE b μ₀) :=
  lieDualCoordCLE_lpTransform_eq_rightCoadjoint b (q (α ⬝ᵥ μ₀) * t) α μ₀

end NonlinearRateModules

/-! ### 2. Sigmoid G-LPNet Modules, Deep Composition, MSE Loss & Casimir Gauge Invariance -/

section SigmoidGLPNets
variable {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Affine-sigmoid scalar rate `q(r) = a * Real.sigmoid r + bias`. -/
def glpSigmoidRate (a bias r : ℝ) : ℝ := a * Real.sigmoid r + bias
theorem glpSigmoidRate_def (a bias : ℝ) :
    glpSigmoidRate a bias = fun r ↦ a * Real.sigmoid r + bias := by rfl
@[simp, grind =] theorem glpSigmoidRate_apply (a bias r : ℝ) :
    glpSigmoidRate a bias r = a * Real.sigmoid r + bias := by rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `glpSigmoidRate a bias`. -/
theorem contDiff_glpSigmoidRate (a bias : ℝ) : ContDiff ℝ ∞ (glpSigmoidRate a bias) :=
  (contDiff_const.mul (contDiff_sigmoid.of_le le_top)).add contDiff_const

/-- Differentiability of `glpSigmoidRate a bias`. -/
theorem differentiable_glpSigmoidRate (a bias : ℝ) : Differentiable ℝ (glpSigmoidRate a bias) :=
  (contDiff_glpSigmoidRate a bias).differentiable (by simp)

/-- Softplus antiderivative `φ(r) = a * log(1 + exp r) + bias * r` of `glpSigmoidRate a bias`. -/
def glpSoftplusProfile (a bias r : ℝ) : ℝ := a * Real.log (1 + Real.exp r) + bias * r
theorem glpSoftplusProfile_def (a bias : ℝ) :
    glpSoftplusProfile a bias = fun r ↦ a * Real.log (1 + Real.exp r) + bias * r := by rfl
@[simp, grind =] theorem glpSoftplusProfile_apply (a bias r : ℝ) :
    glpSoftplusProfile a bias r = a * Real.log (1 + Real.exp r) + bias * r := by rfl

/-- Exact antiderivative identity `φ'(r) = a σ(r) + bias` for `glpSoftplusProfile`. -/
theorem hasDerivAt_glpSoftplusProfile (a bias r : ℝ) :
    HasDerivAt (glpSoftplusProfile a bias) (glpSigmoidRate a bias r) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ bias * s) bias r :=
    ((hasDerivAt_id' r).const_mul bias).congr_deriv (mul_one _)
  exact ((Real.hasDerivAt_log_one_add_exp r).const_mul a).add hlin

/-- Differentiability of `glpSoftplusProfile a bias` on `ℝ`. -/
theorem differentiable_glpSoftplusProfile (a bias : ℝ) :
    Differentiable ℝ (glpSoftplusProfile a bias) :=
  fun r ↦ (hasDerivAt_glpSoftplusProfile a bias r).differentiableAt

/-- Single sigmoid G-LPNet transformation module
`T̃_s(a, α, bias, t) μ₀ = exp((a σ(α ⬝ᵥ μ₀) + bias) t 𝕄(α)) μ₀`. -/
def glpSigmoidModule (b : Module.Basis (Fin n) ℝ L) (a : ℝ) (α : Fin n → ℝ) (bias t : ℝ)
    (μ₀ : Fin n → ℝ) : Fin n → ℝ :=
  glpRateTransform b (glpSigmoidRate a bias) α t μ₀

theorem glpSigmoidModule_def (b : Module.Basis (Fin n) ℝ L) (a : ℝ) (α : Fin n → ℝ)
    (bias t : ℝ) :
    glpSigmoidModule b a α bias t = glpRateTransform b (glpSigmoidRate a bias) α t := by rfl

@[simp, grind =] theorem glpSigmoidModule_apply (b : Module.Basis (Fin n) ℝ L) (a : ℝ)
    (α : Fin n → ℝ) (bias t : ℝ) (μ₀ : Fin n → ℝ) :
    glpSigmoidModule b a α bias t μ₀ =
      lpTransform b ((a * Real.sigmoid (α ⬝ᵥ μ₀) + bias) * t) α μ₀ := by rfl

private lemma contDiff_glpSigmoidModule_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : Module.Basis (Fin n) ℝ L) {fa : P → ℝ} {fα : P → Fin n → ℝ} {fb ft : P → ℝ}
    {fμ : P → Fin n → ℝ} (ha : ContDiff ℝ ∞ fa) (hα : ContDiff ℝ ∞ fα) (hb : ContDiff ℝ ∞ fb)
    (ht : ContDiff ℝ ∞ ft) (hμ : ContDiff ℝ ∞ fμ) :
    ContDiff ℝ ∞ (fun p : P ↦ glpSigmoidModule b (fa p) (fα p) (fb p) (ft p) (fμ p)) := by
  let Lmap : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := lpGeneratorMatrix b
      map_add' := lpGeneratorMatrix_add b
      map_smul' := lpGeneratorMatrix_smul b }
  have hdot : ContDiff ℝ ∞ (fun p : P ↦ fα p ⬝ᵥ fμ p) := ContDiff.sum fun j _ ↦
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp hα).mul
      ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp hμ)
  have hτ : ContDiff ℝ ∞ (fun p : P ↦ (fa p * Real.sigmoid (fα p ⬝ᵥ fμ p) + fb p) * ft p) :=
    ((ha.mul ((contDiff_sigmoid.of_le le_top).comp hdot)).add hb).mul ht
  convert contDiff_exp_linear_mulVec Lmap hτ hα hμ using 1
  ext p i; simp [Lmap, glpSigmoidModule_apply, lpTransform_apply]

/-- Smoothness (`ContDiff ℝ ∞`) of a single sigmoid G-LPNet module `glpSigmoidModule`. -/
theorem contDiff_glpSigmoidModule (b : Module.Basis (Fin n) ℝ L) (a : ℝ) (α : Fin n → ℝ)
    (bias t : ℝ) : ContDiff ℝ ∞ (glpSigmoidModule b a α bias t) :=
  contDiff_glpSigmoidModule_joint b contDiff_const contDiff_const contDiff_const contDiff_const
    contDiff_id

/-- Bijectivity of `glpSigmoidModule b a α bias t` on `Fin n → ℝ`. -/
theorem bijective_glpSigmoidModule (b : Module.Basis (Fin n) ℝ L) (a : ℝ) (α : Fin n → ℝ)
    (bias t : ℝ) : Bijective (glpSigmoidModule b a α bias t) := by
  rw [glpSigmoidModule_def]; exact bijective_glpRateTransform b (glpSigmoidRate a bias) α t

/-- `glpSigmoidModule b a α bias t` is an exact coordinate Poisson map for both `(±)` brackets. -/
theorem isPoissonMap_glpSigmoidModule (b : Module.Basis (Fin n) ℝ L) (a : ℝ) (α : Fin n → ℝ)
    (bias t : ℝ) :
    IsPoissonMap (plusLiePoissonMatrix b) (plusLiePoissonMatrix b)
        (glpSigmoidModule b a α bias t) ∧
      IsPoissonMap (minusLiePoissonMatrix b) (minusLiePoissonMatrix b)
        (glpSigmoidModule b a α bias t) := by
  rw [glpSigmoidModule_def]
  exact isPoissonMap_glpRateTransform b (differentiable_glpSigmoidRate a bias) α t

/-- Deep `M`-module G-LPNet composition `T̃_M ∘ ⋯ ∘ T̃_1` with time substep `dt`. -/
def glpComposedMap (b : Module.Basis (Fin n) ℝ L) {M : ℕ} (a : Fin M → ℝ)
    (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) (dt : ℝ) (μ₀ : Fin n → ℝ) : Fin n → ℝ :=
  (List.finRange M).foldl (fun μ s ↦ glpSigmoidModule b (a s) (α s) (bias s) dt μ) μ₀

theorem glpComposedMap_def (b : Module.Basis (Fin n) ℝ L) {M : ℕ} (a : Fin M → ℝ)
    (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) (dt : ℝ) :
    glpComposedMap b a α bias dt = fun μ₀ ↦
      (List.finRange M).foldl (fun μ s ↦ glpSigmoidModule b (a s) (α s) (bias s) dt μ) μ₀ := by rfl

@[simp, grind =] theorem glpComposedMap_apply (b : Module.Basis (Fin n) ℝ L) {M : ℕ}
    (a : Fin M → ℝ) (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) (dt : ℝ) (μ₀ : Fin n → ℝ) :
    glpComposedMap b a α bias dt μ₀ =
      (List.finRange M).foldl (fun μ s ↦ glpSigmoidModule b (a s) (α s) (bias s) dt μ) μ₀ := by rfl

/-- Empirical mean-square error (MSE) loss over `N` trajectory endpoint pairs `(μ₀ i, μf i)` with
`M` equal time substeps `h / M`. -/
def glpMSELoss (b : Module.Basis (Fin n) ℝ L) {M N : ℕ} (h : ℝ) (μ₀ μf : Fin N → Fin n → ℝ)
    (a : Fin M → ℝ) (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    (glpComposedMap b a α bias (h / (M : ℝ)) (μ₀ i) - μf i) ⬝ᵥ
      (glpComposedMap b a α bias (h / (M : ℝ)) (μ₀ i) - μf i)

theorem glpMSELoss_def (b : Module.Basis (Fin n) ℝ L) {M N : ℕ} (h : ℝ)
    (μ₀ μf : Fin N → Fin n → ℝ) :
    glpMSELoss b (M := M) h μ₀ μf = fun a α bias ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      (glpComposedMap b a α bias (h / (M : ℝ)) (μ₀ i) - μf i) ⬝ᵥ
        (glpComposedMap b a α bias (h / (M : ℝ)) (μ₀ i) - μf i) := by rfl

@[simp, grind =] theorem glpMSELoss_apply (b : Module.Basis (Fin n) ℝ L) {M N : ℕ} (h : ℝ)
    (μ₀ μf : Fin N → Fin n → ℝ) (a : Fin M → ℝ) (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) :
    glpMSELoss b h μ₀ μf a α bias = (N : ℝ)⁻¹ * ∑ i : Fin N,
      (glpComposedMap b a α bias (h / (M : ℝ)) (μ₀ i) - μf i) ⬝ᵥ
        (glpComposedMap b a α bias (h / (M : ℝ)) (μ₀ i) - μf i) := by rfl

private lemma foldl_contDiff {ι : Type*} {m : ℕ} (F : ι → (Fin m → ℝ) → Fin m → ℝ)
    (hF : ∀ s, ContDiff ℝ ∞ (F s)) :
    ∀ l : List ι, ContDiff ℝ ∞ (fun x ↦ l.foldl (fun y s ↦ F s y) x)
  | [] => contDiff_id
  | s :: l => (foldl_contDiff F hF l).comp (hF s)

private lemma foldl_bijective {ι α : Type*} (F : ι → α → α) (hF : ∀ s, Bijective (F s)) :
    ∀ l : List ι, Bijective (fun x ↦ l.foldl (fun y s ↦ F s y) x)
  | [] => bijective_id
  | s :: l => (foldl_bijective F hF l).comp (hF s)

private lemma foldl_isPoissonMap {ι : Type*} {m : ℕ} (J : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (F : ι → (Fin m → ℝ) → Fin m → ℝ) (hd : ∀ s, Differentiable ℝ (F s))
    (hP : ∀ s, IsPoissonMap J J (F s)) :
    ∀ l : List ι, Differentiable ℝ (fun x ↦ l.foldl (fun y s ↦ F s y) x) ∧
      IsPoissonMap J J (fun x ↦ l.foldl (fun y s ↦ F s y) x)
  | [] => ⟨differentiable_id, isPoissonMap_id J⟩
  | s :: l =>
    let ⟨hdl, hPl⟩ := foldl_isPoissonMap J F hd hP l
    ⟨hdl.comp (hd s), hPl.comp (hP s) hdl⟩

private lemma foldl_invariant {ι α β : Type*} (F : ι → α → α) (C : α → β)
    (hC : ∀ s x, C (F s x) = C x) :
    ∀ (l : List ι) (x : α), C (l.foldl (fun y s ↦ F s y) x) = C x
  | [], _ => rfl
  | s :: l, x => (foldl_invariant F C hC l (F s x)).trans (hC s x)

private lemma contDiff_glpComposedMap_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : Module.Basis (Fin n) ℝ L) {M : ℕ} {fa : P → Fin M → ℝ} {fα : P → Fin M → Fin n → ℝ}
    {fb : P → Fin M → ℝ} {fdt : P → ℝ} {fμ : P → Fin n → ℝ}
    (ha : ContDiff ℝ ∞ fa) (hα : ContDiff ℝ ∞ fα) (hb : ContDiff ℝ ∞ fb)
    (hdt : ContDiff ℝ ∞ fdt) (hμ : ContDiff ℝ ∞ fμ) :
    ContDiff ℝ ∞ (fun p : P ↦ glpComposedMap b (fa p) (fα p) (fb p) (fdt p) (fμ p)) := by
  suffices hlist : ∀ (l : List (Fin M)) {g : P → Fin n → ℝ}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ (fun p : P ↦ l.foldl
        (fun μ s ↦ glpSigmoidModule b (fa p s) (fα p s) (fb p s) (fdt p) μ) (g p)) from
    hlist (List.finRange M) hμ
  intro l; induction l with
  | nil => exact fun hg ↦ hg
  | cons s l ih =>
    exact fun hg ↦ ih (contDiff_glpSigmoidModule_joint b
      ((contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) s).comp ha)
      ((contDiff_apply ℝ (fun _ : Fin M ↦ Fin n → ℝ) s).comp hα)
      ((contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) s).comp hb) hdt hg)

/-- Smoothness (`ContDiff ℝ ∞`) of the `M`-module G-LPNet map `glpComposedMap` in state `μ₀`. -/
theorem contDiff_glpComposedMap (b : Module.Basis (Fin n) ℝ L) {M : ℕ} (a : Fin M → ℝ)
    (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) (dt : ℝ) :
    ContDiff ℝ ∞ (glpComposedMap b a α bias dt) :=
  foldl_contDiff (fun s ↦ glpSigmoidModule b (a s) (α s) (bias s) dt)
    (fun s ↦ contDiff_glpSigmoidModule b (a s) (α s) (bias s) dt) (List.finRange M)

/-- Smoothness (`ContDiff ℝ ∞`) of the empirical MSE loss `glpMSELoss` jointly in all parameters
`(a, α, bias)`. -/
theorem contDiff_glpMSELoss (b : Module.Basis (Fin n) ℝ L) {M N : ℕ} (h : ℝ)
    (μ₀ μf : Fin N → Fin n → ℝ) :
    ContDiff ℝ ∞ (fun p : (Fin M → ℝ) × (Fin M → Fin n → ℝ) × (Fin M → ℝ) ↦
      glpMSELoss b h μ₀ μf p.1 p.2.1 p.2.2) := by
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  have hpred : ContDiff ℝ ∞ (fun p : (Fin M → ℝ) × (Fin M → Fin n → ℝ) × (Fin M → ℝ) ↦
      glpComposedMap b p.1 p.2.1 p.2.2 (h / (M : ℝ)) (μ₀ i) - μf i) :=
    (contDiff_glpComposedMap_joint b contDiff_fst (contDiff_fst.comp contDiff_snd)
      (contDiff_snd.comp contDiff_snd) contDiff_const contDiff_const).sub contDiff_const
  exact ContDiff.sum fun j _ ↦
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp hpred).mul
      ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp hpred)

/-- Global bijectivity of the `M`-module G-LPNet composition `glpComposedMap`. -/
theorem bijective_glpComposedMap (b : Module.Basis (Fin n) ℝ L) {M : ℕ} (a : Fin M → ℝ)
    (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) (dt : ℝ) :
    Bijective (glpComposedMap b a α bias dt) :=
  foldl_bijective (fun s ↦ glpSigmoidModule b (a s) (α s) (bias s) dt)
    (fun s ↦ bijective_glpSigmoidModule b (a s) (α s) (bias s) dt) (List.finRange M)

/-- **Deep G-LPNets Poisson Preservation**: for every depth `M`, parameters `(a, α, bias)`, and
substep `dt`, `glpComposedMap b a α bias dt` is an exact coordinate Poisson map for `(±)` brackets.
-/
theorem isPoissonMap_glpComposedMap (b : Module.Basis (Fin n) ℝ L) {M : ℕ} (a : Fin M → ℝ)
    (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) (dt : ℝ) :
    IsPoissonMap (plusLiePoissonMatrix b) (plusLiePoissonMatrix b)
        (glpComposedMap b a α bias dt) ∧
      IsPoissonMap (minusLiePoissonMatrix b) (minusLiePoissonMatrix b)
        (glpComposedMap b a α bias dt) := by
  have hd : ∀ s, Differentiable ℝ (glpSigmoidModule b (a s) (α s) (bias s) dt) := fun s ↦
    (contDiff_glpSigmoidModule b (a s) (α s) (bias s) dt).differentiable (by simp)
  exact ⟨(foldl_isPoissonMap (plusLiePoissonMatrix b) _ hd
      (fun s ↦ (isPoissonMap_glpSigmoidModule b (a s) (α s) (bias s) dt).1) (List.finRange M)).2,
    (foldl_isPoissonMap (minusLiePoissonMatrix b) _ hd
      (fun s ↦ (isPoissonMap_glpSigmoidModule b (a s) (α s) (bias s) dt).2) (List.finRange M)).2⟩

/-- **Deep G-LPNets Casimir Conservation**: every differentiable Casimir `C` of
`plusLiePoissonMatrix b` is conserved identically by `glpComposedMap`. -/
theorem glpComposedMap_conserves_casimir (b : Module.Basis (Fin n) ℝ L)
    {C : (Fin n → ℝ) → ℝ} (hC : IsCasimirInvariant (plusLiePoissonMatrix b) C)
    (hCd : Differentiable ℝ C) {M : ℕ} (a : Fin M → ℝ) (α : Fin M → Fin n → ℝ)
    (bias : Fin M → ℝ) (dt : ℝ) (μ₀ : Fin n → ℝ) :
    C (glpComposedMap b a α bias dt μ₀) = C μ₀ :=
  foldl_invariant (fun s ↦ glpSigmoidModule b (a s) (α s) (bias s) dt) C
    (fun s μ ↦ glpRateTransform_conserves_casimir b hC hCd (glpSigmoidRate (a s) (bias s))
      (α s) dt μ) (List.finRange M) μ₀

/-- **Deep G-LPNets Coadjoint-Orbit Preservation**: `glpComposedMap` preserves every coadjoint
orbit `rightCoadjointOrbit` on any finite-dimensional real Lie group `G`. -/
theorem lieDualCoordCLE_glpComposedMap_mem_rightCoadjointOrbit
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [T2Space G]
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) {M : ℕ} (a : Fin M → ℝ)
    (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) (dt : ℝ) (μ₀ : Fin n → ℝ) :
    lieDualCoordCLE b (glpComposedMap b a α bias dt μ₀) ∈
      rightCoadjointOrbit (lieDualCoordCLE b μ₀) := by
  suffices hlist : ∀ (l : List (Fin M)) (μ : Fin n → ℝ),
      lieDualCoordCLE b (l.foldl (fun ν s ↦ glpSigmoidModule b (a s) (α s) (bias s) dt ν) μ) ∈
        rightCoadjointOrbit (lieDualCoordCLE b μ) from hlist (List.finRange M) μ₀
  intro l; induction l with
  | nil => exact fun μ ↦ mem_rightCoadjointOrbit_self (lieDualCoordCLE b μ)
  | cons s l ih =>
    intro μ
    obtain ⟨g₁, hg₁⟩ := (mem_rightCoadjointOrbit_iff _ _).mp
      (lieDualCoordCLE_glpRateTransform_mem_rightCoadjointOrbit b
        (glpSigmoidRate (a s) (bias s)) (α s) dt μ).2
    obtain ⟨g₂, hg₂⟩ := (mem_rightCoadjointOrbit_iff _ _).mp
      (ih (glpSigmoidModule b (a s) (α s) (bias s) dt μ))
    refine (mem_rightCoadjointOrbit_iff _ _).mpr ⟨g₁ * g₂, ?_⟩
    dsimp only [List.foldl]
    rw [rightCoadjoint_mul, hg₁, ← glpSigmoidModule_def, hg₂]

private lemma dotProduct_self_nonneg_fin {m : ℕ} (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_eq_zero_iff_fin {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)]
  exact ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Nonnegativity `0 ≤ glpMSELoss` of the G-LPNets empirical MSE loss. -/
theorem glpMSELoss_nonneg (b : Module.Basis (Fin n) ℝ L) {M N : ℕ} (h : ℝ)
    (μ₀ μf : Fin N → Fin n → ℝ) (a : Fin M → ℝ) (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) :
    0 ≤ glpMSELoss b h μ₀ μf a α bias :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg_fin _)

/-- Zero-loss characterization of `glpMSELoss` when `0 < N`. -/
theorem glpMSELoss_eq_zero_iff (b : Module.Basis (Fin n) ℝ L) {M N : ℕ} (hN : 0 < N) (h : ℝ)
    (μ₀ μf : Fin N → Fin n → ℝ) (a : Fin M → ℝ) (α : Fin M → Fin n → ℝ) (bias : Fin M → ℝ) :
    glpMSELoss b h μ₀ μf a α bias = 0 ↔
      ∀ i : Fin N, glpComposedMap b a α bias (h / (M : ℝ)) (μ₀ i) = μf i := by
  have hN0 : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [glpMSELoss_apply, mul_eq_zero, or_iff_right hN0,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dotProduct_self_nonneg_fin _]
  refine ⟨fun hz i ↦ sub_eq_zero.mp
    ((dotProduct_self_eq_zero_iff_fin _).mp (hz i (Finset.mem_univ i))),
    fun hz i _ ↦ (dotProduct_self_eq_zero_iff_fin _).mpr (sub_eq_zero.mpr (hz i))⟩

/-- **Casimir Gauge Invariance — Discrete Module Level**: if `α` lies in the span of
`{grad (C j) μ₀}` for Casimirs `C j`, then `𝕄(α) *ᵥ μ₀ = 0` and
`glpSigmoidModule b a α bias t μ₀ = μ₀`. -/
theorem glpSigmoidModule_eq_self_of_mem_span_casimir_grad {d : ℕ} (b : Module.Basis (Fin n) ℝ L)
    {C : Fin d → (Fin n → ℝ) → ℝ} (hC : ∀ j, IsCasimirInvariant (plusLiePoissonMatrix b) (C j))
    {α μ₀ : Fin n → ℝ} (hα : α ∈ Submodule.span ℝ (Set.range fun j : Fin d ↦ grad (C j) μ₀))
    (a bias t : ℝ) :
    lpGeneratorMatrix b α *ᵥ μ₀ = 0 ∧ glpSigmoidModule b a α bias t μ₀ = μ₀ := by
  let K := LinearMap.ker (Matrix.toLin' (lpDualOperatorMatrix b μ₀))
  have hspan : Submodule.span ℝ (Set.range fun j : Fin d ↦ grad (C j) μ₀) ≤ K := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (isCasimirInvariant_plusLiePoissonMatrix_iff_ker b (C j)).mp (hC j) μ₀
  have hM : lpGeneratorMatrix b α *ᵥ μ₀ = 0 :=
    (lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix b α μ₀).trans
      (by simpa only [K, LinearMap.mem_ker, Matrix.toLin'_apply] using hspan hα)
  refine ⟨hM, ?_⟩
  rw [glpSigmoidModule_apply, lpTransform_apply]
  exact exp_smul_mulVec_eq_self_of_mulVec_eq_zero hM _

/-- **Casimir Gauge Invariance — Continuous Hamiltonian Level**: adding any differentiable Casimir
`C` to a differentiable Hamiltonian `H` leaves `noncanonicalHamiltonianVec (plusLiePoissonMatrix b)`
unchanged everywhere. -/
theorem noncanonicalHamiltonianVec_add_casimir (b : Module.Basis (Fin n) ℝ L)
    {H C : (Fin n → ℝ) → ℝ} (hH : Differentiable ℝ H) (hCd : Differentiable ℝ C)
    (hC : IsCasimirInvariant (plusLiePoissonMatrix b) C) :
    noncanonicalHamiltonianVec (plusLiePoissonMatrix b) (fun μ ↦ H μ + C μ) =
      noncanonicalHamiltonianVec (plusLiePoissonMatrix b) H := by
  ext μ i
  have hker : plusLiePoissonMatrix b μ *ᵥ grad C μ = 0 := by
    rw [← lpDualOperatorMatrix_def]
    exact (isCasimirInvariant_plusLiePoissonMatrix_iff_ker b C).mp hC μ
  rw [noncanonicalHamiltonianVec_apply, grad_add (hH μ) (hCd μ), Matrix.mulVec_add, hker,
    add_zero, ← noncanonicalHamiltonianVec_apply]

end SigmoidGLPNets

/-! ### 3. Section 6.2: 6-Module (18-Parameter) Rigid-Body G-LPNets Across All Casimir Spheres -/

section RigidBodyGLPNets

/-- Scalar rotation angle `φ_s(m₀) = a * σ((α_scalar • e_k) ⬝ᵥ m₀) + bias` around axis `k : Fin 3`.
-/
def so3GLPAngle (a α_scalar bias : ℝ) (k : Fin 3) (m₀ : Fin 3 → ℝ) : ℝ :=
  a * Real.sigmoid ((α_scalar • Pi.single k (1 : ℝ)) ⬝ᵥ m₀) + bias
theorem so3GLPAngle_def (a α_scalar bias : ℝ) (k : Fin 3) :
    so3GLPAngle a α_scalar bias k =
      fun m₀ ↦ a * Real.sigmoid ((α_scalar • Pi.single k (1 : ℝ)) ⬝ᵥ m₀) + bias := by rfl
@[simp, grind =] theorem so3GLPAngle_apply (a α_scalar bias : ℝ) (k : Fin 3) (m₀ : Fin 3 → ℝ) :
    so3GLPAngle a α_scalar bias k m₀ =
      a * Real.sigmoid ((α_scalar • Pi.single k (1 : ℝ)) ⬝ᵥ m₀) + bias := by rfl

/-- Coordinate simplification `so3GLPAngle a α_scalar bias k m₀ = a * σ(α_scalar * m₀ k) + bias`. -/
theorem so3GLPAngle_eq_coord (a α_scalar bias : ℝ) (k : Fin 3) (m₀ : Fin 3 → ℝ) :
    so3GLPAngle a α_scalar bias k m₀ = a * Real.sigmoid (α_scalar * m₀ k) + bias := by
  simp [so3GLPAngle_apply, dotProduct, Pi.single_apply]

/-- Single coordinate-axis rigid-body G-LPNet rotation module around fixed basis axis `e_k`. -/
def so3GLPModule (k : Fin 3) (a α_scalar bias : ℝ) (m₀ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  NormedSpace.exp (so3GLPAngle a α_scalar bias k m₀ • crossProductMatrix ℝ (Pi.single k 1)) *ᵥ m₀
theorem so3GLPModule_def (k : Fin 3) (a α_scalar bias : ℝ) :
    so3GLPModule k a α_scalar bias = fun m₀ ↦ NormedSpace.exp
      (so3GLPAngle a α_scalar bias k m₀ • crossProductMatrix ℝ (Pi.single k 1)) *ᵥ m₀ := by rfl
@[simp, grind =] theorem so3GLPModule_apply (k : Fin 3) (a α_scalar bias : ℝ) (m₀ : Fin 3 → ℝ) :
    so3GLPModule k a α_scalar bias m₀ = NormedSpace.exp
      (so3GLPAngle a α_scalar bias k m₀ • crossProductMatrix ℝ (Pi.single k 1)) *ᵥ m₀ := by rfl

/-- Cyclic coordinate-axis schedule `0 → 1 → 2 → 0 → 1 → 2` on `Fin 6`. -/
def so3CycleAxis (s : Fin 6) : Fin 3 := ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩
theorem so3CycleAxis_def :
    so3CycleAxis = fun s : Fin 6 ↦ ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩ := by rfl
@[simp, grind =] theorem so3CycleAxis_apply (s : Fin 6) :
    so3CycleAxis s = ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- 6-module, 18-parameter rigid-body G-LPNet cycling coordinate rotations
`e₁ → e₂ → e₃ → e₁ → e₂ → e₃`. -/
def so3GLPNet6 (a α_scalar bias : Fin 6 → ℝ) (m₀ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (List.finRange 6).foldl
    (fun m s ↦ so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s) m) m₀
theorem so3GLPNet6_def (a α_scalar bias : Fin 6 → ℝ) :
    so3GLPNet6 a α_scalar bias = fun m₀ ↦ (List.finRange 6).foldl
      (fun m s ↦ so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s) m) m₀ := by rfl
@[simp, grind =] theorem so3GLPNet6_apply (a α_scalar bias : Fin 6 → ℝ) (m₀ : Fin 3 → ℝ) :
    so3GLPNet6 a α_scalar bias m₀ = (List.finRange 6).foldl
      (fun m s ↦ so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s) m) m₀ := by rfl

/-- Explicit 6-stage composition expansion of `so3GLPNet6` (`e₁ → e₂ → e₃ → e₁ → e₂ → e₃`). -/
theorem so3GLPNet6_eq_comp (a α_scalar bias : Fin 6 → ℝ) (m₀ : Fin 3 → ℝ) :
    so3GLPNet6 a α_scalar bias m₀ =
      so3GLPModule 2 (a 5) (α_scalar 5) (bias 5)
        (so3GLPModule 1 (a 4) (α_scalar 4) (bias 4)
          (so3GLPModule 0 (a 3) (α_scalar 3) (bias 3)
            (so3GLPModule 2 (a 2) (α_scalar 2) (bias 2)
              (so3GLPModule 1 (a 1) (α_scalar 1) (bias 1)
                (so3GLPModule 0 (a 0) (α_scalar 0) (bias 0) m₀))))) := by
  have h6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [so3GLPNet6_apply, h6]; rfl

/-- Iterated `r`-step discrete trajectory `(so3GLPNet6 a α_scalar bias)^[r] m₀`. -/
def so3GLPNet6Trajectory (a α_scalar bias : Fin 6 → ℝ) (m₀ : Fin 3 → ℝ) (r : ℕ) : Fin 3 → ℝ :=
  (so3GLPNet6 a α_scalar bias)^[r] m₀
theorem so3GLPNet6Trajectory_def (a α_scalar bias : Fin 6 → ℝ) (m₀ : Fin 3 → ℝ) :
    so3GLPNet6Trajectory a α_scalar bias m₀ =
      fun r ↦ (so3GLPNet6 a α_scalar bias)^[r] m₀ := by rfl
@[simp, grind =] theorem so3GLPNet6Trajectory_apply (a α_scalar bias : Fin 6 → ℝ)
    (m₀ : Fin 3 → ℝ) (r : ℕ) :
    so3GLPNet6Trajectory a α_scalar bias m₀ r = (so3GLPNet6 a α_scalar bias)^[r] m₀ := by rfl

/-- Negated hat-map basis `b_k = -soThreeEquiv ℝ (e_k)` of `𝔰𝔬(3)` whose `(+)` Lie–Poisson matrix
matches the body-momentum rigid-body bracket `crossProductOperatorField id`. -/
def so3NegBasis : Module.Basis (Fin 3) ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  (Pi.basisFun ℝ (Fin 3)).map ((LinearEquiv.neg ℝ).trans (soThreeEquiv ℝ))
theorem so3NegBasis_def :
    so3NegBasis = (Pi.basisFun ℝ (Fin 3)).map ((LinearEquiv.neg ℝ).trans (soThreeEquiv ℝ)) := by rfl
@[simp, grind =] theorem so3NegBasis_apply (k : Fin 3) :
    so3NegBasis k = -soThreeEquiv ℝ (Pi.single k 1) := by simp [so3NegBasis]

private lemma lieStructureConstants_so3NegBasis (a c d : Fin 3) :
    lieStructureConstants so3NegBasis a c d = -(Pi.single a (1 : ℝ) ⨯₃ Pi.single c 1) d := by
  let e := (LinearEquiv.neg ℝ).trans (soThreeEquiv ℝ)
  have hlie : ⁅so3NegBasis a, so3NegBasis c⁆ = e (-(Pi.single a (1 : ℝ) ⨯₃ Pi.single c 1)) := by
    simp [e, lie_soThreeEquiv]
  rw [lieStructureConstants_apply, hlie, so3NegBasis_def, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Pi.basisFun_repr, Pi.neg_apply]

/-- Under `so3NegBasis`, `plusLiePoissonMatrix` coincides with `crossProductOperatorField id`. -/
theorem plusLiePoissonMatrix_so3NegBasis :
    plusLiePoissonMatrix so3NegBasis = crossProductOperatorField id := by
  ext m a c
  rw [plusLiePoissonMatrix_apply, crossProductOperatorField_apply, id_eq]
  simp only [lieStructureConstants_so3NegBasis, Fin.sum_univ_three]
  fin_cases a <;> fin_cases c <;> simp [crossProductMatrix_apply]

/-- Under `so3NegBasis`, `lpGeneratorMatrix so3NegBasis α` equals `-crossProductMatrix ℝ α`. -/
theorem lpGeneratorMatrix_so3NegBasis (α : Fin 3 → ℝ) :
    lpGeneratorMatrix so3NegBasis α = -crossProductMatrix ℝ α := by
  ext a d; rw [lpGeneratorMatrix_apply, Matrix.neg_apply]
  simp only [lieStructureConstants_so3NegBasis, Fin.sum_univ_three]
  fin_cases a <;> fin_cases d <;> simp [crossProductMatrix_apply]

/-- Bridge between `so3GLPModule` and `glpSigmoidModule` along aligned axis `α_scalar • e_k` for
`α_scalar ≠ 0` and `α_scalar = 0`. -/
theorem so3GLPModule_eq_glpSigmoidModule (k : Fin 3) (a α_scalar bias : ℝ) :
    (α_scalar ≠ 0 → so3GLPModule k a α_scalar bias =
      glpSigmoidModule so3NegBasis a (α_scalar • Pi.single k 1) bias (-α_scalar⁻¹)) ∧
    so3GLPModule k a 0 bias = lpTransform so3NegBasis (-(a * 2⁻¹ + bias)) (Pi.single k 1) := by
  refine ⟨fun hα ↦ funext fun m₀ ↦ ?_, funext fun m₀ ↦ ?_⟩
  · rw [so3GLPModule_apply, glpSigmoidModule_apply, lpTransform_apply,
      lpGeneratorMatrix_so3NegBasis, map_smul, smul_neg, smul_smul, ← so3GLPAngle_apply]
    have hmul : -(so3GLPAngle a α_scalar bias k m₀ * -α_scalar⁻¹ * α_scalar) =
        so3GLPAngle a α_scalar bias k m₀ := by
      calc -(so3GLPAngle a α_scalar bias k m₀ * -α_scalar⁻¹ * α_scalar)
          = so3GLPAngle a α_scalar bias k m₀ * (α_scalar⁻¹ * α_scalar) := by ring
        _ = so3GLPAngle a α_scalar bias k m₀ := by rw [inv_mul_cancel₀ hα, mul_one]
    rw [← neg_smul, hmul]
  · rw [so3GLPModule_apply, lpTransform_apply, lpGeneratorMatrix_so3NegBasis, smul_neg,
      neg_smul, neg_neg, so3GLPAngle_eq_coord, zero_mul, Real.sigmoid_zero]

/-- Smoothness (`ContDiff ℝ ∞`) of `so3GLPModule k a α_scalar bias` for all parameters. -/
theorem contDiff_so3GLPModule (k : Fin 3) (a α_scalar bias : ℝ) :
    ContDiff ℝ ∞ (so3GLPModule k a α_scalar bias) := by
  let Lmap : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ := crossProductMatrix ℝ
  have hθ : ContDiff ℝ ∞ (so3GLPAngle a α_scalar bias k) := by
    rw [show so3GLPAngle a α_scalar bias k = fun m₀ ↦ a * Real.sigmoid (α_scalar * m₀ k) + bias
      from funext (so3GLPAngle_eq_coord a α_scalar bias k)]
    exact (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k)))).add contDiff_const
  convert contDiff_exp_linear_mulVec Lmap hθ (contDiff_const (c := Pi.single k (1 : ℝ)))
    contDiff_id using 1
  rfl

/-- Smoothness (`ContDiff ℝ ∞`) of the 6-module rigid-body G-LPNet `so3GLPNet6`. -/
theorem contDiff_so3GLPNet6 (a α_scalar bias : Fin 6 → ℝ) :
    ContDiff ℝ ∞ (so3GLPNet6 a α_scalar bias) :=
  foldl_contDiff (fun s ↦ so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s))
    (fun s ↦ contDiff_so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s)) (List.finRange 6)

/-- Global bijectivity of `so3GLPModule k a α_scalar bias` (including `α_scalar = 0`). -/
theorem bijective_so3GLPModule (k : Fin 3) (a α_scalar bias : ℝ) :
    Bijective (so3GLPModule k a α_scalar bias) := by
  by_cases hα : α_scalar = 0
  · subst hα; rw [(so3GLPModule_eq_glpSigmoidModule k a 0 bias).2]
    exact bijective_lpTransform so3NegBasis _ _
  · rw [(so3GLPModule_eq_glpSigmoidModule k a α_scalar bias).1 hα]
    exact bijective_glpSigmoidModule so3NegBasis _ _ _ _

/-- Global bijectivity of the 6-module rigid-body G-LPNet `so3GLPNet6`. -/
theorem bijective_so3GLPNet6 (a α_scalar bias : Fin 6 → ℝ) :
    Bijective (so3GLPNet6 a α_scalar bias) :=
  foldl_bijective (fun s ↦ so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s))
    (fun s ↦ bijective_so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s)) (List.finRange 6)

/-- Every coordinate-axis module `so3GLPModule k a α_scalar bias` is an exact coordinate Poisson
map for `crossProductOperatorField id` (for all `(a, α_scalar, bias)`, including `α_scalar = 0`). -/
theorem isPoissonMap_so3GLPModule (k : Fin 3) (a α_scalar bias : ℝ) :
    IsPoissonMap (crossProductOperatorField id) (crossProductOperatorField id)
      (so3GLPModule k a α_scalar bias) := by
  rw [← plusLiePoissonMatrix_so3NegBasis]
  by_cases hα : α_scalar = 0
  · subst hα; rw [(so3GLPModule_eq_glpSigmoidModule k a 0 bias).2]
    exact (isPoissonMap_lpTransform so3NegBasis _ _).1
  · rw [(so3GLPModule_eq_glpSigmoidModule k a α_scalar bias).1 hα]
    exact (isPoissonMap_glpSigmoidModule so3NegBasis _ _ _ _).1

/-- **Rigid-Body 6-Module G-LPNet Poisson Theorem**: `so3GLPNet6 a α_scalar bias` is an exact
nonlinear coordinate Poisson map for `crossProductOperatorField id`. -/
theorem isPoissonMap_so3GLPNet6 (a α_scalar bias : Fin 6 → ℝ) :
    IsPoissonMap (crossProductOperatorField id) (crossProductOperatorField id)
      (so3GLPNet6 a α_scalar bias) :=
  (foldl_isPoissonMap (crossProductOperatorField id)
    (fun s ↦ so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s))
    (fun s ↦ (contDiff_so3GLPModule _ _ _ _).differentiable (by simp))
    (fun s ↦ isPoissonMap_so3GLPModule _ _ _ _) (List.finRange 6)).2

/-- **Iterated Rigid-Body G-LPNet Rollout Poisson Theorem**: for every iteration `r : ℕ`,
`m₀ ↦ so3GLPNet6Trajectory a α_scalar bias m₀ r` is an exact coordinate Poisson map. -/
theorem isPoissonMap_so3GLPNet6Trajectory (a α_scalar bias : Fin 6 → ℝ) (r : ℕ) :
    IsPoissonMap (crossProductOperatorField id) (crossProductOperatorField id)
      (fun m₀ ↦ so3GLPNet6Trajectory a α_scalar bias m₀ r) := by
  have hd : Differentiable ℝ (so3GLPNet6 a α_scalar bias) :=
    (contDiff_so3GLPNet6 a α_scalar bias).differentiable (by simp)
  have hP := isPoissonMap_so3GLPNet6 a α_scalar bias
  suffices hall : Differentiable ℝ ((so3GLPNet6 a α_scalar bias)^[r]) ∧
      IsPoissonMap (crossProductOperatorField id) (crossProductOperatorField id)
        ((so3GLPNet6 a α_scalar bias)^[r]) from hall.2
  induction r with
  | zero => exact ⟨differentiable_id, isPoissonMap_id _⟩
  | succ r ih => rw [Function.iterate_succ']; exact ⟨hd.comp ih.1, hP.comp ih.2 hd⟩

private lemma exp_crossProductMatrix_dotProduct_self (θ : ℝ) (v m : Fin 3 → ℝ) :
    (NormedSpace.exp (θ • crossProductMatrix ℝ v) *ᵥ m) ⬝ᵥ
      (NormedSpace.exp (θ • crossProductMatrix ℝ v) *ᵥ m) = m ⬝ᵥ m := by
  let R := NormedSpace.exp (θ • crossProductMatrix ℝ v)
  have hR : Rᵀ * R = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp (exp_crossProductMatrix_mem_specialOrthogonalGroup θ v).1
  calc (R *ᵥ m) ⬝ᵥ (R *ᵥ m)
      = m ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ m)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = m ⬝ᵥ m := by rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- Exact Casimir norm-square preservation for a single rigid-body G-LPNet module. -/
theorem so3GLPModule_dotProduct_self (k : Fin 3) (a α_scalar bias : ℝ) (m₀ : Fin 3 → ℝ) :
    so3GLPModule k a α_scalar bias m₀ ⬝ᵥ so3GLPModule k a α_scalar bias m₀ = m₀ ⬝ᵥ m₀ :=
  exp_crossProductMatrix_dotProduct_self _ _ m₀

/-- Exact Casimir norm-square preservation for the 6-module rigid-body G-LPNet `so3GLPNet6`. -/
theorem so3GLPNet6_dotProduct_self (a α_scalar bias : Fin 6 → ℝ) (m₀ : Fin 3 → ℝ) :
    so3GLPNet6 a α_scalar bias m₀ ⬝ᵥ so3GLPNet6 a α_scalar bias m₀ = m₀ ⬝ᵥ m₀ :=
  foldl_invariant (fun s ↦ so3GLPModule (so3CycleAxis s) (a s) (α_scalar s) (bias s))
    (fun m ↦ m ⬝ᵥ m) (fun _ m ↦ so3GLPModule_dotProduct_self _ _ _ _ m) (List.finRange 6) m₀

/-- **Simultaneous Multi-Sphere Casimir Conservation**: a single 18-parameter `so3GLPNet6`
preserves `m ⬝ᵥ m` and `rigidBodyCasimir` identically for every initial momentum `m₀ : Fin 3 → ℝ`
across all Casimir spheres and every rollout step `r : ℕ`. -/
theorem so3GLPNet6Trajectory_dotProduct_self (a α_scalar bias : Fin 6 → ℝ) (m₀ : Fin 3 → ℝ)
    (r : ℕ) :
    let mr := so3GLPNet6Trajectory a α_scalar bias m₀ r
    mr ⬝ᵥ mr = m₀ ⬝ᵥ m₀ ∧ rigidBodyCasimir mr = rigidBodyCasimir m₀ := by
  intro mr
  have hdot : mr ⬝ᵥ mr = m₀ ⬝ᵥ m₀ := by
    dsimp [mr, so3GLPNet6Trajectory]
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ', Function.comp_apply, so3GLPNet6_dotProduct_self, ih]
  refine ⟨hdot, ?_⟩
  have hcas : ∀ x : Fin 3 → ℝ, rigidBodyCasimir x = (1 / 2 : ℝ) * (x ⬝ᵥ x) := fun x ↦ by
    rw [rigidBodyCasimir_def, dotProduct, Fin.sum_univ_three]; ring
  rw [hcas, hcas, hdot]

/-- Off-axis state-dependent rotation around `e₃ = ![0, 0, 1]` by angle `Real.sigmoid (m 0)`. -/
def so3OffAxisSigmoidRotation (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  NormedSpace.exp (Real.sigmoid (m 0) • crossProductMatrix ℝ ![0, 0, 1]) *ᵥ m
theorem so3OffAxisSigmoidRotation_def :
    so3OffAxisSigmoidRotation = fun m ↦
      NormedSpace.exp (Real.sigmoid (m 0) • crossProductMatrix ℝ ![0, 0, 1]) *ᵥ m := by rfl
@[simp, grind =] theorem so3OffAxisSigmoidRotation_apply (m : Fin 3 → ℝ) :
    so3OffAxisSigmoidRotation m =
      NormedSpace.exp (Real.sigmoid (m 0) • crossProductMatrix ℝ ![0, 0, 1]) *ᵥ m := by rfl

/-- **Sharpness of Rotation-Axis Alignment**: `so3OffAxisSigmoidRotation` preserves the rigid-body
Casimir `m ⬝ᵥ m` everywhere on `ℝ³`, yet is **not** a coordinate Poisson map for
`crossProductOperatorField id`. -/
theorem not_isPoissonMap_so3OffAxisSigmoidRotation :
    (∀ m : Fin 3 → ℝ,
      so3OffAxisSigmoidRotation m ⬝ᵥ so3OffAxisSigmoidRotation m = m ⬝ᵥ m) ∧
    ¬IsPoissonMap (crossProductOperatorField id) (crossProductOperatorField id)
      so3OffAxisSigmoidRotation := by
  refine ⟨fun m ↦ exp_crossProductMatrix_dotProduct_self _ _ m, fun hP ↦ ?_⟩
  let e₃ : Fin 3 → ℝ := ![0, 0, 1]
  let m₀ : Fin 3 → ℝ := ![0, 1, 0]
  let τ : (Fin 3 → ℝ) → ℝ := fun m ↦ Real.sigmoid (m 0)
  have hτ : Differentiable ℝ τ := differentiable_sigmoid.comp (differentiable_apply 0)
  obtain ⟨hd, hJ⟩ := differentiable_and_coordJacobianMatrix_exp_smul_mulVec
    (crossProductMatrix ℝ e₃) hτ
  have hcongr := (isPoissonMap_iff_coordJacobianMatrix hd).mp hP m₀
  let E := NormedSpace.exp (τ m₀ • crossProductMatrix ℝ e₃)
  let P := (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    Matrix.vecMulVec (crossProductMatrix ℝ e₃ *ᵥ m₀) (grad τ m₀)
  let J₀ := crossProductOperatorField id m₀
  have hEcongr : E * J₀ * Eᵀ = crossProductOperatorField id (E *ᵥ m₀) := by
    have hE_eq : E = NormedSpace.exp ((-τ m₀) • lpGeneratorMatrix so3NegBasis e₃) := by
      dsimp [E]; rw [lpGeneratorMatrix_so3NegBasis, smul_neg, neg_smul, neg_neg]
    dsimp only [J₀]; rw [← plusLiePoissonMatrix_so3NegBasis, hE_eq]
    exact exp_lpGeneratorMatrix_congr_plusLiePoissonMatrix so3NegBasis (-τ m₀) e₃ m₀
  have hEP : (E * P) * J₀ * (E * P)ᵀ = E * J₀ * Eᵀ := by
    simpa only [so3OffAxisSigmoidRotation_def, hJ m₀, hEcongr] using hcongr
  have hR : Eᵀ * E = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp
      (exp_crossProductMatrix_mem_specialOrthogonalGroup (τ m₀) e₃).1
  have hPcongr : P * J₀ * Pᵀ = J₀ := by
    calc P * J₀ * Pᵀ = (Eᵀ * E) * (P * J₀ * Pᵀ) * (Eᵀ * E) := by
          rw [hR, Matrix.one_mul, Matrix.mul_one]
      _ = Eᵀ * ((E * P) * J₀ * (E * P)ᵀ) * E := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Eᵀ * (E * J₀ * Eᵀ) * E := by rw [hEP]
      _ = (Eᵀ * E) * J₀ * (Eᵀ * E) := by simp only [Matrix.mul_assoc]
      _ = J₀ := by rw [hR, Matrix.one_mul, Matrix.mul_one]
  have hgradτ : grad τ m₀ = (4 : ℝ)⁻¹ • Pi.single 0 1 := by
    ext i; rw [grad_apply, Pi.smul_apply, smul_eq_mul]
    change partialDeriv i (Real.sigmoid ∘ fun m : Fin 3 → ℝ ↦ m 0) m₀ = _
    rw [partialDeriv_comp_real i differentiableAt_sigmoid (differentiableAt_apply 0 m₀),
      Real.deriv_sigmoid]
    dsimp only
    have hm₀0 : m₀ 0 = 0 := rfl
    rw [hm₀0, Real.sigmoid_zero, partialDeriv_coord_ite]
    fin_cases i <;> norm_num [Pi.single_apply]
  have hu : crossProductMatrix ℝ e₃ *ᵥ m₀ = ![-1, 0, 0] := by
    rw [crossProductMatrix_mulVec]; ext i; fin_cases i <;> simp [e₃, m₀]
  have h02 := congrFun (congrFun hPcongr 0) 2
  dsimp only [P, J₀] at h02; rw [hu, hgradτ] at h02
  simp only [crossProductOperatorField_apply, id_eq, Matrix.mul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three,
    Fin.isValue] at h02
  norm_num [m₀, crossProductMatrix_apply, Pi.single_apply] at h02

end RigidBodyGLPNets

end Papers.arxiv_2308_15349
