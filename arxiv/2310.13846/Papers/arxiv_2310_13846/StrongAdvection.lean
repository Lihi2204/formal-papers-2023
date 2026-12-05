module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, "A stabilizing effect of
   advection on planar interfaces in singularly perturbed reaction-diffusion equations",
   arXiv:2310.13846, https://arxiv.org/abs/2310.13846v1, DOI: https://doi.org/10.1137/23m1610872.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2310_13846.LinearStability

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Strong Advection Regime: 3-Fast-1-Slow Fronts, Adjoint Reduction, and Universal Stability
Formalization of Section 4 and Section 2.3's strong-advection stability criterion of Paul Carter,
*A stabilizing effect of advection on planar interfaces in singularly perturbed reaction-diffusion
equations* (`arXiv:2310.13846`, `main.tex`), under standard Lean
axioms.
## Source correspondence (`main.tex`)
* §4.1 (`628–681`): `IsStrongFastTravelingWaveSol`, `IsStrongLayerSol`, `strongLayerJacobian`,
  `IsStrongCriticalManifoldPoint`, `isStrongLayerSol_const_of_isStrongCriticalManifoldPoint`,
  `isStrongLayerSol_const_iff_isStrongCriticalManifoldPoint`, `strongLayer_eigenvalues`,
  `strongSlowFlow_iff`, `not_neg_reducedSlowG_of_isBistableSteadyState`,
  `IsStrongAdvectionExistence`, `deriv_neg_of_isStrongAdvectionExistence`,
  `eventually_eq_of_tendsto_repelling_slow_ode`, `vStar_eq_VPlus_of_repelling_slow_ode`,
  `strongFastQTildeProfile`, `hasDerivAt_strongFastQTildeProfile_and_limits`,
  `strongFastQTildeProfile_limits_isStrongCriticalManifoldPoint`.
* §2.3 (`265–268`) & §4.2 (`685–724`): `IsStrongFastAdjointSol`, `IsStrongSlowAdjointSol`,
  `strongSlowReducedAdjoint_iff`, `strongSlowAdjoint_solves`,
  `strongSlowAdjoint_eq_mul_inv_deriv`, `errata_strong_slow_adjoint_inv_counterexample`,
  `strongSlowAdjoint_alphaMin_eq_zero`, `isStrongAdjoint_witness`,
  `lambdaC2_strong_leading_eq_neg_one`, `isBigO_lambdaC2_strong_advection`.
## Formalization Notes
* Assumption 5 (`main.tex:656–658`, `407–409`): `G < 0` on `[V^+, V^-)` contradicts Assumption 1
  (`not_neg_reducedSlowG_of_isBistableSteadyState`); repaired in `IsStrongAdvectionExistence`.
* Slow reduced adjoint (`main.tex:720`): `(717)` gives `α^- (v_η^-(η))⁻¹`
  (`strongSlowAdjoint_solves`) rather than `α^- v^-(η)⁻¹`
  (`errata_strong_slow_adjoint_inv_counterexample`).
-/
@[expose] public section
namespace Papers.arxiv_2310_13846
open Asymptotics Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff
/-! ### 1. Rescaled 3-fast-1-slow system, layer problem, and normal hyperbolicity -/
/-- Rescaled four-dimensional traveling-wave ODE system in `(u, p, v, qTilde)`. -/
def IsStrongFastTravelingWaveSol (F G : ℝ × ℝ → ℝ) (r eps c : ℝ) (u p v qTilde : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧
    ∀ ξ : ℝ, deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧ deriv v ξ = eps * qTilde ξ ∧
      deriv qTilde ξ = r * (-(1 + eps * c) * qTilde ξ - G (u ξ, v ξ))
theorem isStrongFastTravelingWaveSol_def (F G : ℝ × ℝ → ℝ) (r eps c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsStrongFastTravelingWaveSol F G r eps c u p v qTilde = (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧
      ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ ξ : ℝ, deriv u ξ = p ξ ∧
        deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧ deriv v ξ = eps * qTilde ξ ∧
        deriv qTilde ξ = r * (-(1 + eps * c) * qTilde ξ - G (u ξ, v ξ))) := rfl
@[simp, grind =]
theorem isStrongFastTravelingWaveSol_iff (F G : ℝ × ℝ → ℝ) (r eps c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsStrongFastTravelingWaveSol F G r eps c u p v qTilde ↔ ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧
      ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ ξ : ℝ, deriv u ξ = p ξ ∧
        deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧ deriv v ξ = eps * qTilde ξ ∧
        deriv qTilde ξ = r * (-(1 + eps * c) * qTilde ξ - G (u ξ, v ξ)) := Iff.rfl
/-- Equivalence between `IsFastTravelingWaveSol` and `IsStrongFastTravelingWaveSol` under
`q = (δ / r) * qTilde` when `0 < δ`, `0 < r`, `ν = r / δ ^ 2`, and `eps = δ ^ 2 / r`. -/
theorem isFastTravelingWaveSol_iff_isStrongFastTravelingWaveSol (F G : ℝ × ℝ → ℝ) {δ r ν eps : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hν : ν = r / δ ^ 2) (heps : eps = δ ^ 2 / r) (c : ℝ)
    (u p v qTilde : ℝ → ℝ) : IsFastTravelingWaveSol F G δ ν c u p v (fun ξ ↦ (δ / r) * qTilde ξ) ↔
      IsStrongFastTravelingWaveSol F G r eps c u p v qTilde := by
  have hδ0 : δ ≠ 0 := hδ.ne'; have hr0 : r ≠ 0 := hr.ne'
  subst hν heps; refine ⟨fun ⟨hu, hp, hv, hq, hode⟩ ↦ ?_, fun ⟨hu, hp, hv, hqT, hode⟩ ↦ ?_⟩
  · have hqT : ContDiff ℝ 1 qTilde := by
      rw [show qTilde = fun ξ ↦ (r / δ) * ((δ / r) * qTilde ξ) from funext fun _ ↦ by field_simp]
      exact contDiff_const.mul hq
    refine ⟨hu, hp, hv, hqT, fun ξ ↦ ?_⟩; obtain ⟨h1, h2, h3, h4⟩ := hode ξ
    rw [deriv_const_mul_field] at h4; have hmul := congrArg (fun z ↦ (r / δ) * z) h4
    refine ⟨h1, h2, by rw [h3]; field_simp, ?_⟩
    rwa [show (r / δ) * (δ / r * deriv qTilde ξ) = deriv qTilde ξ by field_simp,
      show (r / δ) * (-δ ^ 2 * (r / δ ^ 2 + c) * (δ / r * qTilde ξ) - δ * G (u ξ, v ξ)) =
        r * (-(1 + δ ^ 2 / r * c) * qTilde ξ - G (u ξ, v ξ)) by field_simp] at hmul
  · refine ⟨hu, hp, hv, contDiff_const.mul hqT, fun ξ ↦ ?_⟩; obtain ⟨h1, h2, h3, h4⟩ := hode ξ
    exact ⟨h1, h2, by rw [h3]; field_simp, by rw [deriv_const_mul_field, h4]; field_simp⟩
/-- Three-dimensional fast layer ODE system at frozen slow coordinate `v` (`eps = 0`). -/
def IsStrongLayerSol (F G : ℝ × ℝ → ℝ) (r c v : ℝ) (u p qTilde : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 qTilde ∧ ∀ ξ : ℝ, deriv u ξ = p ξ ∧
    deriv p ξ = -c * p ξ - F (u ξ, v) ∧ deriv qTilde ξ = -r * (qTilde ξ + G (u ξ, v))
theorem isStrongLayerSol_def (F G : ℝ × ℝ → ℝ) (r c v : ℝ) (u p qTilde : ℝ → ℝ) :
    IsStrongLayerSol F G r c v u p qTilde = (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧
      ContDiff ℝ 1 qTilde ∧ ∀ ξ : ℝ, deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v) ∧
        deriv qTilde ξ = -r * (qTilde ξ + G (u ξ, v))) := rfl
@[simp, grind =]
theorem isStrongLayerSol_iff (F G : ℝ × ℝ → ℝ) (r c v : ℝ) (u p qTilde : ℝ → ℝ) :
    IsStrongLayerSol F G r c v u p qTilde ↔ ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧
      ContDiff ℝ 1 qTilde ∧ ∀ ξ : ℝ, deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v) ∧
        deriv qTilde ξ = -r * (qTilde ξ + G (u ξ, v)) := Iff.rfl
/-- At `eps = 0` with frozen `v₀`, the 4D system reduces to `IsStrongLayerSol`. -/
theorem isStrongFastTravelingWaveSol_zero_eps_iff (F G : ℝ × ℝ → ℝ) (r c v₀ : ℝ)
    (u p qTilde : ℝ → ℝ) : IsStrongFastTravelingWaveSol F G r 0 c u p (fun _ ↦ v₀) qTilde ↔
      IsStrongLayerSol F G r c v₀ u p qTilde := by
  simp only [isStrongFastTravelingWaveSol_iff, isStrongLayerSol_iff, contDiff_const, true_and,
    deriv_const', zero_mul, add_zero]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Point `(u, p, v, qTilde)` lying on the critical manifold branch for a nullcline graph `f`. -/
def IsStrongCriticalManifoldPoint (G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (v u p qTilde : ℝ) : Prop :=
  p = 0 ∧ u = f v ∧ qTilde = -G (f v, v)
theorem isStrongCriticalManifoldPoint_def (G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (v u p qTilde : ℝ) :
    IsStrongCriticalManifoldPoint G f v u p qTilde =
      (p = 0 ∧ u = f v ∧ qTilde = -G (f v, v)) := rfl
@[simp, grind =]
theorem isStrongCriticalManifoldPoint_iff (G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (v u p qTilde : ℝ) :
    IsStrongCriticalManifoldPoint G f v u p qTilde ↔
      p = 0 ∧ u = f v ∧ qTilde = -G (f v, v) := Iff.rfl
/-- For `r ≠ 0`, a constant state solves `IsStrongLayerSol` iff it is on the critical manifold. -/
theorem isStrongLayerSol_const_iff (F G : ℝ × ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) (c v u₀ p₀ q₀ : ℝ) :
    IsStrongLayerSol F G r c v (fun _ ↦ u₀) (fun _ ↦ p₀) (fun _ ↦ q₀) ↔
      p₀ = 0 ∧ F (u₀, v) = 0 ∧ q₀ = -G (u₀, v) := by
  simp only [isStrongLayerSol_iff, contDiff_const, true_and, deriv_const']
  refine ⟨fun h ↦ ?_, fun ⟨hp, hF, hq⟩ _ ↦ by subst hp hq; simp [hF]⟩
  obtain ⟨h1, h2, h3⟩ := h 0; subst p₀
  have hq := (mul_eq_zero.mp h3.symm).resolve_left (neg_ne_zero.mpr hr)
  exact ⟨rfl, by linarith, by linarith⟩
/-- Any critical-manifold point `(u₀, p₀, v, q₀)` on a nullcline branch `f` yields a constant
equilibrium solution of `IsStrongLayerSol`. -/
theorem isStrongLayerSol_const_of_isStrongCriticalManifoldPoint {F : ℝ × ℝ → ℝ}
    (G : ℝ × ℝ → ℝ) {f : ℝ → ℝ} {I : Set ℝ} (r c : ℝ) {v u₀ p₀ q₀ : ℝ}
    (hf : IsNullclineBranch F f I) (hv : v ∈ I)
    (hcm : IsStrongCriticalManifoldPoint G f v u₀ p₀ q₀) :
    IsStrongLayerSol F G r c v (fun _ ↦ u₀) (fun _ ↦ p₀) (fun _ ↦ q₀) := by
  rcases (isStrongCriticalManifoldPoint_iff ..).mp hcm with ⟨rfl, rfl, rfl⟩
  rw [isStrongLayerSol_iff]
  refine ⟨contDiff_const, contDiff_const, contDiff_const, fun _ ↦ ?_⟩
  simp [(hf.2 v hv).1]
/-- For `r ≠ 0` and `u₀ = f v` on a nullcline branch, a constant state solves `IsStrongLayerSol`
iff it satisfies `IsStrongCriticalManifoldPoint`. -/
theorem isStrongLayerSol_const_iff_isStrongCriticalManifoldPoint {F : ℝ × ℝ → ℝ}
    (G : ℝ × ℝ → ℝ) {f : ℝ → ℝ} {I : Set ℝ} {r : ℝ} (hr : r ≠ 0) (c v : ℝ)
    {u₀ : ℝ} (hu : u₀ = f v) (p₀ q₀ : ℝ) (hf : IsNullclineBranch F f I) (hv : v ∈ I) :
    IsStrongLayerSol F G r c v (fun _ ↦ u₀) (fun _ ↦ p₀) (fun _ ↦ q₀) ↔
      IsStrongCriticalManifoldPoint G f v u₀ p₀ q₀ := by
  refine ⟨fun hsol ↦ ?_, isStrongLayerSol_const_of_isStrongCriticalManifoldPoint G r c hf hv⟩
  obtain ⟨hp, _, hq⟩ := (isStrongLayerSol_const_iff F G hr c v u₀ p₀ q₀).mp hsol
  exact (isStrongCriticalManifoldPoint_iff ..).mpr ⟨hp, hu, by rw [← hu, hq]⟩
/-- Jacobian matrix of the 3D fast layer vector field with respect to `(u, p, qTilde)`. -/
noncomputable def strongLayerJacobian (F G : ℝ × ℝ → ℝ) (r c u v : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 1, 0 => -partialU F u v | 1, 1 => -c | 1, 2 => 0
    | 2, 0 => -r * partialU G u v | 2, 1 => 0 | 2, 2 => -r
theorem strongLayerJacobian_def (F G : ℝ × ℝ → ℝ) (r c u v : ℝ) :
    strongLayerJacobian F G r c u v = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 1, 0 => -partialU F u v | 1, 1 => -c | 1, 2 => 0
      | 2, 0 => -r * partialU G u v | 2, 1 => 0 | 2, 2 => -r := rfl
/-- Normal hyperbolicity and `+1` stable dimension: `strongLayerJacobian` at `(f v, v)` has
characteristic polynomial `(X - C μ_-) (X - C μ_+) (X + C r)` with `μ_- < 0`, `-r < 0 < μ_+`. -/
theorem strongLayer_eigenvalues {F : ℝ × ℝ → ℝ} (G : ℝ × ℝ → ℝ) {f : ℝ → ℝ} {I : Set ℝ}
    {r c v : ℝ} (hf : IsNullclineBranch F f I) (hv : v ∈ I) (hr : 0 < r) :
    let a := partialU F (f v) v
    (strongLayerJacobian F G r c (f v) v).charpoly =
        (X - C (fastLayerRootMinus c a)) * (X - C (fastLayerRootPlus c a)) * (X + C r) ∧
      fastLayerRootMinus c a < 0 ∧ -r < 0 ∧ 0 < fastLayerRootPlus c a := by
  intro a; obtain ⟨hneg, hpos, _, _⟩ := fastLayerRoots_saddle c (hf.2 v hv).2
  have hsq := Real.sq_sqrt (by linarith [sq_nonneg c, (hf.2 v hv).2] : 0 ≤ c ^ 2 - 4 * a)
  have hsum : fastLayerRootMinus c a + fastLayerRootPlus c a = -c := by
    rw [fastLayerRootMinus_def, fastLayerRootPlus_def]; ring
  have hprod : fastLayerRootMinus c a * fastLayerRootPlus c a = a := by
    rw [fastLayerRootMinus_def, fastLayerRootPlus_def]; nlinarith
  refine ⟨?_, hneg, neg_lt_zero.mpr hr, hpos⟩; let M := strongLayerJacobian F G r c (f v) v
  rw [Matrix.charpoly, Matrix.det_fin_three,
    show M.charmatrix 0 0 = X by simp [M, strongLayerJacobian_def],
    show M.charmatrix 0 1 = -1 by simp [M, strongLayerJacobian_def],
    show M.charmatrix 0 2 = 0 by simp [M, strongLayerJacobian_def],
    show M.charmatrix 1 0 = C a by simp [M, strongLayerJacobian_def, a],
    show M.charmatrix 1 1 = X + C c by simp [M, strongLayerJacobian_def, sub_eq_add_neg],
    show M.charmatrix 1 2 = 0 by simp [M, strongLayerJacobian_def],
    show M.charmatrix 2 2 = X + C r by simp [M, strongLayerJacobian_def, sub_eq_add_neg],
    show C c = -(C (fastLayerRootMinus c a) + C (fastLayerRootPlus c a)) by
      rw [← map_add, hsum, map_neg, neg_neg],
    show C a = C (fastLayerRootMinus c a) * C (fastLayerRootPlus c a) by rw [← map_mul, hprod]]
  ring

/-! ### 2. Reduced slow flow, repaired existence hypothesis, `v_* = V^+`, and `q̃_*` profile -/
/-- Slow-coordinate chain rule reducing `v' = eps * (-G(f(v), v))` for `v(ξ) = vSlow(eps * ξ)`. -/
theorem strongSlowFlow_iff (G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) {eps : ℝ} (heps : eps ≠ 0)
    {vSlow : ℝ → ℝ} (hv : Differentiable ℝ vSlow) (ξ : ℝ) :
    deriv (fun s ↦ vSlow (eps * s)) ξ = eps * (-G (f (vSlow (eps * ξ)), vSlow (eps * ξ))) ↔
      deriv vSlow (eps * ξ) = -G (f (vSlow (eps * ξ)), vSlow (eps * ξ)) := by
  rw [show deriv (fun s ↦ vSlow (eps * s)) ξ = eps * deriv vSlow (eps * ξ) by
    simpa [Function.comp_def, mul_comm] using
      ((hv (eps * ξ)).hasDerivAt.comp ξ (hasDerivAt_const_mul eps (x := ξ))).deriv,
    mul_right_inj' heps]
/-- Near any bistable steady state `(UMin, VMin)` on `IsNullclineBranch F fMin IMin` with
`VPlus < VMin`, there exists `v ∈ [VPlus, VMin)` where `0 < G(fMin v, v)`. -/
theorem not_neg_reducedSlowG_of_isBistableSteadyState {F G : ℝ × ℝ → ℝ} {fMin : ℝ → ℝ}
    {IMin : Set ℝ} {UMin VMin VPlus : ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hf : IsNullclineBranch F fMin IMin) (hI : IMin ∈ 𝓝 VMin) (hfV : fMin VMin = UMin)
    (hbs : IsBistableSteadyState F G UMin VMin) (hV : VPlus < VMin) :
    (∃ v ∈ Ico VPlus VMin, 0 < G (fMin v, v)) ∧ ¬ ∀ v ∈ Ico VPlus VMin, G (fMin v, v) < 0 := by
  let g : ℝ → ℝ := fun v ↦ G (fMin v, v)
  have hsl : ∀ᶠ v in 𝓝[≠] VMin, slope g VMin v < 0 := (hasDerivAt_iff_tendsto_slope.mp
    ((hasDerivAt_comp_pair hG ((hf.1.contDiffAt hI).differentiableAt one_ne_zero).hasDerivAt
      (hasDerivAt_id' VMin)).differentiableAt.hasDerivAt)).eventually
    (Iio_mem_nhds (deriv_reducedSlowG_neg hF hG hf hI hfV hbs).2)
  obtain ⟨δ, hδ, hsl'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsl)
  let v := max VPlus (VMin - δ / 2)
  have hv_mem : v ∈ Ico VPlus VMin := ⟨le_max_left _ _, max_lt hV (by linarith)⟩
  have hv_sl := hsl' (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv_mem.2)]
    linarith [le_max_right VPlus (VMin - δ / 2)]) hv_mem.2.ne
  rw [slope_def_field, show g VMin = 0 by simp [g, hfV, hbs.1.2], sub_zero, div_neg_iff] at hv_sl
  have hpos := hv_sl.elim And.left fun h ↦ absurd h.2 (by linarith [hv_mem.2])
  exact ⟨⟨v, hv_mem, hpos⟩, fun hall ↦ by linarith [hall v hv_mem]⟩
/-- Repaired strong-advection slow-flow hypothesis: `0 < G(fMin v, v)` on `[VPlus, VMin)`. -/
def IsStrongAdvectionExistence (G : ℝ × ℝ → ℝ) (VMin VPlus : ℝ) (fMin : ℝ → ℝ) (IMin : Set ℝ) :
    Prop := VPlus < VMin ∧ Icc VPlus VMin ⊆ IMin ∧ ∀ v ∈ Ico VPlus VMin, 0 < G (fMin v, v)
theorem isStrongAdvectionExistence_def (G : ℝ × ℝ → ℝ) (VMin VPlus : ℝ) (fMin : ℝ → ℝ)
    (IMin : Set ℝ) : IsStrongAdvectionExistence G VMin VPlus fMin IMin =
      (VPlus < VMin ∧ Icc VPlus VMin ⊆ IMin ∧ ∀ v ∈ Ico VPlus VMin, 0 < G (fMin v, v)) := rfl
@[simp, grind =]
theorem isStrongAdvectionExistence_iff (G : ℝ × ℝ → ℝ) (VMin VPlus : ℝ) (fMin : ℝ → ℝ)
    (IMin : Set ℝ) : IsStrongAdvectionExistence G VMin VPlus fMin IMin ↔
      VPlus < VMin ∧ Icc VPlus VMin ⊆ IMin ∧ ∀ v ∈ Ico VPlus VMin, 0 < G (fMin v, v) := Iff.rfl
/-- Under `IsStrongAdvectionExistence`, slow trajectories in `[VPlus, VMin)` strictly decrease. -/
theorem deriv_neg_of_isStrongAdvectionExistence {G : ℝ × ℝ → ℝ} {VMin VPlus : ℝ}
    {fMin vMin : ℝ → ℝ} {IMin : Set ℝ} (hex : IsStrongAdvectionExistence G VMin VPlus fMin IMin)
    (hode : ∀ η ≤ 0, HasDerivAt vMin (-G (fMin (vMin η), vMin η)) η)
    (hmem : ∀ η ≤ 0, vMin η ∈ Ico VPlus VMin) :
    (∀ η ≤ 0, deriv vMin η < 0) ∧ StrictAntiOn vMin (Iic 0) := by
  have hneg : ∀ η ≤ 0, deriv vMin η < 0 := fun η hη ↦ by
    rw [(hode η hη).deriv]; exact neg_lt_zero.mpr (hex.2.2 (vMin η) (hmem η hη))
  exact ⟨hneg, strictAntiOn_of_deriv_neg (convex_Iic 0)
    (fun η hη ↦ (hode η hη).continuousAt.continuousWithinAt)
    fun η hη ↦ hneg η (by rw [interior_Iic] at hη; exact hη.le)⟩
/-- Local repelling property of `VPlus` on the upper slow critical manifold branch. -/
theorem eventually_eq_of_tendsto_repelling_slow_ode {F G : ℝ × ℝ → ℝ} {fPlus : ℝ → ℝ}
    {IPlus : Set ℝ} {UPlus VPlus : ℝ} {v : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hfPlus : IsNullclineBranch F fPlus IPlus) (hI : IPlus ∈ 𝓝 VPlus) (hfV : fPlus VPlus = UPlus)
    (hbs : IsBistableSteadyState F G UPlus VPlus)
    (hode : ∀ η ≥ 0, HasDerivAt v (-G (fPlus (v η), v η)) η) (hlim : Tendsto v atTop (𝓝 VPlus)) :
    ∃ T ≥ 0, ∀ η ≥ T, v η = VPlus := by
  let g : ℝ → ℝ := fun u ↦ -G (fPlus u, u)
  have hsl : ∀ᶠ u in 𝓝[≠] VPlus, 0 < slope g VPlus u := (hasDerivAt_iff_tendsto_slope.mp
    ((hasDerivAt_comp_pair hG ((hfPlus.1.contDiffAt hI).differentiableAt one_ne_zero).hasDerivAt
      (hasDerivAt_id' VPlus)).differentiableAt.hasDerivAt.neg)).eventually
    (Ioi_mem_nhds (neg_pos.mpr (deriv_reducedSlowG_neg hF hG hfPlus hI hfV hbs).2))
  obtain ⟨ρ, hρ, hsl'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsl)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds VPlus hρ))
  let T := max 0 T₀; let φ : ℝ → ℝ := fun η ↦ (v η - VPlus) ^ 2
  have hφ_d : ∀ η ≥ 0, HasDerivAt φ (2 * (v η - VPlus) * g (v η)) η := fun η hη ↦
    (((hode η hη).sub_const VPlus).pow 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [g]; ring)
  have hmono : MonotoneOn φ (Ici T) := monotoneOn_of_deriv_nonneg (convex_Ici T)
    (fun η hη ↦ (hφ_d η (le_trans (le_max_left 0 T₀) hη)).continuousAt.continuousWithinAt)
    (fun η hη ↦ by rw [interior_Ici] at hη; exact
      (hφ_d η (le_trans (le_max_left 0 T₀) hη.le)).differentiableAt.differentiableWithinAt)
    (fun η hη ↦ by
      rw [interior_Ici] at hη; rw [(hφ_d η (le_trans (le_max_left 0 T₀) hη.le)).deriv]
      by_cases hv_eq : v η = VPlus; · simp [hv_eq]
      have hsl_pos := hsl' (hT₀ η (le_trans (le_max_right 0 T₀) hη.le)) hv_eq
      rw [slope_def_field, show g VPlus = 0 by simp [g, hfV, hbs.1.2], sub_zero, div_pos_iff]
        at hsl_pos
      rcases hsl_pos with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith)
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by simpa [φ] using (hlim.sub_const VPlus).pow 2
  exact ⟨T, le_max_left 0 T₀, fun η hη ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (ge_of_tendsto hφ_lim (Filter.eventually_atTop.mpr ⟨η, fun s hs ↦
      hmono hη (le_trans hη hs) hs⟩)) (sq_nonneg _)))⟩
/-- Global triviality of the stable manifold of `VPlus` on an open convex branch domain `IPlus`,
forcing `v η = VPlus` for all `η ≥ 0` and `v 0 = VPlus`. -/
theorem vStar_eq_VPlus_of_repelling_slow_ode {F G : ℝ × ℝ → ℝ} {fPlus : ℝ → ℝ} {IPlus : Set ℝ}
    {UPlus VPlus : ℝ} {v : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hfPlus : IsNullclineBranch F fPlus IPlus) (hI_open : IsOpen IPlus)
    (hI_conv : Convex ℝ IPlus) (hVP : VPlus ∈ IPlus) (hfV : fPlus VPlus = UPlus)
    (hbs : IsBistableSteadyState F G UPlus VPlus) (hv_mem : ∀ η ≥ 0, v η ∈ IPlus)
    (hode : ∀ η ≥ 0, HasDerivAt v (-G (fPlus (v η), v η)) η) (hlim : Tendsto v atTop (𝓝 VPlus)) :
    (∀ η ≥ 0, v η = VPlus) ∧ v 0 = VPlus := by
  suffices hall : ∀ η ≥ 0, v η = VPlus from ⟨hall, hall 0 le_rfl⟩
  obtain ⟨T, hT0, hTeq⟩ := eventually_eq_of_tendsto_repelling_slow_ode hF hG hfPlus
    (hI_open.mem_nhds hVP) hfV hbs hode hlim
  intro η₀ hη₀; by_cases hge : T ≤ η₀; · exact hTeq η₀ hge
  push Not at hge; let h : ℝ → ℝ := fun u ↦ G (fPlus u, u); let w : ℝ → ℝ := fun s ↦ v (T - s)
  have hh_cd : ContDiffOn ℝ 1 h IPlus := hG.comp_contDiffOn (hfPlus.1.prodMk contDiffOn_id)
  have hw_cont : ContinuousOn w (Icc 0 T) := fun s hs ↦ ((hode (T - s) (by linarith [hs.2])).scomp
    s ((hasDerivAt_const s T).sub (hasDerivAt_id s))).continuousAt.continuousWithinAt
  obtain ⟨s₁, hs₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT0⟩ hw_cont
  obtain ⟨s₂, hs₂, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT0⟩ hw_cont
  have hab : Icc (w s₁) (w s₂) ⊆ IPlus := hI_conv.ordConnected.out
    (hv_mem (T - s₁) (by linarith [hs₁.2])) (hv_mem (T - s₂) (by linarith [hs₂.2]))
  have hVP_ab : VPlus ∈ Icc (w s₁) (w s₂) :=
    (show w 0 = VPlus by simp [w, hTeq T le_rfl]) ▸ ⟨hmin ⟨le_rfl, hT0⟩, hmax ⟨le_rfl, hT0⟩⟩
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hh_cd.continuousOn_derivWithin hI_open.uniqueDiffOn le_rfl).mono hab).congr
      fun u hu ↦ (derivWithin_of_isOpen hI_open (hab hu)).symm)
  have hh_lip : ∀ u ∈ Icc (w s₁) (w s₂), ‖h u - h VPlus‖ ≤ max L 0 * ‖u - VPlus‖ := fun u hu ↦
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hh_cd.contDiffAt (hI_open.mem_nhds (hab hz))).differentiableAt one_ne_zero)
      (fun z hz ↦ (hL z hz).trans (le_max_left L 0)) hVP_ab hu
  have hw_d : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ w s - VPlus) (h (w s) - h VPlus) (Ici s) s := fun s hs ↦ by
    have hd := (hode (T - s) (by linarith [hs.2])).scomp s
      ((hasDerivAt_const s T).sub (hasDerivAt_id s))
    refine ((hd.sub_const VPlus).congr_deriv ?_).hasDerivWithinAt
    rw [smul_eq_mul, show h VPlus = 0 by simp [h, hfV, hbs.1.2]]; dsimp [h, w]; ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hw_cont.sub continuousOn_const) hw_d (by simp [w, hTeq T le_rfl])
    (fun s hs ↦ hh_lip (w s) ⟨hmin ⟨hs.1, hs.2.le⟩, hmax ⟨hs.1, hs.2.le⟩⟩) (T - η₀)
    ⟨by linarith, by linarith⟩
  linarith [show v η₀ - VPlus = 0 by simpa [w] using hzero]
/-- Variation-of-constants fast-layer `q̃_*` profile along a fast heteroclinic jump `u_*`. -/
noncomputable def strongFastQTildeProfile (G : ℝ × ℝ → ℝ) (r vStar : ℝ) (uStar : ℝ → ℝ)
    (ξ : ℝ) : ℝ := -r * ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * G (uStar (ξ - s), vStar)
theorem strongFastQTildeProfile_def (G : ℝ × ℝ → ℝ) (r vStar : ℝ) (uStar : ℝ → ℝ) (ξ : ℝ) :
    strongFastQTildeProfile G r vStar uStar ξ =
      -r * ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * G (uStar (ξ - s), vStar) := rfl
private lemma sub_left_emb_and_mp (b : ℝ) : MeasurableEmbedding (fun s : ℝ ↦ b - s) ∧
    MeasurePreserving (fun s : ℝ ↦ b - s) (volume.restrict (Ici 0))
      (volume.restrict (Iic b)) := by
  refine ⟨?_, ?_⟩
  · rw [show (fun s : ℝ ↦ b - s) = ⇑((Homeomorph.neg ℝ).trans (Homeomorph.addLeft b)) from
      funext fun s ↦ by simp; ring]
    exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft b)).measurableEmbedding
  · have hmp := ((volume : Measure ℝ).measurePreserving_sub_left b).restrict_preimage
      (measurableSet_Iic : MeasurableSet (Iic b))
    rwa [show (fun s : ℝ ↦ b - s) ⁻¹' Iic b = Ici 0 by
      ext; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro <;> linarith] at hmp
/-- Change-of-variables equivalence expressing `strongFastQTildeProfile` over `(-∞, ξ]`. -/
theorem strongFastQTildeProfile_eq_integral_Iic (G : ℝ × ℝ → ℝ) (r vStar : ℝ) (uStar : ℝ → ℝ)
    (ξ : ℝ) : strongFastQTildeProfile G r vStar uStar ξ =
      -r * ∫ ξTilde in Iic ξ, Real.exp (-r * (ξ - ξTilde)) * G (uStar ξTilde, vStar) := by
  rw [strongFastQTildeProfile_def]; congr 1; simpa only [Function.comp_def, sub_sub_cancel] using
    (sub_left_emb_and_mp ξ).2.integral_comp (sub_left_emb_and_mp ξ).1
      (fun ξTilde ↦ Real.exp (-r * (ξ - ξTilde)) * G (uStar ξTilde, vStar))
private lemma integral_exp_neg_mul_Ici {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s ↦ Real.exp (-r * s)) (Ici (0 : ℝ)) ∧
      (∫ s in Ici (0 : ℝ), Real.exp (-r * s)) = 1 / r := by
  have hr0 : r ≠ 0 := hr.ne'; let F : ℝ → ℝ := fun s ↦ -(1 / r) * Real.exp (-r * s)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-r * s)) s := fun s _ ↦
    (((Real.hasDerivAt_exp (-r * s)).comp s (hasDerivAt_const_mul (-r) (x := s))).const_mul
      (-(1 / r))).congr_deriv (by field_simp)
  have hlim : Tendsto F atTop (𝓝 0) := by simpa [F] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul (-(1 / r))
  rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm, integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun s _ ↦ (Real.exp_pos _).le) hlim]
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv (fun s _ ↦ (Real.exp_pos _).le) hlim,
    by simp [F]⟩
private lemma bounded_continuous_of_tendsto {g : ℝ → ℝ} {a b : ℝ} (hg : Continuous g)
    (hbot : Tendsto g atBot (𝓝 a)) (htop : Tendsto g atTop (𝓝 b)) : ∃ M, ∀ x, |g x| ≤ M := by
  obtain ⟨L, hL⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds a zero_lt_one))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds b zero_lt_one))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := min L 0) (b := max R 0)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max C (max (|a| + 1) (|b| + 1)), fun x ↦ ?_⟩
  rcases le_or_gt x (min L 0) with hxL | hxL
  · have hd : |g x - a| < 1 := by simpa [Real.dist_eq] using hL x (hxL.trans (min_le_left L 0))
    exact (by linarith [abs_sub_abs_le_abs_sub (g x) a] : |g x| ≤ |a| + 1).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rcases le_or_gt (max R 0) x with hxR | hxR
    · have hd : |g x - b| < 1 := by simpa [Real.dist_eq] using hR x ((le_max_left R 0).trans hxR)
      exact (by linarith [abs_sub_abs_le_abs_sub (g x) b] : |g x| ≤ |b| + 1).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact (by simpa [Real.norm_eq_abs] using hC x ⟨hxL.le, hxR.le⟩ : |g x| ≤ C).trans
        (le_max_left _ _)
/-- Differentiability, 3D fast-layer ODE satisfaction, and endpoint limits of `q̃_*`. -/
theorem hasDerivAt_strongFastQTildeProfile_and_limits {F G : ℝ × ℝ → ℝ}
    {r vStar cStar uMin uPlus : ℝ} {uStar : ℝ → ℝ} (hr : 0 < r) (hG : Continuous G)
    (hhet : IsFastHeteroclinicOrbit F vStar cStar uMin uPlus uStar) :
    (∀ ξ, HasDerivAt (strongFastQTildeProfile G r vStar uStar)
        (-r * (strongFastQTildeProfile G r vStar uStar ξ + G (uStar ξ, vStar))) ξ) ∧
      IsStrongLayerSol F G r cStar vStar uStar (deriv uStar)
        (strongFastQTildeProfile G r vStar uStar) ∧
      Tendsto (strongFastQTildeProfile G r vStar uStar) atBot (𝓝 (-G (uMin, vStar))) ∧
      Tendsto (strongFastQTildeProfile G r vStar uStar) atTop (𝓝 (-G (uPlus, vStar))) := by
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨hu_cd, hu_ode, hu_bot, hu_top, _, _⟩ := (isFastHeteroclinicOrbit_iff ..).mp hhet
  let g : ℝ → ℝ := fun x ↦ G (uStar x, vStar); let H : ℝ → ℝ := fun s ↦ Real.exp (r * s) * g s
  have hg_cont : Continuous g := hG.comp (hu_cd.continuous.prodMk continuous_const)
  have hg_bot : Tendsto g atBot (𝓝 (G (uMin, vStar))) :=
    (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu_bot
  have hg_top : Tendsto g atTop (𝓝 (G (uPlus, vStar))) :=
    (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu_top
  obtain ⟨M, hM⟩ := bounded_continuous_of_tendsto hg_cont hg_bot hg_top
  obtain ⟨hexp_int, hexp_val⟩ := integral_exp_neg_mul_Ici hr
  have hH_cont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
  have hdom (ξ : ℝ) : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
      ‖Real.exp (-r * s) * g (ξ - s)‖ ≤ M * Real.exp (-r * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM (ξ - s)) (Real.exp_pos _).le
  have hmeas (ξ : ℝ) : AEStronglyMeasurable (fun s ↦ Real.exp (-r * s) * g (ξ - s))
      (volume.restrict (Ici 0)) := ((Real.continuous_exp.comp (continuous_const.mul
        continuous_id)).mul (hg_cont.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hH_int (b : ℝ) : IntegrableOn H (Iic b) := by
    have hcomp : IntegrableOn (fun t ↦ Real.exp (-r * (b - t)) * g t) (Iic b) := by
      refine ((sub_left_emb_and_mp b).2.integrable_comp_emb
        (g := fun t ↦ Real.exp (-r * (b - t)) * g t) (sub_left_emb_and_mp b).1).mp ?_
      rw [show ((fun t ↦ Real.exp (-r * (b - t)) * g t) ∘ fun s ↦ b - s) =
        fun s ↦ Real.exp (-r * s) * g (b - s) from funext fun _ ↦ by simp]
      exact (hexp_int.const_mul M).mono' (hmeas b) (hdom b)
    change Integrable H (volume.restrict (Iic b))
    rw [show H = fun t ↦ Real.exp (r * b) * (Real.exp (-r * (b - t)) * g t) from
      funext fun t ↦ by dsimp [H]; rw [← mul_assoc, ← Real.exp_add]; ring_nf]
    exact hcomp.const_mul (Real.exp (r * b))
  have hq_fact (ξ : ℝ) : strongFastQTildeProfile G r vStar uStar ξ =
      (-r * Real.exp (-r * ξ)) * ((∫ s in Iic 0, H s) + ∫ s in (0 : ℝ)..ξ, H s) := by
    rw [strongFastQTildeProfile_eq_integral_Iic]
    have hsplit : (∫ s in Iic ξ, H s) = (∫ s in Iic 0, H s) + ∫ s in (0 : ℝ)..ξ, H s := by
      rcases le_total 0 ξ with _ | _
      · linarith [intervalIntegral.integral_Iic_sub_Iic (hH_int 0) (hH_int ξ)]
      · have hsub := intervalIntegral.integral_Iic_sub_Iic (hH_int ξ) (hH_int 0)
        rw [intervalIntegral.integral_symm] at hsub; linarith
    rw [show (∫ t in Iic ξ, Real.exp (-r * (ξ - t)) * g t) =
      Real.exp (-r * ξ) * ∫ t in Iic ξ, H t by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by
        dsimp [H]; rw [← mul_assoc, ← Real.exp_add]; ring_nf, hsplit]; ring
  have hq_deriv (ξ : ℝ) : HasDerivAt (strongFastQTildeProfile G r vStar uStar)
      (-r * (strongFastQTildeProfile G r vStar uStar ξ + G (uStar ξ, vStar))) ξ := by
    have he := ((Real.hasDerivAt_exp (-r * ξ)).comp ξ
      (hasDerivAt_const_mul (-r) (x := ξ))).congr_deriv (mul_comm _ _)
    have hB : HasDerivAt (fun x ↦ (∫ s in Iic 0, H s) + ∫ s in (0 : ℝ)..x, H s) (H ξ) ξ := by
      simpa using (hH_cont.integral_hasStrictDerivAt 0 ξ).hasDerivAt.const_add (∫ s in Iic 0, H s)
    refine (((he.const_mul (-r)).fun_mul hB).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hq_fact)).congr_deriv ?_
    rw [hq_fact ξ]; dsimp [H, g]
    have hexp1 : Real.exp (-r * ξ) * Real.exp (r * ξ) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-r) * g ξ * hexp1
  have hq_diff : Differentiable ℝ (strongFastQTildeProfile G r vStar uStar) :=
    fun ξ ↦ (hq_deriv ξ).differentiableAt
  have hlim_aux {l : Filter ℝ} [l.IsCountablyGenerated] {gLim : ℝ}
      (hgt : ∀ s : ℝ, Tendsto (fun ξ ↦ g (ξ - s)) l (𝓝 gLim)) :
      Tendsto (strongFastQTildeProfile G r vStar uStar) l (𝓝 (-gLim)) := by
    have hlim_int : Tendsto (fun ξ ↦ ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * g (ξ - s)) l
        (𝓝 (∫ s in Ici (0 : ℝ), Real.exp (-r * s) * gLim)) :=
      tendsto_integral_filter_of_dominated_convergence (fun s ↦ M * Real.exp (-r * s))
        (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hdom)
        (hexp_int.const_mul M)
        (by filter_upwards [ae_restrict_mem measurableSet_Ici] with s _ using (hgt s).const_mul _)
    rw [show strongFastQTildeProfile G r vStar uStar =
      fun ξ ↦ -r * ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * g (ξ - s) from rfl,
      ← show -r * (∫ s in Ici (0 : ℝ), Real.exp (-r * s) * gLim) = -gLim by
        rw [integral_mul_const, hexp_val]; field_simp]
    exact hlim_int.const_mul (-r)
  refine ⟨hq_deriv, ⟨hu_cd.of_le one_le_two, hu_cd.deriv' (n := 1),
    contDiff_one_iff_deriv.mpr ⟨hq_diff, ?_⟩, fun ξ ↦ ?_⟩,
    hlim_aux fun s ↦ hg_bot.comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id),
    hlim_aux fun s ↦ hg_top.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)⟩
  · rw [show deriv (strongFastQTildeProfile G r vStar uStar) =
      fun ξ ↦ -r * (strongFastQTildeProfile G r vStar uStar ξ + g ξ) from
      funext fun ξ ↦ (hq_deriv ξ).deriv]
    exact continuous_const.mul (hq_diff.continuous.add hg_cont)
  · have h2 := hu_ode ξ; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    exact ⟨rfl, by linarith, (hq_deriv ξ).deriv⟩
/-- Along `strongFastQTildeProfile`, the 3D fast-layer orbit `(uStar, uStar', q̃_*)` solves
`IsStrongLayerSol` and converges at `∓∞` to points of the critical manifold
`IsStrongCriticalManifoldPoint` on the branches `fMin` and `fPlus`. -/
theorem strongFastQTildeProfile_limits_isStrongCriticalManifoldPoint {F G : ℝ × ℝ → ℝ}
    {r vStar cStar uMin uPlus : ℝ} {fMin fPlus uStar : ℝ → ℝ} (hr : 0 < r)
    (hG : Continuous G) (hhet : IsFastHeteroclinicOrbit F vStar cStar uMin uPlus uStar)
    (huMin : uMin = fMin vStar) (huPlus : uPlus = fPlus vStar) :
    IsStrongLayerSol F G r cStar vStar uStar (deriv uStar)
        (strongFastQTildeProfile G r vStar uStar) ∧
      Tendsto (fun ξ ↦ (uStar ξ, deriv uStar ξ, strongFastQTildeProfile G r vStar uStar ξ))
        atBot (𝓝 (uMin, 0, -G (uMin, vStar))) ∧
      Tendsto (fun ξ ↦ (uStar ξ, deriv uStar ξ, strongFastQTildeProfile G r vStar uStar ξ))
        atTop (𝓝 (uPlus, 0, -G (uPlus, vStar))) ∧
      IsStrongCriticalManifoldPoint G fMin vStar uMin 0 (-G (uMin, vStar)) ∧
      IsStrongCriticalManifoldPoint G fPlus vStar uPlus 0 (-G (uPlus, vStar)) := by
  obtain ⟨_, hlayer, hq_bot, hq_top⟩ :=
    hasDerivAt_strongFastQTildeProfile_and_limits hr hG hhet
  obtain ⟨_, _, hu_bot, hu_top, hdu_bot, hdu_top⟩ := (isFastHeteroclinicOrbit_iff ..).mp hhet
  refine ⟨hlayer, ?_, ?_, ?_, ?_⟩
  · simpa [nhds_prod_eq] using hu_bot.prodMk (hdu_bot.prodMk hq_bot)
  · simpa [nhds_prod_eq] using hu_top.prodMk (hdu_top.prodMk hq_top)
  · exact (isStrongCriticalManifoldPoint_iff ..).mpr ⟨rfl, huMin, by rw [huMin]⟩
  · exact (isStrongCriticalManifoldPoint_iff ..).mpr ⟨rfl, huPlus, by rw [huPlus]⟩

/-! ### 3. Strong-advection adjoint equations, slow adjoint solution, and stability criterion -/
/-- Rescaled fast-coordinate adjoint ODE system around `(u_h, v_h)` in `(r, eps, c)`. -/
def IsStrongFastAdjointSol (F G : ℝ × ℝ → ℝ) (r eps c : ℝ) (u_h v_h u v : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ, iteratedDeriv 2 u ξ - c * deriv u ξ + partialU F (u_h ξ) (v_h ξ) * u ξ +
      partialU G (u_h ξ) (v_h ξ) * v ξ = 0 ∧ (1 / r) * iteratedDeriv 2 v ξ -
      (1 + eps * c) * deriv v ξ + eps * partialV F (u_h ξ) (v_h ξ) * u ξ +
      eps * partialV G (u_h ξ) (v_h ξ) * v ξ = 0
theorem isStrongFastAdjointSol_def (F G : ℝ × ℝ → ℝ) (r eps c : ℝ) (u_h v_h u v : ℝ → ℝ) :
    IsStrongFastAdjointSol F G r eps c u_h v_h u v = (∀ ξ : ℝ,
      iteratedDeriv 2 u ξ - c * deriv u ξ + partialU F (u_h ξ) (v_h ξ) * u ξ +
        partialU G (u_h ξ) (v_h ξ) * v ξ = 0 ∧ (1 / r) * iteratedDeriv 2 v ξ -
        (1 + eps * c) * deriv v ξ + eps * partialV F (u_h ξ) (v_h ξ) * u ξ +
        eps * partialV G (u_h ξ) (v_h ξ) * v ξ = 0) := rfl
@[simp, grind =]
theorem isStrongFastAdjointSol_iff (F G : ℝ × ℝ → ℝ) (r eps c : ℝ) (u_h v_h u v : ℝ → ℝ) :
    IsStrongFastAdjointSol F G r eps c u_h v_h u v ↔ ∀ ξ : ℝ,
      iteratedDeriv 2 u ξ - c * deriv u ξ + partialU F (u_h ξ) (v_h ξ) * u ξ +
        partialU G (u_h ξ) (v_h ξ) * v ξ = 0 ∧ (1 / r) * iteratedDeriv 2 v ξ -
        (1 + eps * c) * deriv v ξ + eps * partialV F (u_h ξ) (v_h ξ) * u ξ +
        eps * partialV G (u_h ξ) (v_h ξ) * v ξ = 0 := Iff.rfl
/-- Equivalence between `(adjointOpU = 0 ∧ adjointOpV = 0)` and `IsStrongFastAdjointSol`. -/
theorem adjointOp_eq_zero_iff_isStrongFastAdjointSol (F G : ℝ × ℝ → ℝ) {δ r ν eps : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hν : ν = r / δ ^ 2) (heps : eps = δ ^ 2 / r) (c : ℝ)
    (u_h v_h u v : ℝ → ℝ) :
    (∀ ξ, adjointOpU F G c u_h v_h u v ξ = 0 ∧ adjointOpV F G δ ν c u_h v_h u v ξ = 0) ↔
      IsStrongFastAdjointSol F G r eps c u_h v_h u v := by
  have hδ0 : δ ≠ 0 := hδ.ne'; have hr0 : r ≠ 0 := hr.ne'
  have heps_ne : δ ^ 2 / r ≠ 0 := (div_pos (sq_pos_of_pos hδ) hr).ne'
  subst hν heps; simp only [adjointOpU_def, adjointOpV_def, isStrongFastAdjointSol_iff]
  refine forall_congr' fun ξ ↦ and_congr_right fun _ ↦ ?_
  rw [show (1 / r) * iteratedDeriv 2 v ξ - (1 + δ ^ 2 / r * c) * deriv v ξ +
      δ ^ 2 / r * partialV F (u_h ξ) (v_h ξ) * u ξ +
      δ ^ 2 / r * partialV G (u_h ξ) (v_h ξ) * v ξ =
      (δ ^ 2 / r) * (1 / δ ^ 2 * iteratedDeriv 2 v ξ - (r / δ ^ 2 + c) * deriv v ξ +
        partialV F (u_h ξ) (v_h ξ) * u ξ + partialV G (u_h ξ) (v_h ξ) * v ξ) by field_simp]
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left heps_ne⟩
/-- Rescaled slow-coordinate (`η = eps * ξ`) adjoint ODE system in `(uSlow, vSlow)`. -/
def IsStrongSlowAdjointSol (F G : ℝ × ℝ → ℝ) (r eps c : ℝ) (u_h v_h uSlow vSlow : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, eps ^ 2 * iteratedDeriv 2 uSlow η - eps * c * deriv uSlow η +
      partialU F (u_h (η / eps)) (v_h (η / eps)) * uSlow η +
      partialU G (u_h (η / eps)) (v_h (η / eps)) * vSlow η = 0 ∧
    (eps / r) * iteratedDeriv 2 vSlow η - (1 + eps * c) * deriv vSlow η +
      partialV F (u_h (η / eps)) (v_h (η / eps)) * uSlow η +
      partialV G (u_h (η / eps)) (v_h (η / eps)) * vSlow η = 0
theorem isStrongSlowAdjointSol_def (F G : ℝ × ℝ → ℝ) (r eps c : ℝ)
    (u_h v_h uSlow vSlow : ℝ → ℝ) : IsStrongSlowAdjointSol F G r eps c u_h v_h uSlow vSlow =
      (∀ η : ℝ, eps ^ 2 * iteratedDeriv 2 uSlow η - eps * c * deriv uSlow η +
          partialU F (u_h (η / eps)) (v_h (η / eps)) * uSlow η +
          partialU G (u_h (η / eps)) (v_h (η / eps)) * vSlow η = 0 ∧
        (eps / r) * iteratedDeriv 2 vSlow η - (1 + eps * c) * deriv vSlow η +
          partialV F (u_h (η / eps)) (v_h (η / eps)) * uSlow η +
          partialV G (u_h (η / eps)) (v_h (η / eps)) * vSlow η = 0) := rfl
@[simp, grind =]
theorem isStrongSlowAdjointSol_iff (F G : ℝ × ℝ → ℝ) (r eps c : ℝ)
    (u_h v_h uSlow vSlow : ℝ → ℝ) : IsStrongSlowAdjointSol F G r eps c u_h v_h uSlow vSlow ↔
      ∀ η : ℝ, eps ^ 2 * iteratedDeriv 2 uSlow η - eps * c * deriv uSlow η +
          partialU F (u_h (η / eps)) (v_h (η / eps)) * uSlow η +
          partialU G (u_h (η / eps)) (v_h (η / eps)) * vSlow η = 0 ∧
        (eps / r) * iteratedDeriv 2 vSlow η - (1 + eps * c) * deriv vSlow η +
          partialV F (u_h (η / eps)) (v_h (η / eps)) * uSlow η +
          partialV G (u_h (η / eps)) (v_h (η / eps)) * vSlow η = 0 := Iff.rfl
/-- Fast-to-slow (`η = eps * ξ`) equivalence for `C²` adjoint profiles when `eps ≠ 0`. -/
theorem isStrongFastAdjointSol_iff_isStrongSlowAdjointSol (F G : ℝ × ℝ → ℝ) (r : ℝ) {eps : ℝ}
    (heps : eps ≠ 0) (c : ℝ) (u_h v_h : ℝ → ℝ) {uSlow vSlow : ℝ → ℝ}
    (hu : ContDiff ℝ 2 uSlow) (hv : ContDiff ℝ 2 vSlow) :
    IsStrongFastAdjointSol F G r eps c u_h v_h (fun ξ ↦ uSlow (eps * ξ))
        (fun ξ ↦ vSlow (eps * ξ)) ↔ IsStrongSlowAdjointSol F G r eps c u_h v_h uSlow vSlow := by
  have hu1 := congrFun (iteratedDeriv_comp_const_mul (hu.of_le one_le_two) eps)
  have hv1 := congrFun (iteratedDeriv_comp_const_mul (hv.of_le one_le_two) eps)
  simp only [iteratedDeriv_one, pow_one] at hu1 hv1
  have hu2 := congrFun (iteratedDeriv_comp_const_mul hu eps)
  have hv2 := congrFun (iteratedDeriv_comp_const_mul hv eps)
  simp only [isStrongFastAdjointSol_iff, isStrongSlowAdjointSol_iff, hu1, hv1, hu2, hv2]
  refine ⟨fun hfast η ↦ ?_, fun hslow ξ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hfast (η / eps); rw [mul_div_cancel₀ η heps] at h1 h2
    have h2' : eps * ((eps / r) * iteratedDeriv 2 vSlow η - (1 + eps * c) * deriv vSlow η +
        partialV F (u_h (η / eps)) (v_h (η / eps)) * uSlow η +
        partialV G (u_h (η / eps)) (v_h (η / eps)) * vSlow η) = 0 := by linear_combination h2
    exact ⟨by linarith, (mul_eq_zero.mp h2').resolve_left heps⟩
  · obtain ⟨h1, h2⟩ := hslow (eps * ξ); rw [mul_div_cancel_left₀ ξ heps] at h1 h2
    exact ⟨by linarith, by linear_combination eps * h2⟩
/-- Elimination of `u` in the leading-order slow reduced adjoint system. -/
theorem strongSlowReducedAdjoint_iff (F G : ℝ × ℝ → ℝ) (fMin vMin u v : ℝ → ℝ) (η : ℝ)
    (hFu : partialU F (fMin (vMin η)) (vMin η) ≠ 0) :
    (partialU F (fMin (vMin η)) (vMin η) * u η + partialU G (fMin (vMin η)) (vMin η) * v η = 0 ∧
        -deriv v η + partialV F (fMin (vMin η)) (vMin η) * u η +
          partialV G (fMin (vMin η)) (vMin η) * v η = 0) ↔
      (u η = -(partialU G (fMin (vMin η)) (vMin η) /
          partialU F (fMin (vMin η)) (vMin η)) * v η ∧
        -deriv v η + reducedSlowSlope F G fMin (vMin η) * v η = 0) := by
  rw [reducedSlowSlope_def]; refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hu_eq, h2⟩ ↦ ?_⟩
  · have hu_eq : u η = -(partialU G (fMin (vMin η)) (vMin η) /
        partialU F (fMin (vMin η)) (vMin η)) * v η := by field_simp; linarith
    exact ⟨hu_eq, by rw [hu_eq] at h2; linarith⟩
  · exact ⟨by rw [hu_eq]; field_simp; linarith, by rw [hu_eq]; linarith⟩
private lemma second_deriv_slow_flow {F G : ℝ × ℝ → ℝ} {fMin vMin : ℝ → ℝ} {IMin : Set ℝ} {η : ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hf : IsNullclineBranch F fMin IMin)
    (hI : IMin ∈ 𝓝 (vMin η)) (hv2 : ContDiff ℝ 2 vMin)
    (hode : ∀ s, deriv vMin s = -G (fMin (vMin s), vMin s)) :
    deriv (deriv vMin) η = -(reducedSlowSlope F G fMin (vMin η) * deriv vMin η) := by
  have hg_at : HasDerivAt (fun v ↦ G (fMin v, v)) (reducedSlowSlope F G fMin (vMin η))
      (vMin η) := by
    have hd := (hasDerivAt_comp_pair hG
      ((hf.1.contDiffAt hI).differentiableAt one_ne_zero).hasDerivAt
      (hasDerivAt_id' (vMin η))).differentiableAt.hasDerivAt
    rwa [deriv_reducedSlowG_eq hF hG hf hI] at hd
  have hrhs := (hg_at.comp η
    ((hv2.differentiable (by norm_num)).differentiableAt (x := η)).hasDerivAt).neg
  exact (hv2.differentiable_deriv_two η).hasDerivAt.unique
    ((hrhs.congr_of_eventuallyEq (Filter.Eventually.of_forall hode)).congr_deriv (by ring))
/-- Exact slow-adjoint inverse-derivative formula along any `C²` solution `vMin`. -/
theorem strongSlowAdjoint_solves {F G : ℝ × ℝ → ℝ} {fMin vMin : ℝ → ℝ} {IMin : Set ℝ} {η : ℝ}
    (αMin : ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hf : IsNullclineBranch F fMin IMin)
    (hI : IMin ∈ 𝓝 (vMin η)) (hv2 : ContDiff ℝ 2 vMin) (hdv : deriv vMin η ≠ 0)
    (hode : ∀ s, deriv vMin s = -G (fMin (vMin s), vMin s)) :
    -deriv (fun s ↦ αMin * (deriv vMin s)⁻¹) η +
      reducedSlowSlope F G fMin (vMin η) * (αMin * (deriv vMin η)⁻¹) = 0 := by
  rw [(((hv2.differentiable_deriv_two η).hasDerivAt.fun_inv hdv).const_mul αMin).deriv,
    second_deriv_slow_flow hF hG hf hI hv2 hode]; field_simp; ring
/-- Uniqueness of differentiable solutions of the slow reduced adjoint ODE on `(-∞, 0]`. -/
theorem strongSlowAdjoint_eq_mul_inv_deriv {F G : ℝ × ℝ → ℝ} {fMin vMin w : ℝ → ℝ} {IMin : Set ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hf : IsNullclineBranch F fMin IMin)
    (hI : ∀ η ≤ 0, IMin ∈ 𝓝 (vMin η)) (hv2 : ContDiff ℝ 2 vMin) (hdv : ∀ η ≤ 0, deriv vMin η ≠ 0)
    (hode : ∀ s, deriv vMin s = -G (fMin (vMin s), vMin s))
    (hw_diff : ∀ η ≤ 0, DifferentiableAt ℝ w η)
    (hw_ode : ∀ η ≤ 0, -deriv w η + reducedSlowSlope F G fMin (vMin η) * w η = 0) :
    ∀ η ≤ 0, w η = (w 0 * deriv vMin 0) * (deriv vMin η)⁻¹ := fun η hη ↦ by
  let P : ℝ → ℝ := fun s ↦ w s * deriv vMin s
  have hP_d : ∀ s ≤ 0, HasDerivAt P 0 s := fun s hs ↦ (((hw_diff s hs).hasDerivAt.fun_mul
    (hv2.differentiable_deriv_two s).hasDerivAt).congr_deriv (by
      rw [show deriv w s = reducedSlowSlope F G fMin (vMin s) * w s by linarith [hw_ode s hs],
        second_deriv_slow_flow hF hG hf (hI s hs) hv2 hode]; ring))
  have hP_eq : P η = P 0 := by
    rcases eq_or_lt_of_le hη with rfl | hlt; · rfl
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope P hlt
      (fun s hs ↦ (hP_d s hs.2).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hP_d s hs.2.le).differentiableAt.differentiableWithinAt)
    rw [(hP_d c hc.2.le).deriv] at hsl
    linarith [(div_eq_zero_iff.mp hsl.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  dsimp [P] at hP_eq; rw [← mul_inv_cancel_right₀ (hdv η hη) (w η), hP_eq]
/-- Genuine cubic bistable counterexample refuting `(vMin η)⁻¹` (`-4 ≠ 0` at `η = 0`) while
confirming `(deriv vMin η)⁻¹` for the slow reduced adjoint ODE. -/
theorem errata_strong_slow_adjoint_inv_counterexample :
    let F : ℝ × ℝ → ℝ := fun p ↦ -p.1 * (p.1 - 1) * (p.1 - 2)
    let G : ℝ × ℝ → ℝ := fun p ↦ 1 - (1 / 4) * p.1 - p.2
    let fMin : ℝ → ℝ := fun _ ↦ 0; let fPlus : ℝ → ℝ := fun _ ↦ 2
    let vMin : ℝ → ℝ := fun η ↦ 1 - (1 / 2) * Real.exp η
    IsBistableNullclineBranches F G 0 1 2 (1 / 2) fMin fPlus univ univ ∧
      IsStrongAdvectionExistence G 1 (1 / 2) fMin univ ∧ IsNondegenerateJump G (1 / 2) 0 2 ∧
      (∀ η, deriv vMin η = -G (fMin (vMin η), vMin η)) ∧ vMin 0 = 1 / 2 ∧
      Tendsto vMin atBot (𝓝 1) ∧
      -deriv (fun η ↦ (vMin η)⁻¹) 0 + reducedSlowSlope F G fMin (vMin 0) * (vMin 0)⁻¹ = -4 ∧
      ∀ η, -deriv (fun s ↦ (deriv vMin s)⁻¹) η +
          reducedSlowSlope F G fMin (vMin η) * (deriv vMin η)⁻¹ = 0 := by
  intro F G fMin fPlus vMin
  have hFu (u v) : partialU F u v = -3 * u ^ 2 + 6 * u - 2 := by
    rw [partialU_def, show (fun s : ℝ ↦ F (s, v)) = fun s ↦ (-1 : ℝ) * s ^ 3 + 3 * s ^ 2 +
      (-2) * s from funext fun s ↦ by dsimp [F]; ring, ((((hasDerivAt_pow 3 u).const_mul
      (-1 : ℝ)).fun_add ((hasDerivAt_pow 2 u).const_mul 3)).fun_add
      ((hasDerivAt_id' u).const_mul (-2))).deriv]; ring
  have hFv (u v) : partialV F u v = 0 := by simp [partialV_def, F]
  have hGu (u v) : partialU G u v = -1 / 4 := by
    rw [partialU_def, show (fun s : ℝ ↦ G (s, v)) = fun s ↦ (1 - v) + (-1 / 4) * s from
      funext fun s ↦ by dsimp [G]; ring,
      ((hasDerivAt_const u (1 - v)).fun_add ((hasDerivAt_id' u).const_mul (-1 / 4))).deriv]; ring
  have hGv (u v) : partialV G u v = -1 := by
    rw [partialV_def, show (fun s : ℝ ↦ G (u, s)) = fun s ↦ (1 - (1 / 4) * u) + (-1) * s from
      funext fun s ↦ by dsimp [G]; ring, ((hasDerivAt_const v (1 - (1 / 4) * u)).fun_add
      ((hasDerivAt_id' v).const_mul (-1))).deriv]; ring
  have hfMin_br : IsNullclineBranch F fMin univ :=
    ⟨contDiffOn_const, fun _ _ ↦ ⟨by simp [F, fMin], by rw [hFu]; norm_num [fMin]⟩⟩
  have hbs1 : IsBistableSteadyState F G 0 1 := by
    rw [isBistableSteadyState_iff, isHomogeneousSteadyState_iff, hFu, hFv, hGu, hGv]
    dsimp [F, G]; norm_num
  have hbs2 : IsBistableSteadyState F G 2 (1 / 2) := by
    rw [isBistableSteadyState_iff, isHomogeneousSteadyState_iff, hFu, hFv, hGu, hGv]
    dsimp [F, G]; norm_num
  have hv_d (η) : HasDerivAt vMin (-(1 / 2 * Real.exp η)) η :=
    ((hasDerivAt_const η (1 : ℝ)).fun_sub ((Real.hasDerivAt_exp η).const_mul (1 / 2))).congr_deriv
      (by ring)
  have hv_ode (η) : deriv vMin η = -G (fMin (vMin η), vMin η) := by
    rw [(hv_d η).deriv]; dsimp [G, fMin, vMin]; ring
  refine ⟨⟨hbs1, hbs2, hfMin_br, ⟨contDiffOn_const, fun _ _ ↦ ⟨by simp [F, fPlus], by
        rw [hFu]; norm_num [fPlus]⟩⟩, trivial, trivial, rfl, rfl,
      ⟨0, ⟨trivial, trivial⟩, by norm_num [fMin, fPlus]⟩⟩,
    ⟨by norm_num, subset_univ _, fun v hv ↦ by dsimp [G, fMin]; linarith [hv.2]⟩,
    by rw [isNondegenerateJump_iff, fastJumpGStar_def]; dsimp [G]; norm_num,
    hv_ode, by simp [vMin]; ring, ?_, ?_, fun η ↦ ?_⟩
  · convert tendsto_const_nhds.sub (Real.tendsto_exp_atBot.const_mul (1 / 2 : ℝ)) using 1; simp
  · have hv0 : vMin 0 = 1 / 2 := by simp [vMin]; ring
    rw [((hv_d 0).fun_inv (by rw [hv0]; norm_num)).deriv, reducedSlowSlope_def, hv0, hFv, hGv]
    norm_num [fMin]
  · simpa only [one_mul] using strongSlowAdjoint_solves 1 ((contDiff_fst.neg.mul
      (contDiff_fst.sub contDiff_const)).mul (contDiff_fst.sub contDiff_const))
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub contDiff_snd) hfMin_br univ_mem
      (contDiff_const.sub (contDiff_const.mul Real.contDiff_exp))
      (by rw [(hv_d η).deriv]; exact neg_ne_zero.mpr (by positivity)) hv_ode
private lemma false_of_integrableOn_Iic_eventually_one_le {g : ℝ → ℝ}
    (hint : IntegrableOn g (Iic 0)) (hge : ∀ᶠ η in atBot, 1 ≤ g η) : False := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atBot.mp hge
  let T := min T₀ 0; let I := ∫ η in Iic 0, ‖g η‖; let a := T - (I + 1)
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Iic fun _ _ ↦ norm_nonneg _
  have haT : a ≤ T := by linarith
  have hsub : Icc a T ⊆ Iic 0 := fun η hη ↦ hη.2.trans (min_le_right T₀ 0)
  have h1 : I + 1 = ∫ _ in Icc a T, (1 : ℝ) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le haT, smul_eq_mul, mul_one]; dsimp [a]; ring
  have h2 := setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub).norm
    measurableSet_Icc fun η hη ↦ (hT₀ η (hη.2.trans (min_le_left T₀ 0))).trans (le_abs_self _)
  linarith [setIntegral_mono_set hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    hsub.eventuallySubset]
/-- Vanishing of `αMin = 0` under finite limit, `L¹`, or `L²` localization on `(-∞, 0]`. -/
theorem strongSlowAdjoint_alphaMin_eq_zero {vMin : ℝ → ℝ} {αMin : ℝ}
    (hdv_ne : ∀ᶠ η in atBot, deriv vMin η ≠ 0) (hdv_lim : Tendsto (deriv vMin) atBot (𝓝 0))
    (hcond : (∃ L, Tendsto (fun η ↦ αMin * (deriv vMin η)⁻¹) atBot (𝓝 L)) ∨
      IntegrableOn (fun η ↦ αMin * (deriv vMin η)⁻¹) (Iic 0) ∨
      IntegrableOn (fun η ↦ (αMin * (deriv vMin η)⁻¹) ^ 2) (Iic 0)) : αMin = 0 := by
  have hge_one (hα : αMin ≠ 0) : ∀ᶠ η in atBot, 1 ≤ |αMin * (deriv vMin η)⁻¹| := by
    have hsm : ∀ᶠ η in atBot, |deriv vMin η| < |αMin| := by
      simpa [Real.dist_eq] using hdv_lim.eventually (Metric.ball_mem_nhds 0 (abs_pos.mpr hα))
    filter_upwards [hdv_ne, hsm] with η hne hlt
    rw [abs_mul, abs_inv]; exact (one_le_div (abs_pos.mpr hne)).mpr hlt.le
  rcases hcond with ⟨L, hw_lim⟩ | hint | hint_sq
  · exact tendsto_nhds_unique tendsto_const_nhds (by
      simpa using (hw_lim.mul hdv_lim).congr' (hdv_ne.mono fun η hne ↦ by field_simp))
  · by_contra hα; exact false_of_integrableOn_Iic_eventually_one_le hint.norm
      ((hge_one hα).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  · by_contra hα; exact false_of_integrableOn_Iic_eventually_one_le hint_sq
      ((hge_one hα).mono fun η h ↦ by nlinarith [sq_abs (αMin * (deriv vMin η)⁻¹)])
/-- Concrete non-vacuity witness on a smooth bistable cubic-affine system exhibiting a non-constant
fast heteroclinic orbit (`ODE.huxleyWave`), a nontrivial `IsStrongFastAdjointSol`, and both the
nontrivial `(deriv vMin η)⁻¹` and localized (`αMin = 0`) `IsStrongSlowAdjointSol` solutions along
the non-constant slow orbit `vMin`. -/
theorem isStrongAdjoint_witness :
    let F : ℝ × ℝ → ℝ := fun p ↦ ODE.alleeCubic (1 / 4) p.1
    let G : ℝ × ℝ → ℝ := fun p ↦ 1 - (1 / 2) * p.1 - p.2
    let fMin : ℝ → ℝ := fun _ ↦ 0
    let fPlus : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ := 2 * Real.sqrt 2
    let eps : ℝ := 1 / 8
    let vStar : ℝ := 1 / 2
    let cStar : ℝ := Real.sqrt 2 * (1 / 4 - 1 / 2)
    let uStar : ℝ → ℝ := ODE.huxleyWave
    let vMin : ℝ → ℝ := fun η ↦ 1 - (1 / 2) * Real.exp η
    let uSlow : ℝ → ℝ :=
      fun η ↦ ((1 / 2) / (eps ^ 2 + eps * cStar - 1 / 4)) * (deriv vMin η)⁻¹
    0 < r ∧ 0 < eps ∧
      IsBistableNullclineBranches F G 0 1 1 (1 / 2) fMin fPlus univ univ ∧
      IsStrongAdvectionExistence G 1 (1 / 2) fMin univ ∧
      IsNondegenerateJump G (1 / 2) 0 1 ∧
      IsFastHeteroclinicOrbit F vStar cStar 0 1 uStar ∧
      (∀ ξ, 0 < deriv uStar ξ) ∧
      IsStrongFastAdjointSol F G r eps cStar uStar (fun _ ↦ vStar)
        (fastAdjointKernel cStar uStar) (fun _ ↦ 0) ∧
      (∀ ξ, fastAdjointKernel cStar uStar ξ ≠ 0) ∧
      (∀ η, deriv vMin η = -G (fMin (vMin η), vMin η)) ∧
      vMin 0 = 1 / 2 ∧ Tendsto vMin atBot (𝓝 1) ∧
      (∀ η ≤ 0, deriv vMin η < 0) ∧
      IsStrongSlowAdjointSol F G r eps cStar (fun ξ ↦ fMin (vMin (eps * ξ)))
        (fun ξ ↦ vMin (eps * ξ)) uSlow (fun η ↦ (deriv vMin η)⁻¹) ∧
      (∀ η ≤ 0, (deriv vMin η)⁻¹ ≠ 0) ∧
      IsStrongSlowAdjointSol F G r eps cStar (fun ξ ↦ fMin (vMin (eps * ξ)))
        (fun ξ ↦ vMin (eps * ξ)) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (∀ η, -deriv (fun s ↦ (deriv vMin s)⁻¹) η +
        reducedSlowSlope F G fMin (vMin η) * (deriv vMin η)⁻¹ = 0) := by
  intro F G fMin fPlus r eps vStar cStar uStar vMin uSlow
  have hr_pos : 0 < r := mul_pos two_pos (Real.sqrt_pos.mpr two_pos)
  have heps_pos : 0 < eps := by norm_num [eps]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hcStar_neg : cStar < 0 :=
    mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) (by norm_num)
  have hA_den : eps ^ 2 + eps * cStar - 1 / 4 ≠ 0 := by
    have hlt : eps ^ 2 + eps * cStar - 1 / 4 < 0 := by
      have hm : eps * cStar < 0 := mul_neg_of_pos_of_neg heps_pos hcStar_neg
      dsimp [eps] at hm ⊢; linarith
    exact hlt.ne
  have hrc : 1 / r + cStar = 0 := by
    dsimp [r, cStar]; field_simp [hsq2_ne]; linarith [hsq2]
  have hF_cd : ContDiff ℝ 1 F :=
    (ODE.contDiff_alleeCubic (1 / 4) (n := 1)).comp contDiff_fst
  have hG_cd : ContDiff ℝ 1 G :=
    (contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub contDiff_snd
  have hFu (u v) : partialU F u v = -3 * u ^ 2 + 5 / 2 * u - 1 / 4 := by
    rw [partialU_def]
    change deriv (ODE.alleeCubic (1 / 4)) u = -3 * u ^ 2 + 5 / 2 * u - 1 / 4
    rw [ODE.deriv_alleeCubic]; ring
  have hFv (u v) : partialV F u v = 0 := by
    rw [partialV_def]; exact (hasDerivAt_const v (ODE.alleeCubic (1 / 4) u)).deriv
  have hGu (u v) : partialU G u v = -1 / 2 := by
    rw [partialU_def, show (fun s : ℝ ↦ G (s, v)) = fun s ↦ (1 - v) + (-1 / 2) * s from
        funext fun s ↦ by dsimp [G]; ring,
      ((hasDerivAt_const u (1 - v)).fun_add ((hasDerivAt_id' u).const_mul (-1 / 2))).deriv]
    ring
  have hGv (u v) : partialV G u v = -1 := by
    rw [partialV_def, show (fun s : ℝ ↦ G (u, s)) = fun s ↦ (1 - 1 / 2 * u) + (-1) * s from
        funext fun s ↦ by dsimp [G]; ring,
      ((hasDerivAt_const v (1 - 1 / 2 * u)).fun_add ((hasDerivAt_id' v).const_mul (-1))).deriv]
    ring
  have hfMin_br : IsNullclineBranch F fMin univ :=
    ⟨contDiffOn_const, fun _ _ ↦ ⟨by simp [F, fMin], by rw [hFu]; norm_num [fMin]⟩⟩
  have hfPlus_br : IsNullclineBranch F fPlus univ :=
    ⟨contDiffOn_const, fun _ _ ↦ ⟨by simp [F, fPlus], by rw [hFu]; norm_num [fPlus]⟩⟩
  have hbs1 : IsBistableSteadyState F G 0 1 := by
    rw [isBistableSteadyState_iff, isHomogeneousSteadyState_iff, hFu, hFv, hGu, hGv]
    dsimp [F, G]; norm_num
  have hbs2 : IsBistableSteadyState F G 1 (1 / 2) := by
    rw [isBistableSteadyState_iff, isHomogeneousSteadyState_iff, hFu, hFv, hGu, hGv]
    dsimp [F, G]; norm_num
  have huStar_cd : ContDiff ℝ ∞ uStar := by
    dsimp [uStar]; rw [ODE.huxleyWave_def]
    exact (contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.neg.div_const _))).inv
      fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have huStar_ode (ξ) :
      iteratedDeriv 2 uStar ξ + cStar * deriv uStar ξ + F (uStar ξ, vStar) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (ODE.hasDerivAt_deriv_huxleyWave ξ).deriv,
      ODE.deriv_huxleyWave ξ]
    dsimp [F, uStar, cStar]
    field_simp [hsq2_ne]; ring
  have hdu_eq : deriv uStar = fun ξ ↦ uStar ξ * (1 - uStar ξ) / Real.sqrt 2 :=
    funext ODE.deriv_huxleyWave
  have hdu_bot : Tendsto (deriv uStar) atBot (𝓝 0) := by
    rw [hdu_eq]
    have h := (ODE.tendsto_huxleyWave_atBot.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ODE.tendsto_huxleyWave_atBot)).div_const
        (Real.sqrt 2)
    simpa [uStar] using h
  have hdu_top : Tendsto (deriv uStar) atTop (𝓝 0) := by
    rw [hdu_eq]
    have h := (ODE.tendsto_huxleyWave_atTop.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ODE.tendsto_huxleyWave_atTop)).div_const
        (Real.sqrt 2)
    simpa [uStar] using h
  have hhet : IsFastHeteroclinicOrbit F vStar cStar 0 1 uStar :=
    ⟨huStar_cd.of_le (by norm_num), huStar_ode,
      ODE.tendsto_huxleyWave_atBot, ODE.tendsto_huxleyWave_atTop, hdu_bot, hdu_top⟩
  have hfast_adj : IsStrongFastAdjointSol F G r eps cStar uStar (fun _ ↦ vStar)
      (fastAdjointKernel cStar uStar) (fun _ ↦ 0) := by
    obtain ⟨_, hkern⟩ := fastAdjointKernel_solves hF_cd (huStar_cd.of_le (by norm_num)) huStar_ode
    rw [isStrongFastAdjointSol_iff]
    intro ξ
    exact ⟨by simpa using hkern ξ, by simp [hFv]⟩
  have hv_d (η) : HasDerivAt vMin (-(1 / 2 * Real.exp η)) η :=
    ((hasDerivAt_const η (1 : ℝ)).fun_sub ((Real.hasDerivAt_exp η).const_mul (1 / 2))).congr_deriv
      (by ring)
  have hv_deriv_eq : deriv vMin = fun η ↦ -(1 / 2 * Real.exp η) :=
    funext fun η ↦ (hv_d η).deriv
  have hv_ode (η) : deriv vMin η = -G (fMin (vMin η), vMin η) := by
    rw [(hv_d η).deriv]; dsimp [G, fMin, vMin]; ring
  let vSlow : ℝ → ℝ := fun η ↦ (deriv vMin η)⁻¹
  have hvSlow_eq : vSlow = fun η ↦ -2 * Real.exp (-η) := funext fun η ↦ by
    dsimp [vSlow]; rw [hv_deriv_eq, Real.exp_neg]; field_simp
  have hvSlow_d (η) : HasDerivAt vSlow (-vSlow η) η := by
    rw [hvSlow_eq]
    exact (((Real.hasDerivAt_exp (-η)).comp η (hasDerivAt_neg η)).const_mul (-2)).congr_deriv
      (by ring)
  have hvSlow_d1 : deriv vSlow = -vSlow := funext fun η ↦ (hvSlow_d η).deriv
  have hvSlow_d2 (η) : iteratedDeriv 2 vSlow η = vSlow η := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hvSlow_d1, (hvSlow_d η).neg.deriv, neg_neg]
  let A : ℝ := (1 / 2) / (eps ^ 2 + eps * cStar - 1 / 4)
  have huSlow_eq : uSlow = fun η ↦ A * vSlow η := rfl
  have huSlow_d (η) : HasDerivAt uSlow (-uSlow η) η := by
    rw [huSlow_eq]; exact ((hvSlow_d η).const_mul A).congr_deriv (by ring)
  have huSlow_d1 : deriv uSlow = -uSlow := funext fun η ↦ (huSlow_d η).deriv
  have huSlow_d2 (η) : iteratedDeriv 2 uSlow η = uSlow η := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, huSlow_d1, (huSlow_d η).neg.deriv, neg_neg]
  have hslow_adj : IsStrongSlowAdjointSol F G r eps cStar (fun ξ ↦ fMin (vMin (eps * ξ)))
      (fun ξ ↦ vMin (eps * ξ)) uSlow vSlow := by
    rw [isStrongSlowAdjointSol_iff]
    intro η
    rw [huSlow_d2 η, (huSlow_d η).deriv, hvSlow_d2 η, (hvSlow_d η).deriv, hFu, hGu, hFv, hGv]
    dsimp [fMin]
    refine ⟨?_, ?_⟩
    · have hA : (eps ^ 2 + eps * cStar - 1 / 4) * A = 1 / 2 := mul_div_cancel₀ _ hA_den
      dsimp [uSlow, vSlow] at hA ⊢
      calc eps ^ 2 * (A * (deriv vMin η)⁻¹) - eps * cStar * -(A * (deriv vMin η)⁻¹) +
              (-3 * (0 : ℝ) ^ 2 + 5 / 2 * 0 - 1 / 4) * (A * (deriv vMin η)⁻¹) +
              (-1 / 2) * (deriv vMin η)⁻¹
          = ((eps ^ 2 + eps * cStar - 1 / 4) * A - 1 / 2) * (deriv vMin η)⁻¹ := by ring
        _ = 0 := by rw [hA]; ring
    · dsimp [vSlow]
      calc (eps / r) * (deriv vMin η)⁻¹ - (1 + eps * cStar) * -(deriv vMin η)⁻¹ +
              0 * uSlow η + (-1) * (deriv vMin η)⁻¹
          = eps * (1 / r + cStar) * (deriv vMin η)⁻¹ := by ring
        _ = 0 := by rw [hrc]; ring
  refine ⟨hr_pos, heps_pos,
    ⟨hbs1, hbs2, hfMin_br, hfPlus_br, trivial, trivial, rfl, rfl,
      ⟨0, ⟨trivial, trivial⟩, by norm_num [fMin, fPlus]⟩⟩,
    ⟨by norm_num, subset_univ _, fun v hv ↦ by dsimp [G, fMin]; linarith [hv.2]⟩,
    by rw [isNondegenerateJump_iff, fastJumpGStar_def]; dsimp [G]; norm_num,
    hhet, fun ξ ↦ ODE.deriv_huxleyWave_pos ξ, hfast_adj,
    fun ξ ↦ mul_ne_zero (Real.exp_pos _).ne' (ODE.deriv_huxleyWave_pos ξ).ne',
    hv_ode, by simp [vMin]; ring, ?_,
    fun η _ ↦ by rw [hv_deriv_eq]; exact neg_lt_zero.mpr (by positivity),
    hslow_adj, fun η _ ↦ inv_ne_zero (by rw [hv_deriv_eq]; exact neg_ne_zero.mpr (by positivity)),
    fun _ ↦ by simp, fun η ↦ ?_⟩
  · convert tendsto_const_nhds.sub (Real.tendsto_exp_atBot.const_mul (1 / 2 : ℝ)) using 1; simp
  · simpa only [one_mul] using strongSlowAdjoint_solves 1 hF_cd hG_cd hfMin_br univ_mem
      (contDiff_const.sub (contDiff_const.mul Real.contDiff_exp))
      (by rw [(hv_d η).deriv]; exact neg_ne_zero.mpr (by positivity)) hv_ode
/-- Universal leading-order strong-advection stability formula `lambdaC2 = -1`. -/
theorem lambdaC2_strong_leading_eq_neg_one (δ : ℝ) {cStar αStar : ℝ} {uStar : ℝ → ℝ}
    (v_h : ℝ → ℝ) (hα : αStar ≠ 0) (hpos : 0 < fastNormIntegral cStar uStar) :
    lambdaC2 δ uStar v_h (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (fun _ ↦ 0) = -1 ∧
      Real.sign (lambdaC2 δ uStar v_h (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ)
        (fun _ ↦ 0)) = -1 := by
  have heq : lambdaC2 δ uStar v_h (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ)
      (fun _ ↦ 0) = -1 := by
    rw [lambdaC2_def]; simp only [mul_zero, add_zero]
    rw [show (fun ξ ↦ deriv uStar ξ * (αStar * fastAdjointKernel cStar uStar ξ)) =
      fun ξ ↦ αStar * (Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2) from
      funext fun ξ ↦ by rw [fastAdjointKernel_def]; ring,
      integral_const_mul, ← fastNormIntegral_def]
    exact neg_div_self (mul_ne_zero hα hpos.ne')
  exact ⟨heq, by rw [heq]; exact Real.sign_of_neg neg_one_lt_zero⟩
/-- Perturbed asymptotic strong-advection stability criterion: `lambdaC2 = -1 + O(eps / r)` and
eventually `Real.sign (lambdaC2 ...) = -1`. -/
theorem isBigO_lambdaC2_strong_advection {ι : Type*} {l : Filter ι} {δ eps r : ι → ℝ}
    {δ₀ cStar αStar : ℝ} {uStar : ℝ → ℝ} {u_h v_h uA vA : ι → ℝ → ℝ}
    (hparam : ∀ᶠ i in l, 0 < δ i ∧ δ i ≤ δ₀ ∧ 0 < r i ∧ eps i = (δ i) ^ 2 / r i)
    (hint : ∀ᶠ i in l, Integrable (fun ξ ↦ deriv (u_h i) ξ * uA i ξ) ∧
      Integrable (fun ξ ↦ deriv (v_h i) ξ * vA i ξ))
    (hu_lim : Tendsto (fun i ↦ ∫ ξ, deriv (u_h i) ξ * uA i ξ) l
      (𝓝 (αStar * fastNormIntegral cStar uStar)))
    (hv_bigO : (fun i ↦ (1 / (δ i) ^ 2) * ∫ ξ, deriv (v_h i) ξ * vA i ξ) =O[l]
      (fun i ↦ eps i / r i)) (hrat_lim : Tendsto (fun i ↦ eps i / r i) l (𝓝 0))
    (hα : αStar ≠ 0) (hnorm : 0 < fastNormIntegral cStar uStar) :
    (fun i ↦ lambdaC2 (δ i) (u_h i) (v_h i) (uA i) (vA i) - (-1)) =O[l]
        (fun i ↦ eps i / r i) ∧
      ∀ᶠ i in l, Real.sign (lambdaC2 (δ i) (u_h i) (v_h i) (uA i) (vA i)) = -1 := by
  let I₀ := αStar * fastNormIntegral cStar uStar
  have hI₀_pos : 0 < |I₀| := abs_pos.mpr (mul_ne_zero hα hnorm.ne')
  let IU : ι → ℝ := fun i ↦ ∫ ξ, deriv (u_h i) ξ * uA i ξ
  let IV : ι → ℝ := fun i ↦ (1 / (δ i) ^ 2) * ∫ ξ, deriv (v_h i) ξ * vA i ξ
  let D : ι → ℝ := fun i ↦ IU i + (δ i) ^ 2 * IV i
  have hIV_lim : Tendsto IV l (𝓝 0) := hv_bigO.trans_tendsto hrat_lim
  have hdom : ∀ᶠ i in l, ‖(δ i) ^ 2 * IV i‖ ≤ δ₀ ^ 2 * ‖IV i‖ := hparam.mono fun i hi ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hi.1)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hi.1, hi.2.1]) (abs_nonneg _)
  have hδIV_lim : Tendsto (fun i ↦ (δ i) ^ 2 * IV i) l (𝓝 0) :=
    squeeze_zero_norm' hdom (by simpa using hIV_lim.norm.const_mul (δ₀ ^ 2))
  have hD_near : ∀ᶠ i in l, |D i - I₀| < |I₀| / 2 := by
    simpa [Real.dist_eq] using ((by simpa [D, I₀] using hu_lim.add hδIV_lim :
      Tendsto D l (𝓝 I₀))).eventually (Metric.ball_mem_nhds I₀ (half_pos hI₀_pos))
  have hbigO_IV : (fun i ↦ lambdaC2 (δ i) (u_h i) (v_h i) (uA i) (vA i) - (-1)) =O[l] IV := by
    refine IsBigO.of_bound (2 * (1 + δ₀ ^ 2) / |I₀|) ?_
    filter_upwards [hparam, hint, hD_near] with i ⟨hδ_pos, hδ_le, _, _⟩ ⟨hintU, hintV⟩ hDi
    have hD_lb : |I₀| / 2 ≤ |D i| := by
      linarith [abs_sub_abs_le_abs_sub I₀ (D i), abs_sub_comm (D i) I₀]
    have hδ0 : δ i ≠ 0 := hδ_pos.ne'
    have hIV_eq : (∫ ξ, deriv (v_h i) ξ * vA i ξ) = (δ i) ^ 2 * IV i := by dsimp [IV]; field_simp
    have hden_eq : (∫ ξ, (deriv (u_h i) ξ * uA i ξ + deriv (v_h i) ξ * vA i ξ)) = D i := by
      rw [integral_add hintU hintV, hIV_eq]
    rw [lambdaC2_eq_neg_one_sub hδ0 hintU hintV
      (hden_eq ▸ abs_pos.mp (lt_of_lt_of_le (half_pos hI₀_pos) hD_lb)), hIV_eq, hden_eq,
      show -1 - (1 / (δ i) ^ 2 - 1) * ((δ i) ^ 2 * IV i) / D i - (-1) =
        -(1 - (δ i) ^ 2) * IV i / D i by field_simp; ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_neg]
    have h1_le : |1 - (δ i) ^ 2| ≤ 1 + δ₀ ^ 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (δ i), sq_nonneg δ₀], by nlinarith [sq_nonneg (δ i), sq_nonneg δ₀]⟩
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1_le (abs_nonneg _))
      (half_pos hI₀_pos) hD_lb).trans_eq (by ring)
  have hbigO := hbigO_IV.trans hv_bigO; refine ⟨hbigO, ?_⟩
  filter_upwards [((by simpa using (hbigO.trans_tendsto hrat_lim).add_const (-1) :
    Tendsto (fun i ↦ lambdaC2 (δ i) (u_h i) (v_h i) (uA i) (vA i)) l (𝓝 (-1)))).eventually
    (Iio_mem_nhds neg_one_lt_zero)] with i hi using Real.sign_of_neg hi

end Papers.arxiv_2310_13846
