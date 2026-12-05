module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Helin, N Hyvönen, J Maaninen, J-P Puska,
   "Bayesian design of measurements for magnetorelaxometry imaging *", arXiv:2305.19940,
   https://arxiv.org/abs/2305.19940, DOI: https://doi.org/10.1088/1361-6420/ad07fd. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Target Function Minimization via Wolfe-Bisection Gradient Descent and Modified Newton Method

Formalization under standard Lean axioms of Section 4.2 (*Minimization of the target functions*,
Algorithms 1, 2, and 3, lines 362–437 and 494–496) of `mrxi_opt.tex`
for unconstrained smooth optimal experimental design targets `Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ`.

## Main declarations

* **Euclidean gradient & Hessian API**: `euclidGrad`,
  `euclidHessian`,
  `isSymm_euclidHessian`,
  `symmEuclidHessian`,
  `symmEuclidHessian_eq_euclidHessian`.
* **Algorithm 3 (`\label{alg:wolfe_alg}` — weak-Wolfe bisection line search)**:
  `WolfeBracket`,
  `wolfeInitBracket`,
  `wolfeBisectionStep`,
  `wolfeBisectionLoop`,
  `wolfeBisection`,
  `wolfeBisectionAccepted`,
  `wolfeBisection_pos`,
  `satisfiesWeakWolfe_wolfeBisection_of_accepted`,
  `wolfeBisection_spec_of_accepted`,
  `exists_wolfeBisectionAccepted_of_bddBelow_line`,
  `exists_wolfeBisectionAccepted_of_bddBelow`.
* **Algorithm 1 (`\label{alg:GD}` — normalized gradient descent)**:
  `gdSearchDir`,
  `norm_gdSearchDir_of_gt`,
  `inner_euclidGrad_gdSearchDir_neg`,
  `gradientDescentStep`,
  `gradientDescentRun`,
  `gradientDescentStep_lt_of_accepted`,
  `gradientDescentRun_lt_of_accepted`.
* **Algorithm 2 (`\label{alg:newton}` — eigenvalue-modified Newton's method)**:
  `newtonModifiedHessian`,
  `posSemidef_sub_smul_one_iff_le_minEigenvalue`,
  `posSemidef_newtonModifiedHessian_sub_smul_one`,
  `posDef_newtonModifiedHessian`,
  `isUnit_newtonModifiedHessian`,
  `newtonRawDir`,
  `newtonSearchDir`,
  `newtonModifiedHessian_posDef_and_descent`,
  `newtonStepHessian`,
  `newtonMethodStep`,
  `newtonMethodRun`,
  `newtonMethodStep_lt_of_accepted`,
  `newtonMethodRun_lt_of_accepted`.
* **Domain-authentic `Fin 2` witnesses**:
  `exists_fin2_convex_newton_wolfe_witness`,
  `exists_fin2_nonconvex_modified_newton_wolfe_witness`.

## Source correspondence

* `mrxi_opt.tex`:
  * Lines 362–368: `euclidGrad`, `euclidHessian`, `isSymm_euclidHessian`, `newtonModifiedHessian`,
    `posDef_newtonModifiedHessian`, `newtonModifiedHessian_posDef_and_descent`.
  * `\label{alg:GD}` (Algorithm 1, lines 370–384): `gdSearchDir`, `gradientDescentStep`,
    `gradientDescentRun`, `gradientDescentStep_lt_of_accepted`, `gradientDescentRun_lt_of_accepted`.
  * `\label{alg:newton}` (Algorithm 2, lines 386–405): `newtonModifiedHessian`, `newtonRawDir`,
    `newtonSearchDir`, `newtonStepHessian`, `newtonMethodStep`, `newtonMethodRun`,
    `newtonMethodStep_lt_of_accepted`, `newtonMethodRun_lt_of_accepted`.
  * `\label{alg:wolfe_alg}` (Algorithm 3, lines 408–437): `WolfeBracket`, `wolfeBisectionStep`,
    `wolfeBisectionLoop`, `wolfeBisection`, `wolfeBisectionAccepted`, `wolfeBisection_pos`,
    `wolfeBisection_spec_of_accepted`, `exists_wolfeBisectionAccepted_of_bddBelow_line`.
  * `\label{sec:numerics}` (lines 488–496): `exists_fin2_convex_newton_wolfe_witness`,
    `exists_fin2_nonconvex_modified_newton_wolfe_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_19940

open Filter Matrix Optimization Set
open scoped RealInnerProductSpace Topology ContDiff

/-! ### 1. Euclidean Gradient, Directional Derivatives, and Hessian Matrix API -/

section GradientHessian

variable {Nξ : ℕ}

/-- Euclidean gradient `∇Ψ(ξ) ∈ ℝ^{N_ξ}` of `Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ` at `ξ`. -/
noncomputable def euclidGrad (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) : EuclideanSpace ℝ (Fin Nξ) := gradient Ψ ξ
/-- Definitional unfolding of `euclidGrad`. -/
theorem euclidGrad_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    euclidGrad Ψ ξ = gradient Ψ ξ := rfl
/-- Riesz identity `⟪∇Ψ(ξ), d⟫_ℝ = DΨ(ξ)[d]` on `EuclideanSpace ℝ (Fin Nξ)`. -/
theorem inner_euclidGrad_left (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ d : EuclideanSpace ℝ (Fin Nξ)) : ⟪euclidGrad Ψ ξ, d⟫ = fderiv ℝ Ψ ξ d := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin Nξ)) (gradient Ψ ξ)) d = fderiv ℝ Ψ ξ d
  rw [toDual_gradient]
/-- Symmetric Riesz identity `⟪d, ∇Ψ(ξ)⟫_ℝ = DΨ(ξ)[d]`. -/
theorem inner_euclidGrad_right (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ d : EuclideanSpace ℝ (Fin Nξ)) : ⟪d, euclidGrad Ψ ξ⟫ = fderiv ℝ Ψ ξ d := by
  rw [real_inner_comm, inner_euclidGrad_left]
@[simp, grind =]
theorem euclidGrad_apply (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) (i : Fin Nξ) :
    euclidGrad Ψ ξ i = fderiv ℝ Ψ ξ (EuclideanSpace.single i 1) := by
  simpa [EuclideanSpace.inner_single_right] using
    inner_euclidGrad_left Ψ ξ (EuclideanSpace.single i (1 : ℝ))

section LineDeriv

variable {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ} {ξ d : EuclideanSpace ℝ (Fin Nξ)} {t : ℝ}

/-- Directional derivative along `s ↦ Ψ (ξ + s • d)` at `t : ℝ`. -/
theorem hasDerivAt_line (hΨ : DifferentiableAt ℝ Ψ (ξ + t • d)) :
    HasDerivAt (fun s : ℝ ↦ Ψ (ξ + s • d)) ⟪euclidGrad Ψ (ξ + t • d), d⟫ t := by
  rw [inner_euclidGrad_left]
  exact hΨ.hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const d).const_add ξ)
/-- Directional derivative along `t ↦ Ψ (ξ + t • d)` at `t = 0`. -/
theorem hasDerivAt_line_zero (hΨ : DifferentiableAt ℝ Ψ ξ) :
    HasDerivAt (fun t : ℝ ↦ Ψ (ξ + t • d)) ⟪euclidGrad Ψ ξ, d⟫ 0 := by
  simpa using hasDerivAt_line (d := d) (t := 0) (by simpa using hΨ)
/-- Bridge `⟪∇Ψ(ξ + t • d), d⟫_ℝ = deriv (fun s ↦ Ψ (ξ + s • d)) t` when `DifferentiableAt`. -/
theorem inner_euclidGrad_eq_deriv_line_at (hΨ : DifferentiableAt ℝ Ψ (ξ + t • d)) :
    ⟪euclidGrad Ψ (ξ + t • d), d⟫ = deriv (fun s : ℝ ↦ Ψ (ξ + s • d)) t :=
  (hasDerivAt_line hΨ).deriv.symm
/-- Bridge `⟪∇Ψ(ξ), d⟫_ℝ = deriv (fun t ↦ Ψ (ξ + t • d)) 0` when `DifferentiableAt ℝ Ψ ξ`. -/
theorem inner_euclidGrad_eq_deriv_line (hΨ : DifferentiableAt ℝ Ψ ξ) :
    ⟪euclidGrad Ψ ξ, d⟫ = deriv (fun t : ℝ ↦ Ψ (ξ + t • d)) 0 :=
  (hasDerivAt_line_zero hΨ).deriv.symm

end LineDeriv

/-- Euclidean Hessian matrix `H_Ψ(ξ) ∈ ℝ^{N_ξ × N_ξ}` with entries `D²Ψ(ξ)[e_i, e_j]`. -/
noncomputable def euclidHessian (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) : Matrix (Fin Nξ) (Fin Nξ) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ Ψ) ξ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
/-- Definitional unfolding of `euclidHessian`. -/
theorem euclidHessian_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    euclidHessian Ψ ξ = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ Ψ) ξ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
@[simp, grind =]
theorem euclidHessian_apply (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) (i j : Fin Nξ) :
    euclidHessian Ψ ξ i j =
      fderiv ℝ (fderiv ℝ Ψ) ξ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
private lemma euclideanSpace_eq_sum_single (u : EuclideanSpace ℝ (Fin Nξ)) :
    u = ∑ i : Fin Nξ, u i • EuclideanSpace.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
/-- Bilinear form identity `u ⬝ᵥ (H_Ψ(ξ) *ᵥ v) = D²Ψ(ξ)[u, v]`. -/
theorem dotProduct_mulVec_euclidHessian (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ u v : EuclideanSpace ℝ (Fin Nξ)) :
    dotProduct u.ofLp (euclidHessian Ψ ξ *ᵥ v.ofLp) = fderiv ℝ (fderiv ℝ Ψ) ξ u v := by
  conv_rhs => rw [euclideanSpace_eq_sum_single u, euclideanSpace_eq_sum_single v]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct, mulVec, euclidHessian_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Partial-derivative formula `(H_Ψ(ξ))_{i, j} = D(x ↦ DΨ(x)[e_j])(ξ)[e_i]`. -/
theorem euclidHessian_apply_eq_fderiv_eval {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin Nξ)} (hΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) ξ) (i j : Fin Nξ) :
    euclidHessian Ψ ξ i j =
      fderiv ℝ (fun x ↦ fderiv ℝ Ψ x (EuclideanSpace.single j 1)) ξ
        (EuclideanSpace.single i 1) := by
  have hcomp : HasFDerivAt (fun x ↦ fderiv ℝ Ψ x (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ Ψ) ξ)) ξ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp ξ
      hΨ.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    euclidHessian_apply]
/-- Schwarz's theorem: `(euclidHessian Ψ ξ).IsSymm` whenever `ContDiffAt ℝ 2 Ψ ξ`. -/
theorem isSymm_euclidHessian {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin Nξ)} (hΨ : ContDiffAt ℝ 2 Ψ ξ) : (euclidHessian Ψ ξ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦
    (hΨ.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
/-- Canonical symmetric part `(1 / 2) • (H_Ψ(ξ) + H_Ψ(ξ)ᵀ)` of `euclidHessian Ψ ξ`. -/
noncomputable def symmEuclidHessian (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) : Matrix (Fin Nξ) (Fin Nξ) ℝ :=
  (1 / 2 : ℝ) • (euclidHessian Ψ ξ + (euclidHessian Ψ ξ)ᵀ)
/-- Definitional unfolding of `symmEuclidHessian`. -/
theorem symmEuclidHessian_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    symmEuclidHessian Ψ ξ = (1 / 2 : ℝ) • (euclidHessian Ψ ξ + (euclidHessian Ψ ξ)ᵀ) := rfl
@[simp, grind =]
theorem symmEuclidHessian_apply (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) (i j : Fin Nξ) :
    symmEuclidHessian Ψ ξ i j = (1 / 2 : ℝ) * (euclidHessian Ψ ξ i j + euclidHessian Ψ ξ j i) := by
  simp [symmEuclidHessian_def]
/-- `symmEuclidHessian Ψ ξ` is unconditionally symmetric. -/
theorem isSymm_symmEuclidHessian (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) : (symmEuclidHessian Ψ ξ).IsSymm := by ext i j; simp [add_comm]
/-- `symmEuclidHessian Ψ ξ = euclidHessian Ψ ξ` whenever `ContDiffAt ℝ 2 Ψ ξ`. -/
theorem symmEuclidHessian_eq_euclidHessian {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin Nξ)} (hΨ : ContDiffAt ℝ 2 Ψ ξ) :
    symmEuclidHessian Ψ ξ = euclidHessian Ψ ξ := by
  rw [symmEuclidHessian_def, (isSymm_euclidHessian hΨ).eq]; ext i j; simp; ring

end GradientHessian

/-! ### 2. Algorithm 3: Bisection Line Search with the Weak Wolfe Conditions -/

section WolfeBisection

/-- Bracket and step state `(γ₁, γ₂, λ)` of the weak-Wolfe bisection line search, with `none` for
`γ₂ = ∞` and `some b` for finite `γ₂ = b`. -/
@[ext]
structure WolfeBracket where
  /-- Lower bracket bound `γ₁`. -/
  lower : ℝ
  /-- Upper bracket bound `γ₂` (`none` for `∞`, `some b` for finite `b`). -/
  upper : Option ℝ
  /-- Current trial step size `λ`. -/
  step : ℝ
/-- Initial bracket `(γ₁, γ₂, λ) = (0, ∞, lam₀)` of the weak-Wolfe bisection line search. -/
def wolfeInitBracket (lam₀ : ℝ) : WolfeBracket := ⟨0, none, lam₀⟩
/-- Definitional unfolding of `wolfeInitBracket`. -/
theorem wolfeInitBracket_def (lam₀ : ℝ) : wolfeInitBracket lam₀ = ⟨0, none, lam₀⟩ := rfl
@[simp, grind =]
theorem wolfeInitBracket_lower (lam₀ : ℝ) : (wolfeInitBracket lam₀).lower = 0 := rfl
@[simp, grind =]
theorem wolfeInitBracket_upper (lam₀ : ℝ) : (wolfeInitBracket lam₀).upper = none := rfl
@[simp, grind =]
theorem wolfeInitBracket_step (lam₀ : ℝ) : (wolfeInitBracket lam₀).step = lam₀ := rfl
/-- Ordering invariant of `WolfeBracket`: `0 ≤ γ₁ < λ` and `λ < b` whenever `γ₂ = some b`. -/
def WolfeBracket.Ordered (s : WolfeBracket) : Prop :=
  0 ≤ s.lower ∧ s.lower < s.step ∧ ∀ b : ℝ, s.upper = some b → s.step < b
/-- Definitional unfolding of `WolfeBracket.Ordered`. -/
theorem WolfeBracket.ordered_def (s : WolfeBracket) :
    s.Ordered = (0 ≤ s.lower ∧ s.lower < s.step ∧ ∀ b : ℝ, s.upper = some b → s.step < b) := rfl
@[simp, grind =]
theorem WolfeBracket.ordered_iff (s : WolfeBracket) :
    s.Ordered ↔ 0 ≤ s.lower ∧ s.lower < s.step ∧ ∀ b : ℝ, s.upper = some b → s.step < b := Iff.rfl

variable {Nξ : ℕ}

/-- Single bracket update of the weak-Wolfe bisection line search. -/
noncomputable def wolfeBisectionStep (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) (s : WolfeBracket) : WolfeBracket := by
  classical
  exact
    if Ψ (ξ + s.step • d) - Ψ ξ > s.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ then
      ⟨s.lower, some s.step, (1 / 2) * (s.lower + s.step)⟩
    else if ⟪euclidGrad Ψ (ξ + s.step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫ then
      match s.upper with
      | none => ⟨s.step, none, 2 * s.step⟩
      | some b => ⟨s.step, some b, (1 / 2) * (s.step + b)⟩
    else s
/-- Definitional unfolding of `wolfeBisectionStep`. -/
theorem wolfeBisectionStep_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) (s : WolfeBracket) :
    wolfeBisectionStep Ψ β₁ β₂ ξ d s = by
      classical
      exact
        if Ψ (ξ + s.step • d) - Ψ ξ > s.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ then
          ⟨s.lower, some s.step, (1 / 2) * (s.lower + s.step)⟩
        else if ⟪euclidGrad Ψ (ξ + s.step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫ then
          match s.upper with
          | none => ⟨s.step, none, 2 * s.step⟩
          | some b => ⟨s.step, some b, (1 / 2) * (s.step + b)⟩
        else s := rfl
/-- Bounded `while l < N_Wolfe` loop of the weak-Wolfe bisection line search. -/
noncomputable def wolfeBisectionLoop (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) : ℕ → WolfeBracket → EuclideanSpace ℝ (Fin Nξ) →
    EuclideanSpace ℝ (Fin Nξ) → WolfeBracket × Bool
  | 0, s, _, _ => (s, false)
  | n + 1, s, ξ, d => by
    classical
    exact
      if Ψ (ξ + s.step • d) - Ψ ξ > s.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ then
        wolfeBisectionLoop Ψ β₁ β₂ n ⟨s.lower, some s.step, (1 / 2) * (s.lower + s.step)⟩ ξ d
      else if ⟪euclidGrad Ψ (ξ + s.step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫ then
        match s.upper with
        | none => wolfeBisectionLoop Ψ β₁ β₂ n ⟨s.step, none, 2 * s.step⟩ ξ d
        | some b => wolfeBisectionLoop Ψ β₁ β₂ n ⟨s.step, some b, (1 / 2) * (s.step + b)⟩ ξ d
      else (s, true)
@[simp, grind =]
theorem wolfeBisectionLoop_zero (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (s : WolfeBracket) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    wolfeBisectionLoop Ψ β₁ β₂ 0 s ξ d = (s, false) := rfl
/-- Step-wise unfolding of `wolfeBisectionLoop` at `n + 1` via `wolfeBisectionStep`. -/
theorem wolfeBisectionLoop_succ (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (n : ℕ) (s : WolfeBracket) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    wolfeBisectionLoop Ψ β₁ β₂ (n + 1) s ξ d = by
      classical
      exact
        if Ψ (ξ + s.step • d) - Ψ ξ > s.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ ∨
            ⟪euclidGrad Ψ (ξ + s.step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫ then
          wolfeBisectionLoop Ψ β₁ β₂ n (wolfeBisectionStep Ψ β₁ β₂ ξ d s) ξ d
        else (s, true) := by
  classical
  change (if _ then _ else if _ then _ else _) = _
  by_cases harm : Ψ (ξ + s.step • d) - Ψ ξ > s.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫
  · rw [ite_eq_left harm, ite_eq_left (Or.inl harm), wolfeBisectionStep_def, ite_eq_left harm]
  · rw [ite_eq_right harm]
    by_cases hcurv : ⟪euclidGrad Ψ (ξ + s.step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫
    · rw [ite_eq_left hcurv, ite_eq_left (Or.inr hcurv), wolfeBisectionStep_def,
        ite_eq_right harm, ite_eq_left hcurv]
      cases s.upper <;> rfl
    · rw [ite_eq_right hcurv, ite_eq_right (not_or.mpr ⟨harm, hcurv⟩)]
/-- **Weak-Wolfe bisection line search**: weak-Wolfe bisection line search returning `lamBar`
after at most `N_Wolfe` iterations from initial guess `lam₀` at `ξ` along `d`. -/
noncomputable def wolfeBisection (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) : ℝ :=
  (wolfeBisectionLoop Ψ β₁ β₂ N_Wolfe (wolfeInitBracket lam₀) ξ d).1.step
/-- Definitional unfolding of `wolfeBisection`. -/
theorem wolfeBisection_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d =
      (wolfeBisectionLoop Ψ β₁ β₂ N_Wolfe (wolfeInitBracket lam₀) ξ d).1.step := rfl
@[simp, grind =]
theorem wolfeBisection_zero (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ lam₀ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    wolfeBisection Ψ β₁ β₂ 0 lam₀ ξ d = lam₀ := rfl
/-- Acceptance predicate for the weak-Wolfe bisection line search, holding iff the `else: return`
weak-Wolfe branch was reached within `N_Wolfe` iterations. -/
def wolfeBisectionAccepted (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) : Prop :=
  (wolfeBisectionLoop Ψ β₁ β₂ N_Wolfe (wolfeInitBracket lam₀) ξ d).2 = true
/-- Definitional unfolding of `wolfeBisectionAccepted`. -/
theorem wolfeBisectionAccepted_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d =
      ((wolfeBisectionLoop Ψ β₁ β₂ N_Wolfe (wolfeInitBracket lam₀) ξ d).2 = true) := rfl
@[simp, grind =]
theorem wolfeBisectionAccepted_iff (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d ↔
      (wolfeBisectionLoop Ψ β₁ β₂ N_Wolfe (wolfeInitBracket lam₀) ξ d).2 = true := Iff.rfl
/-- At zero iterations (`N_Wolfe = 0`), `wolfeBisectionAccepted` is false. -/
theorem not_wolfeBisectionAccepted_zero (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ lam₀ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    ¬ wolfeBisectionAccepted Ψ β₁ β₂ 0 lam₀ ξ d := by simp
private lemma wolfeBisectionStep_of_not_or {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ}
    {β₁ β₂ : ℝ} {ξ d : EuclideanSpace ℝ (Fin Nξ)} {s : WolfeBracket}
    (h : ¬ (Ψ (ξ + s.step • d) - Ψ ξ > s.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ ∨
      ⟪euclidGrad Ψ (ξ + s.step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫)) :
    wolfeBisectionStep Ψ β₁ β₂ ξ d s = s := by
  rcases not_or.mp h with ⟨ha, hc⟩
  rw [wolfeBisectionStep_def, ite_eq_right ha, ite_eq_right hc]
/-- Terminal bracket of `wolfeBisectionLoop` equals the `n`-fold iterate of
`wolfeBisectionStep`. -/
theorem wolfeBisectionLoop_fst_eq_iterate (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (n : ℕ) (s : WolfeBracket) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    (wolfeBisectionLoop Ψ β₁ β₂ n s ξ d).1 = (wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    classical
    rw [wolfeBisectionLoop_succ, Function.iterate_succ_apply]; split_ifs with h
    · exact ih _
    · rw [wolfeBisectionStep_of_not_or h]
      exact (Function.iterate_fixed (wolfeBisectionStep_of_not_or h) n).symm
private lemma wolfeBisectionLoop_accepted_spec {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ}
    {β₁ β₂ : ℝ} {n : ℕ} {s : WolfeBracket} {ξ d : EuclideanSpace ℝ (Fin Nξ)}
    (hacc : (wolfeBisectionLoop Ψ β₁ β₂ n s ξ d).2 = true) :
    Ψ (ξ + (wolfeBisectionLoop Ψ β₁ β₂ n s ξ d).1.step • d) - Ψ ξ ≤
        (wolfeBisectionLoop Ψ β₁ β₂ n s ξ d).1.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ ∧
      β₂ * ⟪euclidGrad Ψ ξ, d⟫ ≤
        ⟪euclidGrad Ψ (ξ + (wolfeBisectionLoop Ψ β₁ β₂ n s ξ d).1.step • d), d⟫ ∧
      ∀ m ≥ n, wolfeBisectionLoop Ψ β₁ β₂ m s ξ d =
        ((wolfeBisectionLoop Ψ β₁ β₂ n s ξ d).1, true) := by
  induction n generalizing s with
  | zero => simp at hacc
  | succ n ih =>
    classical
    rw [wolfeBisectionLoop_succ] at hacc ⊢
    by_cases h : Ψ (ξ + s.step • d) - Ψ ξ > s.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ ∨
        ⟪euclidGrad Ψ (ξ + s.step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫
    · rw [ite_eq_left h] at hacc ⊢
      obtain ⟨h1, h2, hmono⟩ := ih hacc
      refine ⟨h1, h2, fun m hm ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [wolfeBisectionLoop_succ, ite_eq_left h]; exact hmono k (by omega)
    · rw [ite_eq_right h]; rcases not_or.mp h with ⟨ha, hc⟩
      refine ⟨le_of_not_gt ha, le_of_not_gt hc, fun m hm ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [wolfeBisectionLoop_succ, ite_eq_right h]
/-- `wolfeBisectionStep` preserves `WolfeBracket.Ordered`. -/
theorem WolfeBracket.Ordered.wolfeBisectionStep {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ}
    {β₁ β₂ : ℝ} {ξ d : EuclideanSpace ℝ (Fin Nξ)} {s : WolfeBracket} (hs : s.Ordered) :
    (wolfeBisectionStep Ψ β₁ β₂ ξ d s).Ordered := by
  rcases hs with ⟨hlo, hstep, hup⟩
  have hpos : 0 < s.step := lt_of_le_of_lt hlo hstep
  classical
  rw [wolfeBisectionStep_def]; split_ifs with harm hcurv
  · refine ⟨hlo, by dsimp; linarith, fun b hb ↦ ?_⟩
    injection hb with hb; subst hb; dsimp; linarith
  · cases hupper : s.upper with
    | none => exact ⟨hpos.le, by dsimp; linarith, fun _ hb ↦ by simp at hb⟩
    | some b =>
      have hsb := hup b hupper
      refine ⟨hpos.le, by dsimp; linarith, fun b' hb' ↦ ?_⟩
      injection hb' with hb'; subst hb'; dsimp; linarith
  · exact ⟨hlo, hstep, hup⟩
/-- Every iterate of `wolfeBisectionStep` from `wolfeInitBracket lam₀` (`0 < lam₀`) is ordered. -/
theorem ordered_iterate_wolfeBisectionStep (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (n : ℕ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)).Ordered := by
  induction n with
  | zero => exact ⟨le_rfl, hlam₀, fun _ h ↦ by simp at h⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.wolfeBisectionStep
/-- The weak-Wolfe bisection line search returns a strictly positive step `wolfeBisection ... >
0` whenever `0 < lam₀`. -/
theorem wolfeBisection_pos (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (ξ d : EuclideanSpace ℝ (Fin Nξ)) :
    0 < wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d := by
  rw [wolfeBisection_def, wolfeBisectionLoop_fst_eq_iterate]
  have hord := ordered_iterate_wolfeBisectionStep Ψ β₁ β₂ N_Wolfe hlam₀ ξ d
  exact lt_of_le_of_lt hord.1 hord.2.1

section AcceptanceProperties

variable {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ} {β₁ β₂ : ℝ} {N_Wolfe N₁ N₂ : ℕ} {lam₀ : ℝ}
  {ξ d : EuclideanSpace ℝ (Fin Nξ)}
/-- Monotonicity of `wolfeBisectionAccepted` in `N_Wolfe`. -/
theorem wolfeBisectionAccepted.mono (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N₁ lam₀ ξ d)
    (hN : N₁ ≤ N₂) : wolfeBisectionAccepted Ψ β₁ β₂ N₂ lam₀ ξ d := by
  rw [wolfeBisectionAccepted_def] at hacc ⊢; rw [(wolfeBisectionLoop_accepted_spec hacc).2.2 N₂ hN]
/-- Stabilization of `wolfeBisection` once accepted. -/
theorem wolfeBisection_eq_of_accepted_le (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N₁ lam₀ ξ d)
    (hN : N₁ ≤ N₂) :
    wolfeBisection Ψ β₁ β₂ N₂ lam₀ ξ d = wolfeBisection Ψ β₁ β₂ N₁ lam₀ ξ d := by
  rw [wolfeBisection_def, wolfeBisection_def, (wolfeBisectionLoop_accepted_spec hacc).2.2 N₂ hN]
/-- Sufficient-decrease inequality upon acceptance in the weak-Wolfe bisection line search. -/
theorem wolfeBisection_sufficient_decrease_of_accepted
    (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :
    let lamBar := wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d
    Ψ (ξ + lamBar • d) ≤ Ψ ξ + lamBar * β₁ * ⟪euclidGrad Ψ ξ, d⟫ := by
  dsimp only
  have h := (wolfeBisectionLoop_accepted_spec hacc).1
  rw [← wolfeBisection_def] at h
  linarith
/-- Strict target decrease `Ψ(ξ + lamBar • d) < Ψ(ξ)` upon acceptance in the weak-Wolfe
bisection line search. -/
theorem wolfeBisection_strict_decrease_of_accepted (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁)
    (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0) (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :
    Ψ (ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d • d) < Ψ ξ := by
  have hlpos := wolfeBisection_pos Ψ β₁ β₂ N_Wolfe hlam₀ ξ d
  have hsuff : Ψ (ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d • d) ≤
      Ψ ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d * β₁ * ⟪euclidGrad Ψ ξ, d⟫ :=
    wolfeBisection_sufficient_decrease_of_accepted hacc
  linarith [mul_neg_of_pos_of_neg (mul_pos hlpos hβ₁) hdesc]
/-- Curvature slope-rate bound `-⟪∇Ψ(ξ + lamBar • d), d⟫ ≤ β₂ * (-⟪∇Ψ(ξ), d⟫)`. -/
theorem wolfeBisection_curvature_rate_of_accepted
    (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :
    let lamBar := wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d;
    -⟪euclidGrad Ψ (ξ + lamBar • d), d⟫ ≤ β₂ * (-⟪euclidGrad Ψ ξ, d⟫) := by
  dsimp only
  have h := (wolfeBisectionLoop_accepted_spec hacc).2.1
  rw [← wolfeBisection_def] at h; linarith
/-- Strict slope-magnitude reduction `-⟪∇Ψ(ξ + lamBar • d), d⟫ < -⟪∇Ψ(ξ), d⟫` when `β₂ < 1`. -/
theorem wolfeBisection_strict_curvature_rate_of_accepted (hβ₂ : β₂ < 1)
    (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0) (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :
    let lamBar := wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d;
    -⟪euclidGrad Ψ (ξ + lamBar • d), d⟫ < -⟪euclidGrad Ψ ξ, d⟫ := by
  dsimp only
  have hcurv : -⟪euclidGrad Ψ (ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d • d), d⟫ ≤
      β₂ * (-⟪euclidGrad Ψ ξ, d⟫) := wolfeBisection_curvature_rate_of_accepted hacc
  linarith [mul_lt_mul_of_pos_right hβ₂ (neg_pos.mpr hdesc)]
/-- Bridge to `Optimization.SatisfiesWeakWolfe` upon acceptance in the weak-Wolfe bisection line
search. -/
theorem satisfiesWeakWolfe_wolfeBisection_of_accepted (hΨ : Differentiable ℝ Ψ) (hlam₀ : 0 < lam₀)
    (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :
    Optimization.SatisfiesWeakWolfe (fun t ↦ Ψ (ξ + t • d)) β₁ β₂
      (wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d) := by
  set lamBar := wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d
  rw [Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt (hasDerivAt_line_zero (hΨ ξ))
    (hasDerivAt_line (hΨ (ξ + lamBar • d)))]
  have hsuff : Ψ (ξ + lamBar • d) ≤ Ψ ξ + lamBar * β₁ * ⟪euclidGrad Ψ ξ, d⟫ :=
    wolfeBisection_sufficient_decrease_of_accepted hacc
  refine ⟨wolfeBisection_pos Ψ β₁ β₂ N_Wolfe hlam₀ ξ d, ?_,
    (wolfeBisectionLoop_accepted_spec hacc).2.1⟩
  simp only [zero_smul, add_zero]; linarith
/-- **Complete acceptance specification of the weak-Wolfe bisection line search**.
-/
theorem wolfeBisection_spec_of_accepted (hΨ : Differentiable ℝ Ψ) (hlam₀ : 0 < lam₀)
    (hβ₁ : 0 < β₁) (hβ₂ : β₂ < 1) (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0)
    (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :
    let lamBar := wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d
    Optimization.SatisfiesWeakWolfe (fun t ↦ Ψ (ξ + t • d)) β₁ β₂ lamBar ∧
      Ψ (ξ + lamBar • d) ≤ Ψ ξ + lamBar * β₁ * ⟪euclidGrad Ψ ξ, d⟫ ∧
      Ψ (ξ + lamBar • d) < Ψ ξ ∧
      -⟪euclidGrad Ψ (ξ + lamBar • d), d⟫ ≤ β₂ * (-⟪euclidGrad Ψ ξ, d⟫) ∧
      -⟪euclidGrad Ψ (ξ + lamBar • d), d⟫ < -⟪euclidGrad Ψ ξ, d⟫ :=
  ⟨satisfiesWeakWolfe_wolfeBisection_of_accepted hΨ hlam₀ hacc,
    wolfeBisection_sufficient_decrease_of_accepted hacc,
    wolfeBisection_strict_decrease_of_accepted hlam₀ hβ₁ hdesc hacc,
    wolfeBisection_curvature_rate_of_accepted hacc,
    wolfeBisection_strict_curvature_rate_of_accepted hβ₂ hdesc hacc⟩

end AcceptanceProperties

section FiniteTermination

variable {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ} {β₁ β₂ lam₀ : ℝ} {ξ d : EuclideanSpace ℝ (Fin Nξ)}
private def WolfeEndpointInv (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (ξ d : EuclideanSpace ℝ (Fin Nξ)) (s : WolfeBracket) : Prop :=
  Ψ (ξ + s.lower • d) - Ψ ξ ≤ s.lower * β₁ * ⟪euclidGrad Ψ ξ, d⟫ ∧
    ⟪euclidGrad Ψ (ξ + s.lower • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫ ∧
    ∀ b : ℝ, s.upper = some b → Ψ (ξ + b • d) - Ψ ξ > b * β₁ * ⟪euclidGrad Ψ ξ, d⟫
private lemma wolfeEndpointInv_iterate (β₁ : ℝ) (hβ₂ : β₂ < 1)
    (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0) (n : ℕ) :
    WolfeEndpointInv Ψ β₁ β₂ ξ d
      ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, fun _ hb ↦ by simp at hb⟩
    · dsimp only [WolfeEndpointInv, Function.iterate_zero_apply, wolfeInitBracket_lower]
      simp
    · dsimp only [Function.iterate_zero_apply, wolfeInitBracket_lower]
      simp only [zero_smul, add_zero]
      linarith [mul_lt_mul_of_neg_right hβ₂ hdesc]
  | succ n ih =>
    rw [Function.iterate_succ_apply']; rcases ih with ⟨hlo_arm, hlo_curv, hhi⟩
    classical
    rw [wolfeBisectionStep_def]; split_ifs with harm hcurv
    · refine ⟨hlo_arm, hlo_curv, fun b hb ↦ ?_⟩; injection hb with hb; subst hb; exact harm
    · cases hup : ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)).upper with
      | none => exact ⟨le_of_not_gt harm, hcurv, fun _ hb ↦ by simp at hb⟩
      | some b =>
        refine ⟨le_of_not_gt harm, hcurv, fun b' hb' ↦ ?_⟩
        injection hb' with hb'; subst hb'; exact hhi b hup
    · exact ⟨hlo_arm, hlo_curv, hhi⟩
private lemma not_accepted_at_iterate
    (hno : ∀ N : ℕ, ¬ wolfeBisectionAccepted Ψ β₁ β₂ N lam₀ ξ d) (n : ℕ) :
    Ψ (ξ + ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)).step • d) - Ψ ξ >
        ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)).step * β₁ *
          ⟪euclidGrad Ψ ξ, d⟫ ∨
      ⟪euclidGrad Ψ (ξ + ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n]
          (wolfeInitBracket lam₀)).step • d), d⟫ < β₂ * ⟪euclidGrad Ψ ξ, d⟫ := by
  suffices ∀ (k : ℕ) (s₀ : WolfeBracket),
      (∀ N : ℕ, (wolfeBisectionLoop Ψ β₁ β₂ N s₀ ξ d).2 = false) →
      Ψ (ξ + ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[k] s₀).step • d) - Ψ ξ >
          ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[k] s₀).step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ ∨
        ⟪euclidGrad Ψ (ξ + ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[k] s₀).step • d), d⟫ <
          β₂ * ⟪euclidGrad Ψ ξ, d⟫ from
    this n (wolfeInitBracket lam₀) fun N ↦ Bool.eq_false_iff.mpr (hno N)
  intro k; induction k with
  | zero =>
    intro s₀ hs₀; by_contra h
    dsimp only [Function.iterate_zero_apply] at h
    have h1 := hs₀ 1; rw [wolfeBisectionLoop_succ, ite_eq_right h] at h1; simp at h1
  | succ k ihk =>
    intro s₀ hs₀; rw [Function.iterate_succ_apply]
    refine ihk (wolfeBisectionStep Ψ β₁ β₂ ξ d s₀) fun N ↦ ?_
    have hN1 := hs₀ (N + 1); rw [wolfeBisectionLoop_succ] at hN1
    split_ifs at hN1
    exact hN1
private lemma exists_finite_upper_of_not_accepted
    (hbdd : BddBelow ((fun t : ℝ ↦ Ψ (ξ + t • d)) '' Set.Ici 0))
    (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁) (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0)
    (hno : ∀ N : ℕ, ¬ wolfeBisectionAccepted Ψ β₁ β₂ N lam₀ ξ d) :
    ∃ n₀ : ℕ, ∃ b₀ : ℝ,
      ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀] (wolfeInitBracket lam₀)).upper = some b₀ ∧
      ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀] (wolfeInitBracket lam₀)).step =
        (1 / 2) * (((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀] (wolfeInitBracket lam₀)).lower + b₀) := by
  by_contra hnone_all
  have hunbdd : ∀ n : ℕ,
      ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)).upper = none ∧
      ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)).step = (2 : ℝ) ^ n * lam₀ := by
    intro n; induction n with
    | zero => simp [wolfeInitBracket_def]
    | succ n ih =>
      rcases ih with ⟨hup_n, hstep_n⟩
      set sn := (wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)
      have harm_false : ¬ (Ψ (ξ + sn.step • d) - Ψ ξ > sn.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫) := by
        intro harm; apply hnone_all; refine ⟨n + 1, sn.step, ?_⟩
        rw [Function.iterate_succ_apply', wolfeBisectionStep_def, ite_eq_left harm]
        exact ⟨rfl, rfl⟩
      have hcurv := (not_accepted_at_iterate hno n).resolve_left harm_false
      rw [Function.iterate_succ_apply', wolfeBisectionStep_def, ite_eq_right harm_false,
        ite_eq_left hcurv]
      change (match sn.upper with
          | none => (⟨sn.step, none, 2 * sn.step⟩ : WolfeBracket)
          | some b => ⟨sn.step, some b, (1 / 2) * (sn.step + b)⟩).upper = none ∧
        (match sn.upper with
          | none => (⟨sn.step, none, 2 * sn.step⟩ : WolfeBracket)
          | some b => ⟨sn.step, some b, (1 / 2) * (sn.step + b)⟩).step = (2 : ℝ) ^ (n + 1) * lam₀
      rw [hup_n]; exact ⟨rfl, by dsimp; rw [hstep_n]; ring⟩
  rcases hbdd with ⟨M, hM⟩
  have hdenom : 0 < lam₀ * β₁ * (-⟪euclidGrad Ψ ξ, d⟫) :=
    mul_pos (mul_pos hlam₀ hβ₁) (neg_pos.mpr hdesc)
  obtain ⟨n, hn⟩ := exists_nat_gt ((Ψ ξ - M) / (lam₀ * β₁ * (-⟪euclidGrad Ψ ξ, d⟫)))
  set sn := (wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n] (wolfeInitBracket lam₀)
  have hstep_n : sn.step = (2 : ℝ) ^ n * lam₀ := (hunbdd n).2
  have harm_le : Ψ (ξ + sn.step • d) - Ψ ξ ≤ sn.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ := by
    by_contra hgt; push Not at hgt
    have h1 : ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n + 1] (wolfeInitBracket lam₀)).upper =
        some sn.step := by
      rw [Function.iterate_succ_apply', wolfeBisectionStep_def, ite_eq_left hgt]
    rw [(hunbdd (n + 1)).1] at h1; simp at h1
  have hsn_nonneg : 0 ≤ sn.step := by rw [hstep_n]; positivity
  have hM_le : M ≤ Ψ (ξ + sn.step • d) := hM ⟨sn.step, hsn_nonneg, rfl⟩
  have h2pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hmul1 := (div_lt_iff₀ hdenom).mp hn
  have hmul2 := mul_lt_mul_of_pos_right h2pow hdenom
  have hrew : sn.step * β₁ * ⟪euclidGrad Ψ ξ, d⟫ =
      -((2 : ℝ) ^ n * (lam₀ * β₁ * (-⟪euclidGrad Ψ ξ, d⟫))) := by rw [hstep_n]; ring
  linarith
private lemma bisection_halving_iterate (hlam₀ : 0 < lam₀)
    (hno : ∀ N : ℕ, ¬ wolfeBisectionAccepted Ψ β₁ β₂ N lam₀ ξ d) {n₀ : ℕ} {b₀ : ℝ}
    (hup₀ : ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀] (wolfeInitBracket lam₀)).upper = some b₀)
    (hmid₀ : ((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀] (wolfeInitBracket lam₀)).step =
      (1 / 2) * (((wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀] (wolfeInitBracket lam₀)).lower + b₀))
    (k : ℕ) :
    let sk := fun m : ℕ ↦ (wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀ + m] (wolfeInitBracket lam₀)
    (sk k).upper = some ((sk k).upper.getD 0) ∧
      (sk k).step = (1 / 2) * ((sk k).lower + (sk k).upper.getD 0) ∧
      (∀ j ≤ k, (sk j).lower ≤ (sk k).lower ∧ (sk k).upper.getD 0 ≤ (sk j).upper.getD 0) ∧
      (sk k).upper.getD 0 - (sk k).lower = (1 / 2 : ℝ) ^ k * (b₀ - (sk 0).lower) := by
  set sk : ℕ → WolfeBracket :=
    fun m ↦ (wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀ + m] (wolfeInitBracket lam₀)
  induction k with
  | zero =>
    have hsk0 : sk 0 = (wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀] (wolfeInitBracket lam₀) := by
      simp [sk]
    have hbk0 : (sk 0).upper.getD 0 = b₀ := by rw [hsk0, hup₀]; rfl
    refine ⟨by rw [hbk0, hsk0, hup₀], by rw [hbk0, hsk0]; exact hmid₀, ?_, by rw [hbk0]; ring⟩
    intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hup_k, hmid_k, hmon_k, hwid_k⟩
    have hsk_succ : sk (k + 1) = wolfeBisectionStep Ψ β₁ β₂ ξ d (sk k) := by
      simp only [sk, Nat.add_succ, Function.iterate_succ_apply']
    have hord := ordered_iterate_wolfeBisectionStep Ψ β₁ β₂ (n₀ + k) hlam₀ ξ d
    have hsb : (sk k).step < (sk k).upper.getD 0 := hord.2.2 _ hup_k
    have hor := not_accepted_at_iterate hno (n₀ + k)
    have hstep : ∃ b' : ℝ, (sk (k + 1)).upper = some b' ∧
        (sk (k + 1)).step = (1 / 2) * ((sk (k + 1)).lower + b') ∧
        (sk k).lower ≤ (sk (k + 1)).lower ∧ b' ≤ (sk k).upper.getD 0 ∧
        b' - (sk (k + 1)).lower = (1 / 2) * ((sk k).upper.getD 0 - (sk k).lower) := by
      rw [hsk_succ, wolfeBisectionStep_def]
      by_cases harm : Ψ (ξ + (sk k).step • d) - Ψ ξ > (sk k).step * β₁ * ⟪euclidGrad Ψ ξ, d⟫
      · rw [ite_eq_left harm]
        exact ⟨(sk k).step, rfl, rfl, le_rfl, hsb.le, by dsimp; rw [hmid_k]; ring⟩
      · rw [ite_eq_right harm, ite_eq_left (hor.resolve_left harm), hup_k]
        exact ⟨(sk k).upper.getD 0, rfl, rfl, hord.2.1.le, le_rfl, by dsimp; rw [hmid_k]; ring⟩
    obtain ⟨b', hup', hmid', hlo', hhi', hwid'⟩ := hstep
    have hbk_succ : (sk (k + 1)).upper.getD 0 = b' := by rw [hup']; rfl
    refine ⟨by rw [hup']; rfl, by rw [hbk_succ]; exact hmid', ?_, ?_⟩
    · intro j hj
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact ⟨(hmon_k j hjk).1.trans hlo', (hbk_succ.symm ▸ hhi').trans (hmon_k j hjk).2⟩
      · exact ⟨le_rfl, le_rfl⟩
    · rw [hbk_succ, hwid', hwid_k]; ring
/-- **Sharp Guaranteed Finite-Step Acceptance Theorem along `[0, ∞)`** for the weak-Wolfe
bisection line search. -/
theorem exists_wolfeBisectionAccepted_of_bddBelow_Ici (hΨ : ContDiff ℝ 1 Ψ)
    (hbdd : BddBelow ((fun t : ℝ ↦ Ψ (ξ + t • d)) '' Set.Ici 0))
    (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ < 1) (hlam₀ : 0 < lam₀) :
    ∃ N₀ : ℕ, ∀ N_Wolfe ≥ N₀,
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d ∧
      0 < wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d ∧
      Optimization.SatisfiesWeakWolfe (fun t ↦ Ψ (ξ + t • d)) β₁ β₂
        (wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d) := by
  have hdiffΨ := hΨ.differentiable one_ne_zero
  suffices ∃ N₀ : ℕ, wolfeBisectionAccepted Ψ β₁ β₂ N₀ lam₀ ξ d by
    obtain ⟨N₀, hacc₀⟩ := this
    exact ⟨N₀, fun N_Wolfe hN ↦ ⟨hacc₀.mono hN, wolfeBisection_pos Ψ β₁ β₂ N_Wolfe hlam₀ ξ d,
      satisfiesWeakWolfe_wolfeBisection_of_accepted hdiffΨ hlam₀ (hacc₀.mono hN)⟩⟩
  by_contra hno_ex; push Not at hno_ex
  obtain ⟨n₀, b₀, hup₀, hmid₀⟩ :=
    exists_finite_upper_of_not_accepted hbdd hlam₀ hβ₁ hdesc hno_ex
  set sk : ℕ → WolfeBracket :=
    fun k ↦ (wolfeBisectionStep Ψ β₁ β₂ ξ d)^[n₀ + k] (wolfeInitBracket lam₀)
  let ak : ℕ → ℝ := fun k ↦ (sk k).lower
  let bk : ℕ → ℝ := fun k ↦ (sk k).upper.getD 0
  have hiter := bisection_halving_iterate hlam₀ hno_ex hup₀ hmid₀
  have hak_mono : Monotone ak := fun i j hij ↦ ((hiter j).2.2.1 i hij).1
  have hbk_anti : Antitone bk := fun i j hij ↦ ((hiter j).2.2.1 i hij).2
  have hak_lt_bk : ∀ k : ℕ, ak k < bk k := fun k ↦ by
    have hord := ordered_iterate_wolfeBisectionStep Ψ β₁ β₂ (n₀ + k) hlam₀ ξ d
    exact hord.2.1.trans (hord.2.2 (bk k) (hiter k).1)
  let αstar : ℝ := ⨆ k, ak k
  have htend_a : Tendsto ak atTop (𝓝 αstar) :=
    tendsto_atTop_ciSup hak_mono
      ⟨bk 0, by rintro _ ⟨k, rfl⟩; exact (hak_lt_bk k).le.trans (hbk_anti (Nat.zero_le k))⟩
  have htend_diff : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (b₀ - ak 0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (b₀ - ak 0)
  have htend_b : Tendsto bk atTop (𝓝 αstar) := by
    have hsum := htend_a.add htend_diff; rw [add_zero] at hsum
    exact hsum.congr fun k ↦ by linarith [(hiter k).2.2.2]
  let φ : ℝ → ℝ := fun t ↦ Ψ (ξ + t • d)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪euclidGrad Ψ (ξ + t • d), d⟫ t :=
    fun t ↦ hasDerivAt_line (hdiffΨ (ξ + t • d))
  have hmvt : ∀ k : ℕ, ∃ c ∈ Set.Ioo (ak k) (bk k),
      β₁ * ⟪euclidGrad Ψ ξ, d⟫ ≤ ⟪euclidGrad Ψ (ξ + c • d), d⟫ := fun k ↦ by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ (hak_lt_bk k)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt)
    rw [(hφ_deriv c).deriv] at hc_eq
    have hend := wolfeEndpointInv_iterate (lam₀ := lam₀) β₁ hβ₂ hdesc (n₀ + k)
    have hlo_arm : φ (ak k) - Ψ ξ ≤ ak k * β₁ * ⟪euclidGrad Ψ ξ, d⟫ := hend.1
    have hhi_arm : φ (bk k) - Ψ ξ > bk k * β₁ * ⟪euclidGrad Ψ ξ, d⟫ := hend.2.2 (bk k) (hiter k).1
    have hdiv : β₁ * ⟪euclidGrad Ψ ξ, d⟫ < (φ (bk k) - φ (ak k)) / (bk k - ak k) :=
      (lt_div_iff₀ (sub_pos.mpr (hak_lt_bk k))).mpr (by linarith)
    rw [← hc_eq] at hdiv; exact ⟨c, hc_mem, hdiv.le⟩
  classical
  let ck : ℕ → ℝ := fun k ↦ Classical.choose (hmvt k)
  have hck_spec := fun k ↦ Classical.choose_spec (hmvt k)
  have htend_c : Tendsto ck atTop (𝓝 αstar) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htend_a htend_b
      (fun k ↦ (hck_spec k).1.1.le) (fun k ↦ (hck_spec k).1.2.le)
  have hcont_slope : Continuous (fun t : ℝ ↦ ⟪euclidGrad Ψ (ξ + t • d), d⟫) := by
    have hray : Continuous (fun t : ℝ ↦ ξ + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hf : Continuous (fun t : ℝ ↦ fderiv ℝ Ψ (ξ + t • d) d) :=
      (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp
        ((hΨ.continuous_fderiv one_ne_zero).comp hray)
    exact hf.congr fun t ↦ (inner_euclidGrad_left Ψ (ξ + t • d) d).symm
  have hlim_ge : β₁ * ⟪euclidGrad Ψ ξ, d⟫ ≤ ⟪euclidGrad Ψ (ξ + αstar • d), d⟫ :=
    ge_of_tendsto' (hcont_slope.continuousAt.tendsto.comp htend_c) fun k ↦ (hck_spec k).2
  have hlim_le : ⟪euclidGrad Ψ (ξ + αstar • d), d⟫ ≤ β₂ * ⟪euclidGrad Ψ ξ, d⟫ :=
    le_of_tendsto' (hcont_slope.continuousAt.tendsto.comp htend_a) fun k ↦
      (wolfeEndpointInv_iterate (lam₀ := lam₀) β₁ hβ₂ hdesc (n₀ + k)).2.1.le
  linarith [mul_lt_mul_of_neg_right hβ₁₂ hdesc]
/-- **Guaranteed Finite-Step Acceptance Theorem for the weak-Wolfe bisection line search** under
`BddBelow (Set.range (fun t : ℝ ↦ Ψ (ξ + t • d)))`. -/
theorem exists_wolfeBisectionAccepted_of_bddBelow_line (hΨ : ContDiff ℝ 1 Ψ)
    (hbdd : BddBelow (Set.range (fun t : ℝ ↦ Ψ (ξ + t • d)))) (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ < 1) (hlam₀ : 0 < lam₀) :
    ∃ N₀ : ℕ, ∀ N_Wolfe ≥ N₀,
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d ∧
      0 < wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d ∧
      Optimization.SatisfiesWeakWolfe (fun t ↦ Ψ (ξ + t • d)) β₁ β₂
        (wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :=
  exists_wolfeBisectionAccepted_of_bddBelow_Ici hΨ
    (hbdd.mono (Set.image_subset_range _ _)) hdesc hβ₁ hβ₁₂ hβ₂ hlam₀
/-- **Guaranteed Finite-Step Acceptance Corollary for the weak-Wolfe bisection line search** under
global lower boundedness `BddBelow (Set.range Ψ)`. -/
theorem exists_wolfeBisectionAccepted_of_bddBelow (hΨ : ContDiff ℝ 1 Ψ)
    (hbdd : BddBelow (Set.range Ψ)) (hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ < 1) (hlam₀ : 0 < lam₀) :
    ∃ N₀ : ℕ, ∀ N_Wolfe ≥ N₀,
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d ∧
      0 < wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d ∧
      Optimization.SatisfiesWeakWolfe (fun t ↦ Ψ (ξ + t • d)) β₁ β₂
        (wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d) :=
  exists_wolfeBisectionAccepted_of_bddBelow_line hΨ
    (hbdd.mono (by rintro _ ⟨t, rfl⟩; exact ⟨ξ + t • d, rfl⟩)) hdesc hβ₁ hβ₁₂ hβ₂ hlam₀

end FiniteTermination

end WolfeBisection

/-! ### 3. Algorithm 1: Normalized Gradient Descent -/

section GradientDescent

variable {Nξ : ℕ}

/-- Normalized steepest-descent direction `d = -∇Ψ(ξ) / ‖∇Ψ(ξ)‖` of normalized gradient descent.
-/
noncomputable def gdSearchDir (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) : EuclideanSpace ℝ (Fin Nξ) :=
  -(‖euclidGrad Ψ ξ‖⁻¹ • euclidGrad Ψ ξ)
/-- Definitional unfolding of `gdSearchDir`. -/
theorem gdSearchDir_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    gdSearchDir Ψ ξ = -(‖euclidGrad Ψ ξ‖⁻¹ • euclidGrad Ψ ξ) := rfl
/-- Normalization identity `gdSearchDir Ψ ξ = ‖-∇Ψ(ξ)‖⁻¹ • (-∇Ψ(ξ))`. -/
theorem gdSearchDir_eq_norm_neg_inv_smul (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    gdSearchDir Ψ ξ = ‖-euclidGrad Ψ ξ‖⁻¹ • (-euclidGrad Ψ ξ) := by
  rw [gdSearchDir_def, norm_neg, smul_neg]
@[simp, grind =]
theorem gdSearchDir_apply (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) (i : Fin Nξ) :
    gdSearchDir Ψ ξ i = -(‖euclidGrad Ψ ξ‖⁻¹ * euclidGrad Ψ ξ i) := by simp [gdSearchDir_def]
@[simp, grind =]
theorem inner_euclidGrad_gdSearchDir (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    ⟪euclidGrad Ψ ξ, gdSearchDir Ψ ξ⟫ = -‖euclidGrad Ψ ξ‖ := by
  rw [gdSearchDir_def, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hg : ‖euclidGrad Ψ ξ‖ = 0 <;> [simp [hg]; field_simp [hg]]
/-- Single outer step `ξ_{i+1} = ξ_i + lamBar • d` of normalized gradient descent. -/
noncomputable def gradientDescentStep (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) : EuclideanSpace ℝ (Fin Nξ) :=
  let d := gdSearchDir Ψ ξ
  ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d • d
/-- Definitional unfolding of `gradientDescentStep`. -/
theorem gradientDescentStep_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    gradientDescentStep Ψ β₁ β₂ N_Wolfe lam₀ ξ =
      ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ (gdSearchDir Ψ ξ) • gdSearchDir Ψ ξ := rfl
/-- **Normalized gradient descent**: `N_GD`-bounded gradient descent loop. -/
noncomputable def gradientDescentRun (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ε β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin Nξ) → EuclideanSpace ℝ (Fin Nξ)
  | 0, ξ => ξ
  | n + 1, ξ => by
    classical
    exact if ‖euclidGrad Ψ ξ‖ > ε then
      gradientDescentRun Ψ ε β₁ β₂ N_Wolfe lam₀ n (gradientDescentStep Ψ β₁ β₂ N_Wolfe lam₀ ξ)
    else ξ
@[simp, grind =]
theorem gradientDescentRun_zero (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ε β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    gradientDescentRun Ψ ε β₁ β₂ N_Wolfe lam₀ 0 ξ = ξ := rfl
theorem gradientDescentRun_succ (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ε β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    gradientDescentRun Ψ ε β₁ β₂ N_Wolfe lam₀ (n + 1) ξ = by
      classical
      exact if ‖euclidGrad Ψ ξ‖ > ε then
        gradientDescentRun Ψ ε β₁ β₂ N_Wolfe lam₀ n (gradientDescentStep Ψ β₁ β₂ N_Wolfe lam₀ ξ)
      else ξ := rfl

section Properties

variable {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ} {ε β₁ β₂ : ℝ} {N_Wolfe : ℕ} {lam₀ : ℝ}
  {ξ ξ₀ : EuclideanSpace ℝ (Fin Nξ)}
/-- Non-vanishing of `euclidGrad Ψ ξ` when `‖∇Ψ(ξ)‖ > ε > 0`. -/
theorem euclidGrad_ne_zero_of_gt (hε : 0 < ε) (hgt : ε < ‖euclidGrad Ψ ξ‖) :
    euclidGrad Ψ ξ ≠ 0 := norm_pos_iff.mp (hε.trans hgt)
/-- Unit norm `‖gdSearchDir Ψ ξ‖ = 1` whenever `euclidGrad Ψ ξ ≠ 0`. -/
theorem norm_gdSearchDir (hg : euclidGrad Ψ ξ ≠ 0) : ‖gdSearchDir Ψ ξ‖ = 1 := by
  have hpos : 0 < ‖euclidGrad Ψ ξ‖ := norm_pos_iff.mpr hg
  rw [gdSearchDir_def, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']
/-- Unit norm `‖gdSearchDir Ψ ξ‖ = 1` when `‖∇Ψ(ξ)‖ > ε > 0`. -/
theorem norm_gdSearchDir_of_gt (hε : 0 < ε) (hgt : ε < ‖euclidGrad Ψ ξ‖) :
    ‖gdSearchDir Ψ ξ‖ = 1 := norm_gdSearchDir (euclidGrad_ne_zero_of_gt hε hgt)
/-- Quantitative descent bound `⟪∇Ψ(ξ), gdSearchDir Ψ ξ⟫_ℝ < -ε` when `‖∇Ψ(ξ)‖ > ε`. -/
theorem inner_euclidGrad_gdSearchDir_lt_neg (hgt : ε < ‖euclidGrad Ψ ξ‖) :
    ⟪euclidGrad Ψ ξ, gdSearchDir Ψ ξ⟫ < -ε := by rw [inner_euclidGrad_gdSearchDir]; linarith
/-- Strict descent `⟪∇Ψ(ξ), gdSearchDir Ψ ξ⟫_ℝ < 0` when `‖∇Ψ(ξ)‖ > ε > 0`. -/
theorem inner_euclidGrad_gdSearchDir_neg (hε : 0 < ε) (hgt : ε < ‖euclidGrad Ψ ξ‖) :
    ⟪euclidGrad Ψ ξ, gdSearchDir Ψ ξ⟫ < 0 :=
  (inner_euclidGrad_gdSearchDir_lt_neg hgt).trans (neg_lt_zero.mpr hε)
/-- Quantitative Armijo decrease of `gradientDescentStep` upon Wolfe acceptance. -/
theorem gradientDescentStep_sufficient_decrease_of_accepted
    (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ (gdSearchDir Ψ ξ)) :
    Ψ (gradientDescentStep Ψ β₁ β₂ N_Wolfe lam₀ ξ) ≤
      Ψ ξ - wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ (gdSearchDir Ψ ξ) * β₁ * ‖euclidGrad Ψ ξ‖ := by
  have hsuff : Ψ (ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ (gdSearchDir Ψ ξ) • gdSearchDir Ψ ξ) ≤
      Ψ ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ (gdSearchDir Ψ ξ) * β₁ *
        ⟪euclidGrad Ψ ξ, gdSearchDir Ψ ξ⟫ :=
    wolfeBisection_sufficient_decrease_of_accepted hacc
  rw [inner_euclidGrad_gdSearchDir] at hsuff; rw [gradientDescentStep_def]; linarith
/-- Strict decrease of `gradientDescentStep` when `‖∇Ψ(ξ)‖ > ε > 0` and Wolfe accepts. -/
theorem gradientDescentStep_lt_of_accepted (hε : 0 < ε) (hgt : ε < ‖euclidGrad Ψ ξ‖)
    (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁)
    (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ (gdSearchDir Ψ ξ)) :
    Ψ (gradientDescentStep Ψ β₁ β₂ N_Wolfe lam₀ ξ) < Ψ ξ :=
  wolfeBisection_strict_decrease_of_accepted hlam₀ hβ₁
    (inner_euclidGrad_gdSearchDir_neg hε hgt) hacc
/-- Guaranteed finite-budget Wolfe acceptance and strict decrease of `gradientDescentStep`. -/
theorem exists_wolfe_gradientDescentStep_lt (hΨ : ContDiff ℝ 1 Ψ) (hbdd : BddBelow (Set.range Ψ))
    (hε : 0 < ε) (hgt : ε < ‖euclidGrad Ψ ξ‖)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ < 1) (hlam₀ : 0 < lam₀) :
    ∃ N₀ : ℕ, ∀ N_Wolfe ≥ N₀,
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ (gdSearchDir Ψ ξ) ∧
      Ψ (gradientDescentStep Ψ β₁ β₂ N_Wolfe lam₀ ξ) < Ψ ξ := by
  obtain ⟨N₀, hN₀⟩ := exists_wolfeBisectionAccepted_of_bddBelow hΨ hbdd
    (inner_euclidGrad_gdSearchDir_neg hε hgt) hβ₁ hβ₁₂ hβ₂ hlam₀
  exact ⟨N₀, fun N_Wolfe hN ↦ ⟨(hN₀ N_Wolfe hN).1,
    gradientDescentStep_lt_of_accepted hε hgt hlam₀ hβ₁ (hN₀ N_Wolfe hN).1⟩⟩
/-- Monotone non-increase across `gradientDescentRun` when active steps are Wolfe-accepted. -/
theorem gradientDescentRun_le_of_accepted (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁)
    (hacc : ∀ x, ε < ‖euclidGrad Ψ x‖ →
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ x (gdSearchDir Ψ x))
    (N_GD : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin Nξ)) :
    Ψ (gradientDescentRun Ψ ε β₁ β₂ N_Wolfe lam₀ N_GD ξ₀) ≤ Ψ ξ₀ := by
  induction N_GD generalizing ξ₀ with
  | zero => exact le_rfl
  | succ n ih =>
    classical
    rw [gradientDescentRun_succ]; split_ifs with hgt
    · exact (ih _).trans (gradientDescentStep_lt_of_accepted hε hgt hlam₀ hβ₁ (hacc ξ₀ hgt)).le
    · exact le_rfl
/-- Strict decrease across `gradientDescentRun` from any active initial point `‖∇Ψ(ξ₀)‖ > ε >
0`. -/
theorem gradientDescentRun_lt_of_accepted {n : ℕ} (hε : 0 < ε) (hgt₀ : ε < ‖euclidGrad Ψ ξ₀‖)
    (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁)
    (hacc : ∀ x, ε < ‖euclidGrad Ψ x‖ →
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ x (gdSearchDir Ψ x)) :
    Ψ (gradientDescentRun Ψ ε β₁ β₂ N_Wolfe lam₀ (n + 1) ξ₀) < Ψ ξ₀ := by
  classical
  rw [gradientDescentRun_succ, ite_eq_left hgt₀]
  exact (gradientDescentRun_le_of_accepted hε hlam₀ hβ₁ hacc n _).trans_lt
    (gradientDescentStep_lt_of_accepted hε hgt₀ hlam₀ hβ₁ (hacc ξ₀ hgt₀))

end Properties

end GradientDescent

/-! ### 4. Algorithm 2: Eigenvalue-Modified Newton's Method -/

section ModifiedNewton

variable {Nξ : ℕ}

/-- Eigenvalue-modified Hessian `H` of the eigenvalue-modified Newton method: returns `H_Ψ` if
`(H_Ψ - δ • 1).PosSemidef`, and `H_Ψ + (δ - hSymm.minEigenvalue) • 1` otherwise. -/
noncomputable def newtonModifiedHessian (HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (hSymm : HΨ.IsSymm) (δ : ℝ) : Matrix (Fin Nξ) (Fin Nξ) ℝ := by
  classical
  exact if (HΨ - δ • 1).PosSemidef then HΨ else HΨ + (δ - hSymm.minEigenvalue) • 1
/-- Definitional unfolding of `newtonModifiedHessian`. -/
theorem newtonModifiedHessian_def (HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (hSymm : HΨ.IsSymm) (δ : ℝ) :
    newtonModifiedHessian HΨ hSymm δ = by
      classical
      exact if (HΨ - δ • 1).PosSemidef then HΨ else HΨ + (δ - hSymm.minEigenvalue) • 1 := rfl
@[simp, grind =]
theorem newtonModifiedHessian_of_posSemidef {HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ}
    (hSymm : HΨ.IsSymm) {δ : ℝ} (h : (HΨ - δ • 1).PosSemidef) :
    newtonModifiedHessian HΨ hSymm δ = HΨ := by rw [newtonModifiedHessian_def, ite_eq_left h]
@[simp, grind =]
theorem newtonModifiedHessian_of_not_posSemidef {HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ}
    (hSymm : HΨ.IsSymm) {δ : ℝ} (h : ¬ (HΨ - δ • 1).PosSemidef) :
    newtonModifiedHessian HΨ hSymm δ = HΨ + (δ - hSymm.minEigenvalue) • 1 := by
  rw [newtonModifiedHessian_def, ite_eq_right h]
private lemma isSymm_sub_smul_one {HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ} (hSymm : HΨ.IsSymm) (s : ℝ) :
    (HΨ - s • 1).IsSymm := by
  rw [Matrix.IsSymm, transpose_sub, transpose_smul, transpose_one, hSymm.eq]
/-- Spectral characterization `(HΨ - δ • 1).PosSemidef ↔ δ ≤ hSymm.minEigenvalue`
when `[NeZero Nξ]`. -/
theorem posSemidef_sub_smul_one_iff_le_minEigenvalue [NeZero Nξ]
    {HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ} (hSymm : HΨ.IsSymm) (δ : ℝ) :
    (HΨ - δ • 1).PosSemidef ↔ δ ≤ hSymm.minEigenvalue := by
  refine ⟨fun hpsd ↦ hSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_, fun hle ↦ ?_⟩
  · have hc : 0 ≤ dotProduct c ((HΨ - δ • 1) *ᵥ c) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg c
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hc
    linarith
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_sub_smul_one hSymm δ)) fun c ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have hcc : 0 ≤ dotProduct c c := by
      simpa only [dotProduct, sq] using
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (c i)
    linarith [mul_le_mul_of_nonneg_right hle hcc, hSymm.minEigenvalue_mul_dotProduct_le c]
/-- `newtonModifiedHessian HΨ hSymm δ` is always symmetric. -/
theorem isSymm_newtonModifiedHessian (HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (hSymm : HΨ.IsSymm) (δ : ℝ) : (newtonModifiedHessian HΨ hSymm δ).IsSymm := by
  classical
  rw [newtonModifiedHessian_def]; split_ifs
  · exact hSymm
  · rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_one, hSymm.eq]
/-- **Loewner lower bound `H ≥ δ I`**: `(newtonModifiedHessian HΨ hSymm δ - δ • 1).PosSemidef`. -/
theorem posSemidef_newtonModifiedHessian_sub_smul_one (HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (hSymm : HΨ.IsSymm) (δ : ℝ) :
    (newtonModifiedHessian HΨ hSymm δ - δ • 1).PosSemidef := by
  classical
  by_cases h : (HΨ - δ • 1).PosSemidef
  · rwa [newtonModifiedHessian_of_posSemidef hSymm h]
  · rw [newtonModifiedHessian_of_not_posSemidef hSymm h]
    have heq : HΨ + (δ - hSymm.minEigenvalue) • (1 : Matrix (Fin Nξ) (Fin Nξ) ℝ) - δ • 1 =
        HΨ - hSymm.minEigenvalue • 1 := by ext i j; simp [sub_mul]; ring
    rw [heq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_sub_smul_one hSymm hSymm.minEigenvalue)) fun c ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    linarith [hSymm.minEigenvalue_mul_dotProduct_le c]
/-- Exact minimum-eigenvalue formula `λ_min(H) = max δ (λ_min(H_Ψ))` (`[NeZero Nξ]`). -/
theorem minEigenvalue_newtonModifiedHessian [NeZero Nξ] (HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (hSymm : HΨ.IsSymm) (δ : ℝ) :
    (isSymm_newtonModifiedHessian HΨ hSymm δ).minEigenvalue = max δ hSymm.minEigenvalue := by
  classical
  by_cases h : (HΨ - δ • 1).PosSemidef
  · rw [max_eq_right ((posSemidef_sub_smul_one_iff_le_minEigenvalue hSymm δ).mp h)]
    congr 1; exact newtonModifiedHessian_of_posSemidef hSymm h
  · have hlt := lt_of_not_ge ((posSemidef_sub_smul_one_iff_le_minEigenvalue hSymm δ).mpr.mt h)
    rw [max_eq_left hlt.le]
    refine le_antisymm ?_ ((posSemidef_sub_smul_one_iff_le_minEigenvalue
      (isSymm_newtonModifiedHessian HΨ hSymm δ) δ).mp
      (posSemidef_newtonModifiedHessian_sub_smul_one HΨ hSymm δ))
    obtain ⟨v, hv1, heig⟩ := hSymm.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have heig' : newtonModifiedHessian HΨ hSymm δ *ᵥ v = δ • v := by
      rw [newtonModifiedHessian_of_not_posSemidef hSymm h, add_mulVec, smul_mulVec, one_mulVec,
        heig, ← add_smul]; congr 1; ring
    exact ((isSymm_newtonModifiedHessian HΨ hSymm δ).eigenvalue_mem_Icc_of_mulVec_eq_smul
      hv_ne heig').1
/-- **Strict positive definiteness of `newtonModifiedHessian`**. -/
theorem posDef_newtonModifiedHessian (HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (hSymm : HΨ.IsSymm) {δ : ℝ} (hδ : 0 < δ) :
    (newtonModifiedHessian HΨ hSymm δ).PosDef := by
  set H := newtonModifiedHessian HΨ hSymm δ
  have hpsd := posSemidef_newtonModifiedHessian_sub_smul_one HΨ hSymm δ
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_newtonModifiedHessian HΨ hSymm δ)) fun c hc ↦ ?_
  rw [star_trivial]
  have hc_pos : 0 < dotProduct c c := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := c)).mpr hc
  have hsub : 0 ≤ dotProduct c ((H - δ • 1) *ᵥ c) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg c
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub
  exact lt_of_lt_of_le (mul_pos hδ hc_pos) (by linarith)
/-- Nonsingularity (`IsUnit`) of `newtonModifiedHessian HΨ hSymm δ` for `0 < δ`. -/
theorem isUnit_newtonModifiedHessian (HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (hSymm : HΨ.IsSymm) {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (newtonModifiedHessian HΨ hSymm δ) := (posDef_newtonModifiedHessian HΨ hSymm hδ).isUnit
/-- Unnormalized Newton vector `d̃ = -H⁻¹ ∇Ψ(ξ)` of the eigenvalue-modified Newton method. -/
noncomputable def newtonRawDir (H : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (g : EuclideanSpace ℝ (Fin Nξ)) : EuclideanSpace ℝ (Fin Nξ) := -(H⁻¹.toEuclideanLin g)
/-- Definitional unfolding of `newtonRawDir`. -/
theorem newtonRawDir_def (H : Matrix (Fin Nξ) (Fin Nξ) ℝ) (g : EuclideanSpace ℝ (Fin Nξ)) :
    newtonRawDir H g = -(H⁻¹.toEuclideanLin g) := rfl
@[simp, grind =]
theorem newtonRawDir_zero (H : Matrix (Fin Nξ) (Fin Nξ) ℝ) : newtonRawDir H 0 = 0 := by
  simp [newtonRawDir_def]
/-- Normalized Newton search direction `d = d̃ / ‖d̃‖` of the eigenvalue-modified Newton method.
-/
noncomputable def newtonSearchDir (H : Matrix (Fin Nξ) (Fin Nξ) ℝ)
    (g : EuclideanSpace ℝ (Fin Nξ)) : EuclideanSpace ℝ (Fin Nξ) :=
  ‖newtonRawDir H g‖⁻¹ • newtonRawDir H g
/-- Definitional unfolding of `newtonSearchDir`. -/
theorem newtonSearchDir_def (H : Matrix (Fin Nξ) (Fin Nξ) ℝ) (g : EuclideanSpace ℝ (Fin Nξ)) :
    newtonSearchDir H g = ‖newtonRawDir H g‖⁻¹ • newtonRawDir H g := rfl
@[simp, grind =]
theorem newtonSearchDir_zero (H : Matrix (Fin Nξ) (Fin Nξ) ℝ) : newtonSearchDir H 0 = 0 := by
  simp [newtonSearchDir_def]

section SearchDirection

variable {H : Matrix (Fin Nξ) (Fin Nξ) ℝ} {g : EuclideanSpace ℝ (Fin Nξ)}

/-- Linear-system identity `H d̃ = -g` whenever `IsUnit H`. -/
theorem toEuclideanLin_newtonRawDir (hH : IsUnit H) (g : EuclideanSpace ℝ (Fin Nξ)) :
    H.toEuclideanLin (newtonRawDir H g) = -g := by
  rw [newtonRawDir_def, map_neg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hH), Matrix.toLpLin_one, LinearMap.id_apply]
/-- Non-vanishing of `newtonRawDir H g` whenever `H.PosDef` and `g ≠ 0`. -/
theorem newtonRawDir_ne_zero_of_posDef (hH : H.PosDef) (hg : g ≠ 0) : newtonRawDir H g ≠ 0 :=
  fun h0 ↦ hg (by have h := toEuclideanLin_newtonRawDir hH.isUnit g; simpa [h0, eq_comm] using h)
/-- Strict positivity `0 < ‖newtonRawDir H g‖` whenever `H.PosDef` and `g ≠ 0`. -/
theorem norm_newtonRawDir_pos_of_posDef (hH : H.PosDef) (hg : g ≠ 0) : 0 < ‖newtonRawDir H g‖ :=
  norm_pos_iff.mpr (newtonRawDir_ne_zero_of_posDef hH hg)
/-- Unit norm `‖newtonSearchDir H g‖ = 1` whenever `H.PosDef` and `g ≠ 0`. -/
theorem norm_newtonSearchDir_of_posDef (hH : H.PosDef) (hg : g ≠ 0) :
    ‖newtonSearchDir H g‖ = 1 := by
  have hpos := norm_newtonRawDir_pos_of_posDef hH hg
  rw [newtonSearchDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']
/-- Strict negative inner product `⟪g, newtonRawDir H g⟫_ℝ < 0` whenever `H.PosDef` and `g ≠ 0`.
-/
theorem inner_newtonRawDir_neg_of_posDef (hH : H.PosDef) (hg : g ≠ 0) :
    ⟪g, newtonRawDir H g⟫ < 0 := by
  set v := newtonRawDir H g
  have hv_ofLp : v.ofLp ≠ 0 := fun h0 ↦
    newtonRawDir_ne_zero_of_posDef hH hg (WithLp.ofLp_injective 2 h0)
  have hg_eq : g = -(H.toEuclideanLin v) := by rw [toEuclideanLin_newtonRawDir hH.isUnit g, neg_neg]
  rw [hg_eq, inner_neg_left, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, WithLp.ofLp_toLp, neg_lt_zero]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv_ofLp
/-- Strict descent `⟪g, newtonSearchDir H g⟫_ℝ < 0` whenever `H.PosDef` and `g ≠ 0`. -/
theorem inner_newtonSearchDir_neg_of_posDef (hH : H.PosDef) (hg : g ≠ 0) :
    ⟪g, newtonSearchDir H g⟫ < 0 := by
  rw [newtonSearchDir_def, real_inner_smul_right]
  exact mul_neg_of_pos_of_neg
    (inv_pos.mpr (norm_newtonRawDir_pos_of_posDef hH hg))
    (inner_newtonRawDir_neg_of_posDef hH hg)

end SearchDirection

/-- **Modified-Newton Positiveness and Descent Theorem**. -/
theorem newtonModifiedHessian_posDef_and_descent [NeZero Nξ]
    {HΨ : Matrix (Fin Nξ) (Fin Nξ) ℝ} (hSymm : HΨ.IsSymm)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin Nξ)} (hgt : ε < ‖g‖) :
    let H := newtonModifiedHessian HΨ hSymm δ
    (H - δ • 1).PosSemidef ∧
      δ ≤ (isSymm_newtonModifiedHessian HΨ hSymm δ).minEigenvalue ∧
      H.PosDef ∧ IsUnit H ∧
      0 < ‖newtonRawDir H g‖ ∧
      ‖newtonSearchDir H g‖ = 1 ∧
      ⟪g, newtonSearchDir H g⟫ < 0 := by
  intro H
  have hH := posDef_newtonModifiedHessian HΨ hSymm hδ
  have hg : g ≠ 0 := norm_pos_iff.mp (hε.trans hgt)
  refine ⟨posSemidef_newtonModifiedHessian_sub_smul_one HΨ hSymm δ, ?_, hH, hH.isUnit,
    norm_newtonRawDir_pos_of_posDef hH hg, norm_newtonSearchDir_of_posDef hH hg,
    inner_newtonSearchDir_neg_of_posDef hH hg⟩
  rw [minEigenvalue_newtonModifiedHessian]; exact le_max_left _ _
/-- Proof-binder-free modified Hessian `H(ξ)` used inside `newtonMethodRun`. -/
noncomputable def newtonStepHessian (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) : Matrix (Fin Nξ) (Fin Nξ) ℝ :=
  newtonModifiedHessian (symmEuclidHessian Ψ ξ) (isSymm_symmEuclidHessian Ψ ξ) δ
/-- Definitional unfolding of `newtonStepHessian`. -/
theorem newtonStepHessian_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    newtonStepHessian Ψ δ ξ =
      newtonModifiedHessian (symmEuclidHessian Ψ ξ) (isSymm_symmEuclidHessian Ψ ξ) δ := rfl

/-- Coincidence with `newtonModifiedHessian (euclidHessian Ψ ξ) ...` at `C²` points. -/
theorem newtonStepHessian_eq_of_contDiffAt {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin Nξ)} (hΨ : ContDiffAt ℝ 2 Ψ ξ) (δ : ℝ) :
    newtonStepHessian Ψ δ ξ =
      newtonModifiedHessian (euclidHessian Ψ ξ) (isSymm_euclidHessian hΨ) δ := by
  rw [newtonStepHessian_def]; congr 1; exact symmEuclidHessian_eq_euclidHessian hΨ

/-- Single outer step `ξ_{i+1} = ξ_i + lamBar • d` of the eigenvalue-modified Newton method. -/
noncomputable def newtonMethodStep (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (δ β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin Nξ)) : EuclideanSpace ℝ (Fin Nξ) :=
  let d := newtonSearchDir (newtonStepHessian Ψ δ ξ) (euclidGrad Ψ ξ)
  ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d • d
/-- Definitional unfolding of `newtonMethodStep`. -/
theorem newtonMethodStep_def (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (δ β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    newtonMethodStep Ψ δ β₁ β₂ N_Wolfe lam₀ ξ =
      let d := newtonSearchDir (newtonStepHessian Ψ δ ξ) (euclidGrad Ψ ξ)
      ξ + wolfeBisection Ψ β₁ β₂ N_Wolfe lam₀ ξ d • d := rfl

/-- **Eigenvalue-modified Newton method**: `N_Newton`-bounded eigenvalue-modified Newton loop. -/
noncomputable def newtonMethodRun (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ε δ β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin Nξ) → EuclideanSpace ℝ (Fin Nξ)
  | 0, ξ => ξ
  | n + 1, ξ => by
    classical
    exact if ‖euclidGrad Ψ ξ‖ > ε then
      newtonMethodRun Ψ ε δ β₁ β₂ N_Wolfe lam₀ n (newtonMethodStep Ψ δ β₁ β₂ N_Wolfe lam₀ ξ)
    else ξ
@[simp, grind =]
theorem newtonMethodRun_zero (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ε δ β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    newtonMethodRun Ψ ε δ β₁ β₂ N_Wolfe lam₀ 0 ξ = ξ := rfl

theorem newtonMethodRun_succ (Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ)
    (ε δ β₁ β₂ : ℝ) (N_Wolfe : ℕ) (lam₀ : ℝ) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin Nξ)) :
    newtonMethodRun Ψ ε δ β₁ β₂ N_Wolfe lam₀ (n + 1) ξ = by
      classical
      exact if ‖euclidGrad Ψ ξ‖ > ε then
        newtonMethodRun Ψ ε δ β₁ β₂ N_Wolfe lam₀ n (newtonMethodStep Ψ δ β₁ β₂ N_Wolfe lam₀ ξ)
      else ξ := rfl

section RunProperties

variable {Ψ : EuclideanSpace ℝ (Fin Nξ) → ℝ} {ε δ β₁ β₂ : ℝ} {N_Wolfe : ℕ} {lam₀ : ℝ}
  {ξ ξ₀ : EuclideanSpace ℝ (Fin Nξ)}

/-- Strict target decrease of `newtonMethodStep` when `0 < δ`, `‖∇Ψ(ξ)‖ > ε > 0`, and Wolfe
accepts. -/
theorem newtonMethodStep_lt_of_accepted (hδ : 0 < δ) (hε : 0 < ε) (hgt : ε < ‖euclidGrad Ψ ξ‖)
    (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁)
    (hacc : wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ
      (newtonSearchDir (newtonStepHessian Ψ δ ξ) (euclidGrad Ψ ξ))) :
    Ψ (newtonMethodStep Ψ δ β₁ β₂ N_Wolfe lam₀ ξ) < Ψ ξ :=
  wolfeBisection_strict_decrease_of_accepted hlam₀ hβ₁
    (inner_newtonSearchDir_neg_of_posDef
      (posDef_newtonModifiedHessian (symmEuclidHessian Ψ ξ) (isSymm_symmEuclidHessian Ψ ξ) hδ)
      (euclidGrad_ne_zero_of_gt hε hgt)) hacc

/-- Guaranteed finite-budget Wolfe acceptance and strict decrease of `newtonMethodStep` on any
bounded-below `C²` target when `‖∇Ψ(ξ)‖ > ε > 0`. -/
theorem exists_wolfe_newtonMethodStep_lt (hΨ : ContDiff ℝ 2 Ψ) (hbdd : BddBelow (Set.range Ψ))
    (hδ : 0 < δ) (hε : 0 < ε) (hgt : ε < ‖euclidGrad Ψ ξ‖)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ < 1) (hlam₀ : 0 < lam₀) :
    let d := newtonSearchDir
      (newtonModifiedHessian (euclidHessian Ψ ξ) (isSymm_euclidHessian hΨ.contDiffAt) δ)
      (euclidGrad Ψ ξ)
    ∃ N₀ : ℕ, ∀ N_Wolfe ≥ N₀,
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ ξ d ∧
      Ψ (newtonMethodStep Ψ δ β₁ β₂ N_Wolfe lam₀ ξ) < Ψ ξ := by
  intro d
  have hd_eq : newtonSearchDir (newtonStepHessian Ψ δ ξ) (euclidGrad Ψ ξ) = d := by
    rw [newtonStepHessian_eq_of_contDiffAt hΨ.contDiffAt δ]
  have hdesc : ⟪euclidGrad Ψ ξ, d⟫ < 0 := by
    rw [← hd_eq]
    exact inner_newtonSearchDir_neg_of_posDef
      (posDef_newtonModifiedHessian (symmEuclidHessian Ψ ξ) (isSymm_symmEuclidHessian Ψ ξ) hδ)
      (euclidGrad_ne_zero_of_gt hε hgt)
  obtain ⟨N₀, hN₀⟩ := exists_wolfeBisectionAccepted_of_bddBelow (hΨ.of_le one_le_two) hbdd
    hdesc hβ₁ hβ₁₂ hβ₂ hlam₀
  refine ⟨N₀, fun N_Wolfe hN ↦ ⟨(hN₀ N_Wolfe hN).1, ?_⟩⟩
  refine newtonMethodStep_lt_of_accepted hδ hε hgt hlam₀ hβ₁ ?_
  rw [hd_eq]; exact (hN₀ N_Wolfe hN).1

/-- Monotone non-increase across `newtonMethodRun` when active steps are Wolfe-accepted. -/
theorem newtonMethodRun_le_of_accepted (hδ : 0 < δ) (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁)
    (hacc : ∀ x, ε < ‖euclidGrad Ψ x‖ →
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ x
        (newtonSearchDir (newtonStepHessian Ψ δ x) (euclidGrad Ψ x)))
    (N_Newton : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin Nξ)) :
    Ψ (newtonMethodRun Ψ ε δ β₁ β₂ N_Wolfe lam₀ N_Newton ξ₀) ≤ Ψ ξ₀ := by
  induction N_Newton generalizing ξ₀ with
  | zero => exact le_rfl
  | succ n ih =>
    classical
    rw [newtonMethodRun_succ]; split_ifs with hgt
    · exact (ih _).trans (newtonMethodStep_lt_of_accepted hδ hε hgt hlam₀ hβ₁ (hacc ξ₀ hgt)).le
    · exact le_rfl

/-- Strict decrease across `newtonMethodRun` from any active initial point `‖∇Ψ(ξ₀)‖ > ε > 0`. -/
theorem newtonMethodRun_lt_of_accepted {n : ℕ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgt₀ : ε < ‖euclidGrad Ψ ξ₀‖) (hlam₀ : 0 < lam₀) (hβ₁ : 0 < β₁)
    (hacc : ∀ x, ε < ‖euclidGrad Ψ x‖ →
      wolfeBisectionAccepted Ψ β₁ β₂ N_Wolfe lam₀ x
        (newtonSearchDir (newtonStepHessian Ψ δ x) (euclidGrad Ψ x))) :
    Ψ (newtonMethodRun Ψ ε δ β₁ β₂ N_Wolfe lam₀ (n + 1) ξ₀) < Ψ ξ₀ := by
  classical
  rw [newtonMethodRun_succ, ite_eq_left hgt₀]
  exact (newtonMethodRun_le_of_accepted hδ hε hlam₀ hβ₁ hacc n _).trans_lt
    (newtonMethodStep_lt_of_accepted hδ hε hgt₀ hlam₀ hβ₁ (hacc ξ₀ hgt₀))

end RunProperties

end ModifiedNewton

/-! ### 5. Domain-Authentic `Fin 2` Smooth Objective Witnesses -/

section Witnesses
private noncomputable def projCoord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i
private lemma projCoord_single (i j : Fin 2) :
    projCoord i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [projCoord]
private lemma separable_fin2_calculus {f₀ f₀' f₁ f₁' : ℝ → ℝ} {h₀ h₁ : ℝ}
    (hf₀ : ∀ t, HasDerivAt f₀ (f₀' t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t)
    {ξ : EuclideanSpace ℝ (Fin 2)}
    (hf₀' : HasDerivAt f₀' h₀ (ξ 0)) (hf₁' : HasDerivAt f₁' h₁ (ξ 1)) :
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f₀ (x 0) + f₁ (x 1)
    euclidGrad Ψ ξ = !₂[f₀' (ξ 0), f₁' (ξ 1)] ∧
      euclidHessian Ψ ξ = Matrix.diagonal ![h₀, h₁] := by
  have hdf : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₀ (y 0) + f₁ (y 1)) x =
        f₀' (x 0) • projCoord 0 + f₁' (x 1) • projCoord 1 := fun x ↦
    (((hf₀ (x 0)).comp_hasFDerivAt x (projCoord 0).hasFDerivAt).add
      ((hf₁ (x 1)).comp_hasFDerivAt x (projCoord 1).hasFDerivAt)).fderiv
  refine ⟨by ext i; fin_cases i <;> simp [euclidGrad_apply, hdf, projCoord_single], ?_⟩
  have ha2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀' (x 0) • projCoord 0)
      ((h₀ • projCoord 0).smulRight (projCoord 0)) ξ :=
    (hf₀'.comp_hasFDerivAt ξ (projCoord 0).hasFDerivAt).smul_const (projCoord 0)
  have hb2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₁' (x 1) • projCoord 1)
      ((h₁ • projCoord 1).smulRight (projCoord 1)) ξ :=
    (hf₁'.comp_hasFDerivAt ξ (projCoord 1).hasFDerivAt).smul_const (projCoord 1)
  have hf2 : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₀ (y 0) + f₁ (y 1)))
      ((h₀ • projCoord 0).smulRight (projCoord 0) +
        (h₁ • projCoord 1).smulRight (projCoord 1)) ξ := by rw [funext hdf]; exact ha2.add hb2
  ext i j; rw [euclidHessian_apply, hf2.fderiv]
  fin_cases i <;> fin_cases j <;> simp [projCoord_single]
private lemma inv_diagonal_fin2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb])
private lemma norm_fin2_eq {x y r : ℝ} (hr : 0 ≤ r) (hsq : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have h : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simpa using hsq
  nlinarith [norm_nonneg (!₂[x, y] : EuclideanSpace ℝ (Fin 2))]
private lemma norm_fin2_gt_one {x y : ℝ} (hsq : 1 < x ^ 2 + y ^ 2) :
    (1 : ℝ) < ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ := by
  have h : 1 < ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simpa using hsq
  nlinarith [norm_nonneg (!₂[x, y] : EuclideanSpace ℝ (Fin 2))]
private lemma hasDerivAt_pow_const (k : ℕ) (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ k) (c * ((k : ℝ) * t ^ (k - 1))) t := by
  have h := ((hasDerivAt_id' t).fun_pow k).const_mul c
  convert h using 1; ring

/-- Smooth anisotropic strictly convex `Fin 2` witness `Ψ(ξ) = ξ₀² + 2 ξ₁²` at `ξ₀ = !₂[3, 4]`
with `δ = 1`: exercises the `(H_Ψ(ξ₀) - δ I).PosSemidef` branch of `newtonModifiedHessian`, unit
Newton direction `d = !₂[-3/5, -4/5]`, Wolfe acceptance at `N_Wolfe = 1` (`lamBar = 5`),
`Optimization.SatisfiesWeakWolfe`, and strict target descent to `0`. -/
theorem exists_fin2_convex_newton_wolfe_witness :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ₀ : EuclideanSpace ℝ (Fin 2))
      (hΨ : ContDiff ℝ 2 Ψ),
      BddBelow (Set.range Ψ) ∧
      euclidGrad Ψ ξ₀ = !₂[6, 16] ∧
      euclidHessian Ψ ξ₀ = Matrix.diagonal ![2, 4] ∧
      (euclidHessian Ψ ξ₀ - (1 : ℝ) • 1).PosSemidef ∧
      newtonModifiedHessian (euclidHessian Ψ ξ₀)
        (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt) 1 = Matrix.diagonal ![2, 4] ∧
      newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀) = !₂[-3 / 5, -4 / 5] ∧
      wolfeBisectionAccepted Ψ (1 / 4) (3 / 4) 1 5 ξ₀
        (newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)) ∧
      Optimization.SatisfiesWeakWolfe
        (fun t ↦ Ψ (ξ₀ + t • newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)))
        (1 / 4) (3 / 4) 5 ∧
      Ψ (newtonMethodStep Ψ 1 (1 / 4) (3 / 4) 1 5 ξ₀) < Ψ ξ₀ := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ 1 * ξ 0 ^ 2 + 2 * ξ 1 ^ 2
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
  have hΨ : ContDiff ℝ 2 Ψ :=
    (contDiff_const.mul ((projCoord 0).contDiff.pow 2)).add
      (contDiff_const.mul ((projCoord 1).contDiff.pow 2))
  have hcalc : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      euclidGrad Ψ ξ = !₂[2 * ξ 0, 4 * ξ 1] ∧ euclidHessian Ψ ξ = Matrix.diagonal ![2, 4] :=
    fun ξ ↦ separable_fin2_calculus (f₀' := fun t ↦ 2 * t) (f₁' := fun t ↦ 4 * t)
      (fun t ↦ by convert hasDerivAt_pow_const 2 1 t using 1; ring)
      (fun t ↦ by convert hasDerivAt_pow_const 2 2 t using 1; ring)
      (by simpa using (hasDerivAt_id' (ξ 0)).const_mul (2 : ℝ))
      (by simpa using (hasDerivAt_id' (ξ 1)).const_mul (4 : ℝ))
  have hgrad₀ : euclidGrad Ψ ξ₀ = !₂[6, 16] := by
    rw [(hcalc ξ₀).1]; ext i; fin_cases i <;> simp [ξ₀] <;> norm_num
  have hhess : euclidHessian Ψ ξ₀ = Matrix.diagonal ![2, 4] := (hcalc ξ₀).2
  have hpsd : (euclidHessian Ψ ξ₀ - (1 : ℝ) • 1).PosSemidef := by
    have hsub : euclidHessian Ψ ξ₀ - (1 : ℝ) • 1 = Matrix.diagonal ![1, 3] := by
      rw [hhess]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsub, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hmod : newtonModifiedHessian (euclidHessian Ψ ξ₀)
      (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt) 1 = Matrix.diagonal ![2, 4] := by
    rw [newtonModifiedHessian_of_posSemidef _ hpsd, hhess]
  have hraw : newtonRawDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀) = !₂[-3, -4] := by
    rw [newtonRawDir_def, newtonStepHessian_eq_of_contDiffAt hΨ.contDiffAt 1, hmod, hgrad₀,
      inv_diagonal_fin2 (by norm_num) (by norm_num)]
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  set d := newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)
  have hdir : d = !₂[-3 / 5, -4 / 5] := by
    dsimp only [d]
    rw [newtonSearchDir_def, hraw, norm_fin2_eq (r := 5) (by norm_num) (by norm_num)]
    ext i; fin_cases i <;> simp <;> norm_num
  have hpt : ξ₀ + (5 : ℝ) • d = 0 := by rw [hdir]; ext i; fin_cases i <;> simp [ξ₀] <;> norm_num
  have hnot_or : ¬ (Ψ (ξ₀ + (5 : ℝ) • d) - Ψ ξ₀ > 5 * (1 / 4) * ⟪euclidGrad Ψ ξ₀, d⟫ ∨
      ⟪euclidGrad Ψ (ξ₀ + (5 : ℝ) • d), d⟫ < (3 / 4) * ⟪euclidGrad Ψ ξ₀, d⟫) := by
    rw [hpt, (hcalc 0).1, hgrad₀, hdir]
    simp [Ψ, ξ₀, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hloop : wolfeBisectionLoop Ψ (1 / 4) (3 / 4) 1 (wolfeInitBracket 5) ξ₀ d =
      (wolfeInitBracket 5, true) := by
    rw [wolfeBisectionLoop_succ]; split_ifs with h
    · exact absurd h hnot_or
    · rfl
  have hacc : wolfeBisectionAccepted Ψ (1 / 4) (3 / 4) 1 5 ξ₀ d := by
    rw [wolfeBisectionAccepted_def, hloop]
  have hw_eq : wolfeBisection Ψ (1 / 4) (3 / 4) 1 5 ξ₀ d = 5 := by
    rw [wolfeBisection_def, hloop]; rfl
  have hgnorm : (1 : ℝ) < ‖euclidGrad Ψ ξ₀‖ := by rw [hgrad₀]; exact norm_fin2_gt_one (by norm_num)
  refine ⟨Ψ, ξ₀, hΨ, ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by dsimp [Ψ]; positivity⟩,
    hgrad₀, hhess, hpsd, hmod, hdir, hacc,
    hw_eq ▸ satisfiesWeakWolfe_wolfeBisection_of_accepted (hΨ.differentiable two_ne_zero)
      (by norm_num) hacc,
    newtonMethodStep_lt_of_accepted (by norm_num) (by norm_num) hgnorm (by norm_num)
      (by norm_num) hacc⟩

/-- Smooth bounded-below nonconvex double-well saddle `Fin 2` witness
`Ψ(ξ) = (-2 ξ₀² + (1 / 4) ξ₀⁴) + ξ₁²` at `ξ₀ = !₂[1, 8]` with `δ = 1`: exercises
`minEigenvalue = -1 < 0`, `¬ (H_Ψ(ξ₀) - δ I).PosSemidef`, the eigenvalue-shift `else` branch
(`H = diagonal ![1, 4]`), unit direction `d = !₂[3/5, -4/5]`, 2-step Wolfe bisection
(`¬ accepted` at `1`, `accepted` at `2` with `lamBar = 5 / 2`), weak Wolfe, and strict descent. -/
theorem exists_fin2_nonconvex_modified_newton_wolfe_witness :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ₀ : EuclideanSpace ℝ (Fin 2))
      (hΨ : ContDiff ℝ 2 Ψ),
      BddBelow (Set.range Ψ) ∧
      euclidGrad Ψ ξ₀ = !₂[-3, 16] ∧
      euclidHessian Ψ ξ₀ = Matrix.diagonal ![-1, 2] ∧
      (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt).minEigenvalue = -1 ∧
      ¬ (euclidHessian Ψ ξ₀ - (1 : ℝ) • 1).PosSemidef ∧
      newtonModifiedHessian (euclidHessian Ψ ξ₀)
        (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt) 1 = Matrix.diagonal ![1, 4] ∧
      newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀) = !₂[3 / 5, -4 / 5] ∧
      ¬ wolfeBisectionAccepted Ψ (1 / 4) (3 / 4) 1 5 ξ₀
        (newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)) ∧
      wolfeBisectionAccepted Ψ (1 / 4) (3 / 4) 2 5 ξ₀
        (newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)) ∧
      wolfeBisection Ψ (1 / 4) (3 / 4) 2 5 ξ₀
        (newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)) = 5 / 2 ∧
      Optimization.SatisfiesWeakWolfe
        (fun t ↦ Ψ (ξ₀ + t • newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)))
        (1 / 4) (3 / 4) (5 / 2) ∧
      Ψ (newtonMethodStep Ψ 1 (1 / 4) (3 / 4) 2 5 ξ₀) < Ψ ξ₀ := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ (-2 * ξ 0 ^ 2 + (1 / 4) * ξ 0 ^ 4) + 1 * ξ 1 ^ 2
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 8]
  have hΨ : ContDiff ℝ 2 Ψ :=
    ((contDiff_const.mul ((projCoord 0).contDiff.pow 2)).add
      (contDiff_const.mul ((projCoord 0).contDiff.pow 4))).add
      (contDiff_const.mul ((projCoord 1).contDiff.pow 2))
  have hcalc : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      euclidGrad Ψ ξ = !₂[-4 * ξ 0 + 1 * ξ 0 ^ 3, 2 * ξ 1] ∧
      euclidHessian Ψ ξ = Matrix.diagonal ![-4 + 3 * ξ 0 ^ 2, 2] :=
    fun ξ ↦ separable_fin2_calculus
      (f₀' := fun t ↦ -4 * t + 1 * t ^ 3) (f₁' := fun t ↦ 2 * t)
      (h₀ := -4 + 3 * ξ 0 ^ 2) (h₁ := 2)
      (fun t ↦ by
        convert (hasDerivAt_pow_const 2 (-2) t).fun_add (hasDerivAt_pow_const 4 (1 / 4) t)
          using 1; ring)
      (fun t ↦ by convert hasDerivAt_pow_const 2 1 t using 1; ring)
      (by
        convert ((hasDerivAt_id' (ξ 0)).const_mul (-4 : ℝ)).fun_add
          (hasDerivAt_pow_const 3 1 (ξ 0)) using 1
        norm_num)
      (by simpa using (hasDerivAt_id' (ξ 1)).const_mul (2 : ℝ))
  have hgrad₀ : euclidGrad Ψ ξ₀ = !₂[-3, 16] := by
    rw [(hcalc ξ₀).1]; ext i; fin_cases i <;> simp [ξ₀] <;> norm_num
  have hhess : euclidHessian Ψ ξ₀ = Matrix.diagonal ![-1, 2] := by
    rw [(hcalc ξ₀).2]; ext i j; fin_cases i <;> fin_cases j <;> simp [ξ₀]; norm_num
  have hmin : (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt).minEigenvalue = -1 := by
    refine le_antisymm ?_ ?_
    · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
      have heig : euclidHessian Ψ ξ₀ *ᵥ ![1, 0] = (-1 : ℝ) • ![1, 0] := by
        rw [hhess]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
      exact ((isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt).eigenvalue_mem_Icc_of_mulVec_eq_smul
        hv heig).1
    · refine (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt).le_minEigenvalue_of_forall_dotProduct_le
        fun c ↦ ?_
      rw [hhess]; simp [dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 1)]
  have hnot_psd : ¬ (euclidHessian Ψ ξ₀ - (1 : ℝ) • 1).PosSemidef := by
    rw [posSemidef_sub_smul_one_iff_le_minEigenvalue
      (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt) 1, hmin]; norm_num
  have hmod : newtonModifiedHessian (euclidHessian Ψ ξ₀)
      (isSymm_euclidHessian (ξ := ξ₀) hΨ.contDiffAt) 1 = Matrix.diagonal ![1, 4] := by
    rw [newtonModifiedHessian_of_not_posSemidef _ hnot_psd, hmin, hhess]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hraw : newtonRawDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀) = !₂[3, -4] := by
    rw [newtonRawDir_def, newtonStepHessian_eq_of_contDiffAt hΨ.contDiffAt 1, hmod, hgrad₀,
      inv_diagonal_fin2 (by norm_num) (by norm_num)]
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  set d := newtonSearchDir (newtonStepHessian Ψ 1 ξ₀) (euclidGrad Ψ ξ₀)
  have hdir : d = !₂[3 / 5, -4 / 5] := by
    dsimp only [d]
    rw [newtonSearchDir_def, hraw, norm_fin2_eq (r := 5) (by norm_num) (by norm_num)]
    ext i; fin_cases i <;> simp <;> norm_num
  have hpt5 : ξ₀ + (5 : ℝ) • d = !₂[4, 4] := by
    rw [hdir]; ext i; fin_cases i <;> simp [ξ₀] <;> norm_num
  have hpt25 : ξ₀ + ((1 / 2 : ℝ) * (0 + 5)) • d = !₂[5 / 2, 6] := by
    rw [hdir]; ext i; fin_cases i <;> simp [ξ₀] <;> norm_num
  have harm5 : Ψ (ξ₀ + (5 : ℝ) • d) - Ψ ξ₀ > 5 * (1 / 4) * ⟪euclidGrad Ψ ξ₀, d⟫ := by
    rw [hpt5, hgrad₀, hdir]; simp [Ψ, ξ₀, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hstep1 : wolfeBisectionStep Ψ (1 / 4) (3 / 4) ξ₀ d (wolfeInitBracket 5) =
      ⟨0, some 5, (1 / 2) * (0 + 5)⟩ := by
    rw [wolfeBisectionStep_def]; split_ifs with h1 h2
    · rfl
    · exact absurd harm5 h1
    · exact absurd harm5 h1
  have hnot_or25 : ¬ (Ψ (ξ₀ + ((1 / 2 : ℝ) * (0 + 5)) • d) - Ψ ξ₀ >
      ((1 / 2 : ℝ) * (0 + 5)) * (1 / 4) * ⟪euclidGrad Ψ ξ₀, d⟫ ∨
      ⟪euclidGrad Ψ (ξ₀ + ((1 / 2 : ℝ) * (0 + 5)) • d), d⟫ <
        (3 / 4) * ⟪euclidGrad Ψ ξ₀, d⟫) := by
    rw [hpt25, (hcalc !₂[5 / 2, 6]).1, hgrad₀, hdir]
    simp [Ψ, ξ₀, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hnot_acc1 : ¬ wolfeBisectionAccepted Ψ (1 / 4) (3 / 4) 1 5 ξ₀ d := by
    rw [wolfeBisectionAccepted_def, wolfeBisectionLoop_succ]; split_ifs with h
    · simp
    · exact absurd (Or.inl harm5) h
  have hloop2 : wolfeBisectionLoop Ψ (1 / 4) (3 / 4) 2 (wolfeInitBracket 5) ξ₀ d =
      (⟨0, some 5, (1 / 2) * (0 + 5)⟩, true) := by
    rw [wolfeBisectionLoop_succ]; split_ifs with h1
    · rw [hstep1, wolfeBisectionLoop_succ]; split_ifs with h2
      · exact absurd h2 hnot_or25
      · rfl
    · exact absurd (Or.inl harm5) h1
  have hacc2 : wolfeBisectionAccepted Ψ (1 / 4) (3 / 4) 2 5 ξ₀ d := by
    rw [wolfeBisectionAccepted_def, hloop2]
  have hw2 : wolfeBisection Ψ (1 / 4) (3 / 4) 2 5 ξ₀ d = 5 / 2 := by
    rw [wolfeBisection_def, hloop2]; norm_num
  have hgnorm : (1 : ℝ) < ‖euclidGrad Ψ ξ₀‖ := by rw [hgrad₀]; exact norm_fin2_gt_one (by norm_num)
  have hbdd : BddBelow (Set.range Ψ) := by
    refine ⟨-4, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    have hsq0 : 0 ≤ (x 0 ^ 2 - 4) ^ 2 := sq_nonneg (x 0 ^ 2 - 4)
    have hexp : (x 0 ^ 2 - 4) ^ 2 = x 0 ^ 4 - 8 * x 0 ^ 2 + 16 := by ring
    have hsq1 : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
    dsimp only [Ψ]; linarith
  refine ⟨Ψ, ξ₀, hΨ, hbdd, hgrad₀, hhess, hmin, hnot_psd, hmod, hdir, hnot_acc1, hacc2, hw2,
    hw2 ▸ satisfiesWeakWolfe_wolfeBisection_of_accepted (hΨ.differentiable two_ne_zero)
      (by norm_num) hacc2,
    newtonMethodStep_lt_of_accepted (by norm_num) (by norm_num) hgnorm (by norm_num)
      (by norm_num) hacc2⟩

end Witnesses

end Papers.arxiv_2305_19940
