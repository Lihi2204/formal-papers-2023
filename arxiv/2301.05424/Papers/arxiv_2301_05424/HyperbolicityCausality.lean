module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "A Causal Formulation
   of Dissipative Relativistic Fluid Dynamics with or without Diffusion", arXiv:2301.05424 (v1),
   https://arxiv.org/abs/2301.05424v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05424.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Equivariant Gradient Ansatz, Principal Symbol, and Characteristic Matrix

Formalization of Section 4 of `arXiv:2301.05424v1` through the rest-frame HKM characteristic
matrices: the general equivariant gradient ansatz and its specialization to the proposed model,
Godunov--Boillat variables and derivative chain-rule identities, the second-order principal
symbol `B^{aβcδ}` and exact curl cancellation on the particle-number current block, symmetric
hyperbolicity (`B^{aβcδ}_{sym} = B^{cβaδ}_{sym}`), universal orthogonal quadratic form of the
characteristic matrices `symbolMat` and `symbolFluidMat`, and rest-frame HKM matrices. HKM
definiteness, causality, sharp causality, and characteristic speed spectrum are proved in
`CausalitySpectrum`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_05424

open PseudoEuclidean TauCeti.Manifold
open scoped BigOperators Matrix

/-! ### 1. Equivariant Gradient Ansatz and Model Specialization -/

section EquivariantAnsatz

/-- General equivariant gradient ansatz for the negated energy-momentum dissipation tensor. -/
noncomputable def equivariantNegDeltaT
    (τ σ ιCheck ν ςCheck υ ω tildeZeta ιTilde η : ℝ)
    (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ) (dθ dψ : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  U α * U β * (τ * ∑ γ, U γ * dθ γ + σ * ∑ γ, dU γ γ + ιCheck * ∑ γ, U γ * dψ γ) +
    ∑ γ, (projTensor U α γ * U β + projTensor U β γ * U α) *
      (ν * dθ γ + ςCheck * ∑ δ, U δ * lowerIndex (dU δ) γ + υ * dψ γ) +
    projTensor U α β *
      (ω * ∑ γ, U γ * dθ γ + tildeZeta * ∑ γ, dU γ γ + ιTilde * ∑ γ, U γ * dψ γ) +
    η * ∑ γ, ∑ δ, projTensor U α γ * projTensor U β δ *
      (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ - (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε)

/-- Definitional unfolding of `equivariantNegDeltaT`. -/
theorem equivariantNegDeltaT_def : equivariantNegDeltaT = fun τ σ ιCheck ν ςCheck υ ω tildeZeta
    ιTilde η U dU dθ dψ α β ↦
    U α * U β * (τ * ∑ γ, U γ * dθ γ + σ * ∑ γ, dU γ γ + ιCheck * ∑ γ, U γ * dψ γ) +
      ∑ γ, (projTensor U α γ * U β + projTensor U β γ * U α) *
        (ν * dθ γ + ςCheck * ∑ δ, U δ * lowerIndex (dU δ) γ + υ * dψ γ) +
      projTensor U α β *
        (ω * ∑ γ, U γ * dθ γ + tildeZeta * ∑ γ, dU γ γ + ιTilde * ∑ γ, U γ * dψ γ) +
      η * ∑ γ, ∑ δ, projTensor U α γ * projTensor U β δ * (lowerIndex (dU δ) γ +
        lowerIndex (dU γ) δ - (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε) := by rfl

/-- Evaluation formula for `equivariantNegDeltaT`. -/
@[simp] theorem equivariantNegDeltaT_apply (τ σ ιCheck ν ςCheck υ ω tildeZeta ιTilde η : ℝ)
    (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ) (dθ dψ : Fin 4 → ℝ) (α β : Fin 4) :
    equivariantNegDeltaT τ σ ιCheck ν ςCheck υ ω tildeZeta ιTilde η U dU dθ dψ α β =
      U α * U β * (τ * ∑ γ, U γ * dθ γ + σ * ∑ γ, dU γ γ + ιCheck * ∑ γ, U γ * dψ γ) +
        ∑ γ, (projTensor U α γ * U β + projTensor U β γ * U α) *
          (ν * dθ γ + ςCheck * ∑ δ, U δ * lowerIndex (dU δ) γ + υ * dψ γ) +
        projTensor U α β *
          (ω * ∑ γ, U γ * dθ γ + tildeZeta * ∑ γ, dU γ γ + ιTilde * ∑ γ, U γ * dψ γ) +
        η * ∑ γ, ∑ δ, projTensor U α γ * projTensor U β δ * (lowerIndex (dU δ) γ +
          lowerIndex (dU γ) δ - (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε) := by rfl

/-- General equivariant gradient ansatz for the negated particle-number dissipation current. -/
def equivariantNegDeltaN (τHat σHat ιHat νHat ςHat υHat : ℝ)
    (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ) (dθ dψ : Fin 4 → ℝ) (β : Fin 4) : ℝ :=
  U β * (τHat * ∑ δ, U δ * dθ δ + σHat * ∑ δ, dU δ δ + ιHat * ∑ δ, U δ * dψ δ) +
    ∑ δ, projTensor U β δ * (νHat * dθ δ + ςHat * ∑ ε, U ε * lowerIndex (dU ε) δ + υHat * dψ δ)

/-- Definitional unfolding of `equivariantNegDeltaN`. -/
theorem equivariantNegDeltaN_def : equivariantNegDeltaN = fun τHat σHat ιHat νHat ςHat υHat U dU dθ
    dψ β ↦
    U β * (τHat * ∑ δ, U δ * dθ δ + σHat * ∑ δ, dU δ δ + ιHat * ∑ δ, U δ * dψ δ) +
      ∑ δ, projTensor U β δ * (νHat * dθ δ + ςHat * ∑ ε, U ε * lowerIndex (dU ε) δ +
        υHat * dψ δ) := by rfl

/-- Evaluation formula for `equivariantNegDeltaN`. -/
@[simp] theorem equivariantNegDeltaN_apply (τHat σHat ιHat νHat ςHat υHat : ℝ)
    (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ) (dθ dψ : Fin 4 → ℝ) (β : Fin 4) :
    equivariantNegDeltaN τHat σHat ιHat νHat ςHat υHat U dU dθ dψ β =
      U β * (τHat * ∑ δ, U δ * dθ δ + σHat * ∑ δ, dU δ δ + ιHat * ∑ δ, U δ * dψ δ) +
        ∑ δ, projTensor U β δ * (νHat * dθ δ + ςHat * ∑ ε, U ε * lowerIndex (dU ε) δ +
          υHat * dψ δ) := by rfl

private theorem sum_projTensor_mul_vec (U v : Fin 4 → ℝ) (α : Fin 4) :
    ∑ γ : Fin 4, projTensor U α γ * v γ = lowerIndex v α + U α * ∑ γ : Fin 4, U γ * v γ := by
  have ht : ∀ γ, projTensor U α γ * v γ =
      minkowskiMetric α γ * v γ + U α * (U γ * v γ) := fun γ ↦ by rw [projTensor_eq]; ring
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, sum_minkowskiMetric_mul, lowerIndex_apply]

private theorem sum_projTensor_mul_dU {U : Fin 4 → ℝ} {dU : Fin 4 → Fin 4 → ℝ}
    (hdU : ∀ δ, minkowskiInner U (dU δ) = 0) (ε : Fin 4) :
    ∑ γ : Fin 4, projTensor U ε γ * ∑ δ : Fin 4, U δ * lowerIndex (dU δ) γ =
      ∑ δ : Fin 4, U δ * dU δ ε := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have h1 : ∀ γ, projTensor U ε γ * (U δ * lowerIndex (dU δ) γ) =
      U δ * (projTensor U ε γ * lowerIndex (dU δ) γ) := fun γ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum, sum_projTensor_mul_vec, sum_mul_lowerIndex, hdU δ, mul_zero,
    add_zero, lowerIndex_lowerIndex_apply]

/-- Under `(i)-(iv)`, `equivariantNegDeltaT` reduces to `negDeltaT` when `⟨U, dU δ⟩ = 0`. -/
theorem equivariantNegDeltaT_proposed (η tildeZeta σ χ : ℝ)
    {U : Fin 4 → ℝ} {dU : Fin 4 → Fin 4 → ℝ} (hdU : ∀ δ, minkowskiInner U (dU δ) = 0)
    (dθ dψ : Fin 4 → ℝ) (α β : Fin 4) :
    equivariantNegDeltaT (-χ) σ 0 χ (-σ) 0 (-χ) tildeZeta 0 η U dU dθ dψ α β =
      negDeltaT η tildeZeta σ χ U dU dθ α β := by
  have hq : ∑ γ, (projTensor U α γ * U β + projTensor U β γ * U α) *
      (χ * dθ γ + -σ * ∑ δ, U δ * lowerIndex (dU δ) γ) =
      χ * (U β * (lowerIndex dθ α + U α * ∑ γ, U γ * dθ γ) +
        U α * (lowerIndex dθ β + U β * ∑ γ, U γ * dθ γ)) -
      σ * (U β * ∑ δ, U δ * dU δ α + U α * ∑ δ, U δ * dU δ β) := by
    have hs : ∀ γ, (projTensor U α γ * U β + projTensor U β γ * U α) *
        (χ * dθ γ + -σ * ∑ δ, U δ * lowerIndex (dU δ) γ) =
        χ * U β * (projTensor U α γ * dθ γ) + χ * U α * (projTensor U β γ * dθ γ) -
        (σ * U β * (projTensor U α γ * ∑ δ, U δ * lowerIndex (dU δ) γ) +
          σ * U α * (projTensor U β γ * ∑ δ, U δ * lowerIndex (dU δ) γ)) := fun γ ↦ by ring
    simp_rw [hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_projTensor_mul_dU hdU, sum_projTensor_mul_vec]
    ring
  have hsig : ∑ γ, ∑ δ, (minkowskiMetric α γ * U β + minkowskiMetric β γ * U α) *
      U δ * lowerIndex (dU δ) γ =
      U β * ∑ δ, U δ * dU δ α + U α * ∑ δ, U δ * dU δ β := by
    have ht : ∀ γ δ, (minkowskiMetric α γ * U β + minkowskiMetric β γ * U α) *
        U δ * lowerIndex (dU δ) γ =
        U β * (U δ * (minkowskiMetric α γ * lowerIndex (dU δ) γ)) +
        U α * (U δ * (minkowskiMetric β γ * lowerIndex (dU δ) γ)) := fun γ δ ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib]
    have hl : ∀ x, ∑ δ, ∑ γ, U δ * (minkowskiMetric x γ * lowerIndex (dU δ) γ) =
        ∑ δ, U δ * dU δ x := fun x ↦ Finset.sum_congr rfl fun δ _ ↦ by
      rw [← Finset.mul_sum, sum_minkowskiMetric_mul, ← lowerIndex_apply,
        lowerIndex_lowerIndex_apply]
    have h1 : ∀ x, ∑ γ, ∑ δ, U δ * (minkowskiMetric x γ * lowerIndex (dU δ) γ) =
        ∑ δ, U δ * dU δ x := fun x ↦ by rw [Finset.sum_comm]; exact hl x
    simp_rw [← Finset.mul_sum, h1]
  rw [equivariantNegDeltaT_apply, negDeltaT_eq]
  simp_rw [zero_mul, add_zero]
  rw [hq, hsig, projTensor_eq U α β]; ring

/-- Under `(i)-(iv)`, `equivariantNegDeltaN` reduces to `negDeltaN` when `⟨U, dU δ⟩ = 0`. -/
theorem equivariantNegDeltaN_proposed (μ tildeSigma : ℝ)
    {U : Fin 4 → ℝ} {dU : Fin 4 → Fin 4 → ℝ} (hdU : ∀ δ, minkowskiInner U (dU δ) = 0)
    (dθ dψ : Fin 4 → ℝ) (β : Fin 4) :
    equivariantNegDeltaN 0 tildeSigma (-μ) 0 (-tildeSigma) μ U dU dθ dψ β =
      negDeltaN μ tildeSigma U dU dψ β := by
  have ht : ∀ δ, projTensor U β δ * (0 * dθ δ + -tildeSigma * ∑ ε, U ε * lowerIndex (dU ε) δ +
      μ * dψ δ) = -tildeSigma * (projTensor U β δ * ∑ ε, U ε * lowerIndex (dU ε) δ) +
      μ * (projTensor U β δ * dψ δ) := fun δ ↦ by ring
  rw [equivariantNegDeltaN_apply, negDeltaN_eq]
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, sum_projTensor_mul_dU hdU,
    sum_projTensor_mul_vec, zero_mul, zero_add]
  ring

end EquivariantAnsatz

/-! ### 2. Godunov-Boillat Variables and Derivative Chain-Rule Identities -/

section GodunovBoillat

/-- Covariant Godunov--Boillat covector `ψ_α = U_α / θ`. -/
noncomputable def godunovCovector (U : Fin 4 → ℝ) (θ : ℝ) (α : Fin 4) : ℝ :=
  lowerIndex U α / θ

/-- Definitional unfolding of `godunovCovector`. -/
theorem godunovCovector_def : godunovCovector = fun U θ α ↦ lowerIndex U α / θ := by rfl

/-- Evaluation formula for `godunovCovector`. -/
@[simp] theorem godunovCovector_apply (U : Fin 4 → ℝ) (θ : ℝ) (α : Fin 4) :
    godunovCovector U θ α = lowerIndex U α / θ := by rfl

/-- Five-component Godunov--Boillat state vector `(ψ_0, ψ_1, ψ_2, ψ_3, ψ)`. -/
noncomputable def godunovVars (U : Fin 4 → ℝ) (θ ψ : ℝ) : Fin 5 → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (godunovCovector U θ) ψ

/-- Definitional unfolding of `godunovVars`. -/
theorem godunovVars_def :
    godunovVars = fun U θ ψ ↦ Fin.snoc (α := fun _ ↦ ℝ) (godunovCovector U θ) ψ := by rfl

/-- Evaluation formula for `godunovVars`. -/
@[simp] theorem godunovVars_apply (U : Fin 4 → ℝ) (θ ψ : ℝ) (a : Fin 5) :
    godunovVars U θ ψ a = Fin.snoc (α := fun _ ↦ ℝ) (godunovCovector U θ) ψ a := by rfl

private theorem spacetimeDeriv_godunovCovector
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hθ : DifferentiableAt ℝ θ x) (hθ0 : θ x ≠ 0) (δ γ : Fin 4) :
    spacetimeDeriv (fun y ↦ godunovCovector (U y) (θ y) γ) x δ =
      (lowerIndex (spacetimeVecDeriv U x δ) γ * θ x -
        lowerIndex (U x) γ * spacetimeDeriv θ x δ) / (θ x) ^ 2 := by
  let projγ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) γ
  have hcomp : HasFDerivAt (fun y ↦ U y γ) (projγ.comp (fderiv ℝ U x)) x :=
    projγ.hasFDerivAt.comp x hU.hasFDerivAt
  have hnum : HasFDerivAt (fun y ↦ lowerIndex (U y) γ)
      (minkowski13Sign γ • (projγ.comp (fderiv ℝ U x))) x := by
    simpa [lowerIndex_apply] using hcomp.const_mul (minkowski13Sign γ)
  have hinv : HasFDerivAt (fun y ↦ (θ y)⁻¹)
      ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (θ x)⁻¹ (θ x)⁻¹)).comp (fderiv ℝ θ x)) x :=
    (hasFDerivAt_inv' hθ0).comp x hθ.hasFDerivAt
  have hprod : HasFDerivAt (fun y ↦ godunovCovector (U y) (θ y) γ)
      (lowerIndex (U x) γ •
        ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (θ x)⁻¹ (θ x)⁻¹)).comp (fderiv ℝ θ x)) +
        (θ x)⁻¹ • (minkowski13Sign γ • (projγ.comp (fderiv ℝ U x)))) x := by
    simpa [godunovCovector_apply, div_eq_mul_inv] using hnum.fun_mul hinv
  rw [spacetimeDeriv_apply, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, ← spacetimeDeriv_apply]
  dsimp only [projγ]
  rw [ContinuousLinearMap.proj_apply, ← spacetimeVecDeriv_apply, lowerIndex_apply,
    lowerIndex_apply]
  field_simp [hθ0]; ring

/-- Chain-rule formula expressing `∂_δ θ` in terms of Godunov--Boillat derivatives `∂_δ ψ_γ`. -/
theorem spacetimeDeriv_theta_eq_godunov
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hθ : DifferentiableAt ℝ θ x)
    (hunit : ∀ᶠ y in nhds x, IsUnitTimelike (U y)) (hθ0 : θ x ≠ 0) (δ : Fin 4) :
    spacetimeDeriv θ x δ = (θ x) ^ 2 *
      ∑ γ : Fin 4, U x γ * spacetimeDeriv (fun y ↦ godunovCovector (U y) (θ y) γ) x δ := by
  have horth := deriv_isUnitTimelike_orth_eventually hU hunit δ
  have hx : minkowskiInner (U x) (U x) = -1 := (isUnitTimelike_eq (U x)).mp hunit.self_of_nhds
  have hsum : ∀ γ, U x γ * spacetimeDeriv (fun y ↦ godunovCovector (U y) (θ y) γ) x δ =
      (U x γ * lowerIndex (spacetimeVecDeriv U x δ) γ) / θ x -
        (U x γ * lowerIndex (U x) γ) * spacetimeDeriv θ x δ / (θ x) ^ 2 := fun γ ↦ by
    rw [spacetimeDeriv_godunovCovector hU hθ hθ0 δ γ]; field_simp [hθ0]
  simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sum_mul_lowerIndex,
    horth, hx]
  field_simp [hθ0]; ring

/-- Chain-rule formula expressing `∂_δ U^s` in terms of Godunov--Boillat derivatives `∂_δ ψ_γ`. -/
theorem spacetimeVecDeriv_eq_godunov
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hθ : DifferentiableAt ℝ θ x)
    (hunit : ∀ᶠ y in nhds x, IsUnitTimelike (U y)) (hθ0 : θ x ≠ 0) (δ s : Fin 4) :
    spacetimeVecDeriv U x δ s = θ x * ∑ γ : Fin 4, projTensor (U x) s γ *
      spacetimeDeriv (fun y ↦ godunovCovector (U y) (θ y) γ) x δ := by
  have horth := deriv_isUnitTimelike_orth_eventually hU hunit δ
  have hsum : ∀ γ, projTensor (U x) s γ *
      spacetimeDeriv (fun y ↦ godunovCovector (U y) (θ y) γ) x δ =
      (projTensor (U x) s γ * lowerIndex (spacetimeVecDeriv U x δ) γ) / θ x -
        (projTensor (U x) s γ * lowerIndex (U x) γ) * (spacetimeDeriv θ x δ / (θ x) ^ 2) :=
    fun γ ↦ by rw [spacetimeDeriv_godunovCovector hU hθ hθ0 δ γ]; field_simp [hθ0]
  simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    projTensor_mul_lowerIndex_self hunit.self_of_nhds s, sum_projTensor_mul_lowerIndex,
    velOrth_eq, horth]
  simp only [zero_smul, add_zero, zero_mul, sub_zero]
  exact (mul_div_cancel₀ _ hθ0).symm

end GodunovBoillat

/-! ### 3. Principal Symbol Tensor, Curl Cancellation, and Symmetrization -/

section PrincipalSymbol

/-- Fluid 4×4 block `B^{αβγδ}` of the principal symbol in Godunov--Boillat variables. -/
noncomputable def symbolFluid (η tildeZeta σ χ θ : ℝ) (U : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  U α * U β * (-χ * θ ^ 2 * U γ * U δ + σ * θ * projTensor U γ δ) +
    projTensor U α β * (-χ * θ ^ 2 * U γ * U δ + tildeZeta * θ * projTensor U γ δ) +
    χ * θ ^ 2 * (projTensor U α δ * U β + projTensor U β δ * U α) * U γ -
    σ * θ * (projTensor U α γ * U β + projTensor U β γ * U α) * U δ +
    η * θ * (projTensor U α γ * projTensor U β δ + projTensor U α δ * projTensor U β γ -
      (2 / 3) * projTensor U α β * projTensor U γ δ)

/-- Definitional unfolding of `symbolFluid`. -/
theorem symbolFluid_def : symbolFluid = fun η tildeZeta σ χ θ U α β γ δ ↦
    U α * U β * (-χ * θ ^ 2 * U γ * U δ + σ * θ * projTensor U γ δ) +
      projTensor U α β * (-χ * θ ^ 2 * U γ * U δ + tildeZeta * θ * projTensor U γ δ) +
      χ * θ ^ 2 * (projTensor U α δ * U β + projTensor U β δ * U α) * U γ -
      σ * θ * (projTensor U α γ * U β + projTensor U β γ * U α) * U δ +
      η * θ * (projTensor U α γ * projTensor U β δ + projTensor U α δ * projTensor U β γ -
        (2 / 3) * projTensor U α β * projTensor U γ δ) := by rfl

/-- Coordinate formula for `symbolFluid`. -/
@[simp] theorem symbolFluid_apply (η tildeZeta σ χ θ : ℝ) (U : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    symbolFluid η tildeZeta σ χ θ U α β γ δ =
      U α * U β * (-χ * θ ^ 2 * U γ * U δ + σ * θ * projTensor U γ δ) +
        projTensor U α β * (-χ * θ ^ 2 * U γ * U δ + tildeZeta * θ * projTensor U γ δ) +
        χ * θ ^ 2 * (projTensor U α δ * U β + projTensor U β δ * U α) * U γ -
        σ * θ * (projTensor U α γ * U β + projTensor U β γ * U α) * U δ +
        η * θ * (projTensor U α γ * projTensor U β δ + projTensor U α δ * projTensor U β γ -
          (2 / 3) * projTensor U α β * projTensor U γ δ) := by rfl

/-- Full 5×5 principal symbol `B^{aβcδ}` in Godunov--Boillat variables. -/
noncomputable def symbolFull (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ)
    (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4) : ℝ :=
  Fin.lastCases (Fin.lastCases (-μ * U β * U δ + μ * projTensor U β δ) (fun _ ↦ 0) c)
    (fun α ↦ Fin.lastCases 0 (fun γ ↦ symbolFluid η tildeZeta σ χ θ U α β γ δ) c) a

/-- Definitional unfolding of `symbolFull`. -/
theorem symbolFull_def : symbolFull = fun η tildeZeta σ χ μ θ U a β c δ ↦
    Fin.lastCases (Fin.lastCases (-μ * U β * U δ + μ * projTensor U β δ) (fun _ ↦ 0) c)
      (fun α ↦ Fin.lastCases 0 (fun γ ↦ symbolFluid η tildeZeta σ χ θ U α β γ δ) c) a := by rfl

/-- Evaluation formula for `symbolFull`. -/
@[simp] theorem symbolFull_apply (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ)
    (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4) :
    symbolFull η tildeZeta σ χ μ θ U a β c δ =
      Fin.lastCases (Fin.lastCases (-μ * U β * U δ + μ * projTensor U β δ) (fun _ ↦ 0) c)
        (fun α ↦ Fin.lastCases 0 (fun γ ↦ symbolFluid η tildeZeta σ χ θ U α β γ δ) c) a := by rfl

/-- Fluid-fluid `(α, γ)` block of `symbolFull`. -/
theorem symbolFull_castSucc_castSucc (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    symbolFull η tildeZeta σ χ μ θ U α.castSucc β γ.castSucc δ =
      symbolFluid η tildeZeta σ χ θ U α β γ δ := by
  simp [symbolFull_apply]

/-- Mixed `(α, 4)` block of `symbolFull` vanishes. -/
theorem symbolFull_castSucc_last (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) (α β δ : Fin 4) :
    symbolFull η tildeZeta σ χ μ θ U α.castSucc β 4 δ = 0 := by
  rw [symbolFull_apply, Fin.lastCases_castSucc, show (4 : Fin 5) = Fin.last 4 from rfl,
    Fin.lastCases_last]

/-- Mixed `(4, γ)` block of `symbolFull` vanishes. -/
theorem symbolFull_last_castSucc (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) (β γ δ : Fin 4) :
    symbolFull η tildeZeta σ χ μ θ U 4 β γ.castSucc δ = 0 := by
  rw [symbolFull_apply, show (4 : Fin 5) = Fin.last 4 from rfl, Fin.lastCases_last,
    Fin.lastCases_castSucc]

/-- Diffusion `(4, 4)` block of `symbolFull`. -/
theorem symbolFull_last_last (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) (β δ : Fin 4) :
    symbolFull η tildeZeta σ χ μ θ U 4 β 4 δ = -μ * U β * U δ + μ * projTensor U β δ := by
  rw [symbolFull_apply, show (4 : Fin 5) = Fin.last 4 from rfl, Fin.lastCases_last,
    Fin.lastCases_last]

/-- On the `(4, 4)` block, `symbolFull` simplifies to `μ * g^{βδ}`. -/
theorem symbolFull_last_last_eq_metric (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) (β δ : Fin 4) :
    symbolFull η tildeZeta σ χ μ θ U 4 β 4 δ = μ * minkowskiMetric β δ := by
  rw [symbolFull_last_last, projTensor_eq]; ring

/-- Unsymmetrized symbol coefficients in `negDeltaN` expressed in Godunov--Boillat gradients. -/
noncomputable def unsymmSymbolN (μ tildeSigma θ : ℝ) (U : Fin 4 → ℝ)
    (β : Fin 4) (c : Fin 5) (δ : Fin 4) : ℝ :=
  Fin.lastCases (μ * minkowskiMetric β δ)
    (fun γ ↦ tildeSigma * θ * (U β * projTensor U δ γ - U δ * projTensor U β γ)) c

/-- Definitional unfolding of `unsymmSymbolN`. -/
theorem unsymmSymbolN_def : unsymmSymbolN = fun μ tildeSigma θ U β c δ ↦
    Fin.lastCases (μ * minkowskiMetric β δ)
      (fun γ ↦ tildeSigma * θ * (U β * projTensor U δ γ - U δ * projTensor U β γ)) c := by rfl

/-- Evaluation formula for `unsymmSymbolN`. -/
@[simp] theorem unsymmSymbolN_apply (μ tildeSigma θ : ℝ) (U : Fin 4 → ℝ)
    (β : Fin 4) (c : Fin 5) (δ : Fin 4) :
    unsymmSymbolN μ tildeSigma θ U β c δ = Fin.lastCases (μ * minkowskiMetric β δ)
      (fun γ ↦ tildeSigma * θ * (U β * projTensor U δ γ - U δ * projTensor U β γ)) c := by rfl

/-- Fluid-variable entry of `unsymmSymbolN`. -/
theorem unsymmSymbolN_castSucc (μ tildeSigma θ : ℝ) (U : Fin 4 → ℝ) (β γ δ : Fin 4) :
    unsymmSymbolN μ tildeSigma θ U β γ.castSucc δ =
      tildeSigma * θ * (U β * projTensor U δ γ - U δ * projTensor U β γ) := by
  simp [unsymmSymbolN_apply]

/-- Diffusion-variable entry of `unsymmSymbolN`. -/
theorem unsymmSymbolN_last (μ tildeSigma θ : ℝ) (U : Fin 4 → ℝ) (β δ : Fin 4) :
    unsymmSymbolN μ tildeSigma θ U β 4 δ = μ * minkowskiMetric β δ := by
  rw [unsymmSymbolN_apply, show (4 : Fin 5) = Fin.last 4 from rfl, Fin.lastCases_last]

/-- Exact curl cancellation: `(β, δ)`-symmetrizing fluid indices of `unsymmSymbolN` yields `0`. -/
theorem unsymmSymbolN_symm_fluid (μ tildeSigma θ : ℝ) (U : Fin 4 → ℝ) (β γ δ : Fin 4) :
    unsymmSymbolN μ tildeSigma θ U β γ.castSucc δ +
      unsymmSymbolN μ tildeSigma θ U δ γ.castSucc β = 0 := by
  simp only [unsymmSymbolN_castSucc]; ring

private theorem sum_projTensor_mul_lowerIndex_dU {U : Fin 4 → ℝ} (hU : IsUnitTimelike U)
    {dU : Fin 4 → Fin 4 → ℝ} {dψ : Fin 4 → Fin 4 → ℝ} {θ : ℝ}
    (hdU : ∀ δ s, dU δ s = θ * ∑ γ, projTensor U s γ * dψ δ γ) (α δ : Fin 4) :
    ∑ a, projTensor U α a * lowerIndex (dU δ) a = θ * ∑ γ, projTensor U α γ * dψ δ γ := by
  have h1 : ∀ a, projTensor U α a * lowerIndex (dU δ) a =
      θ * ∑ γ, (projTensor U α a * minkowski13Sign a * projTensor U a γ) * dψ δ γ := fun a ↦ by
    rw [lowerIndex_apply, hdU δ a]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  calc ∑ a, projTensor U α a * minkowski13Sign a * projTensor U a γ
      = ∑ a, ∑ b, projTensor U α a * minkowskiMetric a b * projTensor U b γ :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [minkowskiMetric_of_ne hba.symm, mul_zero,
            zero_mul]) (fun ha ↦ absurd (Finset.mem_univ a) ha), minkowskiMetric_self]
    _ = projTensor U α γ := projTensor_idemp hU α γ

/-- Expressing `dθ` and `dU` in Godunov--Boillat gradients turns `negDeltaT` into `symbolFluid`. -/
theorem negDeltaT_eq_symbolFluid (η tildeZeta σ χ θ : ℝ) {U : Fin 4 → ℝ} (hU : IsUnitTimelike U)
    {dU : Fin 4 → Fin 4 → ℝ} {dθ : Fin 4 → ℝ} {dψ : Fin 4 → Fin 4 → ℝ}
    (hdθ : ∀ δ, dθ δ = θ ^ 2 * ∑ γ, U γ * dψ δ γ)
    (hdU : ∀ δ s, dU δ s = θ * ∑ γ, projTensor U s γ * dψ δ γ) (α β : Fin 4) :
    negDeltaT η tildeZeta σ χ U dU dθ α β =
      ∑ γ, ∑ δ, symbolFluid η tildeZeta σ χ θ U α β γ δ * dψ δ γ := by
  have htr : ∑ ε, dU ε ε = θ * ∑ γ, ∑ δ, projTensor U γ δ * dψ δ γ := by
    simp_rw [hdU, ← Finset.mul_sum]; rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
      rw [projTensor_symm]
  have hProjMetric : ∑ a, ∑ b, projTensor U α a * projTensor U β b * minkowskiMetric a b =
      projTensor U α β := by
    simp_rw [show ∀ a b, projTensor U α a * projTensor U β b * minkowskiMetric a b =
      projTensor U α a * minkowskiMetric a b * projTensor U b β from fun a b ↦ by
        rw [projTensor_symm U β b]; ring]
    exact projTensor_idemp hU α β
  have h1 : ∑ a, ∑ b, projTensor U β b * (projTensor U α a * lowerIndex (dU b) a) =
      θ * ∑ γ, ∑ δ, (projTensor U α γ * projTensor U β δ) * dψ δ γ := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_projTensor_mul_lowerIndex_dU hU hdU α, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have h2 : ∑ a, ∑ b, projTensor U α a * (projTensor U β b * lowerIndex (dU a) b) =
      θ * ∑ γ, ∑ δ, (projTensor U α δ * projTensor U β γ) * dψ δ γ := by
    simp_rw [← Finset.mul_sum, sum_projTensor_mul_lowerIndex_dU hU hdU β, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have h3 : ∑ a, ∑ b,
      (2 / 3) * (projTensor U α a * projTensor U β b * minkowskiMetric a b) * ∑ ε, dU ε ε =
      θ * ∑ γ, ∑ δ, ((2 / 3) * projTensor U α β * projTensor U γ δ) * dψ δ γ := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hProjMetric, htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have hη : ∑ a, ∑ b, projTensor U α a * projTensor U β b *
      (lowerIndex (dU b) a + lowerIndex (dU a) b - (2 / 3) * minkowskiMetric a b * ∑ ε, dU ε ε) =
      θ * ∑ γ, ∑ δ, (projTensor U α γ * projTensor U β δ + projTensor U α δ * projTensor U β γ -
        (2 / 3) * projTensor U α β * projTensor U γ δ) * dψ δ γ := by
    have hsp : ∀ a b, projTensor U α a * projTensor U β b * (lowerIndex (dU b) a +
        lowerIndex (dU a) b - (2 / 3) * minkowskiMetric a b * ∑ ε, dU ε ε) =
        projTensor U β b * (projTensor U α a * lowerIndex (dU b) a) +
        projTensor U α a * (projTensor U β b * lowerIndex (dU a) b) -
        (2 / 3) * (projTensor U α a * projTensor U β b * minkowskiMetric a b) * ∑ ε, dU ε ε :=
      fun a b ↦ by ring
    simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3,
      sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
  have hσ2 : ∑ a, ∑ δ, (minkowskiMetric α a * U β + minkowskiMetric β a * U α) *
      U δ * lowerIndex (dU δ) a =
      θ * ∑ γ, ∑ δ, (projTensor U α γ * U β + projTensor U β γ * U α) * U δ * dψ δ γ := by
    rw [Finset.sum_comm]
    have hcol : ∀ δ, ∑ a, (minkowskiMetric α a * U β + minkowskiMetric β a * U α) *
        U δ * lowerIndex (dU δ) a =
        θ * ∑ γ, (projTensor U α γ * U β + projTensor U β γ * U α) * U δ * dψ δ γ := fun δ ↦ by
      have ht : ∀ a, (minkowskiMetric α a * U β + minkowskiMetric β a * U α) *
          U δ * lowerIndex (dU δ) a =
          (U β * U δ) * (minkowskiMetric α a * lowerIndex (dU δ) a) +
          (U α * U δ) * (minkowskiMetric β a * lowerIndex (dU δ) a) := fun a ↦ by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, sum_minkowskiMetric_mul,
        ← lowerIndex_apply, lowerIndex_lowerIndex_apply, hdU δ, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ by ring
    simp_rw [hcol, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hχ : U α * lowerIndex dθ β + U β * lowerIndex dθ α -
      minkowskiMetric α β * ∑ δ, U δ * dθ δ =
      θ ^ 2 * ∑ γ, ∑ δ, (-(U α * U β * U γ * U δ) - projTensor U α β * U γ * U δ +
        (projTensor U α δ * U β + projTensor U β δ * U α) * U γ) * dψ δ γ := by
    have ht : ∀ x, lowerIndex dθ x = θ ^ 2 * ∑ γ, ∑ δ, minkowskiMetric x δ * U γ * dψ δ γ :=
      fun x ↦ by
        rw [lowerIndex_apply, ← sum_minkowskiMetric_mul x dθ]; simp_rw [hdθ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
    have hs3 : ∑ δ, U δ * dθ δ = θ ^ 2 * ∑ γ, ∑ δ, U γ * U δ * dψ δ γ := by
      simp_rw [hdθ, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
    have ha : ∀ (c : ℝ) (f : Fin 4 → Fin 4 → ℝ),
        c * (θ ^ 2 * ∑ γ, ∑ δ, f γ δ * dψ δ γ) =
          θ ^ 2 * ∑ γ, ∑ δ, (c * f γ δ) * dψ δ γ := fun c f ↦ by
      rw [← mul_assoc, mul_comm c (θ ^ 2), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ ↦ by ring
    rw [ht β, ht α, hs3, ha (U α), ha (U β), ha (minkowskiMetric α β), ← mul_add, ← mul_sub]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, projTensor_eq]
    congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  rw [negDeltaT_eq, hη, htr, hσ2, hχ]
  have hf1 : ∀ (c : ℝ) (f : Fin 4 → Fin 4 → ℝ),
      c * (θ * ∑ γ, ∑ δ, f γ δ * dψ δ γ) = ∑ γ, ∑ δ, (c * θ * f γ δ) * dψ δ γ := fun c f ↦ by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦
      Finset.sum_congr rfl fun δ _ ↦ by ring
  have hf2 : σ * (U α * U β * (θ * ∑ γ, ∑ δ, projTensor U γ δ * dψ δ γ) -
      θ * ∑ γ, ∑ δ, (projTensor U α γ * U β + projTensor U β γ * U α) * U δ * dψ δ γ) =
      ∑ γ, ∑ δ, (σ * θ * (U α * U β * projTensor U γ δ -
        (projTensor U α γ * U β + projTensor U β γ * U α) * U δ)) * dψ δ γ := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have hf3 : χ * (θ ^ 2 * ∑ γ, ∑ δ, (-(U α * U β * U γ * U δ) - projTensor U α β * U γ * U δ +
      (projTensor U α δ * U β + projTensor U β δ * U α) * U γ) * dψ δ γ) =
      ∑ γ, ∑ δ, (χ * θ ^ 2 * (-(U α * U β * U γ * U δ) - projTensor U α β * U γ * U δ +
        (projTensor U α δ * U β + projTensor U β δ * U α) * U γ)) * dψ δ γ := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦
      Finset.sum_congr rfl fun δ _ ↦ by ring
  rw [hf1 η, hf1 (tildeZeta * projTensor U α β), hf2, hf3]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
    rw [symbolFluid_apply]; ring

/-- Expressing `dU` and `dψ` in Godunov--Boillat gradients turns `negDeltaN` into
`unsymmSymbolN`. -/
theorem negDeltaN_eq_unsymmSymbolN (μ tildeSigma θ : ℝ) {U : Fin 4 → ℝ}
    {dU : Fin 4 → Fin 4 → ℝ} {dψ4 : Fin 4 → ℝ} {dΨ : Fin 4 → Fin 5 → ℝ}
    (hdU : ∀ δ s, dU δ s = θ * ∑ γ, projTensor U s γ * dΨ δ γ.castSucc)
    (hdψ4 : ∀ δ, dψ4 δ = dΨ δ 4) (β : Fin 4) :
    negDeltaN μ tildeSigma U dU dψ4 β =
      ∑ c : Fin 5, ∑ δ : Fin 4, unsymmSymbolN μ tildeSigma θ U β c δ * dΨ δ c := by
  have h1 : μ * lowerIndex dψ4 β = ∑ δ, unsymmSymbolN μ tildeSigma θ U β 4 δ * dΨ δ 4 := by
    simp_rw [unsymmSymbolN_last, mul_assoc, ← Finset.mul_sum, ← hdψ4, sum_minkowskiMetric_mul,
      lowerIndex_apply]
  have ha : ∑ δ, dU δ δ = ∑ γ, ∑ δ, θ * projTensor U δ γ * dΨ δ γ.castSucc := by
    simp_rw [hdU, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have hb : ∑ δ, U δ * dU δ β = ∑ γ, ∑ δ, θ * U δ * projTensor U β γ * dΨ δ γ.castSucc := by
    simp_rw [hdU, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have h2 : tildeSigma * (U β * ∑ δ, dU δ δ - ∑ δ, U δ * dU δ β) =
      ∑ γ : Fin 4, ∑ δ : Fin 4,
        unsymmSymbolN μ tildeSigma θ U β γ.castSucc δ * dΨ δ γ.castSucc := by
    rw [ha, hb]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
      rw [unsymmSymbolN_castSucc]; ring
  rw [negDeltaN_eq, Fin.sum_univ_castSucc (n := 4), show Fin.last 4 = (4 : Fin 5) from rfl,
    h1, h2, add_comm]

/-- The `(β, δ)`-symmetrized 5×5 principal symbol `B^{aβcδ}_{sym}`. -/
noncomputable def symbolFullSymm (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ)
    (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4) : ℝ :=
  (1 / 2) * (symbolFull η tildeZeta σ χ μ θ U a β c δ +
    symbolFull η tildeZeta σ χ μ θ U a δ c β)

/-- Definitional unfolding of `symbolFullSymm`. -/
theorem symbolFullSymm_def : symbolFullSymm = fun η tildeZeta σ χ μ θ U a β c δ ↦
    (1 / 2) * (symbolFull η tildeZeta σ χ μ θ U a β c δ +
      symbolFull η tildeZeta σ χ μ θ U a δ c β) := by rfl

/-- Evaluation formula for `symbolFullSymm`. -/
@[simp] theorem symbolFullSymm_apply (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ)
    (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4) :
    symbolFullSymm η tildeZeta σ χ μ θ U a β c δ =
      (1 / 2) * (symbolFull η tildeZeta σ χ μ θ U a β c δ +
        symbolFull η tildeZeta σ χ μ θ U a δ c β) := by rfl

/-- Symmetric hyperbolicity: `B^{aβcδ}_{sym}` is symmetric under exchanging `(a, c)`. -/
theorem symbolFullSymm_symm (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ)
    (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4) :
    symbolFullSymm η tildeZeta σ χ μ θ U a β c δ =
      symbolFullSymm η tildeZeta σ χ μ θ U c β a δ := by
  cases a using Fin.lastCases with
  | last => cases c using Fin.lastCases with
    | last =>
      simp only [symbolFullSymm_apply, show Fin.last 4 = (4 : Fin 5) from rfl,
        symbolFull_last_last_eq_metric, minkowskiMetric_symm]
    | cast γ =>
      simp only [symbolFullSymm_apply, show Fin.last 4 = (4 : Fin 5) from rfl,
        symbolFull_last_castSucc, symbolFull_castSucc_last]
  | cast α => cases c using Fin.lastCases with
    | last =>
      simp only [symbolFullSymm_apply, show Fin.last 4 = (4 : Fin 5) from rfl,
        symbolFull_last_castSucc, symbolFull_castSucc_last]
    | cast γ =>
      simp only [symbolFullSymm_apply, symbolFull_castSucc_castSucc, symbolFluid_apply]
      rw [projTensor_symm U α β, projTensor_symm U γ δ, projTensor_symm U γ β,
        projTensor_symm U α δ, projTensor_symm U α γ]
      ring

/-- Contracting `unsymmSymbolN` with commuting second partials equals `symbolFull` contraction. -/
theorem secondOrder_negDeltaN_div_eq_symbolFull (η tildeZeta σ χ μ tildeSigma θ : ℝ)
    (U : Fin 4 → ℝ) (d2ψ : Fin 4 → Fin 5 → Fin 4 → ℝ) (hd2 : ∀ β c δ, d2ψ β c δ = d2ψ δ c β) :
    ∑ β : Fin 4, ∑ c : Fin 5, ∑ δ : Fin 4, unsymmSymbolN μ tildeSigma θ U β c δ * d2ψ β c δ =
      ∑ β : Fin 4, ∑ c : Fin 5, ∑ δ : Fin 4,
        symbolFull η tildeZeta σ χ μ θ U 4 β c δ * d2ψ β c δ := by
  have hswap : ∀ F : Fin 4 → Fin 5 → Fin 4 → ℝ,
      ∑ β : Fin 4, ∑ c : Fin 5, ∑ δ : Fin 4, F β c δ =
        ∑ c : Fin 5, ∑ β : Fin 4, ∑ δ : Fin 4, F β c δ := fun F ↦ Finset.sum_comm
  rw [hswap, hswap, Fin.sum_univ_castSucc (n := 4), Fin.sum_univ_castSucc (n := 4)]
  congr 1
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_
    set S := ∑ β : Fin 4, ∑ δ : Fin 4,
      unsymmSymbolN μ tildeSigma θ U β γ.castSucc δ * d2ψ β γ.castSucc δ
    have hS : S + S = 0 := by
      calc S + S = (∑ β, ∑ δ, unsymmSymbolN μ tildeSigma θ U β γ.castSucc δ * d2ψ β γ.castSucc δ) +
            (∑ δ, ∑ β, unsymmSymbolN μ tildeSigma θ U β γ.castSucc δ * d2ψ β γ.castSucc δ) := by
            nth_rw 2 [Finset.sum_comm]
        _ = ∑ β, ∑ δ, (unsymmSymbolN μ tildeSigma θ U β γ.castSucc δ +
              unsymmSymbolN μ tildeSigma θ U δ γ.castSucc β) * d2ψ β γ.castSucc δ := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [hd2 δ γ.castSucc β]; ring
        _ = 0 := by simp only [unsymmSymbolN_symm_fluid, zero_mul, Finset.sum_const_zero]
    have hzero : S = 0 := by linarith
    rw [hzero]; symm
    exact Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun δ _ ↦ by
      rw [symbolFull_last_castSucc, zero_mul]
  · refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [show Fin.last 4 = (4 : Fin 5) from rfl, unsymmSymbolN_last,
      symbolFull_last_last_eq_metric]

/-- Field-level curl cancellation for a `C²` Godunov--Boillat state field `Ψ : ℝ⁴ → ℝ⁵`:
Schwarz symmetry `∂_β ∂_δ Ψ_c = ∂_δ ∂_β Ψ_c` reduces the unsymmetrized second-order divergence
contraction of `-ΔN^β` to the symmetric `B^{4βcδ}` contraction. -/
theorem secondOrder_negDeltaN_div_eq_symbolFull_of_contDiff
    (η tildeZeta σ χ μ tildeSigma θ : ℝ) (U : Fin 4 → ℝ)
    {Ψ : (Fin 4 → ℝ) → Fin 5 → ℝ} {x : Fin 4 → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ x) :
    let d2ψ : Fin 4 → Fin 5 → Fin 4 → ℝ :=
      fun β c δ ↦ fderiv ℝ (fderiv ℝ Ψ) x (Pi.single β 1) (Pi.single δ 1) c
    ∑ β : Fin 4, ∑ c : Fin 5, ∑ δ : Fin 4,
        unsymmSymbolN μ tildeSigma θ U β c δ * d2ψ β c δ =
      ∑ β : Fin 4, ∑ c : Fin 5, ∑ δ : Fin 4,
        symbolFull η tildeZeta σ χ μ θ U 4 β c δ * d2ψ β c δ := by
  intro d2ψ
  refine secondOrder_negDeltaN_div_eq_symbolFull η tildeZeta σ χ μ tildeSigma θ U d2ψ
    fun β c δ ↦ ?_
  have hsym := hΨ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  exact congrFun (hsym.eq (Pi.single β 1) (Pi.single δ 1)) c

end PrincipalSymbol

/-! ### 4. Characteristic Matrix, Orthogonal Quadratic Form, and HKM Matrices -/

section CharacteristicMatrix

/-- Characteristic 5×5 matrix `M^{ac}(ξ) = B^{aβcδ} ξ_β ξ_δ`. -/
noncomputable def symbolMat (η tildeZeta σ χ μ θ : ℝ) (U ξ : Fin 4 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun a c ↦ ∑ β : Fin 4, ∑ δ : Fin 4,
    symbolFull η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ

/-- Definitional unfolding of `symbolMat`. -/
theorem symbolMat_def : symbolMat = fun η tildeZeta σ χ μ θ U ξ ↦
    Matrix.of fun a c ↦ ∑ β : Fin 4, ∑ δ : Fin 4,
      symbolFull η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ := by rfl

/-- Entry formula for `symbolMat`. -/
@[simp] theorem symbolMat_apply (η tildeZeta σ χ μ θ : ℝ) (U ξ : Fin 4 → ℝ) (a c : Fin 5) :
    symbolMat η tildeZeta σ χ μ θ U ξ a c =
      ∑ β : Fin 4, ∑ δ : Fin 4, symbolFull η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ := by rfl

/-- Fluid 4×4 block `M_{fluid}^{αγ}(ξ) = B^{αβγδ} ξ_β ξ_δ` (for the `μ = 0` regime). -/
noncomputable def symbolFluidMat (η tildeZeta σ χ θ : ℝ) (U ξ : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α γ ↦ ∑ β : Fin 4, ∑ δ : Fin 4,
    symbolFluid η tildeZeta σ χ θ U α β γ δ * ξ β * ξ δ

/-- Definitional unfolding of `symbolFluidMat`. -/
theorem symbolFluidMat_def : symbolFluidMat = fun η tildeZeta σ χ θ U ξ ↦
    Matrix.of fun α γ ↦ ∑ β : Fin 4, ∑ δ : Fin 4,
      symbolFluid η tildeZeta σ χ θ U α β γ δ * ξ β * ξ δ := by rfl

/-- Entry formula for `symbolFluidMat`. -/
@[simp] theorem symbolFluidMat_apply (η tildeZeta σ χ θ : ℝ) (U ξ : Fin 4 → ℝ) (α γ : Fin 4) :
    symbolFluidMat η tildeZeta σ χ θ U ξ α γ =
      ∑ β : Fin 4, ∑ δ : Fin 4, symbolFluid η tildeZeta σ χ θ U α β γ δ * ξ β * ξ δ := by rfl

/-- `symbolFluidMat` is the 4×4 principal submatrix of `symbolMat`. -/
theorem symbolFluidMat_eq_submatrix (η tildeZeta σ χ μ θ : ℝ) (U ξ : Fin 4 → ℝ) :
    symbolFluidMat η tildeZeta σ χ θ U ξ =
      (symbolMat η tildeZeta σ χ μ θ U ξ).submatrix Fin.castSucc Fin.castSucc := by
  ext α γ; simp

/-- Expressing `symbolMat` entries via the symmetrized tensor `symbolFullSymm`. -/
theorem symbolMat_eq_symm (η tildeZeta σ χ μ θ : ℝ) (U ξ : Fin 4 → ℝ) (a c : Fin 5) :
    symbolMat η tildeZeta σ χ μ θ U ξ a c =
      ∑ β : Fin 4, ∑ δ : Fin 4, symbolFullSymm η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ := by
  have hcomm : ∑ β : Fin 4, ∑ δ : Fin 4, symbolFull η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ =
      ∑ β : Fin 4, ∑ δ : Fin 4, symbolFull η tildeZeta σ χ μ θ U a δ c β * ξ β * ξ δ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have havg : ∑ β, ∑ δ, symbolFullSymm η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ =
      (1 / 2) * (∑ β, ∑ δ, symbolFull η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ +
        ∑ β, ∑ δ, symbolFull η tildeZeta σ χ μ θ U a δ c β * ξ β * ξ δ) := by
    have ht : ∀ β δ, symbolFullSymm η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ =
        (1 / 2) * (symbolFull η tildeZeta σ χ μ θ U a β c δ * ξ β * ξ δ +
          symbolFull η tildeZeta σ χ μ θ U a δ c β * ξ β * ξ δ) := fun β δ ↦ by
      rw [symbolFullSymm_apply]; ring
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [symbolMat_apply, havg, ← hcomm]; ring

/-- The 5×5 characteristic matrix `symbolMat` is real symmetric (`IsHermitian`). -/
theorem symbolMat_isHermitian (η tildeZeta σ χ μ θ : ℝ) (U ξ : Fin 4 → ℝ) :
    (symbolMat η tildeZeta σ χ μ θ U ξ).IsHermitian := by
  ext a c; simp only [Matrix.conjTranspose_apply, star_trivial]
  rw [symbolMat_eq_symm _ _ _ _ _ _ U ξ c a, symbolMat_eq_symm _ _ _ _ _ _ U ξ a c]
  simp_rw [symbolFullSymm_symm]

/-- The 4×4 fluid characteristic matrix `symbolFluidMat` is real symmetric (`IsHermitian`). -/
theorem symbolFluidMat_isHermitian (η tildeZeta σ χ θ : ℝ) (U ξ : Fin 4 → ℝ) :
    (symbolFluidMat η tildeZeta σ χ θ U ξ).IsHermitian := by
  rw [symbolFluidMat_eq_submatrix (μ := 0)]
  exact (symbolMat_isHermitian η tildeZeta σ χ 0 θ U ξ).submatrix Fin.castSucc

private theorem sum_projTensor_mul_bilinear {U : Fin 4 → ℝ} (hU : IsUnitTimelike U)
    (x y : Fin 4 → ℝ) :
    ∑ α : Fin 4, ∑ β : Fin 4, projTensor U α β * lowerIndex x α * lowerIndex y β =
      minkowskiInner (velOrth U x) (velOrth U y) := by
  have h1 : ∀ α : Fin 4, ∑ β : Fin 4, projTensor U α β * lowerIndex x α * lowerIndex y β =
      lowerIndex x α * velOrth U y α := fun α ↦ by
    simp_rw [show ∀ β, projTensor U α β * lowerIndex x α * lowerIndex y β =
      lowerIndex x α * (projTensor U α β * lowerIndex y β) from fun β ↦ by ring,
      ← Finset.mul_sum, sum_projTensor_mul_lowerIndex]
  simp_rw [h1, sum_lowerIndex_mul]
  conv_lhs => rw [vel_decomp U x]
  rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_velOrth hU y, mul_zero,
    zero_add]

private theorem sum4_ag_bd (A B : Fin 4 → Fin 4 → ℝ) :
    ∑ α, ∑ γ, ∑ β, ∑ δ, A α γ * B β δ = (∑ α, ∑ γ, A α γ) * (∑ β, ∑ δ, B β δ) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private theorem sum4_ab_gd (A B : Fin 4 → Fin 4 → ℝ) :
    ∑ α, ∑ γ, ∑ β, ∑ δ, A α β * B γ δ = (∑ α, ∑ β, A α β) * (∑ γ, ∑ δ, B γ δ) := by
  have hs : ∀ α, ∑ γ, ∑ β, ∑ δ, A α β * B γ δ = ∑ β, ∑ γ, ∑ δ, A α β * B γ δ :=
    fun α ↦ Finset.sum_comm
  simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem sum4_ad_bg (A B : Fin 4 → Fin 4 → ℝ) :
    ∑ α, ∑ γ, ∑ β, ∑ δ, A α δ * B β γ = (∑ α, ∑ δ, A α δ) * (∑ β, ∑ γ, B β γ) := by
  have hs : ∀ α, ∑ γ, ∑ β, ∑ δ, A α δ * B β γ = ∑ δ, ∑ β, ∑ γ, A α δ * B β γ := fun α ↦ by
    rw [Finset.sum_comm]
    exact Eq.trans (Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm) Finset.sum_comm
  simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Universal orthogonal quadratic form identity for `symbolMat`. -/
theorem symbolMat_quadForm (η tildeZeta σ χ μ θ : ℝ) {U : Fin 4 → ℝ} (hU : IsUnitTimelike U)
    (ξ : Fin 4 → ℝ) (V : Fin 5 → ℝ) :
    let ζ := lowerIndex ξ
    let w := lowerIndex (Fin.init V)
    V ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U ξ *ᵥ V) =
      χ * θ ^ 2 * (minkowskiInner (velOrth U ζ) (velOrth U ζ) - velParallel U ζ ^ 2) *
        velParallel U w ^ 2 +
      (η * θ * minkowskiInner (velOrth U ζ) (velOrth U ζ) - σ * θ * velParallel U ζ ^ 2) *
        minkowskiInner (velOrth U w) (velOrth U w) +
      (1 / 3 * η + tildeZeta) * θ * minkowskiInner (velOrth U ζ) (velOrth U w) ^ 2 +
      μ * (minkowskiInner (velOrth U ζ) (velOrth U ζ) - velParallel U ζ ^ 2) * V 4 ^ 2 := by
  intro ζ w; set u := Fin.init V
  have hw : lowerIndex w = u := lowerIndex_lowerIndex u
  have hζ : lowerIndex ζ = ξ := lowerIndex_lowerIndex ξ
  have hu : ∑ α, U α * u α = -velParallel U w := by
    rw [← hw, sum_mul_lowerIndex, velParallel_eq]; ring
  have hξ : ∑ β, U β * ξ β = -velParallel U ζ := by
    rw [← hζ, sum_mul_lowerIndex, velParallel_eq]; ring
  have hProjUU : ∑ α, ∑ γ, projTensor U α γ * u α * u γ =
      minkowskiInner (velOrth U w) (velOrth U w) := by
    rw [← hw]; exact sum_projTensor_mul_bilinear hU w w
  have hProjXX : ∑ β, ∑ δ, projTensor U β δ * ξ β * ξ δ =
      minkowskiInner (velOrth U ζ) (velOrth U ζ) := by
    rw [← hζ]; exact sum_projTensor_mul_bilinear hU ζ ζ
  have hProjUX : ∑ α, ∑ β, projTensor U α β * u α * ξ β =
      minkowskiInner (velOrth U ζ) (velOrth U w) := by
    rw [← hw, ← hζ, sum_projTensor_mul_bilinear hU w ζ, minkowskiInner_comm]
  have hProjXU : ∑ α, ∑ β, projTensor U α β * ξ α * u β =
      minkowskiInner (velOrth U ζ) (velOrth U w) := by
    rw [← hw, ← hζ, sum_projTensor_mul_bilinear hU ζ w]
  have hgXX : ∑ β, ∑ δ, minkowskiMetric β δ * ξ β * ξ δ =
      minkowskiInner (velOrth U ζ) (velOrth U ζ) - velParallel U ζ ^ 2 := by
    rw [sum_mul_minkowskiMetric_mul, ← hζ, minkowskiInner_lowerIndex, minkowskiInner_decomp hU ζ ζ]
    ring
  have hsplit : V ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U ξ *ᵥ V) =
      (∑ α, ∑ γ, ∑ β, ∑ δ, symbolFluid η tildeZeta σ χ θ U α β γ δ * ξ β * ξ δ * u α * u γ) +
      μ * (minkowskiInner (velOrth U ζ) (velOrth U ζ) - velParallel U ζ ^ 2) * V 4 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc (n := 4),
      show Fin.last 4 = (4 : Fin 5) from rfl, symbolMat_apply, symbolFull_castSucc_castSucc,
      symbolFull_castSucc_last, symbolFull_last_castSucc, symbolFull_last_last_eq_metric,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hfl : ∑ α : Fin 4, V α.castSucc * ∑ γ : Fin 4,
        (∑ β, ∑ δ, symbolFluid η tildeZeta σ χ θ U α β γ δ * ξ β * ξ δ) * V γ.castSucc =
        ∑ α, ∑ γ, ∑ β, ∑ δ, symbolFluid η tildeZeta σ χ θ U α β γ δ * ξ β * ξ δ * u α * u γ := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
      simp only [u, Fin.init_def]; ring
    have h44 : ∑ β, ∑ δ, μ * minkowskiMetric β δ * ξ β * ξ δ =
        μ * (minkowskiInner (velOrth U ζ) (velOrth U ζ) - velParallel U ζ ^ 2) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [← hgXX]; congr 1
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
    rw [hfl, h44]; ring
  have h1 : ∑ α, ∑ γ, ∑ β, ∑ δ,
      (U α * U β * (-χ * θ ^ 2 * U γ * U δ + σ * θ * projTensor U γ δ) +
        projTensor U α β * (-χ * θ ^ 2 * U γ * U δ + tildeZeta * θ * projTensor U γ δ) +
        χ * θ ^ 2 * (projTensor U α δ * U β + projTensor U β δ * U α) * U γ -
        σ * θ * (projTensor U α γ * U β + projTensor U β γ * U α) * U δ +
        η * θ * (projTensor U α γ * projTensor U β δ + projTensor U α δ * projTensor U β γ -
          (2 / 3) * projTensor U α β * projTensor U γ δ)) * ξ β * ξ δ * u α * u γ =
      χ * θ ^ 2 * (minkowskiInner (velOrth U ζ) (velOrth U ζ) - velParallel U ζ ^ 2) *
        velParallel U w ^ 2 +
      (η * θ * minkowskiInner (velOrth U ζ) (velOrth U ζ) - σ * θ * velParallel U ζ ^ 2) *
        minkowskiInner (velOrth U w) (velOrth U w) +
      (1 / 3 * η + tildeZeta) * θ * minkowskiInner (velOrth U ζ) (velOrth U w) ^ 2 := by
    have hre : ∀ α γ β δ,
        (U α * U β * (-χ * θ ^ 2 * U γ * U δ + σ * θ * projTensor U γ δ) +
          projTensor U α β * (-χ * θ ^ 2 * U γ * U δ + tildeZeta * θ * projTensor U γ δ) +
          χ * θ ^ 2 * (projTensor U α δ * U β + projTensor U β δ * U α) * U γ -
          σ * θ * (projTensor U α γ * U β + projTensor U β γ * U α) * U δ +
          η * θ * (projTensor U α γ * projTensor U β δ + projTensor U α δ * projTensor U β γ -
            (2 / 3) * projTensor U α β * projTensor U γ δ)) * ξ β * ξ δ * u α * u γ =
        (-χ * θ ^ 2) * ((U α * u α * (U γ * u γ)) * (U β * ξ β * (U δ * ξ δ))) +
        (σ * θ) * ((U α * u α * (projTensor U γ δ * u γ * ξ δ)) * (U β * ξ β)) +
        (-χ * θ ^ 2) * ((projTensor U α β * u α * ξ β) * (U γ * u γ * (U δ * ξ δ))) +
        (tildeZeta * θ) * ((projTensor U α β * u α * ξ β) * (projTensor U γ δ * u γ * ξ δ)) +
        (χ * θ ^ 2) * ((projTensor U α δ * u α * ξ δ) * (U β * ξ β * (U γ * u γ))) +
        (χ * θ ^ 2) * ((U α * u α * (U γ * u γ)) * (projTensor U β δ * ξ β * ξ δ)) -
        (σ * θ) * ((projTensor U α γ * u α * u γ) * (U β * ξ β * (U δ * ξ δ))) -
        (σ * θ) * ((U α * u α * (U δ * ξ δ)) * (projTensor U β γ * ξ β * u γ)) +
        (η * θ) * ((projTensor U α γ * u α * u γ) * (projTensor U β δ * ξ β * ξ δ)) +
        (η * θ) * ((projTensor U α δ * u α * ξ δ) * (projTensor U β γ * ξ β * u γ)) -
        ((2 / 3) * η * θ) * ((projTensor U α β * u α * ξ β) * (projTensor U γ δ * u γ * ξ δ)) :=
      fun α γ β δ ↦ by ring
    have hconst : ∀ (c : ℝ) (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        ∑ α, ∑ γ, ∑ β, ∑ δ, c * F α γ β δ = c * ∑ α, ∑ γ, ∑ β, ∑ δ, F α γ β δ :=
      fun c F ↦ by simp_rw [← Finset.mul_sum]
    have ha1 : ∑ α, ∑ γ, ∑ β, ∑ δ, (U α * u α * (projTensor U γ δ * u γ * ξ δ)) * (U β * ξ β) =
        (-velParallel U w) * (-velParallel U ζ) * minkowskiInner (velOrth U ζ) (velOrth U w) := by
      have hs : ∀ α γ β δ, (U α * u α * (projTensor U γ δ * u γ * ξ δ)) * (U β * ξ β) =
          (U α * u α) * ((projTensor U γ δ * u γ * ξ δ) * (U β * ξ β)) := fun _ _ _ _ ↦ by ring
      simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul, hu]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hProjUX, ← Finset.mul_sum, hξ]; ring
    have ha2 : ∑ α, ∑ γ, ∑ β, ∑ δ, (U α * u α * (U δ * ξ δ)) * (projTensor U β γ * ξ β * u γ) =
        (-velParallel U w) * (-velParallel U ζ) * minkowskiInner (velOrth U ζ) (velOrth U w) := by
      have hs : ∀ α γ β δ, (U α * u α * (U δ * ξ δ)) * (projTensor U β γ * ξ β * u γ) =
          (U α * u α) * ((projTensor U β γ * ξ β * u γ) * (U δ * ξ δ)) := fun _ _ _ _ ↦ by ring
      have h2 : ∑ i, (∑ i_1, projTensor U i_1 i * ξ i_1) * u i =
          minkowskiInner (velOrth U ζ) (velOrth U w) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; exact hProjXU
      simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul, hu, hξ, h2]; ring
    have hUU : ∑ α, ∑ γ, U α * u α * (U γ * u γ) = velParallel U w ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hu]; ring
    have hUX : ∑ β, ∑ δ, U β * ξ β * (U δ * ξ δ) = velParallel U ζ ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hξ]; ring
    have h12 : ∑ γ, ∑ δ, U γ * u γ * (U δ * ξ δ) = velParallel U w * velParallel U ζ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hu, hξ]; ring
    have h13 : ∑ β, ∑ γ, U β * ξ β * (U γ * u γ) = velParallel U w * velParallel U ζ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hu, hξ]; ring
    simp_rw [hre]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [hconst]
    rw [sum4_ag_bd (fun α γ ↦ U α * u α * (U γ * u γ)) (fun β δ ↦ U β * ξ β * (U δ * ξ δ))]
    rw [sum4_ag_bd (fun α γ ↦ U α * u α * (U γ * u γ)) (fun β δ ↦ projTensor U β δ * ξ β * ξ δ)]
    rw [sum4_ag_bd (fun α γ ↦ projTensor U α γ * u α * u γ) (fun β δ ↦ U β * ξ β * (U δ * ξ δ))]
    rw [sum4_ag_bd (fun α γ ↦ projTensor U α γ * u α * u γ)
      (fun β δ ↦ projTensor U β δ * ξ β * ξ δ)]
    rw [sum4_ab_gd (fun α β ↦ projTensor U α β * u α * ξ β) (fun γ δ ↦ U γ * u γ * (U δ * ξ δ))]
    rw [sum4_ab_gd (fun α β ↦ projTensor U α β * u α * ξ β)
      (fun γ δ ↦ projTensor U γ δ * u γ * ξ δ)]
    rw [sum4_ad_bg (fun α δ ↦ projTensor U α δ * u α * ξ δ) (fun β γ ↦ U β * ξ β * (U γ * u γ))]
    rw [sum4_ad_bg (fun α δ ↦ projTensor U α δ * u α * ξ δ)
      (fun β γ ↦ projTensor U β γ * ξ β * u γ)]
    rw [ha1, ha2, hUU, hUX, h12, h13, hProjUU, hProjXX, hProjUX, hProjXU]; ring
  rw [hsplit]; simp_rw [symbolFluid_apply]; rw [h1]

/-- Universal orthogonal quadratic form identity for the 4×4 fluid block `symbolFluidMat`. -/
theorem symbolFluidMat_quadForm (η tildeZeta σ χ θ : ℝ) {U : Fin 4 → ℝ} (hU : IsUnitTimelike U)
    (ξ v : Fin 4 → ℝ) :
    let ζ := lowerIndex ξ
    let w := lowerIndex v
    v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U ξ *ᵥ v) =
      χ * θ ^ 2 * (minkowskiInner (velOrth U ζ) (velOrth U ζ) - velParallel U ζ ^ 2) *
        velParallel U w ^ 2 +
      (η * θ * minkowskiInner (velOrth U ζ) (velOrth U ζ) - σ * θ * velParallel U ζ ^ 2) *
        minkowskiInner (velOrth U w) (velOrth U w) +
      (1 / 3 * η + tildeZeta) * θ * minkowskiInner (velOrth U ζ) (velOrth U w) ^ 2 := by
  let V : Fin 5 → ℝ := Fin.snoc (α := fun _ ↦ ℝ) v 0
  have hQ := symbolMat_quadForm η tildeZeta σ χ 0 θ hU ξ V
  have hdot : V ⬝ᵥ (symbolMat η tildeZeta σ χ 0 θ U ξ *ᵥ V) =
      v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U ξ *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc (n := 4),
      V, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, zero_mul, add_zero,
      symbolFluidMat_apply, symbolMat_apply, symbolFull_castSucc_castSucc]
  have hV4 : V 4 = 0 := by
    rw [show (4 : Fin 5) = Fin.last 4 from rfl]
    simp only [V, Fin.snoc_last]
  have hVinit : Fin.init V = v := by simp only [V, Fin.init_snoc]
  rw [← hdot, hQ, hV4, hVinit]
  ring

private theorem bilinear_polarize {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (u v : n → ℝ) :
    (u + v) ⬝ᵥ (M *ᵥ (u + v)) - (u - v) ⬝ᵥ (M *ᵥ (u - v)) = 4 * (u ⬝ᵥ (M *ᵥ v)) := by
  have hsym : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
    simpa [star_trivial] using (hM.star_dotProduct_mulVec_comm u v).symm
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, hsym]
  ring

private theorem eq_of_quadForm_eq {n : Type*} [Fintype n] {M R : Matrix n n ℝ}
    (hM : M.IsHermitian) (hR : R.IsHermitian) (hQ : ∀ v, v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (R *ᵥ v)) :
    M = R := by
  classical
  have hbil : ∀ u v, u ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (R *ᵥ v) := fun u v ↦ by
    have h4 : 4 * (u ⬝ᵥ (M *ᵥ v)) = 4 * (u ⬝ᵥ (R *ᵥ v)) := by
      rw [← bilinear_polarize hM, ← bilinear_polarize hR, hQ (u + v), hQ (u - v)]
    linarith
  ext a b
  have h := hbil (Pi.single a 1) (Pi.single b 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private theorem minkowskiInner_zero_left (v : Fin 4 → ℝ) : minkowskiInner 0 v = 0 := by
  simp [minkowskiInner_apply]

private theorem rest_velOrth_normSq (V : Fin 5 → ℝ) :
    minkowskiInner (velOrth restVelocity (lowerIndex (Fin.init V)))
      (velOrth restVelocity (lowerIndex (Fin.init V))) = ∑ i : Fin 3, V i.succ.castSucc ^ 2 := by
  have he : ∀ i : Fin 3, spaceEmbed (spaceProj (lowerIndex (Fin.init V))) i.succ =
      V i.succ.castSucc := fun i ↦ by
    rw [spaceEmbed_succ, spaceProj_apply, lowerIndex_apply, Fin.init_def]
    fin_cases i <;> simp [minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
  rw [velOrth_restVelocity, minkowskiInner_apply, spaceEmbed_zero,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    he 0, he 1, he 2, Fin.sum_univ_three]
  simp only [neg_zero, zero_mul, zero_add, sq]

private theorem rest_velParallel_val (V : Fin 5 → ℝ) :
    velParallel restVelocity (lowerIndex (Fin.init V)) = -V 0 := by
  simp [velParallel_apply, lowerIndex_apply, Fin.init_def]

/-- Rest-frame timelike HKM matrix `B^{aβcδ} U_β U_δ` at `U = restVelocity`. -/
theorem symbolMat_rest_time (η tildeZeta σ χ μ θ : ℝ) :
    symbolMat η tildeZeta σ χ μ θ restVelocity (lowerIndex restVelocity) =
      Matrix.diagonal (Fin.snoc (α := fun _ ↦ ℝ)
        (Fin.cons (α := fun _ ↦ ℝ) (-χ * θ ^ 2) (fun _ : Fin 3 ↦ -σ * θ)) (-μ)) := by
  let D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (Fin.snoc (α := fun _ ↦ ℝ)
    (Fin.cons (α := fun _ ↦ ℝ) (-χ * θ ^ 2) (fun _ : Fin 3 ↦ -σ * θ)) (-μ))
  have hD : D.IsHermitian := by
    ext a c; simp only [D, Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  refine eq_of_quadForm_eq (symbolMat_isHermitian _ _ _ _ _ _ _ _) hD fun V ↦ ?_
  have hQ := symbolMat_quadForm η tildeZeta σ χ μ θ isUnitTimelike_restVelocity
    (lowerIndex restVelocity) V
  have hp : velParallel restVelocity (lowerIndex (lowerIndex restVelocity)) = 1 := by
    rw [lowerIndex_lowerIndex, velParallel_restVelocity, restVelocity_zero]
  have ho : velOrth restVelocity (lowerIndex (lowerIndex restVelocity)) = 0 := by
    rw [lowerIndex_lowerIndex, velOrth_restVelocity]
    ext α; cases α using Fin.cases <;> simp
  rw [hQ, hp, ho]
  simp_rw [minkowskiInner_zero_left]
  rw [rest_velOrth_normSq, rest_velParallel_val]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_castSucc (n := 4),
    Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ]
  rw [show Fin.last 4 = (4 : Fin 5) from rfl, show Fin.castSucc (0 : Fin 4) = 0 from rfl,
    Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-- Rest-frame spacelike HKM matrix `B^{aβcδ} N_β N_δ` at `U = restVelocity` for unit
spatial `N`. -/
theorem symbolMat_rest_space (η tildeZeta σ χ μ θ : ℝ) {N : Fin 4 → ℝ}
    (hN0 : N 0 = 0) (hN1 : ∑ k : Fin 3, N k.succ ^ 2 = 1) :
    symbolMat η tildeZeta σ χ μ θ restVelocity N =
      Matrix.of (Fin.snoc (α := fun _ ↦ Fin 5 → ℝ)
        (Fin.cons (α := fun _ ↦ Fin 5 → ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) (χ * θ ^ 2) (fun _ ↦ 0)) 0)
          (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ)
            (Fin.cons (α := fun _ ↦ ℝ) 0
              (fun j ↦ (if i = j then η * θ else 0) +
                (1 / 3 * η + tildeZeta) * θ * N i.succ * N j.succ)) 0))
        (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ 0) μ)) := by
  let R : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of (Fin.snoc (α := fun _ ↦ Fin 5 → ℝ)
      (Fin.cons (α := fun _ ↦ Fin 5 → ℝ)
        (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) (χ * θ ^ 2) (fun _ ↦ 0)) 0)
        (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.cons (α := fun _ ↦ ℝ) 0
            (fun j ↦ (if i = j then η * θ else 0) +
              (1 / 3 * η + tildeZeta) * θ * N i.succ * N j.succ)) 0))
      (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ 0) μ))
  have hR : R.IsHermitian := by
    ext a c; simp only [R, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    cases a using Fin.lastCases with
    | last => cases c using Fin.lastCases with
      | last => rfl
      | cast γ =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        cases γ using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_last]
    | cast α => cases c using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        cases α using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_last]
      | cast γ =>
        simp only [Fin.snoc_castSucc]
        cases α using Fin.cases with
        | zero => cases γ using Fin.cases with
          | zero => rfl
          | succ j => simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc]
        | succ i => cases γ using Fin.cases with
          | zero => simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc]
          | succ j =>
            simp only [Fin.cons_succ, Fin.snoc_castSucc]
            by_cases hij : i = j
            · subst hij; rfl
            · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij))]
              ring
  refine eq_of_quadForm_eq (symbolMat_isHermitian _ _ _ _ _ _ _ _) hR fun V ↦ ?_
  have hQ := symbolMat_quadForm η tildeZeta σ χ μ θ isUnitTimelike_restVelocity N V
  have hζo : velOrth restVelocity (lowerIndex N) = spaceEmbed (fun i ↦ N i.succ) := by
    ext α; cases α using Fin.cases with
    | zero => simp [hN0]
    | succ i =>
      rw [velOrth_restVelocity, spaceEmbed_succ, spaceEmbed_succ, spaceProj_apply,
        lowerIndex_apply]
      fin_cases i <;> simp [minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
  have hζn : minkowskiInner (velOrth restVelocity (lowerIndex N))
      (velOrth restVelocity (lowerIndex N)) = 1 := by
    rw [hζo, minkowskiInner_apply, spaceEmbed_zero,
      show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      spaceEmbed_succ, spaceEmbed_succ, spaceEmbed_succ]
    simpa [Fin.sum_univ_three, sq] using hN1
  have hip : minkowskiInner (velOrth restVelocity (lowerIndex N))
      (velOrth restVelocity (lowerIndex (Fin.init V))) =
      ∑ i : Fin 3, N i.succ * V i.succ.castSucc := by
    have he : ∀ i : Fin 3, spaceEmbed (spaceProj (lowerIndex (Fin.init V))) i.succ =
        V i.succ.castSucc := fun i ↦ by
      rw [spaceEmbed_succ, spaceProj_apply, lowerIndex_apply, Fin.init_def]
      fin_cases i <;> simp [minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
    rw [hζo, velOrth_restVelocity, minkowskiInner_apply, spaceEmbed_zero,
      show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      he 0, he 1, he 2]
    simp only [spaceEmbed_succ, Fin.sum_univ_three, neg_zero, zero_mul, zero_add]
  have hpζ : velParallel restVelocity (lowerIndex N) = 0 := by
    simp [lowerIndex_apply, hN0]
  rw [hQ, hpζ, hζn, rest_velOrth_normSq, hip, rest_velParallel_val]
  have hRV : V ⬝ᵥ (R *ᵥ V) = χ * θ ^ 2 * V 0 ^ 2 + η * θ * ∑ i : Fin 3, V i.succ.castSucc ^ 2 +
      (1 / 3 * η + tildeZeta) * θ * (∑ i : Fin 3, N i.succ * V i.succ.castSucc) ^ 2 +
      μ * V 4 ^ 2 := by
    simp only [R, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_castSucc (n := 4),
      Fin.snoc_last, Fin.snoc_castSucc, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ,
      zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    rw [show Fin.last 4 = (4 : Fin 5) from rfl, show Fin.castSucc (0 : Fin 4) = 0 from rfl]
    have hrow : ∀ i : Fin 3, V i.succ.castSucc * ∑ j : Fin 3,
        ((if i = j then η * θ else 0) +
          (1 / 3 * η + tildeZeta) * θ * N i.succ * N j.succ) * V j.succ.castSucc =
        η * θ * V i.succ.castSucc ^ 2 + (1 / 3 * η + tildeZeta) * θ *
          (N i.succ * V i.succ.castSucc) * ∑ j : Fin 3, N j.succ * V j.succ.castSucc := fun i ↦ by
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, mul_add, mul_assoc, ← Finset.mul_sum]; ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
  rw [hRV]; ring

end CharacteristicMatrix

attribute [nolint defsWithUnderscore] equivariantNegDeltaT equivariantNegDeltaN
  godunovCovector godunovVars symbolFluid symbolFull unsymmSymbolN symbolFullSymm
  symbolMat symbolFluidMat

end Papers.arxiv_2301_05424

end
