module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shivani Aeri, Rakesh Kumar,
Dumitru Baleanu, and Kottakkaran Sooppy Nisar, "Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models", arXiv:2306.16876 (v2),
https://arxiv.org/abs/2306.16876v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_16876.OperationalMatrix
public import Papers.arxiv_2306_16876.SingularODEs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Vieta-Lucas Wavelet Collocation, Tau, and Galerkin Numerical Schemes

This module formalizes the Vieta-Lucas wavelet operational-matrix discretization and the three
weighted-residual numerical schemes—Collocation, Tau, and Galerkin—for second-order singular
ordinary differential equations, together with general polynomial exactness at dilation level
`k = 1` and exact scheme recovery on the benchmark models from Sections 6 and 8 of Shivani Aeri,
Rakesh Kumar, Dumitru Baleanu, and Kottakkaran Sooppy Nisar, *"Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models"*, `arXiv:2306.16876v2`:

1. **Wavelet trial expansion, operational-matrix residual, and boundary conditions**:
   `waveletApprox`, `waveletResidual` (in both column-vector `mulVec` and row-vector `vecMul`
   forms), exact bridge `waveletResidual_eq_singularDiffOp_sub` and equivalence with
   `IsSingularODESolutionOn` off `dyadicBreakpoints k` (noting `0 ∈ dyadicBreakpoints k`), and
   initial/Dirichlet boundary predicates `HasWaveletIVPConditions` (characterized via right-hand
   derivative `derivWithin` on `Set.Ici 0`) and `HasWaveletBVPConditions`.
2. **Weighted residual integral and Collocation, Tau, and Galerkin schemes**:
   `weightedResidualIntegral`, dyadic Vieta-Lucas interior extremum collocation nodes
   `waveletCollocationNode` (strictly inside each dyadic cell, hence in `(0, 2)`, nonzero, off
   `dyadicBreakpoints k`, and pairwise distinct), `IsCollocationIVPSolution` /
   `IsCollocationBVPSolution`, `IsTauIVPSolution` / `IsTauBVPSolution` with explicit
   `IntervalIntegrable` guards, and the boundary-adapted Galerkin basis `galerkinBasis`,
   approximation `galerkinApprox`, residual `galerkinResidual`, and `IsGalerkinSolution`.
3. **General polynomial exactness at `k = 1` and benchmark recovery**:
   exact Collocation, Tau, and Galerkin recovery for degree-`< M` polynomial solutions on `(0, 2)`,
   instantiated on `ex3Exact` (`ζ⁴ - ζ³`) at `k = 1, M = 5` (`η = 5`), together with the general
   logarithmic transformation `Y = exp ∘ u` and operational-matrix residual `logWaveletResidual`
   establishing exact recovery of `ex4Exact` (`exp(-ζ²)`) and `ex5Exact` (`exp(ζ²)`) at
   `k = 1, M = 3` (`η = 3`).

## Main declarations

* Wavelet trial expansion, operational-matrix residual, and boundary conditions:
  `waveletApprox`, `waveletApprox_def`, `truncatedWaveletSeries_eq_waveletApprox`,
  `zero_mem_dyadicBreakpoints`, `ne_zero_of_notMem_dyadicBreakpoints`,
  `hasDerivAt_waveletApprox`, `deriv_waveletApprox`, `iteratedDeriv_waveletApprox`,
  `hasDerivWithinAt_waveletApprox_Ici`, `derivWithin_waveletApprox_Ici`,
  `waveletResidual`, `waveletResidual_def`, `waveletResidual_eq_vecMul`,
  `waveletResidual_eq_singularDiffOp_sub`, `isSingularODESolutionOn_waveletApprox_iff`,
  `HasWaveletIVPConditions`, `hasWaveletIVPConditions_iff`,
  `hasWaveletIVPConditions_iff_derivWithin`, `HasWaveletBVPConditions`,
  `hasWaveletBVPConditions_iff`, `hasDirichletBoundary_waveletApprox`.
* Weighted residual and Collocation, Tau, and Galerkin formulations:
  `weightedResidualIntegral`, `weightedResidualIntegral_def`, `waveletCollocationNode`,
  `waveletCollocationNode_def`, `waveletCollocationNode_mem_Ioo`,
  `waveletCollocationNode_mem_Ioo_zero_two`, `waveletCollocationNode_notMem_dyadicBreakpoints`,
  `waveletCollocationNode_ne_zero`, `waveletCollocationNode_injOn`,
  `IsCollocationIVPSolution`, `isCollocationIVPSolution_iff`, `IsCollocationBVPSolution`,
  `isCollocationBVPSolution_iff`, `IsTauIVPSolution`, `isTauIVPSolution_iff`,
  `IsTauBVPSolution`, `isTauBVPSolution_iff`, `galerkinBasis`, `galerkinBasis_def`,
  `galerkinApprox`, `galerkinApprox_def`, `galerkinApprox_eq_mul_waveletApprox`,
  `galerkinApprox_zero_of_eq_zero`, `hasDerivWithinAt_galerkinApprox_zero_Ici`,
  `hasDirichletBoundary_galerkinApprox`, `galerkinResidual`, `galerkinResidual_def`,
  `IsGalerkinSolution`, `isGalerkinSolution_iff`.
* General polynomial exactness and benchmark recovery:
  `waveletApprox_waveletCoeffVec_eval_of_natDegree_lt`,
  `hasWaveletIVPConditions_waveletCoeffVec_of_natDegree_lt`,
  `hasWaveletBVPConditions_waveletCoeffVec_of_natDegree_lt`,
  `waveletResidual_waveletCoeffVec_eval_eq_zero`,
  `isCollocationIVPSolution_waveletCoeffVec_of_natDegree_lt`,
  `isTauIVPSolution_waveletCoeffVec_of_natDegree_lt`,
  `isCollocationBVPSolution_waveletCoeffVec_of_natDegree_lt`,
  `isTauBVPSolution_waveletCoeffVec_of_natDegree_lt`,
  `galerkinApprox_waveletCoeffVec_eval_of_natDegree_lt`,
  `isGalerkinSolution_waveletCoeffVec_of_natDegree_lt`,
  `ex3WaveletCoeffs`, `ex3CollocationNodes`, `waveletApprox_ex3WaveletCoeffs`,
  `isCollocationIVPSolution_ex3`, `isTauIVPSolution_ex3`, `ex3GalerkinCoeffs`,
  `galerkinApprox_ex3GalerkinCoeffs`, `isGalerkinSolution_ex3`,
  `singularDiffOp_log_exp_comp`, `isSingularODESolutionOn_exp_comp_iff`,
  `logWaveletResidual`, `logWaveletResidual_def`, `singularDiffOp_exp_waveletApprox_eq`,
  `ex4LogExact`, `exp_waveletApprox_ex4`, `hasWaveletIVPConditions_ex4`,
  `logWaveletResidual_ex4_eq_zero`, `isSingularODESolutionOn_exp_waveletApprox_ex4`,
  `isCollocationIVPSolution_ex4_reduced`, `isTauIVPSolution_ex4_reduced`,
  `exp_galerkinApprox_ex4`, `ex5LogExact`, `exp_waveletApprox_ex5`,
  `hasWaveletIVPConditions_ex5`, `logWaveletResidual_ex5_eq_zero`,
  `isSingularODESolutionOn_exp_waveletApprox_ex5`,
  `isCollocationIVPSolution_ex5_reduced`, `isTauIVPSolution_ex5_reduced`,
  `exp_galerkinApprox_ex5`.

## Source correspondence

* `arXiv:2306.16876v2` (`main.tex`):
  - Section 6 (`\label{sec6}`, lines 501–603):
    - Wavelet series ansatz and operational-matrix derivatives (`\label{7d}`–`\label{7f}`,
      lines 516–528): `waveletApprox`, `truncatedWaveletSeries_eq_waveletApprox`,
      `hasDerivAt_waveletApprox`, `iteratedDeriv_waveletApprox`, `waveletResidual`,
      `waveletResidual_eq_vecMul`, `waveletResidual_eq_singularDiffOp_sub`.
    - Initial and Dirichlet boundary discretizations (`\label{7h}`–`\label{7i}`, lines 529–540):
      `HasWaveletIVPConditions`, `hasWaveletIVPConditions_iff_derivWithin`,
      `HasWaveletBVPConditions`, `hasDirichletBoundary_waveletApprox`.
    - Zero-residual exactness observation and weighted-residual equation (lines 541–548):
      `isSingularODESolutionOn_waveletApprox_iff`, `weightedResidualIntegral`, and the polynomial
      exactness theorems `waveletApprox_waveletCoeffVec_eval_of_natDegree_lt` through
      `isGalerkinSolution_waveletCoeffVec_of_natDegree_lt`.
    - Approach I — Collocation (`\label{7c0}`, lines 549–572): `waveletCollocationNode`,
      `waveletCollocationNode_mem_Ioo`, `waveletCollocationNode_mem_Ioo_zero_two`,
      `waveletCollocationNode_notMem_dyadicBreakpoints`, `waveletCollocationNode_injOn`,
      `IsCollocationIVPSolution`, `IsCollocationBVPSolution`.
    - Approach II — Tau (`\label{7g}`, lines 573–580): `IsTauIVPSolution`, `IsTauBVPSolution`.
    - Approach III — Galerkin (`\label{7g3}`, `\label{7g1}`, lines 581–601): `galerkinBasis`,
      `galerkinApprox`, `galerkinApprox_eq_mul_waveletApprox`,
      `hasDerivWithinAt_galerkinApprox_zero_Ici`, `hasDirichletBoundary_galerkinApprox`,
      `galerkinResidual`, `IsGalerkinSolution`.
  - Section 8 (`\label{sec8}`, lines 838–905):
    - Example 8.3 (`\label{ex3}`, lines 838–857, exact recovery at `η = 5`, i.e., `k = 1, M = 5`):
      `ex3WaveletCoeffs`, `ex3CollocationNodes`, `waveletApprox_ex3WaveletCoeffs`,
      `isCollocationIVPSolution_ex3`, `isTauIVPSolution_ex3`, `ex3GalerkinCoeffs`,
      `galerkinApprox_ex3GalerkinCoeffs`, `isGalerkinSolution_ex3`.
    - Example 8.4 (`\label{ex4}`, lines 868–885, exact logarithmic-transform recovery at `η = 3`,
      i.e., `k = 1, M = 3`): `singularDiffOp_log_exp_comp`, `isSingularODESolutionOn_exp_comp_iff`,
      `logWaveletResidual`, `singularDiffOp_exp_waveletApprox_eq`, `ex4LogExact`,
      `exp_waveletApprox_ex4`, `hasWaveletIVPConditions_ex4`, `logWaveletResidual_ex4_eq_zero`,
      `isSingularODESolutionOn_exp_waveletApprox_ex4`, `isCollocationIVPSolution_ex4_reduced`,
      `isTauIVPSolution_ex4_reduced`, `exp_galerkinApprox_ex4`.
    - Example 8.5 (`\label{ex5}`, lines 887–905, exact logarithmic-transform recovery at `η = 3`,
      i.e., `k = 1, M = 3`): `ex5LogExact`, `exp_waveletApprox_ex5`,
      `hasWaveletIVPConditions_ex5`, `logWaveletResidual_ex5_eq_zero`,
      `isSingularODESolutionOn_exp_waveletApprox_ex5`, `isCollocationIVPSolution_ex5_reduced`,
      `isTauIVPSolution_ex5_reduced`, `exp_galerkinApprox_ex5`.

-/

@[expose] public section

open scoped Polynomial Topology Matrix

namespace Papers.arxiv_2306_16876

/-! ### Part 1: Wavelet Trial Expansion, Operational-Matrix Residual, and Boundary Conditions -/

section WaveletTrialAndResidual

/-- Vieta-Lucas wavelet trial expansion `\bar{Y}(ζ) = Λ^T Υ(ζ)` associated with an arbitrary
coefficient vector `Λ : Fin (2 ^ (k - 1) * M) → ℝ`. -/
noncomputable def waveletApprox (k M : ℕ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) : ℝ :=
  dotProduct Λ (waveletVec k M ζ)

/-- Definitional unfolding of `waveletApprox`. -/
theorem waveletApprox_def (k M : ℕ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    waveletApprox k M Λ ζ = dotProduct Λ (waveletVec k M ζ) :=
  rfl

/-- The truncated Vieta-Lucas wavelet series of a function `Y` coincides with `waveletApprox`
evaluated at its inner-product coefficient vector `waveletCoeffVec k M Y`. -/
theorem truncatedWaveletSeries_eq_waveletApprox (k M : ℕ) (Y : ℝ → ℝ) (ζ : ℝ) :
    truncatedWaveletSeries k M Y ζ = waveletApprox k M (waveletCoeffVec k M Y) ζ := by
  rw [truncatedWaveletSeries_eq_dotProduct, waveletApprox_def]

/-- The singular endpoint `0` belongs to `dyadicBreakpoints k` at every dilation level `k : ℕ`. -/
@[simp]
theorem zero_mem_dyadicBreakpoints (k : ℕ) : (0 : ℝ) ∈ dyadicBreakpoints k := by
  rw [dyadicBreakpoints_def, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩

/-- Every point outside `dyadicBreakpoints k` is strictly nonzero. -/
theorem ne_zero_of_notMem_dyadicBreakpoints {k : ℕ} {ζ : ℝ}
    (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) : ζ ≠ 0 := by
  intro rfl
  exact hζ (Finset.mem_coe.mpr (zero_mem_dyadicBreakpoints k))

/-- First derivative `HasDerivAt` of `waveletApprox k M Λ` via `operationalMatrix k M` at every
point `ζ ∉ dyadicBreakpoints k` when `1 ≤ k`. -/
theorem hasDerivAt_waveletApprox {k M : ℕ} (hk : 1 ≤ k) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ}
    (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    HasDerivAt (waveletApprox k M Λ)
      (dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ)) ζ :=
  hasDerivAt_dotProduct_waveletVec hk Λ hζ

/-- Pointwise evaluation of `deriv (waveletApprox k M Λ) ζ` off `dyadicBreakpoints k` when
`1 ≤ k`. -/
theorem deriv_waveletApprox {k M : ℕ} (hk : 1 ≤ k) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ}
    (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    deriv (waveletApprox k M Λ) ζ =
      dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) :=
  deriv_dotProduct_waveletVec hk Λ hζ

/-- `r`-th iterated derivative of `waveletApprox k M Λ` via `operationalMatrix k M ^ r` at every
point `ζ ∉ dyadicBreakpoints k` when `1 ≤ k`. -/
theorem iteratedDeriv_waveletApprox {k M : ℕ} (hk : 1 ≤ k) (r : ℕ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    iteratedDeriv r (waveletApprox k M Λ) ζ =
      dotProduct Λ ((operationalMatrix k M ^ r) *ᵥ waveletVec k M ζ) :=
  iteratedDeriv_dotProduct_waveletVec hk r Λ hζ

/-- Universal right-hand derivative `HasDerivWithinAt` of `waveletApprox k M Λ` on `Set.Ici ζ` at
every `ζ : ℝ` when `1 ≤ k`. -/
theorem hasDerivWithinAt_waveletApprox_Ici {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    HasDerivWithinAt (waveletApprox k M Λ)
      (dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ)) (Set.Ici ζ) ζ :=
  hasDerivWithinAt_dotProduct_waveletVec_Ici hk Λ ζ

/-- Right-hand derivative `derivWithin (waveletApprox k M Λ) (Set.Ici ζ) ζ` at every `ζ : ℝ` when
`1 ≤ k`. -/
theorem derivWithin_waveletApprox_Ici {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    derivWithin (waveletApprox k M Λ) (Set.Ici ζ) ζ =
      dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) :=
  derivWithin_dotProduct_waveletVec_Ici hk Λ ζ

/-- Operational-matrix residual function
`R(ζ) = Λ^T D² Υ(ζ) + (μ / ζ) Λ^T D Υ(ζ) + f(ζ, Λ^T Υ(ζ)) - g(ζ)` for the second-order singular
differential equation `Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ)) = g(ζ)`. -/
noncomputable def waveletResidual (k M : ℕ) (μ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) : ℝ :=
  dotProduct Λ ((operationalMatrix k M ^ 2) *ᵥ waveletVec k M ζ) +
    (μ / ζ) * dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) +
    f ζ (waveletApprox k M Λ ζ) - g ζ

/-- Definitional unfolding of `waveletResidual`. -/
theorem waveletResidual_def (k M : ℕ) (μ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    waveletResidual k M μ f g Λ ζ =
      dotProduct Λ ((operationalMatrix k M ^ 2) *ᵥ waveletVec k M ζ) +
        (μ / ζ) * dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) +
        f ζ (waveletApprox k M Λ ζ) - g ζ :=
  rfl

/-- Row-vector (`vecMul`) form of `waveletResidual`, expressing `Λ^T D² Υ(ζ)` and `Λ^T D Υ(ζ)` as
`(Λ ᵥ* D²) ⬝ᵥ Υ(ζ)` and `(Λ ᵥ* D) ⬝ᵥ Υ(ζ)`. -/
theorem waveletResidual_eq_vecMul (k M : ℕ) (μ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    waveletResidual k M μ f g Λ ζ =
      dotProduct (Λ ᵥ* (operationalMatrix k M ^ 2)) (waveletVec k M ζ) +
        (μ / ζ) * dotProduct (Λ ᵥ* operationalMatrix k M) (waveletVec k M ζ) +
        f ζ (dotProduct Λ (waveletVec k M ζ)) - g ζ := by
  rw [waveletResidual_def, waveletApprox_def, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]

/-- Exact differential bridge: for `1 ≤ k` and every `ζ ∉ dyadicBreakpoints k` (which in
particular guarantees `ζ ≠ 0` since `0 ∈ dyadicBreakpoints k`), the operational-matrix residual
`waveletResidual k M μ f g Λ ζ` equals the classical singular differential residual
`singularDiffOp μ f (waveletApprox k M Λ) ζ - g ζ`. -/
theorem waveletResidual_eq_singularDiffOp_sub {k M : ℕ} (hk : 1 ≤ k) (μ : ℝ)
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ}
    (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    waveletResidual k M μ f g Λ ζ =
      singularDiffOp μ f (waveletApprox k M Λ) ζ - g ζ := by
  rw [waveletResidual_def, singularDiffOp_def, iteratedDeriv_waveletApprox hk 2 Λ hζ,
    deriv_waveletApprox hk Λ hζ]

private lemma differentiableAt_deriv_waveletApprox {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    DifferentiableAt ℝ (deriv (waveletApprox k M Λ)) ζ := by
  have hopen : IsOpen ((dyadicBreakpoints k : Set ℝ)ᶜ) :=
    (dyadicBreakpoints k).finite_toSet.isClosed.isOpen_compl
  have hev : deriv (waveletApprox k M Λ) =ᶠ[𝓝 ζ]
      waveletApprox k M (Λ ᵥ* operationalMatrix k M) := by
    filter_upwards [hopen.mem_nhds hζ] with x hx
    rw [deriv_waveletApprox hk Λ hx, waveletApprox_def, Matrix.dotProduct_mulVec]
  exact ((hasDerivAt_waveletApprox hk (Λ ᵥ* operationalMatrix k M) hζ).congr_of_eventuallyEq
    hev).differentiableAt

/-- On any set `s ⊆ ℝ` disjoint from `dyadicBreakpoints k` (`1 ≤ k`), `waveletApprox k M Λ` is a
genuine classical solution of `Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ)) = g(ζ)` on `s` if and only if
its operational-matrix residual `waveletResidual k M μ f g Λ` vanishes throughout `s`. -/
theorem isSingularODESolutionOn_waveletApprox_iff {k M : ℕ} (hk : 1 ≤ k) (μ : ℝ)
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {s : Set ℝ}
    (hs : ∀ ζ ∈ s, ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    IsSingularODESolutionOn μ f g s (waveletApprox k M Λ) ↔
      ∀ ζ ∈ s, waveletResidual k M μ f g Λ ζ = 0 := by
  rw [isSingularODESolutionOn_iff]
  constructor
  · intro ⟨_, _, hode⟩ ζ hζ
    rw [waveletResidual_eq_singularDiffOp_sub hk μ f g Λ (hs ζ hζ), hode ζ hζ, sub_self]
  · intro hres
    refine ⟨fun ζ hζ ↦ ne_zero_of_notMem_dyadicBreakpoints (hs ζ hζ), fun ζ hζ ↦ ?_,
      fun ζ hζ ↦ ?_⟩
    · exact ⟨(hasDerivAt_waveletApprox hk Λ (hs ζ hζ)).differentiableAt,
        differentiableAt_deriv_waveletApprox hk Λ (hs ζ hζ)⟩
    · have h0 := hres ζ hζ
      rw [waveletResidual_eq_singularDiffOp_sub hk μ f g Λ (hs ζ hζ)] at h0
      exact sub_eq_zero.mp h0

/-- Algebraic initial-value equations `Λ^T Υ(0) = α₀` and `Λ^T D Υ(0) = α₁` for a Vieta-Lucas
wavelet trial expansion at `ζ = 0`. -/
def HasWaveletIVPConditions (k M : ℕ) (α₀ α₁ : ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) : Prop :=
  waveletApprox k M Λ 0 = α₀ ∧ dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M 0) = α₁

@[simp, grind =]
theorem hasWaveletIVPConditions_iff {k M : ℕ} {α₀ α₁ : ℝ} {Λ : Fin (2 ^ (k - 1) * M) → ℝ} :
    HasWaveletIVPConditions k M α₀ α₁ Λ ↔
      waveletApprox k M Λ 0 = α₀ ∧
        dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M 0) = α₁ :=
  Iff.rfl

/-- For `1 ≤ k`, the algebraic initial-value equations `HasWaveletIVPConditions k M α₀ α₁ Λ` are
equivalent to `waveletApprox k M Λ 0 = α₀` together with the right-hand derivative condition
`derivWithin (waveletApprox k M Λ) (Set.Ici 0) 0 = α₁`. -/
theorem hasWaveletIVPConditions_iff_derivWithin {k M : ℕ} (hk : 1 ≤ k) (α₀ α₁ : ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) :
    HasWaveletIVPConditions k M α₀ α₁ Λ ↔
      waveletApprox k M Λ 0 = α₀ ∧ derivWithin (waveletApprox k M Λ) (Set.Ici 0) 0 = α₁ := by
  rw [hasWaveletIVPConditions_iff, derivWithin_waveletApprox_Ici hk Λ 0]

/-- Algebraic two-point Dirichlet boundary equations `Λ^T Υ(0) = β₀` and `Λ^T Υ(L) = β₁` on a
nondegenerate interval `[0, L]` strictly inside the wavelet support domain `[0, 2)`. -/
def HasWaveletBVPConditions (k M : ℕ) (L β₀ β₁ : ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) : Prop :=
  0 < L ∧ L < 2 ∧ waveletApprox k M Λ 0 = β₀ ∧ waveletApprox k M Λ L = β₁

@[simp, grind =]
theorem hasWaveletBVPConditions_iff {k M : ℕ} {L β₀ β₁ : ℝ} {Λ : Fin (2 ^ (k - 1) * M) → ℝ} :
    HasWaveletBVPConditions k M L β₀ β₁ Λ ↔
      0 < L ∧ L < 2 ∧ waveletApprox k M Λ 0 = β₀ ∧ waveletApprox k M Λ L = β₁ :=
  Iff.rfl

/-- Every coefficient vector satisfying `HasWaveletBVPConditions k M L β₀ β₁ Λ` yields a trial
function `waveletApprox k M Λ` satisfying `HasDirichletBoundary L β₀ β₁`. -/
theorem hasDirichletBoundary_waveletApprox {k M : ℕ} {L β₀ β₁ : ℝ}
    {Λ : Fin (2 ^ (k - 1) * M) → ℝ} (h : HasWaveletBVPConditions k M L β₀ β₁ Λ) :
    HasDirichletBoundary L β₀ β₁ (waveletApprox k M Λ) :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

end WaveletTrialAndResidual

/-! ### Part 2: Weighted Residual and Collocation, Tau, and Galerkin Formulations -/

section WeightedResidualSchemes

open MeasureTheory

/-- Weighted residual inner-product integral `⟨W, R⟩ = ∫_0^2 W(ζ) R(ζ) dζ` on `[0, 2]`. -/
noncomputable def weightedResidualIntegral (W R : ℝ → ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..2, W ζ * R ζ

/-- Definitional unfolding of `weightedResidualIntegral`. -/
theorem weightedResidualIntegral_def (W R : ℝ → ℝ) :
    weightedResidualIntegral W R = ∫ ζ in (0 : ℝ)..2, W ζ * R ζ :=
  rfl

/-- Interior Vieta-Lucas extremum collocation node
`ζ_{s, j} = (hatS s + vietaLucasExtremum (M - 1) j) / 2 ^ k` in the `s`-th dyadic cell at dilation
level `k` and polynomial order `M`. -/
noncomputable def waveletCollocationNode (k M s j : ℕ) : ℝ :=
  (hatS s + vietaLucasExtremum (M - 1) j) / (2 : ℝ) ^ k

/-- Definitional unfolding of `waveletCollocationNode`. -/
theorem waveletCollocationNode_def (k M s j : ℕ) :
    waveletCollocationNode k M s j =
      (hatS s + vietaLucasExtremum (M - 1) j) / (2 : ℝ) ^ k :=
  rfl

private lemma vietaLucasExtremum_mem_Ioo {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ m - 1) :
    vietaLucasExtremum m j ∈ Set.Ioo (-2 : ℝ) 2 := by
  rw [vietaLucasExtremum_def, Set.mem_Ioo]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
  set θ : ℝ := (j : ℝ) * Real.pi / (m : ℝ)
  have hθ0 : 0 < θ := div_pos (mul_pos hj_pos Real.pi_pos) hm_pos
  have hθpi : θ < Real.pi := (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])
  have hcos_gt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hθ0.le, hθpi.le⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_nonneg, le_rfl⟩) hθpi
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_nonneg⟩)
      (Set.mem_Icc.mpr ⟨hθ0.le, hθpi.le⟩) hθ0
  exact ⟨by linarith, by linarith⟩

/-- For `3 ≤ M` and `1 ≤ j ≤ M - 2`, the collocation node `waveletCollocationNode k M s j` lies
strictly in the interior `(waveletLeft k s, waveletRight k s)` of the `s`-th dyadic cell. -/
theorem waveletCollocationNode_mem_Ioo {k M s j : ℕ} (hM : 3 ≤ M) (hj1 : 1 ≤ j)
    (hj2 : j ≤ M - 2) :
    waveletCollocationNode k M s j ∈ Set.Ioo (waveletLeft k s) (waveletRight k s) := by
  have hext := vietaLucasExtremum_mem_Ioo (m := M - 1) (by omega) hj1 (by omega)
  rw [Set.mem_Ioo, waveletLeft_def, waveletRight_def, waveletCollocationNode_def]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact ⟨div_lt_div_of_pos_right (by linarith [hext.1]) h2k,
    div_lt_div_of_pos_right (by linarith [hext.2]) h2k⟩

/-- For `1 ≤ k`, `3 ≤ M`, `1 ≤ s ≤ 2 ^ (k - 1)`, and `1 ≤ j ≤ M - 2`, the collocation node
`waveletCollocationNode k M s j` lies strictly inside `(0, 2)`. -/
theorem waveletCollocationNode_mem_Ioo_zero_two {k M s j : ℕ} (hk : 1 ≤ k) (hM : 3 ≤ M)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) (hj1 : 1 ≤ j) (hj2 : j ≤ M - 2) :
    waveletCollocationNode k M s j ∈ Set.Ioo (0 : ℝ) 2 := by
  have hcell := waveletCollocationNode_mem_Ioo (k := k) (s := s) hM hj1 hj2
  have hsupp : waveletCollocationNode k M s j ∈ waveletSupport k s := by
    rw [waveletSupport_def]
    exact Set.Ioo_subset_Ico_self hcell
  have hIco := waveletSupport_subset_Ico hk hs1 hs2 hsupp
  have h0_lt : 0 < waveletCollocationNode k M s j := by
    have hL0 : 0 ≤ waveletLeft k s := by
      rw [waveletLeft_eq_div_zpow]
      have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      exact div_nonneg (by linarith) (by positivity)
    exact lt_of_le_of_lt hL0 hcell.1
  exact ⟨h0_lt, hIco.2⟩

/-- Every interior Vieta-Lucas extremum collocation node (`3 ≤ M`, `1 ≤ s`, `1 ≤ j ≤ M - 2`)
avoids all dyadic breakpoints `dyadicBreakpoints k`. -/
theorem waveletCollocationNode_notMem_dyadicBreakpoints {k M s j : ℕ} (hM : 3 ≤ M) (hs1 : 1 ≤ s)
    (hj1 : 1 ≤ j) (hj2 : j ≤ M - 2) :
    waveletCollocationNode k M s j ∉ (dyadicBreakpoints k : Set ℝ) :=
  notMem_dyadicBreakpoints_of_mem_Ioo hs1 (waveletCollocationNode_mem_Ioo hM hj1 hj2)

/-- Every interior Vieta-Lucas extremum collocation node (`3 ≤ M`, `1 ≤ s`, `1 ≤ j ≤ M - 2`) is
strictly nonzero. -/
theorem waveletCollocationNode_ne_zero {k M s j : ℕ} (hM : 3 ≤ M) (hs1 : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ M - 2) :
    waveletCollocationNode k M s j ≠ 0 :=
  ne_zero_of_notMem_dyadicBreakpoints (waveletCollocationNode_notMem_dyadicBreakpoints hM hs1 hj1
    hj2)

/-- Pairwise distinctness of the interior Vieta-Lucas extremum collocation nodes across all dyadic
cells `1 ≤ s` and extremum indices `1 ≤ j ≤ M - 2` when `3 ≤ M`. -/
theorem waveletCollocationNode_injOn (k : ℕ) {M : ℕ} (hM : 3 ≤ M) :
    Set.InjOn (fun p : ℕ × ℕ ↦ waveletCollocationNode k M p.1 p.2)
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ M - 2} := by
  rintro ⟨s₁, j₁⟩ ⟨hs₁, hj₁_lo, hj₁_hi⟩ ⟨s₂, j₂⟩ ⟨hs₂, hj₂_lo, hj₂_hi⟩ heq
  have hc₁ : waveletCollocationNode k M s₁ j₁ ∈ waveletSupport k s₁ := by
    rw [waveletSupport_def]
    exact Set.Ioo_subset_Ico_self (waveletCollocationNode_mem_Ioo hM hj₁_lo hj₁_hi)
  have hc₂ : waveletCollocationNode k M s₂ j₂ ∈ waveletSupport k s₂ := by
    rw [waveletSupport_def]
    exact Set.Ioo_subset_Ico_self (waveletCollocationNode_mem_Ioo hM hj₂_lo hj₂_hi)
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    exact (disjoint_waveletSupport hne).ne_of_mem hc₁ hc₂ heq
  subst hs_eq
  dsimp only at heq
  rw [waveletCollocationNode_def, waveletCollocationNode_def] at heq
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hext_eq : vietaLucasExtremum (M - 1) j₁ =
      vietaLucasExtremum (M - 1) j₂ := by
    have hmul := congr_arg (· * (2 : ℝ) ^ k) heq
    simp only [div_mul_cancel₀ _ h2k_ne] at hmul
    linarith
  rw [vietaLucasExtremum_def, vietaLucasExtremum_def] at hext_eq
  have hcos_eq : Real.cos ((j₁ : ℝ) * Real.pi / ((M - 1 : ℕ) : ℝ)) =
      Real.cos ((j₂ : ℝ) * Real.pi / ((M - 1 : ℕ) : ℝ)) := by linarith
  have hm_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem₁ : (j₁ : ℝ) * Real.pi / ((M - 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
    have hj₁_le : (j₁ : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact ⟨by positivity, (div_le_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hmem₂ : (j₂ : ℝ) * Real.pi / ((M - 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
    have hj₂_le : (j₂ : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact ⟨by positivity, (div_le_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have harg := Real.injOn_cos hmem₁ hmem₂ hcos_eq
  have hmul := congr_arg (· * ((M - 1 : ℕ) : ℝ)) harg
  simp only [div_mul_cancel₀ _ hm_pos.ne'] at hmul
  have hj_eq : j₁ = j₂ := Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmul)
  exact Prod.ext rfl hj_eq

/-- Vieta-Lucas wavelet collocation solution predicate (`Y_{VLWC}`) for the singular initial value
problem: the `2 ^ (k - 1) * M - 2` collocation nodes lie in `(0, 2) \ dyadicBreakpoints k`, `Λ`
satisfies `HasWaveletIVPConditions k M α₀ α₁ Λ`, and `waveletResidual k M μ f g Λ` vanishes at
each collocation node. -/
def IsCollocationIVPSolution (k M : ℕ) (μ α₀ α₁ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (nodes : Fin (2 ^ (k - 1) * M - 2) → ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) : Prop :=
  (∀ i, nodes i ∈ Set.Ioo (0 : ℝ) 2 ∧ nodes i ∉ (dyadicBreakpoints k : Set ℝ)) ∧
    HasWaveletIVPConditions k M α₀ α₁ Λ ∧
    ∀ i, waveletResidual k M μ f g Λ (nodes i) = 0

@[simp, grind =]
theorem isCollocationIVPSolution_iff {k M : ℕ} {μ α₀ α₁ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {nodes : Fin (2 ^ (k - 1) * M - 2) → ℝ} {Λ : Fin (2 ^ (k - 1) * M) → ℝ} :
    IsCollocationIVPSolution k M μ α₀ α₁ f g nodes Λ ↔
      (∀ i, nodes i ∈ Set.Ioo (0 : ℝ) 2 ∧ nodes i ∉ (dyadicBreakpoints k : Set ℝ)) ∧
        HasWaveletIVPConditions k M α₀ α₁ Λ ∧
        ∀ i, waveletResidual k M μ f g Λ (nodes i) = 0 :=
  Iff.rfl

/-- Vieta-Lucas wavelet collocation solution predicate (`Y_{VLWC}`) for the singular Dirichlet
boundary value problem on `[0, L]`. -/
def IsCollocationBVPSolution (k M : ℕ) (μ L β₀ β₁ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (nodes : Fin (2 ^ (k - 1) * M - 2) → ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) : Prop :=
  (∀ i, nodes i ∈ Set.Ioo (0 : ℝ) 2 ∧ nodes i ∉ (dyadicBreakpoints k : Set ℝ)) ∧
    HasWaveletBVPConditions k M L β₀ β₁ Λ ∧
    ∀ i, waveletResidual k M μ f g Λ (nodes i) = 0

@[simp, grind =]
theorem isCollocationBVPSolution_iff {k M : ℕ} {μ L β₀ β₁ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {nodes : Fin (2 ^ (k - 1) * M - 2) → ℝ} {Λ : Fin (2 ^ (k - 1) * M) → ℝ} :
    IsCollocationBVPSolution k M μ L β₀ β₁ f g nodes Λ ↔
      (∀ i, nodes i ∈ Set.Ioo (0 : ℝ) 2 ∧ nodes i ∉ (dyadicBreakpoints k : Set ℝ)) ∧
        HasWaveletBVPConditions k M L β₀ β₁ Λ ∧
        ∀ i, waveletResidual k M μ f g Λ (nodes i) = 0 :=
  Iff.rfl

/-- Vieta-Lucas wavelet Tau solution predicate (`Y_{VLWT}`) for the singular initial value problem:
`Λ` satisfies `HasWaveletIVPConditions k M α₀ α₁ Λ` and `waveletResidual k M μ f g Λ` is
interval-integrable and orthogonal on `[0, 2]` to the first `2 ^ (k - 1) * M - 2` wavelets
(`i.1 + 2 < 2 ^ (k - 1) * M`). -/
def IsTauIVPSolution (k M : ℕ) (μ α₀ α₁ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) : Prop :=
  HasWaveletIVPConditions k M α₀ α₁ Λ ∧
    ∀ i : Fin (2 ^ (k - 1) * M), i.1 + 2 < 2 ^ (k - 1) * M →
      IntervalIntegrable (fun ζ ↦ waveletVec k M ζ i * waveletResidual k M μ f g Λ ζ)
        MeasureTheory.volume 0 2 ∧
      weightedResidualIntegral (fun ζ ↦ waveletVec k M ζ i) (waveletResidual k M μ f g Λ) = 0

@[simp, grind =]
theorem isTauIVPSolution_iff {k M : ℕ} {μ α₀ α₁ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {Λ : Fin (2 ^ (k - 1) * M) → ℝ} :
    IsTauIVPSolution k M μ α₀ α₁ f g Λ ↔
      HasWaveletIVPConditions k M α₀ α₁ Λ ∧
        ∀ i : Fin (2 ^ (k - 1) * M), i.1 + 2 < 2 ^ (k - 1) * M →
          IntervalIntegrable (fun ζ ↦ waveletVec k M ζ i * waveletResidual k M μ f g Λ ζ)
            MeasureTheory.volume 0 2 ∧
          weightedResidualIntegral (fun ζ ↦ waveletVec k M ζ i)
            (waveletResidual k M μ f g Λ) = 0 :=
  Iff.rfl

/-- Vieta-Lucas wavelet Tau solution predicate (`Y_{VLWT}`) for the singular Dirichlet boundary
value problem on `[0, L]`. -/
def IsTauBVPSolution (k M : ℕ) (μ L β₀ β₁ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) : Prop :=
  HasWaveletBVPConditions k M L β₀ β₁ Λ ∧
    ∀ i : Fin (2 ^ (k - 1) * M), i.1 + 2 < 2 ^ (k - 1) * M →
      IntervalIntegrable (fun ζ ↦ waveletVec k M ζ i * waveletResidual k M μ f g Λ ζ)
        MeasureTheory.volume 0 2 ∧
      weightedResidualIntegral (fun ζ ↦ waveletVec k M ζ i) (waveletResidual k M μ f g Λ) = 0

@[simp, grind =]
theorem isTauBVPSolution_iff {k M : ℕ} {μ L β₀ β₁ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {Λ : Fin (2 ^ (k - 1) * M) → ℝ} :
    IsTauBVPSolution k M μ L β₀ β₁ f g Λ ↔
      HasWaveletBVPConditions k M L β₀ β₁ Λ ∧
        ∀ i : Fin (2 ^ (k - 1) * M), i.1 + 2 < 2 ^ (k - 1) * M →
          IntervalIntegrable (fun ζ ↦ waveletVec k M ζ i * waveletResidual k M μ f g Λ ζ)
            MeasureTheory.volume 0 2 ∧
          weightedResidualIntegral (fun ζ ↦ waveletVec k M ζ i)
            (waveletResidual k M μ f g Λ) = 0 :=
  Iff.rfl

/-- Boundary-adapted Galerkin basis vector `Ψ(ζ) = ν(ζ) Υ(ζ)` formed by multiplying the wavelet
vector `waveletVec k M ζ` by a boundary-enforcing multiplier function `ν : ℝ → ℝ`. -/
noncomputable def galerkinBasis (k M : ℕ) (ν : ℝ → ℝ) (ζ : ℝ)
    (idx : Fin (2 ^ (k - 1) * M)) : ℝ :=
  ν ζ * waveletVec k M ζ idx

/-- Definitional unfolding of `galerkinBasis`. -/
theorem galerkinBasis_def (k M : ℕ) (ν : ℝ → ℝ) (ζ : ℝ) (idx : Fin (2 ^ (k - 1) * M)) :
    galerkinBasis k M ν ζ idx = ν ζ * waveletVec k M ζ idx :=
  rfl

/-- Vieta-Lucas wavelet Galerkin trial series `Y_{VLWG}(ζ) = Λ^T Ψ(ζ)`. -/
noncomputable def galerkinApprox (k M : ℕ) (ν : ℝ → ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ)
    (ζ : ℝ) : ℝ :=
  dotProduct Λ (galerkinBasis k M ν ζ)

/-- Definitional unfolding of `galerkinApprox`. -/
theorem galerkinApprox_def (k M : ℕ) (ν : ℝ → ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    galerkinApprox k M ν Λ ζ = dotProduct Λ (galerkinBasis k M ν ζ) :=
  rfl

/-- Factorization `galerkinApprox k M ν Λ ζ = ν ζ * waveletApprox k M Λ ζ`. -/
@[simp, grind =]
theorem galerkinApprox_eq_mul_waveletApprox (k M : ℕ) (ν : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    galerkinApprox k M ν Λ ζ = ν ζ * waveletApprox k M Λ ζ := by
  rw [galerkinApprox_def, waveletApprox_def, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [galerkinBasis_def]
  ring

/-- Whenever `ν 0 = 0`, every Galerkin trial function `galerkinApprox k M ν Λ` vanishes at `0`. -/
theorem galerkinApprox_zero_of_eq_zero (k M : ℕ) {ν : ℝ → ℝ} (hν : ν 0 = 0)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) :
    galerkinApprox k M ν Λ 0 = 0 := by
  rw [galerkinApprox_eq_mul_waveletApprox, hν, zero_mul]

/-- Whenever `1 ≤ k`, `ν 0 = 0`, and `HasDerivWithinAt ν 0 (Set.Ici 0) 0`, every Galerkin trial
function `galerkinApprox k M ν Λ` automatically satisfies homogeneous initial value and right-hand
slope conditions at `ζ = 0`. -/
theorem hasDerivWithinAt_galerkinApprox_zero_Ici {k M : ℕ} (hk : 1 ≤ k) {ν : ℝ → ℝ}
    (hν0 : ν 0 = 0) (hν' : HasDerivWithinAt ν 0 (Set.Ici 0) 0)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) :
    HasDerivWithinAt (galerkinApprox k M ν Λ) 0 (Set.Ici 0) 0 := by
  have hmul := hν'.mul (hasDerivWithinAt_waveletApprox_Ici hk Λ 0)
  rw [zero_mul, hν0, zero_mul, add_zero] at hmul
  exact hmul.congr (fun ζ _ ↦ galerkinApprox_eq_mul_waveletApprox k M ν Λ ζ)
    (galerkinApprox_eq_mul_waveletApprox k M ν Λ 0)

/-- Whenever `0 < L`, `ν 0 = 0`, and `ν L = 0`, every Galerkin trial function
`galerkinApprox k M ν Λ` automatically satisfies homogeneous Dirichlet boundary conditions on
`[0, L]`. -/
theorem hasDirichletBoundary_galerkinApprox (k M : ℕ) {L : ℝ} (hL : 0 < L) {ν : ℝ → ℝ}
    (hν0 : ν 0 = 0) (hνL : ν L = 0) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) :
    HasDirichletBoundary L 0 0 (galerkinApprox k M ν Λ) := by
  refine ⟨hL, galerkinApprox_zero_of_eq_zero k M hν0 Λ, ?_⟩
  rw [galerkinApprox_eq_mul_waveletApprox, hνL, zero_mul]

/-- Differential residual `singularDiffOp μ f (galerkinApprox k M ν Λ) ζ - g ζ` of the Galerkin
trial expansion `galerkinApprox k M ν Λ`. -/
noncomputable def galerkinResidual (k M : ℕ) (μ : ℝ) (f : ℝ → ℝ → ℝ) (g ν : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) : ℝ :=
  singularDiffOp μ f (galerkinApprox k M ν Λ) ζ - g ζ

/-- Definitional unfolding of `galerkinResidual`. -/
theorem galerkinResidual_def (k M : ℕ) (μ : ℝ) (f : ℝ → ℝ → ℝ) (g ν : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    galerkinResidual k M μ f g ν Λ ζ =
      singularDiffOp μ f (galerkinApprox k M ν Λ) ζ - g ζ :=
  rfl

/-- Vieta-Lucas wavelet Galerkin solution predicate (`Y_{VLWG}`): for every basis index
`i : Fin (2 ^ (k - 1) * M)`, the product of `galerkinBasis k M ν · i` with the interior residual
`Set.indicator (Set.Ioo 0 2) (galerkinResidual k M μ f g ν Λ)` is interval-integrable on `0..2`
and has vanishing integral. -/
def IsGalerkinSolution (k M : ℕ) (μ : ℝ) (f : ℝ → ℝ → ℝ) (g ν : ℝ → ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) : Prop :=
  ∀ i : Fin (2 ^ (k - 1) * M),
    IntervalIntegrable
      (fun ζ ↦ galerkinBasis k M ν ζ i *
        Set.indicator (Set.Ioo 0 2) (galerkinResidual k M μ f g ν Λ) ζ)
      MeasureTheory.volume 0 2 ∧
    (∫ ζ in (0 : ℝ)..2,
      galerkinBasis k M ν ζ i *
        Set.indicator (Set.Ioo 0 2) (galerkinResidual k M μ f g ν Λ) ζ) = 0

@[simp, grind =]
theorem isGalerkinSolution_iff {k M : ℕ} {μ : ℝ} {f : ℝ → ℝ → ℝ} {g ν : ℝ → ℝ}
    {Λ : Fin (2 ^ (k - 1) * M) → ℝ} :
    IsGalerkinSolution k M μ f g ν Λ ↔
      ∀ i : Fin (2 ^ (k - 1) * M),
        IntervalIntegrable
          (fun ζ ↦ galerkinBasis k M ν ζ i *
            Set.indicator (Set.Ioo 0 2) (galerkinResidual k M μ f g ν Λ) ζ)
          MeasureTheory.volume 0 2 ∧
        (∫ ζ in (0 : ℝ)..2,
          galerkinBasis k M ν ζ i *
            Set.indicator (Set.Ioo 0 2) (galerkinResidual k M μ f g ν Λ) ζ) = 0 :=
  Iff.rfl

end WeightedResidualSchemes

/-! ### Part 3: General Polynomial Exactness at `k = 1` -/

section PolynomialExactnessOfSchemes

open MeasureTheory

private lemma intervalIntegrable_and_integral_eq_zero_of_eq_zero_on_Ioo {h : ℝ → ℝ}
    (hh : ∀ ζ ∈ Set.Ioo (0 : ℝ) 2, h ζ = 0) :
    IntervalIntegrable h volume 0 2 ∧ (∫ ζ in (0 : ℝ)..2, h ζ) = 0 := by
  have hae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 2)] h := by
    have hnot2 : ∀ᵐ ζ ∂volume, ζ ≠ (2 : ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton (2 : ℝ))
    filter_upwards [ae_restrict_of_ae hnot2, self_mem_ae_restrict measurableSet_Ioc] with ζ hne hIoc
    exact (hh ζ ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne⟩).symm
  have hint_on : IntegrableOn h (Set.Ioc (0 : ℝ) 2) volume :=
    (integrable_zero ℝ ℝ (volume.restrict (Set.Ioc (0 : ℝ) 2))).congr hae
  have hle : (0 : ℝ) ≤ 2 := by norm_num
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hint_on, ?_⟩
  rw [intervalIntegral.integral_of_le hle, integral_congr_ae hae.symm, integral_zero]

private lemma notMem_dyadicBreakpoints_one_of_mem_Ioo {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 2) :
    ζ ∉ (dyadicBreakpoints 1 : Set ℝ) := by
  rw [dyadicBreakpoints_one]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or]
  exact ⟨hζ.1.ne', hζ.2.ne⟩

/-- At dilation level `k = 1`, `waveletApprox 1 M` evaluated at the inner-product coefficient
vector `waveletCoeffVec 1 M (fun x ↦ P.eval x)` reproduces `P.eval` identically on `[0, 2)`
whenever `P ≠ 0 → P.natDegree < M`. -/
theorem waveletApprox_waveletCoeffVec_eval_of_natDegree_lt {M : ℕ} {P : ℝ[X]}
    (hP : P ≠ 0 → P.natDegree < M) {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    waveletApprox 1 M (waveletCoeffVec 1 M (fun x ↦ P.eval x)) ζ = P.eval ζ := by
  rw [waveletApprox_def, ← eval_eq_dotProduct_waveletCoeffVec_of_natDegree_lt hP hζ]

/-- For every polynomial `P : ℝ[X]` with `P ≠ 0 → P.natDegree < M`, `P.eval 0 = α₀`, and
`(Polynomial.derivative P).eval 0 = α₁`, the wavelet coefficient vector
`waveletCoeffVec 1 M (fun x ↦ P.eval x)` satisfies `HasWaveletIVPConditions 1 M α₀ α₁`. -/
theorem hasWaveletIVPConditions_waveletCoeffVec_of_natDegree_lt {M : ℕ} {P : ℝ[X]}
    (hP : P ≠ 0 → P.natDegree < M) {α₀ α₁ : ℝ} (h0 : P.eval 0 = α₀)
    (h1 : (Polynomial.derivative P).eval 0 = α₁) :
    HasWaveletIVPConditions 1 M α₀ α₁ (waveletCoeffVec 1 M (fun x ↦ P.eval x)) := by
  rw [hasWaveletIVPConditions_iff_derivWithin (by decide : 1 ≤ 1)]
  have hmem0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  refine ⟨(waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hP hmem0).trans h0, ?_⟩
  have hnhds : Set.Ico (0 : ℝ) 2 ∈ 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ) := by
    rw [← Set.Ici_inter_Iio]
    exact Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 2)))
  have hev : waveletApprox 1 M (waveletCoeffVec 1 M (fun x ↦ P.eval x)) =ᶠ[𝓝[Set.Ici 0] 0]
      fun x ↦ P.eval x := by
    filter_upwards [hnhds] with x hx
    exact waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hP hx
  have hd : HasDerivWithinAt (waveletApprox 1 M (waveletCoeffVec 1 M (fun x ↦ P.eval x)))
      ((Polynomial.derivative P).eval 0) (Set.Ici 0) 0 :=
    (P.hasDerivAt 0).hasDerivWithinAt.congr_of_eventuallyEq hev
      (waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hP hmem0)
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl)), h1]

/-- For every polynomial `P : ℝ[X]` with `P ≠ 0 → P.natDegree < M` and `0 < L < 2`, if
`P.eval 0 = β₀` and `P.eval L = β₁`, then `waveletCoeffVec 1 M (fun x ↦ P.eval x)` satisfies
`HasWaveletBVPConditions 1 M L β₀ β₁`. -/
theorem hasWaveletBVPConditions_waveletCoeffVec_of_natDegree_lt {M : ℕ} {P : ℝ[X]}
    (hP : P ≠ 0 → P.natDegree < M) {L β₀ β₁ : ℝ} (hL0 : 0 < L) (hL2 : L < 2)
    (h0 : P.eval 0 = β₀) (hL : P.eval L = β₁) :
    HasWaveletBVPConditions 1 M L β₀ β₁ (waveletCoeffVec 1 M (fun x ↦ P.eval x)) :=
  ⟨hL0, hL2,
    (waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hP ⟨le_rfl, by norm_num⟩).trans h0,
    (waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hP ⟨hL0.le, hL2⟩).trans hL⟩

/-- If `P : ℝ[X]` satisfies `P ≠ 0 → P.natDegree < M` and `fun x ↦ P.eval x` solves the singular
ODE on `(0, 2)`, then `waveletResidual 1 M μ f g (waveletCoeffVec 1 M (fun x ↦ P.eval x))`
vanishes identically on `(0, 2)`. -/
theorem waveletResidual_waveletCoeffVec_eval_eq_zero {M : ℕ} {μ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {P : ℝ[X]} (hP : P ≠ 0 → P.natDegree < M)
    (hode : IsSingularODESolutionOn μ f g (Set.Ioo 0 2) (fun x ↦ P.eval x)) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) 2) :
    waveletResidual 1 M μ f g (waveletCoeffVec 1 M (fun x ↦ P.eval x)) ζ = 0 := by
  set Λ := waveletCoeffVec 1 M (fun x ↦ P.eval x)
  rw [waveletResidual_eq_singularDiffOp_sub (by decide : 1 ≤ 1) μ f g Λ
    (notMem_dyadicBreakpoints_one_of_mem_Ioo hζ)]
  have hev : waveletApprox 1 M Λ =ᶠ[𝓝 ζ] fun x ↦ P.eval x := by
    filter_upwards [isOpen_Ioo.mem_nhds hζ] with x hx
    exact waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hP (Set.Ioo_subset_Ico_self hx)
  rw [singularDiffOp_def, hev.iteratedDeriv_eq 2, hev.deriv_eq,
    waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hP (Set.Ioo_subset_Ico_self hζ),
    ← singularDiffOp_def, hode.2.2 ζ hζ, sub_self]

/-- Exactness of the `k = 1` Vieta-Lucas wavelet collocation IVP scheme on polynomials of degree
`< M`: for any interior collocation nodes in `(0, 2)`, `waveletCoeffVec 1 M (fun x ↦ P.eval x)` is
an exact `IsCollocationIVPSolution`. -/
theorem isCollocationIVPSolution_waveletCoeffVec_of_natDegree_lt {M : ℕ} {μ α₀ α₁ : ℝ}
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {P : ℝ[X]} (hP : P ≠ 0 → P.natDegree < M)
    (hode : IsSingularODESolutionOn μ f g (Set.Ioo 0 2) (fun x ↦ P.eval x))
    (h0 : P.eval 0 = α₀) (h1 : (Polynomial.derivative P).eval 0 = α₁)
    {nodes : Fin (2 ^ (1 - 1) * M - 2) → ℝ} (hnodes : ∀ i, nodes i ∈ Set.Ioo (0 : ℝ) 2) :
    IsCollocationIVPSolution 1 M μ α₀ α₁ f g nodes
      (waveletCoeffVec 1 M (fun x ↦ P.eval x)) :=
  ⟨fun i ↦ ⟨hnodes i, notMem_dyadicBreakpoints_one_of_mem_Ioo (hnodes i)⟩,
    hasWaveletIVPConditions_waveletCoeffVec_of_natDegree_lt hP h0 h1,
    fun i ↦ waveletResidual_waveletCoeffVec_eval_eq_zero hP hode (hnodes i)⟩

/-- Exactness of the `k = 1` Vieta-Lucas wavelet Tau IVP scheme on polynomials of degree `< M`. -/
theorem isTauIVPSolution_waveletCoeffVec_of_natDegree_lt {M : ℕ} {μ α₀ α₁ : ℝ} {f : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} {P : ℝ[X]} (hP : P ≠ 0 → P.natDegree < M)
    (hode : IsSingularODESolutionOn μ f g (Set.Ioo 0 2) (fun x ↦ P.eval x))
    (h0 : P.eval 0 = α₀) (h1 : (Polynomial.derivative P).eval 0 = α₁) :
    IsTauIVPSolution 1 M μ α₀ α₁ f g (waveletCoeffVec 1 M (fun x ↦ P.eval x)) := by
  refine ⟨hasWaveletIVPConditions_waveletCoeffVec_of_natDegree_lt hP h0 h1, fun i _ ↦ ?_⟩
  rw [weightedResidualIntegral_def]
  refine intervalIntegrable_and_integral_eq_zero_of_eq_zero_on_Ioo fun ζ hζ ↦ ?_
  rw [waveletResidual_waveletCoeffVec_eval_eq_zero hP hode hζ, mul_zero]

/-- Exactness of the `k = 1` Vieta-Lucas wavelet collocation Dirichlet BVP scheme on polynomials of
degree `< M`. -/
theorem isCollocationBVPSolution_waveletCoeffVec_of_natDegree_lt {M : ℕ} {μ L β₀ β₁ : ℝ}
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {P : ℝ[X]} (hP : P ≠ 0 → P.natDegree < M)
    (hode : IsSingularODESolutionOn μ f g (Set.Ioo 0 2) (fun x ↦ P.eval x))
    (hL0 : 0 < L) (hL2 : L < 2) (h0 : P.eval 0 = β₀) (hL : P.eval L = β₁)
    {nodes : Fin (2 ^ (1 - 1) * M - 2) → ℝ} (hnodes : ∀ i, nodes i ∈ Set.Ioo (0 : ℝ) 2) :
    IsCollocationBVPSolution 1 M μ L β₀ β₁ f g nodes
      (waveletCoeffVec 1 M (fun x ↦ P.eval x)) :=
  ⟨fun i ↦ ⟨hnodes i, notMem_dyadicBreakpoints_one_of_mem_Ioo (hnodes i)⟩,
    hasWaveletBVPConditions_waveletCoeffVec_of_natDegree_lt hP hL0 hL2 h0 hL,
    fun i ↦ waveletResidual_waveletCoeffVec_eval_eq_zero hP hode (hnodes i)⟩

/-- Exactness of the `k = 1` Vieta-Lucas wavelet Tau Dirichlet BVP scheme on polynomials of degree
`< M`. -/
theorem isTauBVPSolution_waveletCoeffVec_of_natDegree_lt {M : ℕ} {μ L β₀ β₁ : ℝ} {f : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} {P : ℝ[X]} (hP : P ≠ 0 → P.natDegree < M)
    (hode : IsSingularODESolutionOn μ f g (Set.Ioo 0 2) (fun x ↦ P.eval x))
    (hL0 : 0 < L) (hL2 : L < 2) (h0 : P.eval 0 = β₀) (hL : P.eval L = β₁) :
    IsTauBVPSolution 1 M μ L β₀ β₁ f g (waveletCoeffVec 1 M (fun x ↦ P.eval x)) := by
  refine ⟨hasWaveletBVPConditions_waveletCoeffVec_of_natDegree_lt hP hL0 hL2 h0 hL, fun i _ ↦ ?_⟩
  rw [weightedResidualIntegral_def]
  refine intervalIntegrable_and_integral_eq_zero_of_eq_zero_on_Ioo fun ζ hζ ↦ ?_
  rw [waveletResidual_waveletCoeffVec_eval_eq_zero hP hode hζ, mul_zero]

/-- Exact `[0, 2)` reproduction of `ν(ζ) * Q.eval ζ` by `galerkinApprox 1 M ν` when `Q` has degree
`< M`. -/
theorem galerkinApprox_waveletCoeffVec_eval_of_natDegree_lt {M : ℕ} (ν : ℝ → ℝ) {Q : ℝ[X]}
    (hQ : Q ≠ 0 → Q.natDegree < M) {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    galerkinApprox 1 M ν (waveletCoeffVec 1 M (fun x ↦ Q.eval x)) ζ = ν ζ * Q.eval ζ := by
  rw [galerkinApprox_eq_mul_waveletApprox,
    waveletApprox_waveletCoeffVec_eval_of_natDegree_lt hQ hζ]

/-- Exactness of the `k = 1` Vieta-Lucas wavelet Galerkin scheme whenever the exact solution on
`(0, 2)` factors as `ν(x) * Q.eval x` with `Q.natDegree < M`. -/
theorem isGalerkinSolution_waveletCoeffVec_of_natDegree_lt {M : ℕ} {μ : ℝ} {f : ℝ → ℝ → ℝ}
    {g ν : ℝ → ℝ} {Q : ℝ[X]} (hQ : Q ≠ 0 → Q.natDegree < M)
    (hode : IsSingularODESolutionOn μ f g (Set.Ioo 0 2) (fun x ↦ ν x * Q.eval x)) :
    IsGalerkinSolution 1 M μ f g ν (waveletCoeffVec 1 M (fun x ↦ Q.eval x)) := by
  intro i
  set Λ := waveletCoeffVec 1 M (fun x ↦ Q.eval x)
  have hres_zero : ∀ ζ ∈ Set.Ioo (0 : ℝ) 2, galerkinResidual 1 M μ f g ν Λ ζ = 0 := by
    intro ζ hζ
    have hev : galerkinApprox 1 M ν Λ =ᶠ[𝓝 ζ] fun x ↦ ν x * Q.eval x := by
      filter_upwards [isOpen_Ioo.mem_nhds hζ] with x hx
      exact galerkinApprox_waveletCoeffVec_eval_of_natDegree_lt ν hQ (Set.Ioo_subset_Ico_self hx)
    rw [galerkinResidual_def, singularDiffOp_def, hev.iteratedDeriv_eq 2, hev.deriv_eq,
      galerkinApprox_waveletCoeffVec_eval_of_natDegree_lt ν hQ (Set.Ioo_subset_Ico_self hζ),
      ← singularDiffOp_def, hode.2.2 ζ hζ, sub_self]
  have hfun_zero : (fun ζ ↦ galerkinBasis 1 M ν ζ i *
        Set.indicator (Set.Ioo 0 2) (galerkinResidual 1 M μ f g ν Λ) ζ) = fun _ ↦ 0 := by
    ext ζ
    by_cases hζ : ζ ∈ Set.Ioo (0 : ℝ) 2
    · rw [Set.indicator_of_mem hζ, hres_zero ζ hζ, mul_zero]
    · rw [Set.indicator_of_notMem hζ, mul_zero]
  rw [hfun_zero]
  exact ⟨intervalIntegrable_const, intervalIntegral.integral_zero⟩

end PolynomialExactnessOfSchemes

/-! ### Part 4: Concrete Benchmark Recovery (`ex3Exact`, `ex4Exact`, `ex5Exact`) -/

section BenchmarkSchemeRecovery

open MeasureTheory

/-- Exact `k = 1, M = 5` (`η = 5`) Vieta-Lucas wavelet coefficient vector of the quartic
Emden–Fowler benchmark solution `ex3Exact` (`ζ⁴ - ζ³`). -/
noncomputable def ex3WaveletCoeffs : Fin (2 ^ (1 - 1) * 5) → ℝ :=
  waveletCoeffVec 1 5 ex3Exact

/-- Definitional unfolding of `ex3WaveletCoeffs`. -/
theorem ex3WaveletCoeffs_def : ex3WaveletCoeffs = waveletCoeffVec 1 5 ex3Exact :=
  rfl

/-- Interior Vieta-Lucas extremum collocation nodes `ζ_{1, 1}, ζ_{1, 2}, ζ_{1, 3}` in `(0, 2)` at
`k = 1, M = 5` (`η = 5`). -/
noncomputable def ex3CollocationNodes : Fin (2 ^ (1 - 1) * 5 - 2) → ℝ :=
  fun i ↦ waveletCollocationNode 1 5 1 (i.1 + 1)

/-- Definitional unfolding of `ex3CollocationNodes`. -/
theorem ex3CollocationNodes_def :
    ex3CollocationNodes = fun i ↦ waveletCollocationNode 1 5 1 (i.1 + 1) :=
  rfl

/-- Every collocation node in `ex3CollocationNodes` lies strictly inside `(0, 2)`. -/
theorem ex3CollocationNodes_mem_Ioo (i : Fin (2 ^ (1 - 1) * 5 - 2)) :
    ex3CollocationNodes i ∈ Set.Ioo (0 : ℝ) 2 :=
  waveletCollocationNode_mem_Ioo_zero_two (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)

/-- The three collocation nodes `ex3CollocationNodes` at `k = 1, M = 5` are pairwise distinct. -/
theorem ex3CollocationNodes_injective : Function.Injective ex3CollocationNodes := by
  intro i₁ i₂ heq
  have heq' : waveletCollocationNode 1 5 1 (i₁.1 + 1) =
      waveletCollocationNode 1 5 1 (i₂.1 + 1) := by
    simpa only [ex3CollocationNodes_def] using heq
  have hinj := @waveletCollocationNode_injOn 1 5 (by decide)
    (1, i₁.1 + 1) ⟨le_rfl, by omega, by omega⟩
    (1, i₂.1 + 1) ⟨le_rfl, by omega, by omega⟩ heq'
  have hval : i₁.1 + 1 = i₂.1 + 1 := (Prod.ext_iff.mp hinj).2
  ext
  omega

private lemma ex3Poly_eq :
    (fun x : ℝ ↦ (Polynomial.X ^ 4 - Polynomial.X ^ 3 : ℝ[X]).eval x) = ex3Exact := by
  ext x
  simp [ex3Exact_def]

private lemma ex3Poly_natDegree_lt :
    (Polynomial.X ^ 4 - Polynomial.X ^ 3 : ℝ[X]) ≠ 0 →
      (Polynomial.X ^ 4 - Polynomial.X ^ 3 : ℝ[X]).natDegree < 5 := by
  intro _
  have hle : (Polynomial.X ^ 4 - Polynomial.X ^ 3 : ℝ[X]).natDegree ≤
      max (Polynomial.X ^ 4 : ℝ[X]).natDegree (Polynomial.X ^ 3 : ℝ[X]).natDegree :=
    Polynomial.natDegree_sub_le _ _
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hle
  omega

private lemma ex3Poly_deriv_eval_zero :
    (Polynomial.derivative (Polynomial.X ^ 4 - Polynomial.X ^ 3 : ℝ[X])).eval 0 = 0 := by
  simp [Polynomial.derivative_pow]

/-- Exact `[0, 2)` reproduction of `ex3Exact` (`ζ⁴ - ζ³`) by its `k = 1, M = 5` Vieta-Lucas
wavelet expansion. -/
theorem waveletApprox_ex3WaveletCoeffs {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    waveletApprox 1 5 ex3WaveletCoeffs ζ = ex3Exact ζ := by
  rw [ex3WaveletCoeffs_def, ← ex3Poly_eq]
  exact waveletApprox_waveletCoeffVec_eval_of_natDegree_lt ex3Poly_natDegree_lt hζ

/-- `ex3WaveletCoeffs` is an exact `k = 1, M = 5` collocation solution (at the interior
Vieta-Lucas extremum nodes `ex3CollocationNodes`) of the non-homogeneous Emden–Fowler singular
initial value problem `Y''(ζ) + (8 / ζ) Y'(ζ) + ζ Y(ζ) = ζ⁵ - ζ⁴ + 44 ζ² - 30 ζ`, `Y(0) = 0`,
`Y'(0) = 0`. -/
theorem isCollocationIVPSolution_ex3 :
    IsCollocationIVPSolution 1 5 8 0 0 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) ex3CollocationNodes ex3WaveletCoeffs := by
  rw [ex3WaveletCoeffs_def, ← ex3Poly_eq]
  have hode : IsSingularODESolutionOn 8 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) (Set.Ioo 0 2)
      (fun x : ℝ ↦ (Polynomial.X ^ 4 - Polynomial.X ^ 3 : ℝ[X]).eval x) := by
    rw [ex3Poly_eq]
    exact isSingularIVPSolutionOn_ex3Exact.2.2.2.mono Set.Ioo_subset_Ioc_self
  exact isCollocationIVPSolution_waveletCoeffVec_of_natDegree_lt ex3Poly_natDegree_lt hode
    (by simp) ex3Poly_deriv_eval_zero ex3CollocationNodes_mem_Ioo

/-- `ex3WaveletCoeffs` is an exact `k = 1, M = 5` Tau solution (`Y_{VLWT}`) of the non-homogeneous
Emden–Fowler singular initial value problem. -/
theorem isTauIVPSolution_ex3 :
    IsTauIVPSolution 1 5 8 0 0 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) ex3WaveletCoeffs := by
  rw [ex3WaveletCoeffs_def, ← ex3Poly_eq]
  have hode : IsSingularODESolutionOn 8 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) (Set.Ioo 0 2)
      (fun x : ℝ ↦ (Polynomial.X ^ 4 - Polynomial.X ^ 3 : ℝ[X]).eval x) := by
    rw [ex3Poly_eq]
    exact isSingularIVPSolutionOn_ex3Exact.2.2.2.mono Set.Ioo_subset_Ioc_self
  exact isTauIVPSolution_waveletCoeffVec_of_natDegree_lt ex3Poly_natDegree_lt hode
    (by simp) ex3Poly_deriv_eval_zero

/-- Exact `k = 1, M = 5` Galerkin coefficient vector for `ex3Exact` associated with the
homogeneous-initial-value multiplier `ν(ζ) = ζ²` (`ex3Exact ζ = ζ² * (ζ² - ζ)`). -/
noncomputable def ex3GalerkinCoeffs : Fin (2 ^ (1 - 1) * 5) → ℝ :=
  waveletCoeffVec 1 5 (fun ζ ↦ ζ ^ 2 - ζ)

/-- Definitional unfolding of `ex3GalerkinCoeffs`. -/
theorem ex3GalerkinCoeffs_def : ex3GalerkinCoeffs = waveletCoeffVec 1 5 (fun ζ ↦ ζ ^ 2 - ζ) :=
  rfl

private lemma ex3GalerkinPoly_eq :
    (fun x : ℝ ↦ (Polynomial.X ^ 2 - Polynomial.X : ℝ[X]).eval x) = fun x : ℝ ↦ x ^ 2 - x := by
  ext x
  simp

private lemma ex3GalerkinPoly_natDegree_lt :
    (Polynomial.X ^ 2 - Polynomial.X : ℝ[X]) ≠ 0 →
      (Polynomial.X ^ 2 - Polynomial.X : ℝ[X]).natDegree < 5 := by
  intro _
  have hle : (Polynomial.X ^ 2 - Polynomial.X : ℝ[X]).natDegree ≤
      max (Polynomial.X ^ 2 : ℝ[X]).natDegree (Polynomial.X : ℝ[X]).natDegree :=
    Polynomial.natDegree_sub_le _ _
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hle
  omega

/-- Exact `[0, 2)` reproduction of `ex3Exact` (`ζ⁴ - ζ³`) by the `k = 1, M = 5` Galerkin trial
expansion `galerkinApprox 1 5 (fun ζ ↦ ζ ^ 2) ex3GalerkinCoeffs`. -/
theorem galerkinApprox_ex3GalerkinCoeffs {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    galerkinApprox 1 5 (fun ζ ↦ ζ ^ 2) ex3GalerkinCoeffs ζ = ex3Exact ζ := by
  rw [ex3GalerkinCoeffs_def, ← ex3GalerkinPoly_eq,
    galerkinApprox_waveletCoeffVec_eval_of_natDegree_lt (fun ζ ↦ ζ ^ 2)
      ex3GalerkinPoly_natDegree_lt hζ, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, ex3Exact_def]
  ring

/-- `ex3GalerkinCoeffs` is an exact `k = 1, M = 5` Galerkin solution (`Y_{VLWG}`) with multiplier
`ν(ζ) = ζ²` of the non-homogeneous Emden–Fowler singular initial value problem. -/
theorem isGalerkinSolution_ex3 :
    IsGalerkinSolution 1 5 8 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) (fun ζ ↦ ζ ^ 2) ex3GalerkinCoeffs := by
  rw [ex3GalerkinCoeffs_def, ← ex3GalerkinPoly_eq]
  have hode : IsSingularODESolutionOn 8 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) (Set.Ioo 0 2)
      (fun x : ℝ ↦ x ^ 2 * (Polynomial.X ^ 2 - Polynomial.X : ℝ[X]).eval x) := by
    have hfun : (fun x : ℝ ↦ x ^ 2 * (Polynomial.X ^ 2 - Polynomial.X : ℝ[X]).eval x) =
        ex3Exact := by
      ext x
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ex3Exact_def]
      ring
    rw [hfun]
    exact isSingularIVPSolutionOn_ex3Exact.2.2.2.mono Set.Ioo_subset_Ioc_self
  exact isGalerkinSolution_waveletCoeffVec_of_natDegree_lt ex3GalerkinPoly_natDegree_lt hode

/-! #### Logarithmic Dependent-Variable Transform and Exponential Benchmark Recovery -/

/-- General logarithmic-transform identity for nonlinear singular differential equations with
`Y log Y` nonlinearity: if `u` is differentiable near `ζ` and `deriv u` is differentiable at `ζ`,
then for `Y(x) = exp(u(x))`,
`Y''(ζ) + (μ / ζ) Y'(ζ) + c Y(ζ) + κ Y(ζ) log(Y(ζ)) =
  (u''(ζ) + (μ / ζ) u'(ζ) + u'(ζ)² + κ u(ζ) + c) * exp(u(ζ))`. -/
theorem singularDiffOp_log_exp_comp (μ c κ : ℝ) {u : ℝ → ℝ} {ζ : ℝ}
    (hu : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ (deriv u) ζ) :
    singularDiffOp μ (fun _ y ↦ c * y + κ * y * Real.log y) (fun x ↦ Real.exp (u x)) ζ =
      (iteratedDeriv 2 u ζ + (μ / ζ) * deriv u ζ + (deriv u ζ) ^ 2 + κ * u ζ + c) *
        Real.exp (u ζ) := by
  have hu_at : DifferentiableAt ℝ u ζ := hu.self_of_nhds
  have hdY_ev : ∀ᶠ x in 𝓝 ζ,
      HasDerivAt (fun w ↦ Real.exp (u w)) (Real.exp (u x) * deriv u x) x :=
    hu.mono fun x hx ↦ (Real.hasDerivAt_exp (u x)).comp x hx.hasDerivAt
  have hderivY_at : deriv (fun w ↦ Real.exp (u w)) ζ = Real.exp (u ζ) * deriv u ζ :=
    hdY_ev.self_of_nhds.deriv
  have hderivY_eq : deriv (fun w ↦ Real.exp (u w)) =ᶠ[𝓝 ζ] fun x ↦ Real.exp (u x) * deriv u x :=
    hdY_ev.mono fun x hx ↦ hx.deriv
  have hd2_prod : HasDerivAt (fun x ↦ Real.exp (u x) * deriv u x)
      ((Real.exp (u ζ) * deriv u ζ) * deriv u ζ +
        Real.exp (u ζ) * deriv (deriv u) ζ) ζ :=
    hdY_ev.self_of_nhds.mul hu'.hasDerivAt
  have hiter2Y : iteratedDeriv 2 (fun w ↦ Real.exp (u w)) ζ =
      (iteratedDeriv 2 u ζ + (deriv u ζ) ^ 2) * Real.exp (u ζ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (hd2_prod.congr_of_eventuallyEq hderivY_eq).deriv, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  rw [singularDiffOp_def, hiter2Y, hderivY_at, Real.log_exp]
  ring

/-- On any open set `s ⊆ ℝ` avoiding `0`, `x ↦ exp(u(x))` is a classical solution of
`Y''(ζ) + (μ / ζ) Y'(ζ) + c Y(ζ) + κ Y(ζ) log(Y(ζ)) = 0` if and only if `u` is twice
differentiable on `s` and satisfies `u''(ζ) + (μ / ζ) u'(ζ) + u'(ζ)² + κ u(ζ) + c = 0` on `s`. -/
theorem isSingularODESolutionOn_exp_comp_iff (μ c κ : ℝ) {s : Set ℝ} (hs_open : IsOpen s)
    (hs0 : ∀ ζ ∈ s, ζ ≠ 0) (u : ℝ → ℝ) :
    IsSingularODESolutionOn μ (fun _ y ↦ c * y + κ * y * Real.log y) (fun _ ↦ 0) s
        (fun x ↦ Real.exp (u x)) ↔
      (∀ ζ ∈ s, DifferentiableAt ℝ u ζ ∧ DifferentiableAt ℝ (deriv u) ζ) ∧
        ∀ ζ ∈ s, iteratedDeriv 2 u ζ + (μ / ζ) * deriv u ζ + (deriv u ζ) ^ 2 + κ * u ζ + c = 0 := by
  rw [isSingularODESolutionOn_iff]
  constructor
  · rintro ⟨_, hdiffY, hodeY⟩
    have hu_diff : ∀ ζ ∈ s, DifferentiableAt ℝ u ζ := by
      intro ζ hζ
      have heq : u = fun x ↦ Real.log (Real.exp (u x)) := funext fun x ↦ (Real.log_exp (u x)).symm
      rw [heq]
      exact ((hdiffY ζ hζ).1.log (Real.exp_pos (u ζ)).ne')
    have hu'_diff : ∀ ζ ∈ s, DifferentiableAt ℝ (deriv u) ζ := by
      intro ζ hζ
      have hev : deriv u =ᶠ[𝓝 ζ]
          fun x ↦ deriv (fun w ↦ Real.exp (u w)) x / Real.exp (u x) := by
        filter_upwards [hs_open.mem_nhds hζ] with x hx
        have hd : HasDerivAt (fun w ↦ Real.exp (u w)) (Real.exp (u x) * deriv u x) x :=
          (Real.hasDerivAt_exp (u x)).comp x (hu_diff x hx).hasDerivAt
        rw [hd.deriv, mul_div_cancel_left₀ _ (Real.exp_pos (u x)).ne']
      exact (((hdiffY ζ hζ).2.div (hdiffY ζ hζ).1 (Real.exp_pos (u ζ)).ne').congr_of_eventuallyEq
        hev)
    refine ⟨fun ζ hζ ↦ ⟨hu_diff ζ hζ, hu'_diff ζ hζ⟩, fun ζ hζ ↦ ?_⟩
    have hu_nhds : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℝ u x :=
      Filter.eventually_of_mem (hs_open.mem_nhds hζ) fun x hx ↦ hu_diff x hx
    have hmul := hodeY ζ hζ
    rw [singularDiffOp_log_exp_comp μ c κ hu_nhds (hu'_diff ζ hζ)] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (Real.exp_pos (u ζ)).ne'
  · rintro ⟨hdiff_u, hode_u⟩
    refine ⟨hs0, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
    · have hu_nhds : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℝ u x :=
        Filter.eventually_of_mem (hs_open.mem_nhds hζ) fun x hx ↦ (hdiff_u x hx).1
      have hdY_ev : ∀ᶠ x in 𝓝 ζ,
          HasDerivAt (fun w ↦ Real.exp (u w)) (Real.exp (u x) * deriv u x) x :=
        hu_nhds.mono fun x hx ↦ (Real.hasDerivAt_exp (u x)).comp x hx.hasDerivAt
      have hdY_diff : DifferentiableAt ℝ (fun x ↦ Real.exp (u x)) ζ :=
        hdY_ev.self_of_nhds.differentiableAt
      have hderivY_eq : deriv (fun w ↦ Real.exp (u w)) =ᶠ[𝓝 ζ]
          fun x ↦ Real.exp (u x) * deriv u x :=
        hdY_ev.mono fun x hx ↦ hx.deriv
      exact ⟨hdY_diff, (hdY_diff.mul (hdiff_u ζ hζ).2).congr_of_eventuallyEq hderivY_eq⟩
    · have hu_nhds : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℝ u x :=
        Filter.eventually_of_mem (hs_open.mem_nhds hζ) fun x hx ↦ (hdiff_u x hx).1
      rw [singularDiffOp_log_exp_comp μ c κ hu_nhds (hdiff_u ζ hζ).2, hode_u ζ hζ, zero_mul]

/-- Operational-matrix residual
`Λ^T D² Υ(ζ) + (μ / ζ) Λ^T D Υ(ζ) + (Λ^T D Υ(ζ))² + κ Λ^T Υ(ζ) + c` of the log-transformed
singular differential equation `u'' + (μ / ζ) u' + (u')² + κ u + c = 0` (`Y = exp u`). -/
noncomputable def logWaveletResidual (k M : ℕ) (μ c κ : ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) : ℝ :=
  dotProduct Λ ((operationalMatrix k M ^ 2) *ᵥ waveletVec k M ζ) +
    (μ / ζ) * dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) +
    (dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ)) ^ 2 +
    κ * waveletApprox k M Λ ζ + c

/-- Definitional unfolding of `logWaveletResidual`. -/
theorem logWaveletResidual_def (k M : ℕ) (μ c κ : ℝ) (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    logWaveletResidual k M μ c κ Λ ζ =
      dotProduct Λ ((operationalMatrix k M ^ 2) *ᵥ waveletVec k M ζ) +
        (μ / ζ) * dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) +
        (dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ)) ^ 2 +
        κ * waveletApprox k M Λ ζ + c :=
  rfl

/-- Exact bridge between `logWaveletResidual` and the nonlinear logarithmic singular differential
operator applied to `x ↦ exp(waveletApprox k M Λ x)` off `dyadicBreakpoints k` (`1 ≤ k`). -/
theorem singularDiffOp_exp_waveletApprox_eq {k M : ℕ} (hk : 1 ≤ k) (μ c κ : ℝ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    singularDiffOp μ (fun _ y ↦ c * y + κ * y * Real.log y)
        (fun x ↦ Real.exp (waveletApprox k M Λ x)) ζ =
      logWaveletResidual k M μ c κ Λ ζ * Real.exp (waveletApprox k M Λ ζ) := by
  have hopen : IsOpen ((dyadicBreakpoints k : Set ℝ)ᶜ) :=
    (dyadicBreakpoints k).finite_toSet.isClosed.isOpen_compl
  have hu_nhds : ∀ᶠ x in 𝓝 ζ, DifferentiableAt ℝ (waveletApprox k M Λ) x :=
    Filter.eventually_of_mem (hopen.mem_nhds hζ) fun x hx ↦
      (hasDerivAt_waveletApprox hk Λ hx).differentiableAt
  rw [singularDiffOp_log_exp_comp μ c κ hu_nhds (differentiableAt_deriv_waveletApprox hk Λ hζ),
    iteratedDeriv_waveletApprox hk 2 Λ hζ, deriv_waveletApprox hk Λ hζ, logWaveletResidual_def]

/-- Exact logarithmic exponent `u(ζ) = -ζ² = log(ex4Exact ζ)` of the Gaussian Emden–Fowler
benchmark solution `ex4Exact`. -/
def ex4LogExact (ζ : ℝ) : ℝ :=
  -ζ ^ 2

/-- Definitional unfolding of `ex4LogExact`. -/
theorem ex4LogExact_def (ζ : ℝ) : ex4LogExact ζ = -ζ ^ 2 :=
  rfl

@[simp]
theorem exp_ex4LogExact (ζ : ℝ) : Real.exp (ex4LogExact ζ) = ex4Exact ζ := by
  rw [ex4LogExact_def, ex4Exact_def]

@[simp]
theorem log_ex4Exact (ζ : ℝ) : Real.log (ex4Exact ζ) = ex4LogExact ζ := by
  rw [ex4Exact_def, Real.log_exp, ex4LogExact_def]

private lemma ex4LogPoly_eq :
    (fun x : ℝ ↦ (-Polynomial.X ^ 2 : ℝ[X]).eval x) = ex4LogExact := by
  ext x
  simp [ex4LogExact_def]

private lemma ex4LogPoly_natDegree_lt :
    (-Polynomial.X ^ 2 : ℝ[X]) ≠ 0 → (-Polynomial.X ^ 2 : ℝ[X]).natDegree < 3 := by
  intro _
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  decide

private lemma ex4LogPoly_deriv_eval_zero :
    (Polynomial.derivative (-Polynomial.X ^ 2 : ℝ[X])).eval 0 = 0 := by
  simp [Polynomial.derivative_pow]

/-- Exact `[0, 2)` reproduction of `ex4LogExact` (`-ζ²`) at `k = 1, M = 3` (`η = 3`). -/
theorem waveletApprox_ex4LogExact {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    waveletApprox 1 3 (waveletCoeffVec 1 3 ex4LogExact) ζ = ex4LogExact ζ := by
  rw [← ex4LogPoly_eq]
  exact waveletApprox_waveletCoeffVec_eval_of_natDegree_lt ex4LogPoly_natDegree_lt hζ

/-- Exact `[0, 2)` recovery of the Gaussian benchmark solution `ex4Exact` (`exp(-ζ²)`) via
`exp(waveletApprox 1 3 (waveletCoeffVec 1 3 ex4LogExact) ζ)` at `k = 1, M = 3` (`η = 3`). -/
theorem exp_waveletApprox_ex4 {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex4LogExact) ζ) = ex4Exact ζ := by
  rw [waveletApprox_ex4LogExact hζ, exp_ex4LogExact]

/-- Homogeneous initial conditions `u(0) = 0, u'(0) = 0` of `waveletCoeffVec 1 3 ex4LogExact`
corresponding to `Y(0) = 1, Y'(0) = 0` under `Y = exp u`. -/
theorem hasWaveletIVPConditions_ex4 :
    HasWaveletIVPConditions 1 3 0 0 (waveletCoeffVec 1 3 ex4LogExact) := by
  rw [← ex4LogPoly_eq]
  exact hasWaveletIVPConditions_waveletCoeffVec_of_natDegree_lt ex4LogPoly_natDegree_lt
    (by simp) ex4LogPoly_deriv_eval_zero

/-- Identical vanishing on `(0, 2)` of the operational-matrix residual `logWaveletResidual` for
`ex4LogExact` at `k = 1, M = 3` (`η = 3`). -/
theorem logWaveletResidual_ex4_eq_zero {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 2) :
    logWaveletResidual 1 3 8 18 4 (waveletCoeffVec 1 3 ex4LogExact) ζ = 0 := by
  have hnotMem := notMem_dyadicBreakpoints_one_of_mem_Ioo hζ
  have hbridge := singularDiffOp_exp_waveletApprox_eq (by decide : 1 ≤ 1) 8 18 4
    (waveletCoeffVec 1 3 ex4LogExact) hnotMem
  have hev : (fun x ↦ Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex4LogExact) x)) =ᶠ[𝓝 ζ]
      ex4Exact := by
    filter_upwards [isOpen_Ioo.mem_nhds hζ] with x hx
    exact exp_waveletApprox_ex4 (Set.Ioo_subset_Ico_self hx)
  have hode : singularDiffOp 8 (fun _ y ↦ 18 * y + 4 * y * Real.log y)
      (fun x ↦ Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex4LogExact) x)) ζ = 0 := by
    rw [singularDiffOp_def, hev.iteratedDeriv_eq 2, hev.deriv_eq,
      exp_waveletApprox_ex4 (Set.Ioo_subset_Ico_self hζ)]
    have h := ex4Exact_ode hζ.1
    linarith
  rw [hode] at hbridge
  exact (mul_eq_zero.mp hbridge.symm).resolve_right (Real.exp_pos _).ne'

/-- On `(0, 1]`, `ζ ↦ exp(waveletApprox 1 3 (waveletCoeffVec 1 3 ex4LogExact) ζ)` is an exact
classical solution of the nonlinear logarithmic Emden–Fowler equation
`Y''(ζ) + (8 / ζ) Y'(ζ) + 18 Y(ζ) + 4 Y(ζ) log(Y(ζ)) = 0`. -/
theorem isSingularODESolutionOn_exp_waveletApprox_ex4 :
    IsSingularODESolutionOn 8 (fun _ y ↦ 18 * y + 4 * y * Real.log y) (fun _ ↦ 0) (Set.Ioc 0 1)
      (fun ζ ↦ Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex4LogExact) ζ)) := by
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 2 :=
    fun ζ hζ ↦ ⟨hζ.1, lt_of_le_of_lt hζ.2 (by norm_num)⟩
  refine IsSingularODESolutionOn.mono ?_ hsub
  rw [isSingularODESolutionOn_exp_comp_iff 8 18 4 isOpen_Ioo (fun ζ hζ ↦ hζ.1.ne')]
  refine ⟨fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hnotMem := notMem_dyadicBreakpoints_one_of_mem_Ioo hζ
    exact ⟨(hasDerivAt_waveletApprox (by decide) _ hnotMem).differentiableAt,
      differentiableAt_deriv_waveletApprox (by decide) _ hnotMem⟩
  · have hnotMem := notMem_dyadicBreakpoints_one_of_mem_Ioo hζ
    have h0 := logWaveletResidual_ex4_eq_zero hζ
    rwa [logWaveletResidual_def, ← iteratedDeriv_waveletApprox (by decide) 2 _ hnotMem,
      ← deriv_waveletApprox (by decide) _ hnotMem] at h0

private lemma isSingularODESolutionOn_const_mul_sq {a μ c : ℝ}
    (hc : 2 * a * (1 + μ) + c = 0) :
    IsSingularODESolutionOn μ (fun _ _ ↦ c) (fun _ ↦ 0) (Set.Ioo 0 2)
      (fun x : ℝ ↦ a * x ^ 2) := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun w : ℝ ↦ a * w ^ 2) (2 * a * x) x := fun x ↦ by
    refine ((hasDerivAt_pow 2 x).const_mul a).congr_deriv ?_
    ring
  have hd1_eq : deriv (fun w : ℝ ↦ a * w ^ 2) = fun x : ℝ ↦ 2 * a * x :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (fun w : ℝ ↦ 2 * a * w) (2 * a) x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul (2 * a)
  refine ⟨fun ζ hζ ↦ hζ.1.ne', fun ζ _ ↦ ⟨(hd1 ζ).differentiableAt, ?_⟩, fun ζ hζ ↦ ?_⟩
  · rw [hd1_eq]
    exact (hd2 ζ).differentiableAt
  · have hiter : iteratedDeriv 2 (fun w : ℝ ↦ a * w ^ 2) ζ = 2 * a := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1_eq,
        (hd2 ζ).deriv]
    have hζ_ne : ζ ≠ 0 := hζ.1.ne'
    rw [singularDiffOp_def, hiter, (hd1 ζ).deriv]
    field_simp [hζ_ne]
    linear_combination hc

private lemma isSingularODESolutionOn_ex4LogExact_reduced :
    IsSingularODESolutionOn 8 (fun _ _ ↦ 18) (fun _ ↦ 0) (Set.Ioo 0 2)
      (fun x : ℝ ↦ (-Polynomial.X ^ 2 : ℝ[X]).eval x) := by
  have hfun : (fun x : ℝ ↦ (-Polynomial.X ^ 2 : ℝ[X]).eval x) = fun x : ℝ ↦ (-1 : ℝ) * x ^ 2 := by
    ext x; simp
  rw [hfun]
  exact isSingularODESolutionOn_const_mul_sq (by norm_num)

/-- Collocation exactness at `k = 1, M = 3` (`η = 3`, node `waveletCollocationNode 1 3 1 1 = 1`)
for `ex4LogExact` on the reduced singular IVP `u'' + (8 / ζ) u' + 18 = 0` (`(u')² + 4 u = 0`). -/
theorem isCollocationIVPSolution_ex4_reduced :
    IsCollocationIVPSolution 1 3 8 0 0 (fun _ _ ↦ 18) (fun _ ↦ 0)
      (fun i ↦ waveletCollocationNode 1 3 1 (i.1 + 1))
      (waveletCoeffVec 1 3 ex4LogExact) := by
  rw [← ex4LogPoly_eq]
  refine isCollocationIVPSolution_waveletCoeffVec_of_natDegree_lt ex4LogPoly_natDegree_lt
    isSingularODESolutionOn_ex4LogExact_reduced (by simp) ex4LogPoly_deriv_eval_zero fun i ↦ ?_
  exact waveletCollocationNode_mem_Ioo_zero_two (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)

/-- Tau exactness at `k = 1, M = 3` (`η = 3`) for `ex4LogExact` on the reduced singular IVP
`u'' + (8 / ζ) u' + 18 = 0`. -/
theorem isTauIVPSolution_ex4_reduced :
    IsTauIVPSolution 1 3 8 0 0 (fun _ _ ↦ 18) (fun _ ↦ 0) (waveletCoeffVec 1 3 ex4LogExact) := by
  rw [← ex4LogPoly_eq]
  exact isTauIVPSolution_waveletCoeffVec_of_natDegree_lt ex4LogPoly_natDegree_lt
    isSingularODESolutionOn_ex4LogExact_reduced (by simp) ex4LogPoly_deriv_eval_zero

/-- Galerkin exact recovery (`Y_{VLWG}`) of `ex4Exact` (`exp(-ζ²)`) on `[0, 2)` at `k = 1, M = 3`
(`η = 3`) using the homogeneous-slope multiplier `ν(ζ) = ζ²`. -/
theorem exp_galerkinApprox_ex4 {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    Real.exp (galerkinApprox 1 3 (fun ζ ↦ ζ ^ 2) (waveletCoeffVec 1 3 (fun _ ↦ -1)) ζ) =
      ex4Exact ζ := by
  have hconst_eq : (fun x : ℝ ↦ (-1 : ℝ[X]).eval x) = fun _ : ℝ ↦ (-1 : ℝ) := by
    ext x; simp
  have hdeg : (-1 : ℝ[X]) ≠ 0 → (-1 : ℝ[X]).natDegree < 3 := fun _ ↦ by simp
  rw [← hconst_eq, galerkinApprox_waveletCoeffVec_eval_of_natDegree_lt (fun ζ ↦ ζ ^ 2) hdeg hζ,
    Polynomial.eval_neg, Polynomial.eval_one, mul_neg_one, ex4Exact_def]

/-- Exact logarithmic exponent `u(ζ) = ζ² = log(ex5Exact ζ)` of the Lane–Emden benchmark solution
`ex5Exact`. -/
def ex5LogExact (ζ : ℝ) : ℝ :=
  ζ ^ 2

/-- Definitional unfolding of `ex5LogExact`. -/
theorem ex5LogExact_def (ζ : ℝ) : ex5LogExact ζ = ζ ^ 2 :=
  rfl

@[simp]
theorem exp_ex5LogExact (ζ : ℝ) : Real.exp (ex5LogExact ζ) = ex5Exact ζ := by
  rw [ex5LogExact_def, ex5Exact_def]

@[simp]
theorem log_ex5Exact (ζ : ℝ) : Real.log (ex5Exact ζ) = ex5LogExact ζ := by
  rw [ex5Exact_def, Real.log_exp, ex5LogExact_def]

private lemma ex5LogPoly_eq :
    (fun x : ℝ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval x) = ex5LogExact := by
  ext x
  simp [ex5LogExact_def]

private lemma ex5LogPoly_natDegree_lt :
    (Polynomial.X ^ 2 : ℝ[X]) ≠ 0 → (Polynomial.X ^ 2 : ℝ[X]).natDegree < 3 := by
  intro _
  rw [Polynomial.natDegree_X_pow]
  decide

private lemma ex5LogPoly_deriv_eval_zero :
    (Polynomial.derivative (Polynomial.X ^ 2 : ℝ[X])).eval 0 = 0 := by
  simp [Polynomial.derivative_pow]

/-- Exact `[0, 2)` reproduction of `ex5LogExact` (`ζ²`) at `k = 1, M = 3` (`η = 3`). -/
theorem waveletApprox_ex5LogExact {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    waveletApprox 1 3 (waveletCoeffVec 1 3 ex5LogExact) ζ = ex5LogExact ζ := by
  rw [← ex5LogPoly_eq]
  exact waveletApprox_waveletCoeffVec_eval_of_natDegree_lt ex5LogPoly_natDegree_lt hζ

/-- Exact `[0, 2)` recovery of the exponential Lane–Emden benchmark solution `ex5Exact`
(`exp(ζ²)`) via `exp(waveletApprox 1 3 (waveletCoeffVec 1 3 ex5LogExact) ζ)` at `k = 1, M = 3`
(`η = 3`). -/
theorem exp_waveletApprox_ex5 {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex5LogExact) ζ) = ex5Exact ζ := by
  rw [waveletApprox_ex5LogExact hζ, exp_ex5LogExact]

/-- Homogeneous initial conditions `u(0) = 0, u'(0) = 0` of `waveletCoeffVec 1 3 ex5LogExact`
corresponding to `Y(0) = 1, Y'(0) = 0` under `Y = exp u`. -/
theorem hasWaveletIVPConditions_ex5 :
    HasWaveletIVPConditions 1 3 0 0 (waveletCoeffVec 1 3 ex5LogExact) := by
  rw [← ex5LogPoly_eq]
  exact hasWaveletIVPConditions_waveletCoeffVec_of_natDegree_lt ex5LogPoly_natDegree_lt
    (by simp) ex5LogPoly_deriv_eval_zero

/-- Identical vanishing on `(0, 2)` of the operational-matrix residual `logWaveletResidual` for
`ex5LogExact` at `k = 1, M = 3` (`η = 3`). -/
theorem logWaveletResidual_ex5_eq_zero {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 2) :
    logWaveletResidual 1 3 2 (-6) (-4) (waveletCoeffVec 1 3 ex5LogExact) ζ = 0 := by
  have hnotMem := notMem_dyadicBreakpoints_one_of_mem_Ioo hζ
  have hbridge := singularDiffOp_exp_waveletApprox_eq (by decide : 1 ≤ 1) 2 (-6) (-4)
    (waveletCoeffVec 1 3 ex5LogExact) hnotMem
  have hev : (fun x ↦ Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex5LogExact) x)) =ᶠ[𝓝 ζ]
      ex5Exact := by
    filter_upwards [isOpen_Ioo.mem_nhds hζ] with x hx
    exact exp_waveletApprox_ex5 (Set.Ioo_subset_Ico_self hx)
  have hode : singularDiffOp 2 (fun _ y ↦ -6 * y + -4 * y * Real.log y)
      (fun x ↦ Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex5LogExact) x)) ζ = 0 := by
    rw [singularDiffOp_def, hev.iteratedDeriv_eq 2, hev.deriv_eq,
      exp_waveletApprox_ex5 (Set.Ioo_subset_Ico_self hζ)]
    have h := ex5Exact_ode hζ.1
    linarith
  rw [hode] at hbridge
  exact (mul_eq_zero.mp hbridge.symm).resolve_right (Real.exp_pos _).ne'

/-- On `(0, 1]`, `ζ ↦ exp(waveletApprox 1 3 (waveletCoeffVec 1 3 ex5LogExact) ζ)` is an exact
classical solution of the nonlinear logarithmic Lane–Emden equation
`Y''(ζ) + (2 / ζ) Y'(ζ) - 6 Y(ζ) - 4 Y(ζ) log(Y(ζ)) = 0`. -/
theorem isSingularODESolutionOn_exp_waveletApprox_ex5 :
    IsSingularODESolutionOn 2 (fun _ y ↦ -6 * y - 4 * y * Real.log y) (fun _ ↦ 0) (Set.Ioc 0 1)
      (fun ζ ↦ Real.exp (waveletApprox 1 3 (waveletCoeffVec 1 3 ex5LogExact) ζ)) := by
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 2 :=
    fun ζ hζ ↦ ⟨hζ.1, lt_of_le_of_lt hζ.2 (by norm_num)⟩
  have hfun : (fun (_ : ℝ) (y : ℝ) ↦ -6 * y - 4 * y * Real.log y) =
      fun _ y ↦ -6 * y + -4 * y * Real.log y := by
    ext _ y; ring
  rw [hfun]
  refine IsSingularODESolutionOn.mono ?_ hsub
  rw [isSingularODESolutionOn_exp_comp_iff 2 (-6) (-4) isOpen_Ioo (fun ζ hζ ↦ hζ.1.ne')]
  refine ⟨fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hnotMem := notMem_dyadicBreakpoints_one_of_mem_Ioo hζ
    exact ⟨(hasDerivAt_waveletApprox (by decide) _ hnotMem).differentiableAt,
      differentiableAt_deriv_waveletApprox (by decide) _ hnotMem⟩
  · have hnotMem := notMem_dyadicBreakpoints_one_of_mem_Ioo hζ
    have h0 := logWaveletResidual_ex5_eq_zero hζ
    rwa [logWaveletResidual_def, ← iteratedDeriv_waveletApprox (by decide) 2 _ hnotMem,
      ← deriv_waveletApprox (by decide) _ hnotMem] at h0

private lemma isSingularODESolutionOn_ex5LogExact_reduced :
    IsSingularODESolutionOn 2 (fun _ _ ↦ -6) (fun _ ↦ 0) (Set.Ioo 0 2)
      (fun x : ℝ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval x) := by
  have hfun : (fun x : ℝ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval x) = fun x : ℝ ↦ (1 : ℝ) * x ^ 2 := by
    ext x; simp
  rw [hfun]
  exact isSingularODESolutionOn_const_mul_sq (by norm_num)

/-- Collocation exactness at `k = 1, M = 3` (`η = 3`, node `waveletCollocationNode 1 3 1 1 = 1`)
for `ex5LogExact` on the reduced singular IVP `u'' + (2 / ζ) u' - 6 = 0` (`(u')² - 4 u = 0`). -/
theorem isCollocationIVPSolution_ex5_reduced :
    IsCollocationIVPSolution 1 3 2 0 0 (fun _ _ ↦ -6) (fun _ ↦ 0)
      (fun i ↦ waveletCollocationNode 1 3 1 (i.1 + 1))
      (waveletCoeffVec 1 3 ex5LogExact) := by
  rw [← ex5LogPoly_eq]
  refine isCollocationIVPSolution_waveletCoeffVec_of_natDegree_lt ex5LogPoly_natDegree_lt
    isSingularODESolutionOn_ex5LogExact_reduced (by simp) ex5LogPoly_deriv_eval_zero fun i ↦ ?_
  exact waveletCollocationNode_mem_Ioo_zero_two (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)

/-- Tau exactness at `k = 1, M = 3` (`η = 3`) for `ex5LogExact` on the reduced singular IVP
`u'' + (2 / ζ) u' - 6 = 0`. -/
theorem isTauIVPSolution_ex5_reduced :
    IsTauIVPSolution 1 3 2 0 0 (fun _ _ ↦ -6) (fun _ ↦ 0) (waveletCoeffVec 1 3 ex5LogExact) := by
  rw [← ex5LogPoly_eq]
  exact isTauIVPSolution_waveletCoeffVec_of_natDegree_lt ex5LogPoly_natDegree_lt
    isSingularODESolutionOn_ex5LogExact_reduced (by simp) ex5LogPoly_deriv_eval_zero

/-- Galerkin exact recovery (`Y_{VLWG}`) of `ex5Exact` (`exp(ζ²)`) on `[0, 2)` at `k = 1, M = 3`
(`η = 3`) using the homogeneous-slope multiplier `ν(ζ) = ζ²`. -/
theorem exp_galerkinApprox_ex5 {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    Real.exp (galerkinApprox 1 3 (fun ζ ↦ ζ ^ 2) (waveletCoeffVec 1 3 (fun _ ↦ 1)) ζ) =
      ex5Exact ζ := by
  have hconst_eq : (fun x : ℝ ↦ (1 : ℝ[X]).eval x) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext x; simp
  have hdeg : (1 : ℝ[X]) ≠ 0 → (1 : ℝ[X]).natDegree < 3 := fun _ ↦ by simp
  rw [← hconst_eq, galerkinApprox_waveletCoeffVec_eval_of_natDegree_lt (fun ζ ↦ ζ ^ 2) hdeg hζ,
    Polynomial.eval_one, mul_one, ex5Exact_def]

end BenchmarkSchemeRecovery

end Papers.arxiv_2306_16876
