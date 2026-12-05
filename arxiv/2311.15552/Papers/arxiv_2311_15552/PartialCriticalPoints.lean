module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Role of partial functionals
   in the study of variational systems", arXiv:2311.15552 (v1),
   https://arxiv.org/abs/2311.15552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2311_15552.VariationalPrelims

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Partial Functionals, Existence of Partial Critical Points, and Mountain Pass Comparison

This module formalizes the abstract Hilbert-space variational system, partial energy functionals,
existence of partial critical points (and Nash equilibria), Mountain Pass comparison, and
Palais--Smale theory from Section 2 of `arXiv:2311.15552v1` under standard Lean axioms:

1. **Energy functional, partial functionals, and Riesz partial gradients**:
   - `energyFunctional`, `partialEnergy1`, `partialEnergy2`: the indefinite system energy
     `E(u, v) = (1/2) ‖u‖² - (1/2) ‖v‖² - N(u, v)` and the associated partial functionals
     `E₁(u, v) = (1/2) ‖u‖² - N(u, v)` and `E₂(u, v) = -(1/2) ‖v‖² - N(u, v)`.
   - `partialGradU`, `partialGradV`, `partialGradE1`, `partialGradE2`: Riesz partial gradients
     `N_u`, `N_v`, `E₁₁(u, v) = u - N_u(u, v)`, and `E₂₂(u, v) = -v - N_v(u, v)` on any real
     Hilbert space `H`, together with inner-product characterizations, Fréchet differentiability,
     operator-norm identities, and `C¹` continuity.
   - `IsPartialCriticalPoint` and `fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint`:
     equivalence between critical points of `E` and partial critical points of `(E₁, E₂)`.
2. **Existence of partial critical points and Nash equilibria**:
   - `exists_isPartialCriticalPoint_of_partial_coercive`: generalized existence and Nash
     saddle-point theorem under partial quadratic growth in each variable separately, componentwise
     dissipative/monotone bounds controlled by an entrywise nonnegative `2 × 2` matrix `M`, and
     power convergence `M ^ k → 0`.
   - `exists_isPartialCriticalPoint_and_nashEquilibrium`: the main existence theorem and Nash
     equilibrium characterization under uniform two-sided quadratic growth `(h1)`, matrix
     monotonicity `(h2)`, and `IsConvergentToZero M` `(h3)`.
3. **Comparison with the Ambrosetti--Rabinowitz Mountain Pass geometry and Palais--Smale theory**:
   - `mountainPass_I1_iff_bound` and `mountainPass_I1_implies_sub_lt`: exact reformulation of the
     Mountain Pass sphere condition `(I1)` on `‖u‖ + ‖v‖ = τ` and the resulting upper bound on
     `N(u, v) - N(0, 0)`.
   - `tendsto_energyFunctional_zero_smul_atBot` and `exists_mountainPass_I2_of_h1`: verification of
     condition `(I2)` along `γ ↦ (0, γ • e)` under `(h1)`.
   - `IsPalaisSmaleBounded` and `isPalaisSmaleBounded_iff_isPalaisSmale`: equivalence between the
     bounded-value Palais--Smale condition and the levelwise `TauCeti.IsPalaisSmale` condition.
   - `isBounded_of_tendsto_fderiv_energyFunctional_zero`: norm boundedness and weak subsequence
     compactness of every sequence with `‖fderiv ℝ (energyFunctional N) (e k)‖ → 0` under `(h2)`
     and `(h3)`.
   - `OpenQuestionPalaisSmaleUnderH1H3`: statement of the open question on whether `(h1)`--`(h3)`
     alone imply the Palais--Smale condition on arbitrary real Hilbert spaces.
   - `isPalaisSmale_energyFunctional_of_compact_grad`: Palais--Smale property of `energyFunctional`
     when `K(u, v) = (N_u(u, v), N_v(u, v))` maps bounded sets into relatively compact sets.
4. **Infinite-dimensional witness separating `(h1)`--`(h3)` from Mountain Pass `(I1)`**:
   - `exists_infiniteDim_h1_h3_not_mountainPass_I1`: concrete `C¹` functional on `ℓ²(ℕ, ℝ)`
     (`lp (fun _ : ℕ ↦ ℝ) 2`) satisfying `(h1)`--`(h3)` while violating the Mountain Pass sphere
     condition `(I1)` for every radius `τ > 0` and level `α > E(0, 0)`.

## Main declarations

- `Papers.arxiv_2311_15552.energyFunctional`
- `Papers.arxiv_2311_15552.partialEnergy1`
- `Papers.arxiv_2311_15552.partialEnergy2`
- `Papers.arxiv_2311_15552.partialGradU`
- `Papers.arxiv_2311_15552.partialGradV`
- `Papers.arxiv_2311_15552.partialGradE1`
- `Papers.arxiv_2311_15552.partialGradE2`
- `Papers.arxiv_2311_15552.IsPartialCriticalPoint`
- `Papers.arxiv_2311_15552.fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint`
- `Papers.arxiv_2311_15552.exists_isPartialCriticalPoint_of_partial_coercive`
- `Papers.arxiv_2311_15552.exists_isPartialCriticalPoint_and_nashEquilibrium`
- `Papers.arxiv_2311_15552.mountainPass_I1_iff_bound`
- `Papers.arxiv_2311_15552.mountainPass_I1_implies_sub_lt`
- `Papers.arxiv_2311_15552.tendsto_energyFunctional_zero_smul_atBot`
- `Papers.arxiv_2311_15552.exists_mountainPass_I2_of_h1`
- `Papers.arxiv_2311_15552.IsPalaisSmaleBounded`
- `Papers.arxiv_2311_15552.isPalaisSmaleBounded_iff_isPalaisSmale`
- `Papers.arxiv_2311_15552.isBounded_of_tendsto_fderiv_energyFunctional_zero`
- `Papers.arxiv_2311_15552.OpenQuestionPalaisSmaleUnderH1H3`
- `Papers.arxiv_2311_15552.isPalaisSmale_energyFunctional_of_compact_grad`
- `Papers.arxiv_2311_15552.exists_infiniteDim_h1_h3_not_mountainPass_I1`

## Source correspondence

Read against `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`,
Section 2, lines 326--613):

- Section 2, system, Remark 2.1, and partial derivatives
  (, lines 328--356):
  `energyFunctional`, `partialEnergy1`, `partialEnergy2`, `partialGradU`, `partialGradV`,
  `partialGradE1`, `partialGradE2`, `IsPartialCriticalPoint`,
  `isPartialCriticalPoint_iff_eq_partialGrad`.
- Section 2, Lemma 2.2 (, lines 358--368):
  `fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint`.
- Subsection 2.1, Theorem 2.3 (, ,
  lines 378--497) and Remark 2.4 (lines 499--504):
  `exists_isPartialCriticalPoint_of_partial_coercive`,
  `exists_isPartialCriticalPoint_and_nashEquilibrium`.
- Subsection 2.2, Condition (I1) (, , lines 527--547):
  `mountainPass_I1_iff_bound`, `mountainPass_I1_implies_sub_lt`,
  `exists_infiniteDim_h1_h3_not_mountainPass_I1`.
- Subsection 2.2, Condition (I2) (lines 553--559):
  `tendsto_energyFunctional_zero_smul_atBot`, `exists_mountainPass_I2_of_h1`.
- Subsection 2.2, Condition (I3) (, , lines 560--596), Open Question
  (lines 598--600), and Theorem 2.5 (lines 603--612):
  `IsPalaisSmaleBounded`, `isPalaisSmaleBounded_iff_isPalaisSmale`,
  `isBounded_of_tendsto_fderiv_energyFunctional_zero`, `OpenQuestionPalaisSmaleUnderH1H3`,
  `isPalaisSmale_energyFunctional_of_compact_grad`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2311_15552

/-! ### Functionals, Riesz partial gradients, and partial critical points -/

section PartialFunctionals

variable {H : Type*} [NormedAddCommGroup H]

/-- Indefinite variational energy functional
`E(u, v) = (1 / 2) * ‖u‖ ^ 2 - (1 / 2) * ‖v‖ ^ 2 - N(u, v)` on `H × H`. -/
def energyFunctional (N : H × H → ℝ) (p : H × H) : ℝ :=
  (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - (1 / 2 : ℝ) * ‖p.2‖ ^ 2 - N p

/-- Definitional equality expanding `energyFunctional N p`. -/
theorem energyFunctional_def (N : H × H → ℝ) (p : H × H) :
    energyFunctional N p = (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - (1 / 2 : ℝ) * ‖p.2‖ ^ 2 - N p :=
  rfl

/-- Evaluation of `energyFunctional N` on a pair `(u, v)`. -/
@[simp, grind =]
theorem energyFunctional_apply (N : H × H → ℝ) (u v : H) :
    energyFunctional N (u, v) = (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 - N (u, v) :=
  rfl

/-- First partial energy functional `E₁(u, v) = (1 / 2) * ‖u‖ ^ 2 - N(u, v)`. -/
def partialEnergy1 (N : H × H → ℝ) (u v : H) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - N (u, v)

/-- Definitional equality expanding `partialEnergy1 N u v`. -/
theorem partialEnergy1_def (N : H × H → ℝ) (u v : H) :
    partialEnergy1 N u v = (1 / 2 : ℝ) * ‖u‖ ^ 2 - N (u, v) :=
  rfl

/-- Simp evaluation of `partialEnergy1 N u v`. -/
@[simp, grind =]
theorem partialEnergy1_apply (N : H × H → ℝ) (u v : H) :
    partialEnergy1 N u v = (1 / 2 : ℝ) * ‖u‖ ^ 2 - N (u, v) :=
  rfl

/-- Second partial energy functional `E₂(u, v) = -(1 / 2) * ‖v‖ ^ 2 - N(u, v)`. -/
def partialEnergy2 (N : H × H → ℝ) (u v : H) : ℝ :=
  -(1 / 2 : ℝ) * ‖v‖ ^ 2 - N (u, v)

/-- Definitional equality expanding `partialEnergy2 N u v`. -/
theorem partialEnergy2_def (N : H × H → ℝ) (u v : H) :
    partialEnergy2 N u v = -(1 / 2 : ℝ) * ‖v‖ ^ 2 - N (u, v) :=
  rfl

/-- Simp evaluation of `partialEnergy2 N u v`. -/
@[simp, grind =]
theorem partialEnergy2_apply (N : H × H → ℝ) (u v : H) :
    partialEnergy2 N u v = -(1 / 2 : ℝ) * ‖v‖ ^ 2 - N (u, v) :=
  rfl

end PartialFunctionals

section PartialGradients

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz partial gradient `N_u(u, v) : H` representing `h ↦ fderiv ℝ N (u, v) (h, 0)`. -/
def partialGradU (N : H × H → ℝ) (u v : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm
    ((fderiv ℝ N (u, v)).comp (ContinuousLinearMap.inl ℝ H H))

/-- Definitional equality expanding `partialGradU N u v`. -/
theorem partialGradU_def (N : H × H → ℝ) (u v : H) :
    partialGradU N u v =
      (InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ N (u, v)).comp (ContinuousLinearMap.inl ℝ H H)) :=
  rfl

/-- Riesz partial gradient `N_v(u, v) : H` representing `h ↦ fderiv ℝ N (u, v) (0, h)`. -/
def partialGradV (N : H × H → ℝ) (u v : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm
    ((fderiv ℝ N (u, v)).comp (ContinuousLinearMap.inr ℝ H H))

/-- Definitional equality expanding `partialGradV N u v`. -/
theorem partialGradV_def (N : H × H → ℝ) (u v : H) :
    partialGradV N u v =
      (InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ N (u, v)).comp (ContinuousLinearMap.inr ℝ H H)) :=
  rfl

/-- Riesz partial gradient `E₁₁(u, v) = u - N_u(u, v)` of `u ↦ partialEnergy1 N u v`. -/
def partialGradE1 (N : H × H → ℝ) (u v : H) : H :=
  u - partialGradU N u v

/-- Definitional equality expanding `partialGradE1 N u v`. -/
theorem partialGradE1_def (N : H × H → ℝ) (u v : H) :
    partialGradE1 N u v = u - partialGradU N u v :=
  rfl

/-- Simp unfolding of `partialGradE1 N u v`. -/
@[simp, grind =]
theorem partialGradE1_apply (N : H × H → ℝ) (u v : H) :
    partialGradE1 N u v = u - partialGradU N u v :=
  rfl

/-- Riesz partial gradient `E₂₂(u, v) = -v - N_v(u, v)` of `v ↦ partialEnergy2 N u v`. -/
def partialGradE2 (N : H × H → ℝ) (u v : H) : H :=
  -v - partialGradV N u v

/-- Definitional equality expanding `partialGradE2 N u v`. -/
theorem partialGradE2_def (N : H × H → ℝ) (u v : H) :
    partialGradE2 N u v = -v - partialGradV N u v :=
  rfl

/-- Simp unfolding of `partialGradE2 N u v`. -/
@[simp, grind =]
theorem partialGradE2_apply (N : H × H → ℝ) (u v : H) :
    partialGradE2 N u v = -v - partialGradV N u v :=
  rfl

/-- Inner-product characterization of `partialGradU`:
`⟪partialGradU N u v, h⟫_ℝ = fderiv ℝ N (u, v) (h, 0)`. -/
@[simp, grind =]
theorem inner_partialGradU (N : H × H → ℝ) (u v h : H) :
    ⟪partialGradU N u v, h⟫_ℝ = fderiv ℝ N (u, v) (h, 0) := by
  simp [partialGradU]

/-- Inner-product characterization of `partialGradV`:
`⟪partialGradV N u v, h⟫_ℝ = fderiv ℝ N (u, v) (0, h)`. -/
@[simp, grind =]
theorem inner_partialGradV (N : H × H → ℝ) (u v h : H) :
    ⟪partialGradV N u v, h⟫_ℝ = fderiv ℝ N (u, v) (0, h) := by
  simp [partialGradV]

/-- Inner-product characterization of `partialGradE1`. -/
theorem inner_partialGradE1 (N : H × H → ℝ) (u v h : H) :
    ⟪partialGradE1 N u v, h⟫_ℝ = ⟪u, h⟫_ℝ - fderiv ℝ N (u, v) (h, 0) := by
  rw [partialGradE1, inner_sub_left, inner_partialGradU]

/-- Inner-product characterization of `partialGradE2`. -/
theorem inner_partialGradE2 (N : H × H → ℝ) (u v h : H) :
    ⟪partialGradE2 N u v, h⟫_ℝ = -⟪v, h⟫_ℝ - fderiv ℝ N (u, v) (0, h) := by
  rw [partialGradE2, inner_sub_left, inner_neg_left, inner_partialGradV]

omit [CompleteSpace H] in
private lemma hasFDerivAt_half_norm_sq (x : H) :
    HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w
  simp [innerSL_apply_apply]

omit [CompleteSpace H] in
private lemma hasFDerivAt_neg_half_norm_sq (x : H) :
    HasFDerivAt (fun z : H ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) (-innerSL ℝ x) x := by
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
  ext w
  simp [innerSL_apply_apply]

omit [CompleteSpace H] in
/-- Pointwise Fréchet derivative formula for `energyFunctional N` at `(u, v)`. -/
theorem hasFDerivAt_energyFunctional {N : H × H → ℝ} {u v : H}
    (hN : DifferentiableAt ℝ N (u, v)) :
    HasFDerivAt (energyFunctional N)
      ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H H) -
        (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ H H) - fderiv ℝ N (u, v)) (u, v) := by
  have h1 : HasFDerivAt (fun p : H × H ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2)
      ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H H)) (u, v) :=
    HasFDerivAt.comp (f := ContinuousLinearMap.fst ℝ H H) (u, v) (hasFDerivAt_half_norm_sq u)
      (ContinuousLinearMap.fst ℝ H H).hasFDerivAt
  have h2 : HasFDerivAt (fun p : H × H ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2)
      ((innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ H H)) (u, v) :=
    HasFDerivAt.comp (f := ContinuousLinearMap.snd ℝ H H) (u, v) (hasFDerivAt_half_norm_sq v)
      (ContinuousLinearMap.snd ℝ H H).hasFDerivAt
  exact (h1.sub h2).sub hN.hasFDerivAt

/-- Pointwise Fréchet derivative of `energyFunctional N` paired with `(h₁, h₂)` equals
`⟪partialGradE1 N u v, h₁⟫_ℝ + ⟪partialGradE2 N u v, h₂⟫_ℝ`. -/
theorem fderiv_energyFunctional_apply {N : H × H → ℝ} {u v : H}
    (hN : DifferentiableAt ℝ N (u, v)) (h₁ h₂ : H) :
    fderiv ℝ (energyFunctional N) (u, v) (h₁, h₂) =
      ⟪partialGradE1 N u v, h₁⟫_ℝ + ⟪partialGradE2 N u v, h₂⟫_ℝ := by
  rw [(hasFDerivAt_energyFunctional hN).fderiv]
  have hsplit : (h₁, h₂) = (h₁, (0 : H)) + ((0 : H), h₂) := by simp
  have hlin : fderiv ℝ N (u, v) (h₁, h₂) =
      fderiv ℝ N (u, v) (h₁, 0) + fderiv ℝ N (u, v) (0, h₂) := by
    conv_lhs => rw [hsplit]
    exact (fderiv ℝ N (u, v)).map_add (h₁, 0) (0, h₂)
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply]
  rw [hlin, inner_partialGradE1, inner_partialGradE2]
  ring

omit [CompleteSpace H] in
/-- Global Fréchet differentiability of `energyFunctional N` when `N` is differentiable. -/
theorem differentiable_energyFunctional {N : H × H → ℝ} (hN : Differentiable ℝ N) :
    Differentiable ℝ (energyFunctional N) :=
  fun p ↦ (hasFDerivAt_energyFunctional (hN p)).differentiableAt

/-- Pointwise Fréchet derivative of `x ↦ partialEnergy1 N x v` at `u` is represented via
`InnerProductSpace.toDual ℝ H` by `partialGradE1 N u v`. -/
theorem hasFDerivAt_partialEnergy1 {N : H × H → ℝ} {u v : H}
    (hN : DifferentiableAt ℝ N (u, v)) :
    HasFDerivAt (fun x : H ↦ partialEnergy1 N x v)
      (InnerProductSpace.toDual ℝ H (partialGradE1 N u v)) u := by
  have hN1 : HasFDerivAt (fun x : H ↦ N (x, v))
      ((fderiv ℝ N (u, v)).comp (ContinuousLinearMap.inl ℝ H H)) u :=
    hN.hasFDerivAt.comp u (hasFDerivAt_prodMk_left u v)
  refine ((hasFDerivAt_half_norm_sq u).sub hN1).congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Pointwise Fréchet derivative of `y ↦ partialEnergy2 N u y` at `v` is represented via
`InnerProductSpace.toDual ℝ H` by `partialGradE2 N u v`. -/
theorem hasFDerivAt_partialEnergy2 {N : H × H → ℝ} {u v : H}
    (hN : DifferentiableAt ℝ N (u, v)) :
    HasFDerivAt (fun y : H ↦ partialEnergy2 N u y)
      (InnerProductSpace.toDual ℝ H (partialGradE2 N u v)) v := by
  have hN2 : HasFDerivAt (fun y : H ↦ N (u, y))
      ((fderiv ℝ N (u, v)).comp (ContinuousLinearMap.inr ℝ H H)) v :=
    hN.hasFDerivAt.comp v (hasFDerivAt_prodMk_right u v)
  refine ((hasFDerivAt_neg_half_norm_sq v).sub hN2).congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Global Fréchet differentiability of `x ↦ partialEnergy1 N x v` when `N` is differentiable. -/
theorem differentiable_partialEnergy1 {N : H × H → ℝ} (hN : Differentiable ℝ N) (v : H) :
    Differentiable ℝ (fun x : H ↦ partialEnergy1 N x v) :=
  fun u ↦ (hasFDerivAt_partialEnergy1 (hN (u, v))).differentiableAt

/-- Global Fréchet differentiability of `y ↦ partialEnergy2 N u y` when `N` is differentiable. -/
theorem differentiable_partialEnergy2 {N : H × H → ℝ} (hN : Differentiable ℝ N) (u : H) :
    Differentiable ℝ (fun y : H ↦ partialEnergy2 N u y) :=
  fun v ↦ (hasFDerivAt_partialEnergy2 (hN (u, v))).differentiableAt

/-- Operator norm identity `‖fderiv ℝ (fun x ↦ partialEnergy1 N x v) u‖ = ‖partialGradE1 N u v‖`
from Riesz isometric duality. -/
theorem norm_fderiv_partialEnergy1 {N : H × H → ℝ} {u v : H}
    (hN : DifferentiableAt ℝ N (u, v)) :
    ‖fderiv ℝ (fun x : H ↦ partialEnergy1 N x v) u‖ = ‖partialGradE1 N u v‖ := by
  rw [(hasFDerivAt_partialEnergy1 hN).fderiv, LinearIsometryEquiv.norm_map]

/-- Operator norm identity `‖fderiv ℝ (fun y ↦ partialEnergy2 N u y) v‖ = ‖partialGradE2 N u v‖`
from Riesz isometric duality. -/
theorem norm_fderiv_partialEnergy2 {N : H × H → ℝ} {u v : H}
    (hN : DifferentiableAt ℝ N (u, v)) :
    ‖fderiv ℝ (fun y : H ↦ partialEnergy2 N u y) v‖ = ‖partialGradE2 N u v‖ := by
  rw [(hasFDerivAt_partialEnergy2 hN).fderiv, LinearIsometryEquiv.norm_map]

/-- Continuity of `p ↦ partialGradU N p.1 p.2` when `N` is `C¹`. -/
theorem continuous_partialGradU {N : H × H → ℝ} (hN : ContDiff ℝ 1 N) :
    Continuous (fun p : H × H ↦ partialGradU N p.1 p.2) := by
  let compInl : ((H × H) →L[ℝ] ℝ) →L[ℝ] H →L[ℝ] ℝ :=
    (ContinuousLinearMap.compSL H (H × H) ℝ (RingHom.id ℝ) (RingHom.id ℝ)).flip
      (ContinuousLinearMap.inl ℝ H H)
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
    (compInl.continuous.comp (hN.continuous_fderiv one_ne_zero))

/-- Continuity of `p ↦ partialGradV N p.1 p.2` when `N` is `C¹`. -/
theorem continuous_partialGradV {N : H × H → ℝ} (hN : ContDiff ℝ 1 N) :
    Continuous (fun p : H × H ↦ partialGradV N p.1 p.2) := by
  let compInr : ((H × H) →L[ℝ] ℝ) →L[ℝ] H →L[ℝ] ℝ :=
    (ContinuousLinearMap.compSL H (H × H) ℝ (RingHom.id ℝ) (RingHom.id ℝ)).flip
      (ContinuousLinearMap.inr ℝ H H)
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
    (compInr.continuous.comp (hN.continuous_fderiv one_ne_zero))

/-- Continuity of `p ↦ partialGradE1 N p.1 p.2` when `N` is `C¹`. -/
theorem continuous_partialGradE1 {N : H × H → ℝ} (hN : ContDiff ℝ 1 N) :
    Continuous (fun p : H × H ↦ partialGradE1 N p.1 p.2) :=
  continuous_fst.sub (continuous_partialGradU hN)

/-- Continuity of `p ↦ partialGradE2 N p.1 p.2` when `N` is `C¹`. -/
theorem continuous_partialGradE2 {N : H × H → ℝ} (hN : ContDiff ℝ 1 N) :
    Continuous (fun p : H × H ↦ partialGradE2 N p.1 p.2) :=
  continuous_snd.neg.sub (continuous_partialGradV hN)

/-- Partial critical point predicate for `(partialEnergy1 N, partialEnergy2 N)`:
`partialGradE1 N u v = 0` and `partialGradE2 N u v = 0`. -/
def IsPartialCriticalPoint (N : H × H → ℝ) (u v : H) : Prop :=
  partialGradE1 N u v = 0 ∧ partialGradE2 N u v = 0

/-- Definitional equality expanding `IsPartialCriticalPoint N u v`. -/
theorem isPartialCriticalPoint_def (N : H × H → ℝ) (u v : H) :
    IsPartialCriticalPoint N u v = (partialGradE1 N u v = 0 ∧ partialGradE2 N u v = 0) :=
  rfl

/-- Simp characterization of `IsPartialCriticalPoint N u v`. -/
@[simp, grind =]
theorem isPartialCriticalPoint_iff {N : H × H → ℝ} {u v : H} :
    IsPartialCriticalPoint N u v ↔ partialGradE1 N u v = 0 ∧ partialGradE2 N u v = 0 :=
  Iff.rfl

/-- Equivalence between `IsPartialCriticalPoint N u v` and the coupled system
`u = partialGradU N u v ∧ -v = partialGradV N u v`. -/
theorem isPartialCriticalPoint_iff_eq_partialGrad {N : H × H → ℝ} {u v : H} :
    IsPartialCriticalPoint N u v ↔ u = partialGradU N u v ∧ -v = partialGradV N u v := by
  simp only [isPartialCriticalPoint_iff, partialGradE1, partialGradE2, sub_eq_zero]

/-- Norms of both partial gradients are bounded by the operator norm of
`fderiv ℝ (energyFunctional N) (u, v)`. -/
theorem norm_partialGradE_le_norm_fderiv_energyFunctional {N : H × H → ℝ} {u v : H}
    (hN : DifferentiableAt ℝ N (u, v)) :
    ‖partialGradE1 N u v‖ ≤ ‖fderiv ℝ (energyFunctional N) (u, v)‖ ∧
      ‖partialGradE2 N u v‖ ≤ ‖fderiv ℝ (energyFunctional N) (u, v)‖ := by
  constructor
  · by_cases h1 : partialGradE1 N u v = 0
    · rw [h1, norm_zero]
      exact norm_nonneg _
    · have hpos : 0 < ‖partialGradE1 N u v‖ := norm_pos_iff.mpr h1
      have heval := fderiv_energyFunctional_apply hN (partialGradE1 N u v) 0
      rw [inner_zero_right, add_zero, real_inner_self_eq_norm_sq] at heval
      have hle : ‖partialGradE1 N u v‖ ^ 2 ≤
          ‖fderiv ℝ (energyFunctional N) (u, v)‖ * ‖(partialGradE1 N u v, (0 : H))‖ :=
        heval ▸ (le_abs_self _).trans
          ((fderiv ℝ (energyFunctional N) (u, v)).le_opNorm (partialGradE1 N u v, 0))
      rw [show ‖(partialGradE1 N u v, (0 : H))‖ = ‖partialGradE1 N u v‖ by simp [Prod.norm_def],
        sq] at hle
      exact le_of_mul_le_mul_right hle hpos
  · by_cases h2 : partialGradE2 N u v = 0
    · rw [h2, norm_zero]
      exact norm_nonneg _
    · have hpos : 0 < ‖partialGradE2 N u v‖ := norm_pos_iff.mpr h2
      have heval := fderiv_energyFunctional_apply hN 0 (partialGradE2 N u v)
      rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at heval
      have hle : ‖partialGradE2 N u v‖ ^ 2 ≤
          ‖fderiv ℝ (energyFunctional N) (u, v)‖ * ‖((0 : H), partialGradE2 N u v)‖ :=
        heval ▸ (le_abs_self _).trans
          ((fderiv ℝ (energyFunctional N) (u, v)).le_opNorm (0, partialGradE2 N u v))
      rw [show ‖((0 : H), partialGradE2 N u v)‖ = ‖partialGradE2 N u v‖ by simp [Prod.norm_def],
        sq] at hle
      exact le_of_mul_le_mul_right hle hpos

/-- **Equivalence between critical points of `energyFunctional` and partial critical points.** If
`N` is Fréchet differentiable at `(u_star, v_star)`, then `(u_star, v_star)` is a critical point of
`energyFunctional N` if and only if it is a partial critical point of
`(partialEnergy1 N, partialEnergy2 N)`. -/
theorem fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint {N : H × H → ℝ}
    {u_star v_star : H} (hN : DifferentiableAt ℝ N (u_star, v_star)) :
    fderiv ℝ (energyFunctional N) (u_star, v_star) = 0 ↔
      IsPartialCriticalPoint N u_star v_star := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨hle1, hle2⟩ := norm_partialGradE_le_norm_fderiv_energyFunctional hN
    rw [h0, norm_zero] at hle1 hle2
    exact ⟨norm_le_zero_iff.mp hle1, norm_le_zero_iff.mp hle2⟩
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [← Prod.eta w, fderiv_energyFunctional_apply hN w.1 w.2, h1, h2]
    simp

end PartialGradients

/-! ### Existence of partial critical points and Nash equilibria -/

section Existence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma partialGradE1_linear_bound {N : H × H → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00_pos : 0 < 1 - M 0 0) (h01_nn : 0 ≤ M 0 1)
    (h2u : ∀ u v u' v' : H,
      ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
        M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖)
    {u w : H} {R : ℝ} (hR : 0 ≤ R) (he1 : ‖partialGradE1 N u w‖ ≤ R) :
    ‖u‖ ≤ (M 0 1 / (1 - M 0 0)) * ‖w‖ + (R + ‖partialGradU N 0 0‖) / (1 - M 0 0) := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [norm_zero]
    positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hpair : ⟪partialGradE1 N u w, u⟫_ℝ ≤ R * ‖u‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he1 (norm_nonneg u))
    have hid : ⟪partialGradE1 N u w, u⟫_ℝ =
        ‖u‖ ^ 2 - ⟪partialGradU N u w - partialGradU N 0 0, u⟫_ℝ - ⟪partialGradU N 0 0, u⟫_ℝ := by
      simp only [partialGradE1, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hmon := h2u u w 0 0
    simp only [sub_zero] at hmon
    have hcs : ⟪partialGradU N 0 0, u⟫_ℝ ≤ ‖partialGradU N 0 0‖ * ‖u‖ := real_inner_le_norm _ _
    have hmul : ((1 - M 0 0) * ‖u‖) * ‖u‖ ≤
        (M 0 1 * ‖w‖ + R + ‖partialGradU N 0 0‖) * ‖u‖ := by
      nlinarith [sq ‖u‖]
    have hlin := le_of_mul_le_mul_right hmul hu_pos
    rw [← le_div_iff₀' h00_pos] at hlin
    calc ‖u‖ ≤ (M 0 1 * ‖w‖ + R + ‖partialGradU N 0 0‖) / (1 - M 0 0) := hlin
      _ = (M 0 1 / (1 - M 0 0)) * ‖w‖ + (R + ‖partialGradU N 0 0‖) / (1 - M 0 0) := by ring

private lemma partialGradE2_linear_bound {N : H × H → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h11_pos : 0 < 1 - M 1 1) (h10_nn : 0 ≤ M 1 0)
    (h2v : ∀ u v u' v' : H,
      ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
        -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖))
    {u v : H} {R : ℝ} (hR : 0 ≤ R) (he2 : ‖partialGradE2 N u v‖ ≤ R) :
    ‖v‖ ≤ (M 1 0 / (1 - M 1 1)) * ‖u‖ + (R + ‖partialGradV N 0 0‖) / (1 - M 1 1) := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [norm_zero]
    positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hpair : ⟪-partialGradE2 N u v, v⟫_ℝ ≤ R * ‖v‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right he2 (norm_nonneg v)
    have hid : ⟪-partialGradE2 N u v, v⟫_ℝ =
        ‖v‖ ^ 2 + ⟪partialGradV N u v - partialGradV N 0 0, v⟫_ℝ + ⟪partialGradV N 0 0, v⟫_ℝ := by
      simp only [partialGradE2, neg_sub, sub_neg_eq_add, inner_add_left, inner_sub_left,
        real_inner_self_eq_norm_sq]
      ring
    have hmon := h2v u v 0 0
    simp only [sub_zero] at hmon
    have hcs : -⟪partialGradV N 0 0, v⟫_ℝ ≤ ‖partialGradV N 0 0‖ * ‖v‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans (by rw [norm_neg])
    have hmul : ((1 - M 1 1) * ‖v‖) * ‖v‖ ≤
        (M 1 0 * ‖u‖ + R + ‖partialGradV N 0 0‖) * ‖v‖ := by
      nlinarith [sq ‖v‖]
    have hlin := le_of_mul_le_mul_right hmul hv_pos
    rw [← le_div_iff₀' h11_pos] at hlin
    calc ‖v‖ ≤ (M 1 0 * ‖u‖ + R + ‖partialGradV N 0 0‖) / (1 - M 1 1) := hlin
      _ = (M 1 0 / (1 - M 1 1)) * ‖u‖ + (R + ‖partialGradV N 0 0‖) / (1 - M 1 1) := by ring

/-- **Generalized existence of partial critical points and Nash equilibria under partial quadratic
coercivity.** Assume `N : H × H → ℝ` is `C¹`, `u ↦ N(u, v)` grows at most like `α_over * ‖u‖² + C_v`
with `α_over < 1/2` for each fixed `v`, `v ↦ N(u, v)` is bounded below by `-α_under * ‖v‖² - C_u`
with `α_under < 1/2` for each fixed `u`, and `(partialGradU N, partialGradV N)` satisfies the
matrix monotonicity condition with an entrywise nonnegative `2 × 2` matrix `M` convergent to zero.
Then there exists `(u_star, v_star) : H × H` which is simultaneously a partial critical point of
`(partialEnergy1 N, partialEnergy2 N)`, a critical point of `energyFunctional N`, a global minimizer
of `u ↦ partialEnergy1 N u v_star`, and a global maximizer of `v ↦ partialEnergy2 N u_star v`. -/
theorem exists_isPartialCriticalPoint_of_partial_coercive {N : H × H → ℝ}
    (hN : ContDiff ℝ 1 N)
    (hcoerc : ∃ α_over < (1 / 2 : ℝ), ∃ α_under < (1 / 2 : ℝ),
      (∀ v : H, ∃ C_v : ℝ, ∀ u : H, N (u, v) ≤ α_over * ‖u‖ ^ 2 + C_v) ∧
      (∀ u : H, ∃ C_u : ℝ, ∀ v : H, -α_under * ‖v‖ ^ 2 - C_u ≤ N (u, v)))
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsEntrywiseNonneg)
    (h2 : ∀ u v u' v' : H,
      ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
        M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
      ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
        -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖))
    (h3 : IsConvergentToZero M) :
    ∃ p : H × H,
      IsPartialCriticalPoint N p.1 p.2 ∧
      fderiv ℝ (energyFunctional N) p = 0 ∧
      partialEnergy1 N p.1 p.2 = (⨅ u : H, partialEnergy1 N u p.2) ∧
      IsMinOn (fun u : H ↦ partialEnergy1 N u p.2) Set.univ p.1 ∧
      partialEnergy2 N p.1 p.2 = (⨆ v : H, partialEnergy2 N p.1 v) ∧
      IsMaxOn (fun v : H ↦ partialEnergy2 N p.1 v) Set.univ p.2 := by
  have hN_diff : Differentiable ℝ N := hN.differentiable one_ne_zero
  obtain ⟨α_over, hα_over, α_under, hα_under, hN_up, hN_low⟩ := hcoerc
  -- Step 1: Partial boundedness below of E₁(·, v) and above of E₂(u, ·)
  have hE1_bdd (v : H) : BddBelow (Set.range fun u : H ↦ partialEnergy1 N u v) := by
    obtain ⟨C_v, hC_v⟩ := hN_up v
    refine ⟨-C_v, forall_mem_range.mpr fun u ↦ ?_⟩
    have hpos : 0 ≤ (1 / 2 - α_over) * ‖u‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith [hC_v u, partialEnergy1_apply N u v]
  have hE2_bdd (u : H) : BddAbove (Set.range fun v : H ↦ partialEnergy2 N u v) := by
    obtain ⟨C_u, hC_u⟩ := hN_low u
    refine ⟨C_u, forall_mem_range.mpr fun v ↦ ?_⟩
    have hpos : 0 ≤ (1 / 2 - α_under) * ‖v‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith [hC_u v, partialEnergy2_apply N u v]
  -- Step 2: Ekeland recursive sequence construction (indexed directly at k = 0, 1, 2, ...)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by simp only [ε]; positivity
  have hε_le_one (k : ℕ) : ε k ≤ 1 := by
    simp only [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hstep_u (w : H) (k : ℕ) :
      ∃ u' : H, partialEnergy1 N u' w ≤ (⨅ u : H, partialEnergy1 N u w) + ε k ∧
        ‖partialGradE1 N u' w‖ ≤ ε k := by
    obtain ⟨u', hval, hdf⟩ :=
      exists_approxInf_and_norm_fderiv_le (differentiable_partialEnergy1 hN_diff w)
        (hE1_bdd w) (hε_pos k)
    rw [norm_fderiv_partialEnergy1 (hN_diff (u', w))] at hdf
    exact ⟨u', hval, hdf⟩
  have hstep_v (u' : H) (k : ℕ) :
      ∃ v' : H, (⨆ v : H, partialEnergy2 N u' v) - ε k ≤ partialEnergy2 N u' v' ∧
        ‖partialGradE2 N u' v'‖ ≤ ε k := by
    obtain ⟨v', hval, hdf⟩ :=
      exists_approxSup_and_norm_fderiv_le (differentiable_partialEnergy2 hN_diff u')
        (hE2_bdd u') (hε_pos k)
    rw [norm_fderiv_partialEnergy2 (hN_diff (u', v'))] at hdf
    exact ⟨v', hval, hdf⟩
  choose nextU hnextU_val hnextU_grad using hstep_u
  choose nextV hnextV_val hnextV_grad using hstep_v
  let uv : ℕ → H × H :=
    Nat.rec ((0 : H), (0 : H)) fun n prev ↦
      let u_next := nextU prev.2 (n + 1)
      let v_next := nextV u_next (n + 1)
      (u_next, v_next)
  let u_seq : ℕ → H := fun k ↦ (uv k).1
  let v_seq : ℕ → H := fun k ↦ (uv k).2
  have hu_val (n : ℕ) :
      partialEnergy1 N (u_seq (n + 1)) (v_seq n) ≤
        (⨅ u : H, partialEnergy1 N u (v_seq n)) + ε (n + 1) :=
    hnextU_val (v_seq n) (n + 1)
  have hv_val (n : ℕ) :
      (⨆ v : H, partialEnergy2 N (u_seq (n + 1)) v) - ε (n + 1) ≤
        partialEnergy2 N (u_seq (n + 1)) (v_seq (n + 1)) :=
    hnextV_val (u_seq (n + 1)) (n + 1)
  have hu_grad (n : ℕ) : ‖partialGradE1 N (u_seq (n + 1)) (v_seq n)‖ ≤ ε (n + 1) :=
    hnextU_grad (v_seq n) (n + 1)
  have hv_grad (n : ℕ) : ‖partialGradE2 N (u_seq (n + 1)) (v_seq (n + 1))‖ ≤ ε (n + 1) :=
    hnextV_grad (u_seq (n + 1)) (n + 1)
  -- Step 3: Norm boundedness of (u_seq k) and (v_seq k)
  obtain ⟨h00, h11, hdet⟩ := (isConvergentToZero_fin_two_iff hM).mp h3
  have h00_pos : 0 < 1 - M 0 0 := sub_pos.mpr h00
  have h11_pos : 0 < 1 - M 1 1 := sub_pos.mpr h11
  have h01_nn : 0 ≤ M 0 1 := hM 0 1
  have h10_nn : 0 ≤ M 1 0 := hM 1 0
  set ρ : ℝ := (M 1 0 / (1 - M 1 1)) * (M 0 1 / (1 - M 0 0))
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := by
    have hmul_pos : 0 < (1 - M 0 0) * (1 - M 1 1) := mul_pos h00_pos h11_pos
    have heq : ρ = (M 0 1 * M 1 0) / ((1 - M 0 0) * (1 - M 1 1)) := by
      simp only [ρ, div_mul_div_comm, mul_comm (M 1 0) (M 0 1),
        mul_comm (1 - M 1 1) (1 - M 0 0)]
    rw [heq]
    exact (div_lt_one hmul_pos).mpr hdet
  set K_u : ℝ := (1 + ‖partialGradU N 0 0‖) / (1 - M 0 0)
  set K_v : ℝ := (M 1 0 / (1 - M 1 1)) * K_u + (1 + ‖partialGradV N 0 0‖) / (1 - M 1 1)
  have hKu_nn : 0 ≤ K_u := by positivity
  have hKv_nn : 0 ≤ K_v := by positivity
  have hu_step_bd (n : ℕ) :
      ‖u_seq (n + 1)‖ ≤ (M 0 1 / (1 - M 0 0)) * ‖v_seq n‖ + K_u :=
    partialGradE1_linear_bound h00_pos h01_nn (fun a b c d ↦ (h2 a b c d).1) zero_le_one
      ((hu_grad n).trans (hε_le_one (n + 1)))
  have hv_step_bd (n : ℕ) : ‖v_seq (n + 1)‖ ≤ ρ * ‖v_seq n‖ + K_v := by
    have hv_u := partialGradE2_linear_bound h11_pos h10_nn (fun a b c d ↦ (h2 a b c d).2)
      zero_le_one ((hv_grad n).trans (hε_le_one (n + 1)))
    have hmul_u := mul_le_mul_of_nonneg_left (hu_step_bd n) (div_nonneg h10_nn h11_pos.le)
    calc ‖v_seq (n + 1)‖
        ≤ (M 1 0 / (1 - M 1 1)) * ((M 0 1 / (1 - M 0 0)) * ‖v_seq n‖ + K_u) +
            (1 + ‖partialGradV N 0 0‖) / (1 - M 1 1) := by linarith
      _ = ρ * ‖v_seq n‖ + K_v := by simp only [ρ, K_v]; ring
  set B_max_v : ℝ := K_v / (1 - ρ)
  have h1_sub_ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hv_all_bd : ∀ k : ℕ, ‖v_seq k‖ ≤ B_max_v := by
    intro k
    induction k with
    | zero =>
        change ‖(0 : H)‖ ≤ B_max_v
        rw [norm_zero]
        exact div_nonneg hKv_nn h1_sub_ρ.le
    | succ n ih =>
        have hstep := hv_step_bd n
        have hmul_ih : ρ * ‖v_seq n‖ ≤ ρ * B_max_v := mul_le_mul_of_nonneg_left ih hρ_nn
        have heq : ρ * B_max_v + K_v = B_max_v := by
          simp only [B_max_v]
          field_simp [h1_sub_ρ.ne']
          ring
        linarith
  set B_max_u : ℝ := (M 0 1 / (1 - M 0 0)) * B_max_v + K_u
  have hu_all_bd : ∀ k : ℕ, ‖u_seq k‖ ≤ B_max_u := by
    intro k
    rcases k with _ | n
    · change ‖(0 : H)‖ ≤ B_max_u
      rw [norm_zero]
      have : 0 ≤ B_max_v := div_nonneg hKv_nn h1_sub_ρ.le
      positivity
    · have hstep := hu_step_bd n
      have hmul := mul_le_mul_of_nonneg_left (hv_all_bd n) (div_nonneg h01_nn h00_pos.le)
      linarith
  -- Step 4: Cauchy property via Varga regular splitting and uniform vector iteration
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![M 0 0, 0], ![M 1 0, M 1 1]]
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, M 0 1], ![0, 0]]
  have hL_nn : L.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [L, hM 0 0, hM 1 0, hM 1 1]
  have hU_nn : U.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U, h01_nn]
  have hLU_eq : L + U = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, U]
  obtain ⟨h1L_unit, h1L_inv_nn, hA_nn, hA_conv⟩ :=
    isConvergentToZero_inv_one_sub_mul_of_add hL_nn hU_nn (hLU_eq.symm ▸ h3)
  have hdet1L : IsUnit (1 - L).det := (Matrix.isUnit_iff_isUnit_det _).mp h1L_unit
  let x : ℕ → ℕ → Fin 2 → ℝ :=
    fun k p ↦ ![‖u_seq (k + 1 + p) - u_seq (k + 1)‖, ‖v_seq (k + 1 + p) - v_seq (k + 1)‖]
  let z : ℕ → ℕ → Fin 2 → ℝ := fun k _ ↦ ![2 / ((k : ℝ) + 2), 2 / ((k : ℝ) + 2)]
  let y : ℕ → ℕ → Fin 2 → ℝ := fun k p ↦ (1 - L)⁻¹ *ᵥ z k p
  have hx_diff_u (n p : ℕ) :
      ‖u_seq (n + 1 + p) - u_seq (n + 1)‖ ≤
        2 / ((n : ℝ) + 2) + M 0 0 * ‖u_seq (n + 1 + p) - u_seq (n + 1)‖ +
          M 0 1 * ‖v_seq (n + p) - v_seq n‖ := by
    set du : H := u_seq (n + 1 + p) - u_seq (n + 1)
    by_cases hdu0 : du = 0
    · rw [show ‖du‖ = 0 by simp [hdu0]]
      have h1 : 0 ≤ 2 / ((n : ℝ) + 2) := by positivity
      have h3' : 0 ≤ M 0 1 * ‖v_seq (n + p) - v_seq n‖ := mul_nonneg h01_nn (norm_nonneg _)
      linarith
    · have hdu_pos : 0 < ‖du‖ := norm_pos_iff.mpr hdu0
      have hidx : n + 1 + p = (n + p) + 1 := by omega
      have hid : ‖du‖ ^ 2 =
          ⟪partialGradE1 N (u_seq ((n + p) + 1)) (v_seq (n + p)) -
              partialGradE1 N (u_seq (n + 1)) (v_seq n), du⟫_ℝ +
            ⟪partialGradU N (u_seq ((n + p) + 1)) (v_seq (n + p)) -
              partialGradU N (u_seq (n + 1)) (v_seq n), du⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ← inner_add_left]
        congr 1
        simp only [du, hidx, partialGradE1]
        abel
      have he1_sum : ‖partialGradE1 N (u_seq ((n + p) + 1)) (v_seq (n + p)) -
          partialGradE1 N (u_seq (n + 1)) (v_seq n)‖ ≤ 2 / ((n : ℝ) + 2) := by
        have hkp_le : ε ((n + p) + 1) ≤ ε (n + 1) := by
          simp only [ε]
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right n p) 1) 1
        calc ‖partialGradE1 N (u_seq ((n + p) + 1)) (v_seq (n + p)) -
              partialGradE1 N (u_seq (n + 1)) (v_seq n)‖
            ≤ ‖partialGradE1 N (u_seq ((n + p) + 1)) (v_seq (n + p))‖ +
                ‖partialGradE1 N (u_seq (n + 1)) (v_seq n)‖ := norm_sub_le _ _
          _ ≤ ε ((n + p) + 1) + ε (n + 1) := add_le_add (hu_grad (n + p)) (hu_grad n)
          _ ≤ ε (n + 1) + ε (n + 1) := by linarith
          _ = 2 / ((n : ℝ) + 2) := by simp only [ε]; push_cast; ring
      have hcs : ⟪partialGradE1 N (u_seq ((n + p) + 1)) (v_seq (n + p)) -
          partialGradE1 N (u_seq (n + 1)) (v_seq n), du⟫_ℝ ≤ (2 / ((n : ℝ) + 2)) * ‖du‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he1_sum (norm_nonneg du))
      have hmon : ⟪partialGradU N (u_seq ((n + p) + 1)) (v_seq (n + p)) -
            partialGradU N (u_seq (n + 1)) (v_seq n), du⟫_ℝ ≤
          M 0 0 * ‖du‖ ^ 2 + M 0 1 * ‖du‖ * ‖v_seq (n + p) - v_seq n‖ := by
        have h := (h2 (u_seq (n + 1 + p)) (v_seq (n + p)) (u_seq (n + 1)) (v_seq n)).1
        simpa only [du, hidx] using h
      have hmul : ‖du‖ * ‖du‖ ≤
          (2 / ((n : ℝ) + 2) + M 0 0 * ‖du‖ + M 0 1 * ‖v_seq (n + p) - v_seq n‖) * ‖du‖ := by
        nlinarith [sq ‖du‖]
      exact le_of_mul_le_mul_right hmul hdu_pos
  have hx_diff_v (n p : ℕ) :
      ‖v_seq (n + 1 + p) - v_seq (n + 1)‖ ≤
        2 / ((n : ℝ) + 2) + M 1 1 * ‖v_seq (n + 1 + p) - v_seq (n + 1)‖ +
          M 1 0 * ‖u_seq (n + 1 + p) - u_seq (n + 1)‖ := by
    set dv : H := v_seq (n + 1 + p) - v_seq (n + 1)
    by_cases hdv0 : dv = 0
    · rw [show ‖dv‖ = 0 by simp [hdv0]]
      have h1 : 0 ≤ 2 / ((n : ℝ) + 2) := by positivity
      have h3' : 0 ≤ M 1 0 * ‖u_seq (n + 1 + p) - u_seq (n + 1)‖ :=
        mul_nonneg h10_nn (norm_nonneg _)
      linarith
    · have hdv_pos : 0 < ‖dv‖ := norm_pos_iff.mpr hdv0
      have hidx : n + 1 + p = (n + p) + 1 := by omega
      have hid : ‖dv‖ ^ 2 =
          ⟪partialGradE2 N (u_seq (n + 1)) (v_seq (n + 1)) -
              partialGradE2 N (u_seq ((n + p) + 1)) (v_seq ((n + p) + 1)), dv⟫_ℝ -
            ⟪partialGradV N (u_seq ((n + p) + 1)) (v_seq ((n + p) + 1)) -
              partialGradV N (u_seq (n + 1)) (v_seq (n + 1)), dv⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]
        congr 1
        simp only [dv, hidx, partialGradE2]
        abel
      have he2_sum : ‖partialGradE2 N (u_seq (n + 1)) (v_seq (n + 1)) -
          partialGradE2 N (u_seq ((n + p) + 1)) (v_seq ((n + p) + 1))‖ ≤ 2 / ((n : ℝ) + 2) := by
        have hkp_le : ε ((n + p) + 1) ≤ ε (n + 1) := by
          simp only [ε]
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right n p) 1) 1
        calc ‖partialGradE2 N (u_seq (n + 1)) (v_seq (n + 1)) -
              partialGradE2 N (u_seq ((n + p) + 1)) (v_seq ((n + p) + 1))‖
            ≤ ‖partialGradE2 N (u_seq (n + 1)) (v_seq (n + 1))‖ +
                ‖partialGradE2 N (u_seq ((n + p) + 1)) (v_seq ((n + p) + 1))‖ := norm_sub_le _ _
          _ ≤ ε (n + 1) + ε ((n + p) + 1) := add_le_add (hv_grad n) (hv_grad (n + p))
          _ ≤ ε (n + 1) + ε (n + 1) := by linarith
          _ = 2 / ((n : ℝ) + 2) := by simp only [ε]; push_cast; ring
      have hcs : ⟪partialGradE2 N (u_seq (n + 1)) (v_seq (n + 1)) -
          partialGradE2 N (u_seq ((n + p) + 1)) (v_seq ((n + p) + 1)), dv⟫_ℝ ≤
            (2 / ((n : ℝ) + 2)) * ‖dv‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he2_sum (norm_nonneg dv))
      have hmon : ⟪partialGradV N (u_seq ((n + p) + 1)) (v_seq ((n + p) + 1)) -
            partialGradV N (u_seq (n + 1)) (v_seq (n + 1)), dv⟫_ℝ ≥
          -(M 1 1 * ‖dv‖ ^ 2 + M 1 0 * ‖u_seq (n + 1 + p) - u_seq (n + 1)‖ * ‖dv‖) := by
        have h := (h2 (u_seq (n + 1 + p)) (v_seq (n + 1 + p))
          (u_seq (n + 1)) (v_seq (n + 1))).2
        simpa only [dv, ← hidx] using h
      have hmul : ‖dv‖ * ‖dv‖ ≤
          (2 / ((n : ℝ) + 2) + M 1 1 * ‖dv‖ +
            M 1 0 * ‖u_seq (n + 1 + p) - u_seq (n + 1)‖) * ‖dv‖ := by
        nlinarith [sq ‖dv‖]
      exact le_of_mul_le_mul_right hmul hdv_pos
  have hx_nn : ∀ k p i, 0 ≤ x k p i := by
    intro k p i
    fin_cases i <;> simp [x]
  have hz_nn : ∀ k p i, 0 ≤ z k p i := by
    intro k p i
    fin_cases i <;>
      · change 0 ≤ 2 / ((k : ℝ) + 2)
        positivity
  have hy_nn : ∀ k p i, 0 ≤ y k p i :=
    fun k p i ↦ h1L_inv_nn.mulVec_nonneg (hz_nn k p) i
  have hrec_raw : ∀ k ≥ 1, ∀ p : ℕ, x k p ≤ L *ᵥ x k p + U *ᵥ x (k - 1) p + z k p := by
    intro k hk p i
    have hidx1 : k + p = k - 1 + 1 + p := by omega
    have hidx2 : k = k - 1 + 1 := by omega
    fin_cases i
    · change x k p 0 ≤ (L *ᵥ x k p + U *ᵥ x (k - 1) p + z k p) 0
      have hu_ineq := hx_diff_u k p
      have heval : (L *ᵥ x k p + U *ᵥ x (k - 1) p + z k p) 0 =
          M 0 0 * ‖u_seq (k + 1 + p) - u_seq (k + 1)‖ +
            M 0 1 * ‖v_seq (k - 1 + 1 + p) - v_seq (k - 1 + 1)‖ + 2 / ((k : ℝ) + 2) := by
        simp [x, z, L, U]
        ring
      have hx0 : x k p 0 = ‖u_seq (k + 1 + p) - u_seq (k + 1)‖ := rfl
      rw [hx0, heval, ← hidx1, ← hidx2]
      linarith
    · change x k p 1 ≤ (L *ᵥ x k p + U *ᵥ x (k - 1) p + z k p) 1
      have hv_ineq := hx_diff_v k p
      have heval : (L *ᵥ x k p + U *ᵥ x (k - 1) p + z k p) 1 =
          M 1 0 * ‖u_seq (k + 1 + p) - u_seq (k + 1)‖ +
            M 1 1 * ‖v_seq (k + 1 + p) - v_seq (k + 1)‖ + 2 / ((k : ℝ) + 2) := by
        simp [x, z, L, U]
        ring
      have hx1 : x k p 1 = ‖v_seq (k + 1 + p) - v_seq (k + 1)‖ := rfl
      rw [hx1, heval]
      linarith
  have hrec_split : ∀ k ≥ 1, ∀ p : ℕ, x k p ≤ ((1 - L)⁻¹ * U) *ᵥ x (k - 1) p + y k p := by
    intro k hk p
    have h1 : (1 - L) *ᵥ x k p ≤ U *ᵥ x (k - 1) p + z k p := by
      intro i
      have hi := hrec_raw k hk p i
      simp only [Pi.add_apply] at hi ⊢
      have hsub : ((1 - L) *ᵥ x k p) i = x k p i - (L *ᵥ x k p) i := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      linarith
    have hmon : (1 - L)⁻¹ *ᵥ ((1 - L) *ᵥ x k p) ≤ (1 - L)⁻¹ *ᵥ (U *ᵥ x (k - 1) p + z k p) := by
      intro i
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h1 j) (h1L_inv_nn i j)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet1L, Matrix.one_mulVec,
      Matrix.mulVec_add, y] using hmon
  have hx_bdd : ∃ C_x : ℝ, ∀ k p i, x k p i ≤ C_x := by
    refine ⟨max (2 * B_max_u) (2 * B_max_v), fun k p i ↦ ?_⟩
    fin_cases i
    · change ‖u_seq (k + 1 + p) - u_seq (k + 1)‖ ≤ _
      have hle : ‖u_seq (k + 1 + p) - u_seq (k + 1)‖ ≤ 2 * B_max_u := by
        calc ‖u_seq (k + 1 + p) - u_seq (k + 1)‖
            ≤ ‖u_seq (k + 1 + p)‖ + ‖u_seq (k + 1)‖ := norm_sub_le _ _
          _ ≤ B_max_u + B_max_u := add_le_add (hu_all_bd (k + 1 + p)) (hu_all_bd (k + 1))
          _ = 2 * B_max_u := by ring
      exact hle.trans (le_max_left _ _)
    · change ‖v_seq (k + 1 + p) - v_seq (k + 1)‖ ≤ _
      have hle : ‖v_seq (k + 1 + p) - v_seq (k + 1)‖ ≤ 2 * B_max_v := by
        calc ‖v_seq (k + 1 + p) - v_seq (k + 1)‖
            ≤ ‖v_seq (k + 1 + p)‖ + ‖v_seq (k + 1)‖ := norm_sub_le _ _
          _ ≤ B_max_v + B_max_v := add_le_add (hv_all_bd (k + 1 + p)) (hv_all_bd (k + 1))
          _ = 2 * B_max_v := by ring
      exact hle.trans (le_max_right _ _)
  have hy_unif : TendstoUniformly (fun k p ↦ y k p) 0 atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have hz_lim : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ ↦ 2 * (1 / (((k + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
        (h1.comp (tendsto_add_atTop_nat 1)).const_mul 2
      simpa only [mul_zero, Function.comp_def, Nat.cast_add, Nat.cast_one,
        show ∀ k : ℕ, 2 * (1 / ((k : ℝ) + 1 + 1)) = 2 / ((k : ℝ) + 2) by intro k; ring] using h2
    have hvec_lim : Tendsto (fun k : ℕ ↦ z k 0) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i <;> exact hz_lim
    have hcont : Continuous fun v : Fin 2 → ℝ ↦ (1 - L)⁻¹ *ᵥ v :=
      continuous_const.matrix_mulVec continuous_id
    have hy0_lim : Tendsto (fun k : ℕ ↦ (1 - L)⁻¹ *ᵥ z k 0) atTop (𝓝 0) := by
      have h := (hcont.tendsto 0).comp hvec_lim
      rw [Matrix.mulVec_zero] at h
      exact h
    filter_upwards [(Metric.tendsto_nhds.mp hy0_lim) δ hδ] with k hk p
    simpa only [y, z, Pi.zero_apply, dist_comm] using hk
  have hx_unif : TendstoUniformly (fun k p ↦ x k p) 0 atTop :=
    tendstoUniformly_zero_of_le_mulVec_add hA_nn hA_conv hx_nn hy_nn hrec_split hx_bdd hy_unif
  have hcauchy_u_shift : CauchySeq (fun k : ℕ ↦ u_seq (k + 1)) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hx_unif δ hδ)
    refine ⟨K₀, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have h0 : ‖x m (n - m) 0‖ ≤ ‖x m (n - m)‖ := norm_le_pi_norm (x m (n - m)) 0
      have hlt : ‖x m (n - m)‖ < δ := by
        simpa [Pi.zero_apply, dist_zero_left] using hK₀ m hm (n - m)
      have heq : m + 1 + (n - m) = n + 1 := by omega
      have hval0 : x m (n - m) 0 = dist (u_seq (m + 1)) (u_seq (n + 1)) := by
        change ‖u_seq (m + 1 + (n - m)) - u_seq (m + 1)‖ = _
        rw [heq, dist_eq_norm, norm_sub_rev]
      rw [hval0, Real.norm_of_nonneg dist_nonneg] at h0
      exact h0.trans_lt hlt
    · have h0 : ‖x n (m - n) 0‖ ≤ ‖x n (m - n)‖ := norm_le_pi_norm (x n (m - n)) 0
      have hlt : ‖x n (m - n)‖ < δ := by
        simpa [Pi.zero_apply, dist_zero_left] using hK₀ n hn (m - n)
      have heq : n + 1 + (m - n) = m + 1 := by omega
      have hval0 : x n (m - n) 0 = dist (u_seq (m + 1)) (u_seq (n + 1)) := by
        change ‖u_seq (n + 1 + (m - n)) - u_seq (n + 1)‖ = _
        rw [heq, dist_eq_norm]
      rw [hval0, Real.norm_of_nonneg dist_nonneg] at h0
      exact h0.trans_lt hlt
  have hcauchy_v_shift : CauchySeq (fun k : ℕ ↦ v_seq (k + 1)) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hx_unif δ hδ)
    refine ⟨K₀, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have h1 : ‖x m (n - m) 1‖ ≤ ‖x m (n - m)‖ := norm_le_pi_norm (x m (n - m)) 1
      have hlt : ‖x m (n - m)‖ < δ := by
        simpa [Pi.zero_apply, dist_zero_left] using hK₀ m hm (n - m)
      have heq : m + 1 + (n - m) = n + 1 := by omega
      have hval1 : x m (n - m) 1 = dist (v_seq (m + 1)) (v_seq (n + 1)) := by
        change ‖v_seq (m + 1 + (n - m)) - v_seq (m + 1)‖ = _
        rw [heq, dist_eq_norm, norm_sub_rev]
      rw [hval1, Real.norm_of_nonneg dist_nonneg] at h1
      exact h1.trans_lt hlt
    · have h1 : ‖x n (m - n) 1‖ ≤ ‖x n (m - n)‖ := norm_le_pi_norm (x n (m - n)) 1
      have hlt : ‖x n (m - n)‖ < δ := by
        simpa [Pi.zero_apply, dist_zero_left] using hK₀ n hn (m - n)
      have heq : n + 1 + (m - n) = m + 1 := by omega
      have hval1 : x n (m - n) 1 = dist (v_seq (m + 1)) (v_seq (n + 1)) := by
        change ‖v_seq (n + 1 + (m - n)) - v_seq (n + 1)‖ = _
        rw [heq, dist_eq_norm]
      rw [hval1, Real.norm_of_nonneg dist_nonneg] at h1
      exact h1.trans_lt hlt
  obtain ⟨u_star, hu_shift_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_u_shift
  obtain ⟨v_star, hv_shift_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_v_shift
  have hv_lim : Tendsto v_seq atTop (𝓝 v_star) :=
    (tendsto_add_atTop_iff_nat 1).mp hv_shift_lim
  -- Step 5: Passing to the limit for partial critical point and Nash saddle-point equalities
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε_shift_lim : Tendsto (fun k : ℕ ↦ ε (k + 1)) atTop (𝓝 0) :=
    hε_lim.comp (tendsto_add_atTop_nat 1)
  have he1_lim : Tendsto (fun k : ℕ ↦ ‖partialGradE1 N (u_seq (k + 1)) (v_seq k)‖) atTop
      (𝓝 ‖partialGradE1 N u_star v_star‖) := by
    have hc := ((continuous_partialGradE1 hN).norm.tendsto (u_star, v_star)).comp
      (hu_shift_lim.prodMk_nhds hv_lim)
    exact hc.congr fun _ ↦ rfl
  have he1_zero_lim : Tendsto (fun k : ℕ ↦ ‖partialGradE1 N (u_seq (k + 1)) (v_seq k)‖) atTop
      (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hu_grad hε_shift_lim
  have he1_eq : partialGradE1 N u_star v_star = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique he1_lim he1_zero_lim)
  have he2_lim : Tendsto (fun k : ℕ ↦ ‖partialGradE2 N (u_seq (k + 1)) (v_seq (k + 1))‖) atTop
      (𝓝 ‖partialGradE2 N u_star v_star‖) := by
    have hc := ((continuous_partialGradE2 hN).norm.tendsto (u_star, v_star)).comp
      (hu_shift_lim.prodMk_nhds hv_shift_lim)
    exact hc.congr fun _ ↦ rfl
  have he2_zero_lim : Tendsto (fun k : ℕ ↦ ‖partialGradE2 N (u_seq (k + 1)) (v_seq (k + 1))‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hv_grad hε_shift_lim
  have he2_eq : partialGradE2 N u_star v_star = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique he2_lim he2_zero_lim)
  have hpcp : IsPartialCriticalPoint N u_star v_star := ⟨he1_eq, he2_eq⟩
  have hfderiv_zero : fderiv ℝ (energyFunctional N) (u_star, v_star) = 0 :=
    (fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint (hN_diff (u_star, v_star))).mpr hpcp
  have hE1_cont : Continuous fun p : H × H ↦ partialEnergy1 N p.1 p.2 :=
    ((continuous_fst.norm.pow 2).const_mul (1 / 2 : ℝ)).sub hN.continuous
  have hE2_cont : Continuous fun p : H × H ↦ partialEnergy2 N p.1 p.2 :=
    ((continuous_snd.norm.pow 2).const_mul (-(1 / 2 : ℝ))).sub hN.continuous
  have hmin_u : ∀ w : H, partialEnergy1 N u_star v_star ≤ partialEnergy1 N w v_star := by
    intro w
    have hlhs : Tendsto (fun k : ℕ ↦ partialEnergy1 N (u_seq (k + 1)) (v_seq k)) atTop
        (𝓝 (partialEnergy1 N u_star v_star)) :=
      ((hE1_cont.tendsto (u_star, v_star)).comp (hu_shift_lim.prodMk_nhds hv_lim)).congr
        fun _ ↦ rfl
    have hrhs : Tendsto (fun k : ℕ ↦ partialEnergy1 N w (v_seq k) + ε (k + 1)) atTop
        (𝓝 (partialEnergy1 N w v_star + 0)) :=
      (((hE1_cont.tendsto (w, v_star)).comp (tendsto_const_nhds.prodMk_nhds hv_lim)).congr
        fun _ ↦ rfl).add hε_shift_lim
    rw [add_zero] at hrhs
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
    have hinf_le : (⨅ u : H, partialEnergy1 N u (v_seq k)) ≤ partialEnergy1 N w (v_seq k) :=
      ciInf_le (hE1_bdd (v_seq k)) w
    linarith [hu_val k]
  have hmax_v : ∀ w : H, partialEnergy2 N u_star w ≤ partialEnergy2 N u_star v_star := by
    intro w
    have hlhs : Tendsto (fun k : ℕ ↦ partialEnergy2 N (u_seq (k + 1)) w - ε (k + 1)) atTop
        (𝓝 (partialEnergy2 N u_star w - 0)) :=
      (((hE2_cont.tendsto (u_star, w)).comp (hu_shift_lim.prodMk_nhds tendsto_const_nhds)).congr
        fun _ ↦ rfl).sub hε_shift_lim
    have hrhs : Tendsto (fun k : ℕ ↦ partialEnergy2 N (u_seq (k + 1)) (v_seq (k + 1))) atTop
        (𝓝 (partialEnergy2 N u_star v_star)) :=
      ((hE2_cont.tendsto (u_star, v_star)).comp (hu_shift_lim.prodMk_nhds hv_shift_lim)).congr
        fun _ ↦ rfl
    rw [sub_zero] at hlhs
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
    have hle_sup : partialEnergy2 N (u_seq (k + 1)) w ≤
        ⨆ v : H, partialEnergy2 N (u_seq (k + 1)) v :=
      le_ciSup (hE2_bdd (u_seq (k + 1))) w
    linarith [hv_val k]
  have hE1_inf : partialEnergy1 N u_star v_star = ⨅ u : H, partialEnergy1 N u v_star :=
    le_antisymm (le_ciInf hmin_u) (ciInf_le (hE1_bdd v_star) u_star)
  have hE2_sup : partialEnergy2 N u_star v_star = ⨆ v : H, partialEnergy2 N u_star v :=
    le_antisymm (le_ciSup (hE2_bdd u_star) v_star) (ciSup_le hmax_v)
  exact ⟨(u_star, v_star), hpcp, hfderiv_zero, hE1_inf, fun w _ ↦ hmin_u w, hE2_sup,
    fun w _ ↦ hmax_v w⟩

/-- **Main existence and Nash equilibrium theorem for partial functionals.** Let `H` be a real
Hilbert space and `N : H × H → ℝ` be `C¹`. Assume:
- `(h1)` two-sided quadratic growth `-α_under * ‖v‖ ^ 2 - C ≤ N(u, v) ≤ α_over * ‖u‖ ^ 2 + C` with
  `0 ≤ α_over`, `0 ≤ α_under`, `α_over + α_under < 1 / 2`, and `0 < C`;
- `(h2)` componentwise monotonicity of `(partialGradU N, partialGradV N)` controlled by an
  entrywise nonnegative matrix `M : Matrix (Fin 2) (Fin 2) ℝ`;
- `(h3)` `IsConvergentToZero M`.

Then there exists `(u_star, v_star) : H × H` which is a partial critical point of
`(partialEnergy1 N, partialEnergy2 N)`, a critical point of `energyFunctional N`, and a Nash
saddle-point satisfying `partialEnergy1 N u_star v_star = ⨅ u, partialEnergy1 N u v_star` and
`partialEnergy2 N u_star v_star = ⨆ v, partialEnergy2 N u_star v`. -/
theorem exists_isPartialCriticalPoint_and_nashEquilibrium {N : H × H → ℝ}
    (hN : ContDiff ℝ 1 N)
    {α_under α_over C : ℝ} (hα_over : 0 ≤ α_over) (hα_under : 0 ≤ α_under)
    (hα_sum : α_over + α_under < 1 / 2) (hC : 0 < C)
    (h1 : ∀ u v : H, -α_under * ‖v‖ ^ 2 - C ≤ N (u, v) ∧ N (u, v) ≤ α_over * ‖u‖ ^ 2 + C)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsEntrywiseNonneg)
    (h2 : ∀ u v u' v' : H,
      ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
        M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
      ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
        -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖))
    (h3 : IsConvergentToZero M) :
    ∃ p : H × H,
      IsPartialCriticalPoint N p.1 p.2 ∧
      fderiv ℝ (energyFunctional N) p = 0 ∧
      partialEnergy1 N p.1 p.2 = (⨅ u : H, partialEnergy1 N u p.2) ∧
      IsMinOn (fun u : H ↦ partialEnergy1 N u p.2) Set.univ p.1 ∧
      partialEnergy2 N p.1 p.2 = (⨆ v : H, partialEnergy2 N p.1 v) ∧
      IsMaxOn (fun v : H ↦ partialEnergy2 N p.1 v) Set.univ p.2 := by
  have hover_lt : α_over < 1 / 2 := by linarith
  have hunder_lt : α_under < 1 / 2 := by linarith
  have hC_pos : -C < C := by linarith
  exact exists_isPartialCriticalPoint_of_partial_coercive hN
    ⟨α_over, hover_lt, α_under, hunder_lt,
      ⟨fun v ↦ ⟨C, fun u ↦ (h1 u v).2⟩,
       fun u ↦ ⟨max C (-C), fun v ↦ by linarith [(h1 u v).1, le_max_left C (-C), hC_pos]⟩⟩⟩
    hM h2 h3

end Existence

/-! ### Relation with the Mountain Pass geometry and Palais--Smale theory -/

section MountainPassAndPalaisSmale

/-- Equivalence of the Mountain Pass sphere bound `α ≤ energyFunctional N (u, v)` on the sphere
`‖u‖ + ‖v‖ = τ` with `N (u, v) ≤ (τ / 2) * (‖u‖ - ‖v‖) - α`. -/
theorem mountainPass_I1_iff_bound {H : Type*} [NormedAddCommGroup H]
    (N : H × H → ℝ) {τ α : ℝ} {u v : H} (hsphere : ‖u‖ + ‖v‖ = τ) :
    α ≤ energyFunctional N (u, v) ↔ N (u, v) ≤ (τ / 2) * (‖u‖ - ‖v‖) - α := by
  have hdiff : (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 = (τ / 2) * (‖u‖ - ‖v‖) := by
    calc (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2
        = ((‖u‖ + ‖v‖) / 2) * (‖u‖ - ‖v‖) := by ring
      _ = (τ / 2) * (‖u‖ - ‖v‖) := by rw [hsphere]
  rw [energyFunctional_apply, hdiff]
  constructor <;> intro h <;> linarith

/-- If the Mountain Pass condition `(I1)` holds at level `α > E(0, 0)` on the sphere
`‖u‖ + ‖v‖ = τ`, then `N(u, v) - N(0, 0) < (τ / 2) * (‖u‖ - ‖v‖)` for every `(u, v)` on that
sphere. -/
theorem mountainPass_I1_implies_sub_lt {H : Type*} [NormedAddCommGroup H]
    {N : H × H → ℝ} {τ α : ℝ} (h0 : energyFunctional N (0, 0) < α)
    (hsphere_ge : ∀ u v : H, ‖u‖ + ‖v‖ = τ → α ≤ energyFunctional N (u, v)) :
    ∀ u v : H, ‖u‖ + ‖v‖ = τ → N (u, v) - N (0, 0) < (τ / 2) * (‖u‖ - ‖v‖) := by
  intro u v hsphere
  have hbound := (mountainPass_I1_iff_bound N hsphere).mp (hsphere_ge u v hsphere)
  have h0' : -N (0, 0) < α := by
    rw [energyFunctional_apply] at h0
    norm_num at h0
    linarith
  linarith

/-- Verification of Mountain Pass divergence `(I2)` along `(0, γ • e)`: under the lower quadratic
bound `-α_under * ‖v‖² - C ≤ N(0, v)` with `α_under < 1 / 2`, for every `e ≠ 0`,
`energyFunctional N (0, γ • e) → -∞` as `γ → +∞`. -/
theorem tendsto_energyFunctional_zero_smul_atBot {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {N : H × H → ℝ} {α_under C : ℝ} (hα : α_under < 1 / 2)
    (hlow : ∀ v : H, -α_under * ‖v‖ ^ 2 - C ≤ N (0, v)) {e : H} (he : e ≠ 0) :
    Tendsto (fun γ : ℝ ↦ energyFunctional N (0, γ • e)) atTop atBot := by
  set c : ℝ := (1 / 2 - α_under) * ‖e‖ ^ 2
  have hc_pos : 0 < c := mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr he) 2)
  have hle (γ : ℝ) : energyFunctional N (0, γ • e) ≤ -c * γ ^ 2 + C := by
    have hlow_γ := hlow (γ • e)
    have hnorm : ‖γ • e‖ ^ 2 = γ ^ 2 * ‖e‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [energyFunctional_apply, norm_zero, hnorm]
    rw [hnorm] at hlow_γ
    simp only [c]
    linarith
  have hquad_atTop : Tendsto (fun γ : ℝ ↦ c * γ ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
  have hneg_atBot : Tendsto (fun γ : ℝ ↦ -c * γ ^ 2 + C) atTop atBot := by
    have h1 : Tendsto (fun γ : ℝ ↦ -(c * γ ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hquad_atTop
    have h2 : Tendsto (fun γ : ℝ ↦ -(c * γ ^ 2) + C) atTop atBot :=
      h1.atBot_add (tendsto_const_nhds (x := C))
    exact h2.congr fun γ ↦ by ring
  exact tendsto_atBot_mono hle hneg_atBot

/-- Existence of a Mountain Pass point `(I2)` outside the `ℓ¹`-product sphere of radius `τ > 0` on
any nontrivial normed space `H`: for every bound `B : ℝ` and radius `τ > 0`, there exists `p` with
`τ < ‖p.1‖ + ‖p.2‖` and `energyFunctional N p < B`. -/
theorem exists_mountainPass_I2_of_h1 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Nontrivial H] {N : H × H → ℝ} {α_under C : ℝ} (hα : α_under < 1 / 2)
    (hlow : ∀ v : H, -α_under * ‖v‖ ^ 2 - C ≤ N (0, v)) {τ : ℝ} (hτ : 0 < τ) (B : ℝ) :
    ∃ p : H × H, τ < ‖p.1‖ + ‖p.2‖ ∧ energyFunctional N p < B := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hlim := tendsto_energyFunctional_zero_smul_atBot hα hlow he
  have hev1 : ∀ᶠ γ : ℝ in atTop, energyFunctional N (0, γ • e) < B :=
    (tendsto_atBot.mp hlim (B - 1)).mono fun γ hγ ↦ by linarith
  have hev2 : ∀ᶠ γ : ℝ in atTop, τ / ‖e‖ < γ := eventually_gt_atTop (τ / ‖e‖)
  obtain ⟨γ, hγB, hγτ⟩ := (hev1.and hev2).exists
  have hγ_pos : 0 < γ := (div_pos hτ he_pos).trans hγτ
  refine ⟨(0, γ • e), ?_, hγB⟩
  rw [norm_zero, zero_add, norm_smul, Real.norm_of_nonneg hγ_pos.le]
  exact (div_lt_iff₀ he_pos).mp hγτ

/-- **Bounded-value Palais--Smale condition** on a real normed space `E`: every sequence
`e : ℕ → E` whose energy values `Φ (e k)` form a bounded set in `ℝ` and whose Fréchet derivative
norms satisfy `‖fderiv ℝ Φ (e k)‖ → 0` admits a norm-convergent subsequence. -/
def IsPalaisSmaleBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ) : Prop :=
  ∀ e : ℕ → E, Bornology.IsBounded (Set.range (Φ ∘ e)) →
    Tendsto (fun k ↦ ‖fderiv ℝ Φ (e k)‖) atTop (𝓝 0) →
    ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (e ∘ σ) atTop (𝓝 x₀)

/-- Definitional equality expanding `IsPalaisSmaleBounded Φ`. -/
theorem isPalaisSmaleBounded_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → ℝ) :
    IsPalaisSmaleBounded Φ =
      (∀ e : ℕ → E, Bornology.IsBounded (Set.range (Φ ∘ e)) →
        Tendsto (fun k ↦ ‖fderiv ℝ Φ (e k)‖) atTop (𝓝 0) →
        ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (e ∘ σ) atTop (𝓝 x₀)) :=
  rfl

/-- Simp characterization of `IsPalaisSmaleBounded Φ`. -/
@[simp, grind =]
theorem isPalaisSmaleBounded_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} :
    IsPalaisSmaleBounded Φ ↔
      ∀ e : ℕ → E, Bornology.IsBounded (Set.range (Φ ∘ e)) →
        Tendsto (fun k ↦ ‖fderiv ℝ Φ (e k)‖) atTop (𝓝 0) →
        ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (e ∘ σ) atTop (𝓝 x₀) :=
  Iff.rfl

/-- Equivalence between the bounded-value Palais--Smale condition `IsPalaisSmaleBounded Φ` and the
levelwise Palais--Smale condition `TauCeti.IsPalaisSmale Φ`. -/
theorem isPalaisSmaleBounded_iff_isPalaisSmale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} :
    IsPalaisSmaleBounded Φ ↔ TauCeti.IsPalaisSmale Φ := by
  refine ⟨fun h c u hu ↦ ?_, fun h e hbdd hdf ↦ ?_⟩
  · exact h u (Metric.isBounded_range_of_tendsto _ hu.1) hu.2
  · obtain ⟨c, -, φ, hφ, hc_lim⟩ :=
      tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
    have hps : TauCeti.IsPalaisSmaleSeqAt Φ c (e ∘ φ) :=
      ⟨hc_lim, hdf.comp hφ.tendsto_atTop⟩
    obtain ⟨x₀, ψ, hψ, hx₀_lim⟩ := h c (e ∘ φ) hps
    exact ⟨x₀, φ ∘ ψ, hφ.comp hψ, hx₀_lim⟩

/-- **Boundedness and weak subsequence extraction for asymptotically critical sequences.** Let `H`
be a real Hilbert space and `N : H × H → ℝ` be Fréchet differentiable. Under `(h2)` and `(h3)`,
every sequence `e : ℕ → H × H` satisfying `‖fderiv ℝ (energyFunctional N) (e k)‖ → 0` is
norm-bounded in `H × H` and admits a weakly convergent subsequence. -/
theorem isBounded_of_tendsto_fderiv_energyFunctional_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : H × H → ℝ} (hN : Differentiable ℝ N)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsEntrywiseNonneg)
    (h2 : ∀ u v u' v' : H,
      ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
        M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
      ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
        -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖))
    (h3 : IsConvergentToZero M) {e : ℕ → H × H}
    (hdf : Tendsto (fun k ↦ ‖fderiv ℝ (energyFunctional N) (e k)‖) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range e) ∧
      ∃ e_star : H × H, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (e (σ k)).1) atTop (𝓝 (toWeakSpace ℝ H e_star.1)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (e (σ k)).2) atTop (𝓝 (toWeakSpace ℝ H e_star.2)) := by
  obtain ⟨h00, h11, -⟩ := (isConvergentToZero_fin_two_iff hM).mp h3
  have h00_pos : 0 < 1 - M 0 0 := sub_pos.mpr h00
  have h11_pos : 0 < 1 - M 1 1 := sub_pos.mpr h11
  have hβ1 : 0 < 1 - M 1 1 - M 0 1 * M 1 0 / (1 - M 0 0) :=
    one_sub_diag_one_sub_div_pos_of_isConvergentToZero hM h3
  obtain ⟨R_df, hR_df⟩ :=
    isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hdf)
  set R : ℝ := max R_df 0
  have hR_nn : 0 ≤ R := le_max_right R_df 0
  have hdf_le (k : ℕ) : ‖fderiv ℝ (energyFunctional N) (e k)‖ ≤ R := by
    have h1 := hR_df _ (mem_range_self k)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left R_df 0)
  set β : ℝ := 1 - M 1 1 - M 0 1 * M 1 0 / (1 - M 0 0)
  set D₂ : ℝ := (R + ‖partialGradV N 0 0‖ +
    M 1 0 * ((R + ‖partialGradU N 0 0‖) / (1 - M 0 0))) / β
  set D₁ : ℝ := (M 0 1 / (1 - M 0 0)) * D₂ + (R + ‖partialGradU N 0 0‖) / (1 - M 0 0)
  set D : ℝ := max D₁ D₂
  have he_norm (k : ℕ) : ‖e k‖ ≤ D := by
    obtain ⟨hle1, hle2⟩ := norm_partialGradE_le_norm_fderiv_energyFunctional (hN (e k))
    have hu_le := partialGradE1_linear_bound h00_pos (hM 0 1) (fun a b c d ↦ (h2 a b c d).1)
      hR_nn (hle1.trans (hdf_le k))
    have hv_le := partialGradE2_linear_bound h11_pos (hM 1 0) (fun a b c d ↦ (h2 a b c d).2)
      hR_nn (hle2.trans (hdf_le k))
    have hv_mul : (1 - M 1 1) * ‖(e k).2‖ ≤
        M 1 0 * ‖(e k).1‖ + R + ‖partialGradV N 0 0‖ := by
      have hdiv : ‖(e k).2‖ ≤
          (M 1 0 * ‖(e k).1‖ + R + ‖partialGradV N 0 0‖) / (1 - M 1 1) := by
        calc ‖(e k).2‖
            ≤ (M 1 0 / (1 - M 1 1)) * ‖(e k).1‖ +
                (R + ‖partialGradV N 0 0‖) / (1 - M 1 1) := hv_le
          _ = (M 1 0 * ‖(e k).1‖ + R + ‖partialGradV N 0 0‖) / (1 - M 1 1) := by ring
      exact (le_div_iff₀' h11_pos).mp hdiv
    have hsub : M 1 0 * ‖(e k).1‖ ≤
        M 1 0 * ((M 0 1 / (1 - M 0 0)) * ‖(e k).2‖ +
          (R + ‖partialGradU N 0 0‖) / (1 - M 0 0)) :=
      mul_le_mul_of_nonneg_left hu_le (hM 1 0)
    have hβ_v : β * ‖(e k).2‖ ≤
        R + ‖partialGradV N 0 0‖ + M 1 0 * ((R + ‖partialGradU N 0 0‖) / (1 - M 0 0)) := by
      calc β * ‖(e k).2‖
          = (1 - M 1 1) * ‖(e k).2‖ - M 1 0 * ((M 0 1 / (1 - M 0 0)) * ‖(e k).2‖) := by
              simp only [β]; ring
        _ ≤ R + ‖partialGradV N 0 0‖ +
              M 1 0 * ((R + ‖partialGradU N 0 0‖) / (1 - M 0 0)) := by linarith
    have hv_bd : ‖(e k).2‖ ≤ D₂ := (le_div_iff₀' hβ1).mpr hβ_v
    have hu_bd : ‖(e k).1‖ ≤ D₁ := by
      have hm := mul_le_mul_of_nonneg_left hv_bd (div_nonneg (hM 0 1) h00_pos.le)
      simp only [D₁]
      linarith
    rw [Prod.norm_def]
    exact max_le (hu_bd.trans (le_max_left _ _)) (hv_bd.trans (le_max_right _ _))
  have hrange_bdd : Bornology.IsBounded (Set.range e) :=
    isBounded_iff_forall_norm_le.mpr ⟨D, forall_mem_range.mpr he_norm⟩
  have he1_norm (k : ℕ) : ‖(e k).1‖ ≤ D := (le_max_left _ _).trans (he_norm k)
  obtain ⟨u₀, -, σ₁, hσ₁, hu₀_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded he1_norm
  have he2_norm (k : ℕ) : ‖(e (σ₁ k)).2‖ ≤ D := (le_max_right _ _).trans (he_norm (σ₁ k))
  obtain ⟨v₀, -, σ₂, hσ₂, hv₀_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded he2_norm
  exact ⟨hrange_bdd, (u₀, v₀), σ₁ ∘ σ₂, hσ₁.comp hσ₂,
    hu₀_weak.comp hσ₂.tendsto_atTop, hv₀_weak⟩

/-- **Open Question (`arXiv:2311.15552v1`):** Does every `C¹` functional `N : H × H → ℝ` on every
real Hilbert space `H` satisfying hypotheses `(h1)`--`(h3)` have the property that
`energyFunctional N` satisfies the Palais--Smale condition? -/
def OpenQuestionPalaisSmaleUnderH1H3 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (N : H × H → ℝ), ContDiff ℝ 1 N →
    (∃ α_under α_over C : ℝ, 0 ≤ α_over ∧ 0 ≤ α_under ∧ α_over + α_under < 1 / 2 ∧ 0 < C ∧
      ∀ u v : H, -α_under * ‖v‖ ^ 2 - C ≤ N (u, v) ∧ N (u, v) ≤ α_over * ‖u‖ ^ 2 + C) →
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsEntrywiseNonneg ∧ IsConvergentToZero M ∧
      ∀ u v u' v' : H,
        ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
          M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
        ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
          -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖)) →
    IsPalaisSmaleBounded (energyFunctional N)

/-- Equivalence expanding `OpenQuestionPalaisSmaleUnderH1H3`. -/
@[simp, grind =]
theorem openQuestionPalaisSmaleUnderH1H3_iff :
    OpenQuestionPalaisSmaleUnderH1H3 ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (N : H × H → ℝ), ContDiff ℝ 1 N →
        (∃ α_under α_over C : ℝ, 0 ≤ α_over ∧ 0 ≤ α_under ∧ α_over + α_under < 1 / 2 ∧ 0 < C ∧
          ∀ u v : H, -α_under * ‖v‖ ^ 2 - C ≤ N (u, v) ∧ N (u, v) ≤ α_over * ‖u‖ ^ 2 + C) →
        (∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsEntrywiseNonneg ∧ IsConvergentToZero M ∧
          ∀ u v u' v' : H,
            ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
              M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
            ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
              -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖)) →
        IsPalaisSmaleBounded (energyFunctional N) :=
  Iff.rfl

/-- **Palais--Smale theorem under nonlinear gradient compactness.** Let `H` be a real Hilbert space
and `N : H × H → ℝ` be Fréchet differentiable satisfying `(h2)` and `(h3)`. If the nonlinear
gradient operator `K(u, v) = (partialGradU N u v, partialGradV N u v)` is compact in the sense that
`closure (K '' s)` is compact for every norm-bounded subset `s ⊆ H × H`, then `energyFunctional N`
satisfies both `TauCeti.IsPalaisSmale` and `IsPalaisSmaleBounded`. -/
theorem isPalaisSmale_energyFunctional_of_compact_grad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : H × H → ℝ} (hN : Differentiable ℝ N)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsEntrywiseNonneg)
    (h2 : ∀ u v u' v' : H,
      ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
        M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
      ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
        -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖))
    (h3 : IsConvergentToZero M)
    (hK_compact : ∀ s : Set (H × H), Bornology.IsBounded s →
      IsCompact
        (closure ((fun p : H × H ↦ (partialGradU N p.1 p.2, partialGradV N p.1 p.2)) '' s))) :
    TauCeti.IsPalaisSmale (energyFunctional N) ∧ IsPalaisSmaleBounded (energyFunctional N) := by
  suffices hps_bdd : IsPalaisSmaleBounded (energyFunctional N) by
    exact ⟨isPalaisSmaleBounded_iff_isPalaisSmale.mp hps_bdd, hps_bdd⟩
  intro e _ hdf
  obtain ⟨he_bdd, -⟩ := isBounded_of_tendsto_fderiv_energyFunctional_zero hN hM h2 h3 hdf
  let K : H × H → H × H := fun p ↦ (partialGradU N p.1 p.2, partialGradV N p.1 p.2)
  have hK_seq : IsSeqCompact (closure (K '' Set.range e)) :=
    (hK_compact (Set.range e) he_bdd).isSeqCompact
  obtain ⟨q, -, σ, hσ, hq_lim⟩ :=
    hK_seq fun k ↦ subset_closure (mem_image_of_mem K (mem_range_self k))
  let target : H × H := (q.1, -q.2)
  have he1_lim : Tendsto (fun k ↦ ‖partialGradE1 N (e (σ k)).1 (e (σ k)).2‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hdf.comp hσ.tendsto_atTop)
    exact (norm_partialGradE_le_norm_fderiv_energyFunctional (hN (e (σ k)))).1
  have he2_lim : Tendsto (fun k ↦ ‖partialGradE2 N (e (σ k)).1 (e (σ k)).2‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hdf.comp hσ.tendsto_atTop)
    exact (norm_partialGradE_le_norm_fderiv_energyFunctional (hN (e (σ k)))).2
  have hu_lim : Tendsto (fun k ↦ (e (σ k)).1) atTop (𝓝 q.1) := by
    have h1 : Tendsto (fun k ↦ partialGradE1 N (e (σ k)).1 (e (σ k)).2) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr he1_lim
    have h2 : Tendsto (fun k ↦ partialGradU N (e (σ k)).1 (e (σ k)).2) atTop (𝓝 q.1) :=
      (continuous_fst.tendsto q).comp hq_lim
    simpa only [partialGradE1, sub_add_cancel, zero_add] using h1.add h2
  have hv_lim : Tendsto (fun k ↦ (e (σ k)).2) atTop (𝓝 (-q.2)) := by
    have h1 : Tendsto (fun k ↦ partialGradE2 N (e (σ k)).1 (e (σ k)).2) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr he2_lim
    have h2 : Tendsto (fun k ↦ partialGradV N (e (σ k)).1 (e (σ k)).2) atTop (𝓝 q.2) :=
      (continuous_snd.tendsto q).comp hq_lim
    have hsum : Tendsto (fun k ↦ -(partialGradE2 N (e (σ k)).1 (e (σ k)).2 +
        partialGradV N (e (σ k)).1 (e (σ k)).2)) atTop (𝓝 (-(0 + q.2))) :=
      (h1.add h2).neg
    refine hsum.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (by simp)
    simp only [partialGradE2]
    abel
  refine ⟨target, σ, hσ, ?_⟩
  exact (hu_lim.prodMk_nhds hv_lim).congr fun k ↦ Prod.ext rfl rfl

end MountainPassAndPalaisSmale

/-! ### Concrete infinite-dimensional non-vacuity and Mountain Pass separation witness -/

section InfiniteDimensionalWitness

/-- **Concrete infinite-dimensional witness on `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`) separating
`(h1)`--`(h3)` from the Mountain Pass condition `(I1)`.** There exists an explicit `C¹` functional
`N` on `ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ)` with nontrivial linear-quadratic coupling along the standard basis
vector `e₀` that satisfies all of `(h1)`, `(h2)` (with a strictly positive `2 × 2` matrix `M`), and
`(h3)` (hence admits a partial critical point and Nash saddle-point), yet violates the Mountain Pass
sphere condition `(I1)` for every radius `τ > 0` and level `α > energyFunctional N (0, 0)`. -/
theorem exists_infiniteDim_h1_h3_not_mountainPass_I1 :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (N : H × H → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      ContDiff ℝ 1 N ∧
      (∀ i j : Fin 2, 0 < M i j) ∧
      M.IsEntrywiseNonneg ∧
      IsConvergentToZero M ∧
      (∀ u v : H,
        -(1 / 5 : ℝ) * ‖v‖ ^ 2 - 4 ≤ N (u, v) ∧ N (u, v) ≤ (1 / 5 : ℝ) * ‖u‖ ^ 2 + 4) ∧
      (∀ u v u' v' : H,
        ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
          M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
        ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
          -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖)) ∧
      (∃ p : H × H, p.1 ≠ 0 ∧ IsPartialCriticalPoint N p.1 p.2 ∧
        fderiv ℝ (energyFunctional N) p = 0 ∧
        partialEnergy1 N p.1 p.2 = (⨅ u : H, partialEnergy1 N u p.2) ∧
        partialEnergy2 N p.1 p.2 = (⨆ v : H, partialEnergy2 N p.1 v)) ∧
      ¬ (∃ τ > (0 : ℝ), ∃ α > energyFunctional N (0, 0),
          ∀ u v : H, ‖u‖ + ‖v‖ = τ → α ≤ energyFunctional N (u, v)) := by
  intro H
  let e0 : H := lp.single 2 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ)]
    norm_num
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have : (1 : ℝ) = 0 := by simpa [h0] using he0_norm.symm
    norm_num at this
  let N : H × H → ℝ := fun p ↦ (1 / 8 : ℝ) * ‖p.1‖ ^ 2 + ⟪e0, p.1⟫_ℝ - 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  have hN_c1 : ContDiff ℝ 1 N := by
    have h1 : ContDiff ℝ 1 (fun p : H × H ↦ (1 / 8 : ℝ) * ‖p.1‖ ^ 2) :=
      contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)
    have h2 : ContDiff ℝ 1 (fun p : H × H ↦ ⟪e0, p.1⟫_ℝ) :=
      ContDiff.inner (𝕜 := ℝ) contDiff_const contDiff_fst
    exact (h1.add h2).sub contDiff_const
  have hM_pos : ∀ i j : Fin 2, 0 < M i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_nn : M.IsEntrywiseNonneg := fun i j ↦ (hM_pos i j).le
  have hM_conv : IsConvergentToZero M := by
    rw [isConvergentToZero_fin_two_iff hM_nn]
    norm_num [M]
  have hN_fderiv (u v : H) :
      HasFDerivAt N
        (((1 / 4 : ℝ) • innerSL ℝ u + innerSL ℝ e0).comp (ContinuousLinearMap.fst ℝ H H))
        (u, v) := by
    have h1 : HasFDerivAt (fun p : H × H ↦ (1 / 8 : ℝ) * ‖p.1‖ ^ 2)
        (((1 / 4 : ℝ) • innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H H)) (u, v) := by
      have hsq : HasFDerivAt (fun z : H ↦ (1 / 8 : ℝ) * ‖z‖ ^ 2) ((1 / 4 : ℝ) • innerSL ℝ u) u := by
        refine ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 8 : ℝ)).congr_fderiv ?_
        ext z
        simp [innerSL_apply_apply]
        ring
      exact HasFDerivAt.comp (f := ContinuousLinearMap.fst ℝ H H) (u, v) hsq
        (ContinuousLinearMap.fst ℝ H H).hasFDerivAt
    have h2 : HasFDerivAt (fun p : H × H ↦ ⟪e0, p.1⟫_ℝ)
        ((innerSL ℝ e0).comp (ContinuousLinearMap.fst ℝ H H)) (u, v) :=
      HasFDerivAt.comp (f := ContinuousLinearMap.fst ℝ H H) (u, v) (innerSL ℝ e0).hasFDerivAt
        (ContinuousLinearMap.fst ℝ H H).hasFDerivAt
    refine ((h1.add h2).sub (hasFDerivAt_const (1 : ℝ) (u, v))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp
  have hgradU (u v : H) : partialGradU N u v = (1 / 4 : ℝ) • u + e0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_partialGradU, (hN_fderiv u v).fderiv]
    simp [inner_add_left, inner_smul_left, innerSL_apply_apply]
  have hgradV (u v : H) : partialGradV N u v = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_partialGradV, (hN_fderiv u v).fderiv]
    simp
  have hh1 : ∀ u v : H,
      -(1 / 5 : ℝ) * ‖v‖ ^ 2 - 4 ≤ N (u, v) ∧ N (u, v) ≤ (1 / 5 : ℝ) * ‖u‖ ^ 2 + 4 := by
    intro u v
    have hcs1 : |⟪e0, u⟫_ℝ| ≤ ‖u‖ := by
      simpa [he0_norm, one_mul] using abs_real_inner_le_norm e0 u
    have hcs_low : -‖u‖ ≤ ⟪e0, u⟫_ℝ := neg_le_of_abs_le hcs1
    have hcs_up : ⟪e0, u⟫_ℝ ≤ ‖u‖ := le_of_abs_le hcs1
    constructor
    · have hsq1 : 0 ≤ (‖u‖ - 4) ^ 2 := sq_nonneg (‖u‖ - 4)
      have hv_nn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
      simp only [N]
      nlinarith
    · have hsq2 : 0 ≤ (3 * ‖u‖ - 20) ^ 2 := sq_nonneg (3 * ‖u‖ - 20)
      simp only [N]
      nlinarith
  have hh2 : ∀ u v u' v' : H,
      ⟪partialGradU N u v - partialGradU N u' v', u - u'⟫_ℝ ≤
        M 0 0 * ‖u - u'‖ ^ 2 + M 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
      ⟪partialGradV N u v - partialGradV N u' v', v - v'⟫_ℝ ≥
        -(M 1 1 * ‖v - v'‖ ^ 2 + M 1 0 * ‖u - u'‖ * ‖v - v'‖) := by
    intro u v u' v'
    rw [hgradU, hgradU, hgradV, hgradV]
    have hsubU : ((1 / 4 : ℝ) • u + e0) - ((1 / 4 : ℝ) • u' + e0) = (1 / 4 : ℝ) • (u - u') := by
      rw [add_sub_add_right_eq_sub, ← smul_sub]
    rw [hsubU, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sub_self,
      inner_zero_left]
    have hprod_nn : 0 ≤ ‖u - u'‖ * ‖v - v'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hv_sq_nn : 0 ≤ ‖v - v'‖ ^ 2 := sq_nonneg _
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p, hpcp, hfderiv, hE1_inf, -, hE2_sup, -⟩ :=
    exists_isPartialCriticalPoint_and_nashEquilibrium hN_c1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) + 1 / 5 < 1 / 2)
      (by norm_num : (0 : ℝ) < 4) hh1 hM_nn hh2 hM_conv
  have hp1_ne : p.1 ≠ 0 := by
    intro hp1_zero
    have heq := (isPartialCriticalPoint_iff_eq_partialGrad.mp hpcp).1
    rw [hgradU, hp1_zero, smul_zero, zero_add] at heq
    exact he0_ne heq.symm
  have hnot_mp : ¬ (∃ τ > (0 : ℝ), ∃ α > energyFunctional N (0, 0),
      ∀ u v : H, ‖u‖ + ‖v‖ = τ → α ≤ energyFunctional N (u, v)) := by
    rintro ⟨τ, hτ, α, hα, hsphere⟩
    have hlt := mountainPass_I1_implies_sub_lt hα hsphere 0 (τ • e0) (by
      rw [norm_zero, zero_add, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hτ.le])
    have hN0 : N (0, τ • e0) - N (0, 0) = 0 := by simp [N]
    have hnorm_v : ‖τ • e0‖ = τ := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hτ.le]
    rw [hN0, norm_zero, hnorm_v] at hlt
    nlinarith [sq_pos_of_pos hτ]
  exact ⟨N, M, hN_c1, hM_pos, hM_nn, hM_conv, hh1, hh2,
    ⟨p, hp1_ne, hpcp, hfderiv, hE1_inf, hE2_sup⟩, hnot_mp⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2311_15552
