module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "General Derivative-Free Optimization Methods under Global and Local Lipschitz
   Continuity of Gradients", arXiv:2311.16850, https://arxiv.org/abs/2311.16850v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16850/README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2311_16850.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3: Global and Local Approximations of Gradients

Formalization of Section 3 ("Global and Local Approximations of Gradients", lines 269–398) of
*General Derivative-Free Optimization Methods under Global and Local Lipschitz Continuity of
Gradients* (`arXiv:2311.16850v1`) under standard Lean axioms, using `EuclideanSpace ℝ (Fin n)`
and Hilbert gradients `∇ f x`:

1. **Gradient approximation classes**: global gradient approximations (`IsGlobalGradApprox`) and
   local gradient approximations (`IsLocalGradApprox`) with `_def` and `@[simp, grind =] _iff` APIs,
   together with `IsGlobalGradApprox.isLocalGradApprox` and the pointwise right-neighborhood
   boundedness and `EReal` `limsup < ⊤` consequences at every point.
2. **Finite difference approximations**: forward finite difference (`forwardFiniteDiff`) and
   central finite difference (`centralFiniteDiff`) with `_def` and `@[simp]` coordinate evaluation
   formulas.
3. **Finite-difference error bounds**: ball-wise, global, and bounded-set error bounds
   `L * √n * δ / 2` for both forward and central finite differences, establishing that both belong
   to `IsGlobalGradApprox` when `IsC11With f L` and to `IsLocalGradApprox` when `IsC11 f`.
4. **Sharpness counterexample**: the `C¹` cusp objective `cuspC1Example` signed on
   `EuclideanSpace ℝ (Fin 1)`, proving `ContDiff ℝ 1` everywhere, exact gradient formula
   `√|x 0| • e₀`, failure of local Lipschitz continuity of `∇ cuspC1Example` around `0` (hence
   `¬ IsC11 cuspC1Example`), exact formulas at `0` for `forwardFiniteDiff` and `centralFiniteDiff`
   (`(2 / 3) * √δ`), divergence of `‖G 0 δ - ∇ cuspC1Example 0‖ / δ` to `∞` as `δ → 0⁺`, and
   failure of `IsLocalGradApprox` for both finite differences.

## Main declarations

- `IsGlobalGradApprox`, `isGlobalGradApprox_def`, `isGlobalGradApprox_iff`.
- `IsLocalGradApprox`, `isLocalGradApprox_def`, `isLocalGradApprox_iff`,
  `IsGlobalGradApprox.isLocalGradApprox`, `IsLocalGradApprox.exists_bound_at`,
  `IsLocalGradApprox.isBoundedUnder_div`, `limsup_div_lt_top_of_isLocalGradApprox`.
- `forwardFiniteDiff`, `forwardFiniteDiff_def`, `forwardFiniteDiff_apply`,
  `centralFiniteDiff`, `centralFiniteDiff_def`, `centralFiniteDiff_apply`.
- `norm_forwardFiniteDiff_sub_gradient_le_of_closedBall`,
  `norm_centralFiniteDiff_sub_gradient_le_of_closedBall`,
  `norm_forwardFiniteDiff_sub_gradient_le_of_global`,
  `norm_centralFiniteDiff_sub_gradient_le_of_global`,
  `exists_norm_forwardFiniteDiff_sub_gradient_le_of_local`,
  `exists_norm_centralFiniteDiff_sub_gradient_le_of_local`,
  `isGlobalGradApprox_forwardFiniteDiff`, `isGlobalGradApprox_centralFiniteDiff`,
  `isLocalGradApprox_forwardFiniteDiff`, `isLocalGradApprox_centralFiniteDiff`.
- `cuspC1Example`, `cuspC1Example_def`, `cuspC1Example_contDiff`,
  `cuspC1Example_gradient`, `cuspC1Example_gradient_apply`, `cuspC1Example_gradient_zero`,
  `cuspC1Example_not_locally_lipschitz_gradient`, `cuspC1Example_not_isC11`,
  `cuspC1Example_forwardFiniteDiff_zero`, `cuspC1Example_centralFiniteDiff_zero`,
  `centralFiniteDiff_cuspC1Example_zero_ne_four_thirds`,
  `tendsto_norm_forwardFiniteDiff_cuspC1Example_div`,
  `tendsto_norm_centralFiniteDiff_cuspC1Example_div`,
  `cuspC1Example_not_isLocalGradApprox_forward`,
  `cuspC1Example_not_isLocalGradApprox_central`.

## Source correspondence

Read against `main.tex` Section 3 (`\label{sec:3}`, lines 269–398):

- `\label{defi approx}`: `IsGlobalGradApprox`, `IsLocalGradApprox`.
- `\label{rmk error bound}`, `\label{limsup bound}`: `IsGlobalGradApprox.isLocalGradApprox`,
  `IsLocalGradApprox.exists_bound_at`, `IsLocalGradApprox.isBoundedUnder_div`,
  `limsup_div_lt_top_of_isLocalGradApprox`.
- `\label{forward}`: `forwardFiniteDiff`, `forwardFiniteDiff_apply`.
- `\label{central}`: `centralFiniteDiff`, `centralFiniteDiff_apply`.
- `\label{for err bound}`,
  `\label{local err bound for}`: `norm_forwardFiniteDiff_sub_gradient_le_of_closedBall`,
  `norm_centralFiniteDiff_sub_gradient_le_of_closedBall`,
  `norm_forwardFiniteDiff_sub_gradient_le_of_global`,
  `norm_centralFiniteDiff_sub_gradient_le_of_global`,
  `exists_norm_forwardFiniteDiff_sub_gradient_le_of_local`,
  `exists_norm_centralFiniteDiff_sub_gradient_le_of_local`,
  `isGlobalGradApprox_forwardFiniteDiff`, `isGlobalGradApprox_centralFiniteDiff`,
  `isLocalGradApprox_forwardFiniteDiff`, `isLocalGradApprox_centralFiniteDiff`.
- Example 1 (lines 374–398): `cuspC1Example`, `cuspC1Example_contDiff`,
  `cuspC1Example_gradient`, `cuspC1Example_gradient_apply`, `cuspC1Example_gradient_zero`,
  `cuspC1Example_not_locally_lipschitz_gradient`, `cuspC1Example_not_isC11`,
  `cuspC1Example_forwardFiniteDiff_zero`, `cuspC1Example_centralFiniteDiff_zero`,
  `centralFiniteDiff_cuspC1Example_zero_ne_four_thirds`,
  `tendsto_norm_forwardFiniteDiff_cuspC1Example_div`,
  `tendsto_norm_centralFiniteDiff_cuspC1Example_div`,
  `cuspC1Example_not_isLocalGradApprox_forward`,
  `cuspC1Example_not_isLocalGradApprox_central`.

## Formalization Notes

- In Example 1 (`main.tex`, line 395, `arXiv:2311.16850v1`), the
  central finite difference of `f` at `0` is displayed as `(f(δ) - f(-δ)) / (2δ) = 4√δ / 3`,
  omitting the factor of `1 / 2` from `\label{central}`: since `f(δ) - f(-δ) = (4 / 3) δ √δ`,
  dividing by `2δ` gives `(2 / 3) √δ` (`cuspC1Example_centralFiniteDiff_zero`), which is distinct
  from `4√δ / 3` for every `δ > 0` (`centralFiniteDiff_cuspC1Example_zero_ne_four_thirds`, taking
  value `2 / 3` at `δ = 1`). The conclusion that `‖G(0, δ) - ∇ f(0)‖ / δ → ∞` as `δ ↓ 0` and that
  central finite differences are not a local gradient approximation of `∇ f` holds unchanged
  (`tendsto_norm_centralFiniteDiff_cuspC1Example_div`,
  `cuspC1Example_not_isLocalGradApprox_central`).
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2311_16850

/-! ### 1. Global and local gradient approximations -/

section ApproximationClasses

/-- Global approximation of `∇ f`: there exists `C > 0` such that
`‖G x δ - ∇ f x‖ ≤ C * δ` for all `x` and `δ > 0`. -/
def IsGlobalGradApprox {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ C > 0, ∀ x, ∀ δ > 0, ‖G x δ - ∇ f x‖ ≤ C * δ

/-- Definitional equality unfolding `IsGlobalGradApprox`. -/
lemma isGlobalGradApprox_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsGlobalGradApprox f G = (∃ C > 0, ∀ x, ∀ δ > 0, ‖G x δ - ∇ f x‖ ≤ C * δ) :=
  rfl

/-- Simplification characterization of `IsGlobalGradApprox`. -/
@[simp, grind =]
lemma isGlobalGradApprox_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} :
    IsGlobalGradApprox f G ↔ ∃ C > 0, ∀ x, ∀ δ > 0, ‖G x δ - ∇ f x‖ ≤ C * δ :=
  Iff.rfl

/-- Local approximation of `∇ f`: for every bounded set `Ω` and every `Δ > 0`, there exists
`C > 0` such that `‖G x δ - ∇ f x‖ ≤ C * δ` for all `x ∈ Ω` and `δ ∈ (0, Δ]`. -/
def IsLocalGradApprox {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded Ω → ∀ Δ > 0,
    ∃ C > 0, ∀ x ∈ Ω, ∀ δ ∈ Set.Ioc 0 Δ, ‖G x δ - ∇ f x‖ ≤ C * δ

/-- Definitional equality unfolding `IsLocalGradApprox`. -/
lemma isLocalGradApprox_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLocalGradApprox f G =
      (∀ Ω : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded Ω → ∀ Δ > 0,
        ∃ C > 0, ∀ x ∈ Ω, ∀ δ ∈ Set.Ioc 0 Δ, ‖G x δ - ∇ f x‖ ≤ C * δ) :=
  rfl

/-- Simplification characterization of `IsLocalGradApprox`. -/
@[simp, grind =]
lemma isLocalGradApprox_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLocalGradApprox f G ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded Ω → ∀ Δ > 0,
        ∃ C > 0, ∀ x ∈ Ω, ∀ δ ∈ Set.Ioc 0 Δ, ‖G x δ - ∇ f x‖ ≤ C * δ :=
  Iff.rfl

/-- Every global approximation of `∇ f` is also a local approximation of `∇ f`. -/
theorem IsGlobalGradApprox.isLocalGradApprox {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsGlobalGradApprox f G) : IsLocalGradApprox f G := by
  rcases hG with ⟨C, hC, hbound⟩
  exact fun _ _ _ _ ↦ ⟨C, hC, fun x _ δ hδ ↦ hbound x δ hδ.1⟩

/-- Pointwise bound on `‖G x δ - ∇ f x‖ / δ` for a local approximation of `∇ f` on `(0, Δ]`. -/
theorem IsLocalGradApprox.exists_bound_at {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) (x : EuclideanSpace ℝ (Fin n)) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C > 0, ∀ δ ∈ Set.Ioc 0 Δ, ‖G x δ - ∇ f x‖ / δ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hG {x} Bornology.isBounded_singleton Δ hΔ
  exact ⟨C, hC, fun δ hδ ↦ (div_le_iff₀ hδ.1).mpr (hbound x rfl δ hδ)⟩

/-- If `G` is a local approximation of `∇ f`, then `δ ↦ ‖G x δ - ∇ f x‖ / δ` is eventually
bounded above along `𝓝[>] (0 : ℝ)`. -/
theorem IsLocalGradApprox.isBoundedUnder_div {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) (x : EuclideanSpace ℝ (Fin n)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun δ ↦ ‖G x δ - ∇ f x‖ / δ) := by
  obtain ⟨C, _, hC⟩ := hG.exists_bound_at x zero_lt_one
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖G x δ - ∇ f x‖ / δ ≤ C := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
    exact hC δ hδ
  exact ⟨C, hle⟩

/-- If `G` is a local approximation of `∇ f`, then the extended-real `limsup` of
`‖G x δ - ∇ f x‖ / δ` as `δ → 0⁺` is strictly below `⊤`. -/
theorem limsup_div_lt_top_of_isLocalGradApprox {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) (x : EuclideanSpace ℝ (Fin n)) :
    Filter.limsup (fun δ : ℝ ↦ ((‖G x δ - ∇ f x‖ / δ : ℝ) : EReal)) (𝓝[>] 0) < ⊤ := by
  obtain ⟨C, _, hC⟩ := hG.exists_bound_at x zero_lt_one
  refine lt_of_le_of_lt (Filter.limsup_le_of_le (h := ?_)) (EReal.coe_lt_top C)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
  exact EReal.coe_le_coe_iff.mpr (hC δ hδ)

end ApproximationClasses

/-! ### 2. Forward and central finite differences -/

section FiniteDifferences

/-- Forward finite difference gradient approximation:
`G(x, δ) = δ⁻¹ ∑ i, (f(x + δ eᵢ) - f(x)) eᵢ`. -/
noncomputable def forwardFiniteDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  δ⁻¹ • ∑ i : Fin n, (f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x) •
    EuclideanSpace.single i (1 : ℝ)

/-- Definitional equality unfolding `forwardFiniteDiff`. -/
lemma forwardFiniteDiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    forwardFiniteDiff f x δ =
      δ⁻¹ • ∑ i : Fin n, (f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x) •
        EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- Coordinate formula for `forwardFiniteDiff`. -/
@[simp]
lemma forwardFiniteDiff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    forwardFiniteDiff f x δ i =
      δ⁻¹ * (f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x) := by
  rw [forwardFiniteDiff]
  have hsum : (∑ j : Fin n, ((f (x + δ • EuclideanSpace.single j (1 : ℝ)) - f x) •
      EuclideanSpace.single j (1 : ℝ)) i) =
      f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [PiLp.smul_apply, EuclideanSpace.single, hji.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  change δ⁻¹ * (∑ j : Fin n, (f (x + δ • EuclideanSpace.single j (1 : ℝ)) - f x) •
      EuclideanSpace.single j (1 : ℝ)) i =
    δ⁻¹ * (f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x)
  have hsum_apply : (∑ j : Fin n, (f (x + δ • EuclideanSpace.single j (1 : ℝ)) - f x) •
      EuclideanSpace.single j (1 : ℝ)) i =
      ∑ j : Fin n, ((f (x + δ • EuclideanSpace.single j (1 : ℝ)) - f x) •
      EuclideanSpace.single j (1 : ℝ)) i := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum_apply, hsum]

/-- Central finite difference gradient approximation:
`G(x, δ) = (2 * δ)⁻¹ ∑ i, (f(x + δ eᵢ) - f(x - δ eᵢ)) eᵢ`. -/
noncomputable def centralFiniteDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (2 * δ)⁻¹ • ∑ i : Fin n,
    (f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
      f (x - δ • EuclideanSpace.single i (1 : ℝ))) •
    EuclideanSpace.single i (1 : ℝ)

/-- Definitional equality unfolding `centralFiniteDiff`. -/
lemma centralFiniteDiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    centralFiniteDiff f x δ =
      (2 * δ)⁻¹ • ∑ i : Fin n,
        (f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
          f (x - δ • EuclideanSpace.single i (1 : ℝ))) •
        EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- Coordinate formula for `centralFiniteDiff`. -/
@[simp]
lemma centralFiniteDiff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    centralFiniteDiff f x δ i =
      (2 * δ)⁻¹ * (f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
        f (x - δ • EuclideanSpace.single i (1 : ℝ))) := by
  rw [centralFiniteDiff]
  have hsum : (∑ j : Fin n,
      ((f (x + δ • EuclideanSpace.single j (1 : ℝ)) -
        f (x - δ • EuclideanSpace.single j (1 : ℝ))) •
        EuclideanSpace.single j (1 : ℝ)) i) =
      f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
        f (x - δ • EuclideanSpace.single i (1 : ℝ)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [PiLp.smul_apply, EuclideanSpace.single, hji.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  change (2 * δ)⁻¹ * (∑ j : Fin n,
      (f (x + δ • EuclideanSpace.single j (1 : ℝ)) -
        f (x - δ • EuclideanSpace.single j (1 : ℝ))) •
        EuclideanSpace.single j (1 : ℝ)) i =
    (2 * δ)⁻¹ * (f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
      f (x - δ • EuclideanSpace.single i (1 : ℝ)))
  have hsum_apply : (∑ j : Fin n,
      (f (x + δ • EuclideanSpace.single j (1 : ℝ)) -
        f (x - δ • EuclideanSpace.single j (1 : ℝ))) •
        EuclideanSpace.single j (1 : ℝ)) i =
      ∑ j : Fin n, ((f (x + δ • EuclideanSpace.single j (1 : ℝ)) -
        f (x - δ • EuclideanSpace.single j (1 : ℝ))) •
        EuclideanSpace.single j (1 : ℝ)) i := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum_apply, hsum]

end FiniteDifferences

/-! ### 3. Error bounds for forward and central finite differences -/

section FiniteDiffBounds

private lemma inner_gradient_single {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪∇ f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = ∇ f x i := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hji
    simp [EuclideanSpace.single, hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma norm_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

private lemma seg_add_subset_closedBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin n) :
    segment ℝ x (x + δ • EuclideanSpace.single i (1 : ℝ)) ⊆ Metric.closedBall x δ := by
  refine (convex_closedBall x δ).segment_subset (Metric.mem_closedBall_self hδ.le) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hδ.le, norm_single_one, mul_one]

private lemma seg_sub_subset_closedBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin n) :
    segment ℝ x (x - δ • EuclideanSpace.single i (1 : ℝ)) ⊆ Metric.closedBall x δ := by
  refine (convex_closedBall x δ).segment_subset (Metric.mem_closedBall_self hδ.le) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hδ.le, norm_single_one, mul_one]

private lemma norm_le_sqrt_nat_mul_of_coord_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : Fin n, |v i| ≤ B) :
    ‖v‖ ≤ B * Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ) * B ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        = ∑ i : Fin n, |v i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (n : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
  calc Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (n : ℝ) * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt (n : ℝ) * B := by rw [Real.sqrt_sq hB]
    _ = B * Real.sqrt n := mul_comm _ _

/-- **Forward finite difference error on a closed ball**: if `f` is `C¹` and `∇ f` is
`L`-Lipschitz continuous (`L > 0`) on `Metric.closedBall x δ`, then
`‖forwardFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2`. -/
theorem norm_forwardFiniteDiff_sub_gradient_le_of_closedBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {δ L : ℝ}
    (hf : ContDiff ℝ 1 f) (hδ : 0 < δ) (hL : 0 < L)
    (hlip : ∀ u ∈ Metric.closedBall x δ, ∀ v ∈ Metric.closedBall x δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    ‖forwardFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2 := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcoord : ∀ i : Fin n, |forwardFiniteDiff f x δ i - ∇ f x i| ≤ L * δ / 2 := fun i ↦ by
    have hseg := seg_add_subset_closedBall x hδ i
    have hdesc := abs_sub_sub_inner_gradient_le (x := x)
      (y := x + δ • EuclideanSpace.single i (1 : ℝ)) hL
      (fun z _ ↦ hdiff z) (fun u hu v hv ↦ hlip u (hseg hu) v (hseg hv))
    rw [add_sub_cancel_left, inner_smul_right, inner_gradient_single, norm_smul,
      Real.norm_of_nonneg hδ.le, norm_single_one, mul_one] at hdesc
    have hdiv : |forwardFiniteDiff f x δ i - ∇ f x i| =
        |f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x - δ * ∇ f x i| / δ := by
      rw [forwardFiniteDiff_apply]
      have hsub : δ⁻¹ * (f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x) - ∇ f x i =
          (f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x - δ * ∇ f x i) / δ := by
        field_simp [hδ.ne']
      rw [hsub, abs_div, abs_of_pos hδ]
    rw [hdiv, div_le_iff₀ hδ]
    calc |f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x - δ * ∇ f x i|
        ≤ L / 2 * δ ^ 2 := hdesc
      _ = L * δ / 2 * δ := by ring
  have hnorm := norm_le_sqrt_nat_mul_of_coord_le (forwardFiniteDiff f x δ - ∇ f x)
    (by positivity : 0 ≤ L * δ / 2)
    (fun i ↦ by simpa only [PiLp.sub_apply] using hcoord i)
  calc ‖forwardFiniteDiff f x δ - ∇ f x‖ ≤ L * δ / 2 * Real.sqrt n := hnorm
    _ = L * Real.sqrt n * δ / 2 := by ring

/-- **Central finite difference error on a closed ball**: if `f` is `C¹` and `∇ f` is
`L`-Lipschitz continuous (`L > 0`) on `Metric.closedBall x δ`, then
`‖centralFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2`. -/
theorem norm_centralFiniteDiff_sub_gradient_le_of_closedBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {δ L : ℝ}
    (hf : ContDiff ℝ 1 f) (hδ : 0 < δ) (hL : 0 < L)
    (hlip : ∀ u ∈ Metric.closedBall x δ, ∀ v ∈ Metric.closedBall x δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    ‖centralFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2 := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcoord : ∀ i : Fin n, |centralFiniteDiff f x δ i - ∇ f x i| ≤ L * δ / 2 := fun i ↦ by
    have hseg_p := seg_add_subset_closedBall x hδ i
    have hseg_m := seg_sub_subset_closedBall x hδ i
    have h1 := abs_sub_sub_inner_gradient_le (x := x)
      (y := x + δ • EuclideanSpace.single i (1 : ℝ)) hL
      (fun z _ ↦ hdiff z) (fun u hu v hv ↦ hlip u (hseg_p hu) v (hseg_p hv))
    rw [add_sub_cancel_left, inner_smul_right, inner_gradient_single, norm_smul,
      Real.norm_of_nonneg hδ.le, norm_single_one, mul_one] at h1
    have h2 := abs_sub_sub_inner_gradient_le (x := x)
      (y := x - δ • EuclideanSpace.single i (1 : ℝ)) hL
      (fun z _ ↦ hdiff z) (fun u hu v hv ↦ hlip u (hseg_m hu) v (hseg_m hv))
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, inner_gradient_single,
      norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, norm_single_one, mul_one] at h2
    have hsum : |f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
        f (x - δ • EuclideanSpace.single i (1 : ℝ)) - 2 * δ * ∇ f x i| ≤ L * δ ^ 2 := by
      have heq : f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
          f (x - δ • EuclideanSpace.single i (1 : ℝ)) - 2 * δ * ∇ f x i =
          (f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x - δ * ∇ f x i) -
            (f (x - δ • EuclideanSpace.single i (1 : ℝ)) - f x - -(δ * ∇ f x i)) := by ring
      rw [heq]
      calc |(f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x - δ * ∇ f x i) -
            (f (x - δ • EuclideanSpace.single i (1 : ℝ)) - f x - -(δ * ∇ f x i))|
          ≤ |f (x + δ • EuclideanSpace.single i (1 : ℝ)) - f x - δ * ∇ f x i| +
              |f (x - δ • EuclideanSpace.single i (1 : ℝ)) - f x - -(δ * ∇ f x i)| :=
            abs_sub _ _
        _ ≤ L / 2 * δ ^ 2 + L / 2 * δ ^ 2 := add_le_add h1 h2
        _ = L * δ ^ 2 := by ring
    have hdiv : |centralFiniteDiff f x δ i - ∇ f x i| =
        |f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
          f (x - δ • EuclideanSpace.single i (1 : ℝ)) - 2 * δ * ∇ f x i| / (2 * δ) := by
      rw [centralFiniteDiff_apply]
      have hsub : (2 * δ)⁻¹ * (f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
          f (x - δ • EuclideanSpace.single i (1 : ℝ))) - ∇ f x i =
          (f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
            f (x - δ • EuclideanSpace.single i (1 : ℝ)) - 2 * δ * ∇ f x i) / (2 * δ) := by
        field_simp [hδ.ne']
      rw [hsub, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
    rw [hdiv, div_le_iff₀ (by positivity : 0 < 2 * δ)]
    calc |f (x + δ • EuclideanSpace.single i (1 : ℝ)) -
          f (x - δ • EuclideanSpace.single i (1 : ℝ)) - 2 * δ * ∇ f x i|
        ≤ L * δ ^ 2 := hsum
      _ = L * δ / 2 * (2 * δ) := by ring
  have hnorm := norm_le_sqrt_nat_mul_of_coord_le (centralFiniteDiff f x δ - ∇ f x)
    (by positivity : 0 ≤ L * δ / 2)
    (fun i ↦ by simpa only [PiLp.sub_apply] using hcoord i)
  calc ‖centralFiniteDiff f x δ - ∇ f x‖ ≤ L * δ / 2 * Real.sqrt n := hnorm
    _ = L * Real.sqrt n * δ / 2 := by ring

/-- Global error bound `L * √n * δ / 2` for `forwardFiniteDiff` when `IsC11With f L`. -/
theorem norm_forwardFiniteDiff_sub_gradient_le_of_global {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : IsC11With f L)
    (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    ‖forwardFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2 :=
  norm_forwardFiniteDiff_sub_gradient_le_of_closedBall hf.1 hδ hf.2.1
    fun u _ v _ ↦ hf.2.2 u v

/-- Global error bound `L * √n * δ / 2` for `centralFiniteDiff` when `IsC11With f L`. -/
theorem norm_centralFiniteDiff_sub_gradient_le_of_global {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : IsC11With f L)
    (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    ‖centralFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2 :=
  norm_centralFiniteDiff_sub_gradient_le_of_closedBall hf.1 hδ hf.2.1
    fun u _ v _ ↦ hf.2.2 u v

/-- Local error bound on `Ω × (0, Δ]` for `forwardFiniteDiff` when `IsC11 f`. -/
theorem exists_norm_forwardFiniteDiff_sub_gradient_le_of_local {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC11 f)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω) (Δ : ℝ) :
    ∃ L > 0, ∀ x ∈ Ω, ∀ δ ∈ Set.Ioc 0 Δ,
      ‖forwardFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2 := by
  obtain ⟨r, hr⟩ := hΩ.subset_closedBall 0
  let R : ℝ := max r 0 + Δ
  obtain ⟨L, hL, hLip⟩ := hf.2 (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
  refine ⟨L, hL, fun x hx δ hδ ↦ norm_forwardFiniteDiff_sub_gradient_le_of_closedBall hf.1 hδ.1 hL
    fun u hu v hv ↦ hLip u ?_ v ?_⟩
  · have hxR : dist x 0 ≤ max r 0 := (Metric.mem_closedBall.mp (hr hx)).trans (le_max_left r 0)
    have huR : dist u x ≤ Δ := (Metric.mem_closedBall.mp hu).trans hδ.2
    exact Metric.mem_closedBall.mpr ((dist_triangle u x 0).trans (add_le_add huR hxR |>.trans_eq
      (add_comm Δ (max r 0))))
  · have hxR : dist x 0 ≤ max r 0 := (Metric.mem_closedBall.mp (hr hx)).trans (le_max_left r 0)
    have hvR : dist v x ≤ Δ := (Metric.mem_closedBall.mp hv).trans hδ.2
    exact Metric.mem_closedBall.mpr ((dist_triangle v x 0).trans (add_le_add hvR hxR |>.trans_eq
      (add_comm Δ (max r 0))))

/-- Local error bound on `Ω × (0, Δ]` for `centralFiniteDiff` when `IsC11 f`. -/
theorem exists_norm_centralFiniteDiff_sub_gradient_le_of_local {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC11 f)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω) (Δ : ℝ) :
    ∃ L > 0, ∀ x ∈ Ω, ∀ δ ∈ Set.Ioc 0 Δ,
      ‖centralFiniteDiff f x δ - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2 := by
  obtain ⟨r, hr⟩ := hΩ.subset_closedBall 0
  let R : ℝ := max r 0 + Δ
  obtain ⟨L, hL, hLip⟩ := hf.2 (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
  refine ⟨L, hL, fun x hx δ hδ ↦ norm_centralFiniteDiff_sub_gradient_le_of_closedBall hf.1 hδ.1 hL
    fun u hu v hv ↦ hLip u ?_ v ?_⟩
  · have hxR : dist x 0 ≤ max r 0 := (Metric.mem_closedBall.mp (hr hx)).trans (le_max_left r 0)
    have huR : dist u x ≤ Δ := (Metric.mem_closedBall.mp hu).trans hδ.2
    exact Metric.mem_closedBall.mpr ((dist_triangle u x 0).trans (add_le_add huR hxR |>.trans_eq
      (add_comm Δ (max r 0))))
  · have hxR : dist x 0 ≤ max r 0 := (Metric.mem_closedBall.mp (hr hx)).trans (le_max_left r 0)
    have hvR : dist v x ≤ Δ := (Metric.mem_closedBall.mp hv).trans hδ.2
    exact Metric.mem_closedBall.mpr ((dist_triangle v x 0).trans (add_le_add hvR hxR |>.trans_eq
      (add_comm Δ (max r 0))))

/-- `forwardFiniteDiff f` is a global gradient approximation whenever `IsC11With f L`. -/
theorem isGlobalGradApprox_forwardFiniteDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hf : IsC11With f L) :
    IsGlobalGradApprox f (forwardFiniteDiff f) := by
  refine ⟨max (L * Real.sqrt n / 2) 1, by positivity, fun x δ hδ ↦ ?_⟩
  have h1 := norm_forwardFiniteDiff_sub_gradient_le_of_global hf x hδ
  calc ‖forwardFiniteDiff f x δ - ∇ f x‖ ≤ (L * Real.sqrt n / 2) * δ := by linarith
    _ ≤ max (L * Real.sqrt n / 2) 1 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le

/-- `centralFiniteDiff f` is a global gradient approximation whenever `IsC11With f L`. -/
theorem isGlobalGradApprox_centralFiniteDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hf : IsC11With f L) :
    IsGlobalGradApprox f (centralFiniteDiff f) := by
  refine ⟨max (L * Real.sqrt n / 2) 1, by positivity, fun x δ hδ ↦ ?_⟩
  have h1 := norm_centralFiniteDiff_sub_gradient_le_of_global hf x hδ
  calc ‖centralFiniteDiff f x δ - ∇ f x‖ ≤ (L * Real.sqrt n / 2) * δ := by linarith
    _ ≤ max (L * Real.sqrt n / 2) 1 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le

/-- `forwardFiniteDiff f` is a local gradient approximation whenever `IsC11 f`. -/
theorem isLocalGradApprox_forwardFiniteDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) : IsLocalGradApprox f (forwardFiniteDiff f) := by
  rintro Ω hΩ Δ -
  obtain ⟨L, hL, hbound⟩ := exists_norm_forwardFiniteDiff_sub_gradient_le_of_local hf hΩ Δ
  refine ⟨max (L * Real.sqrt n / 2) 1, by positivity, fun x hx δ hδ ↦ ?_⟩
  have h1 := hbound x hx δ hδ
  calc ‖forwardFiniteDiff f x δ - ∇ f x‖ ≤ (L * Real.sqrt n / 2) * δ := by linarith
    _ ≤ max (L * Real.sqrt n / 2) 1 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.1.le

/-- `centralFiniteDiff f` is a local gradient approximation whenever `IsC11 f`. -/
theorem isLocalGradApprox_centralFiniteDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) : IsLocalGradApprox f (centralFiniteDiff f) := by
  rintro Ω hΩ Δ -
  obtain ⟨L, hL, hbound⟩ := exists_norm_centralFiniteDiff_sub_gradient_le_of_local hf hΩ Δ
  refine ⟨max (L * Real.sqrt n / 2) 1, by positivity, fun x hx δ hδ ↦ ?_⟩
  have h1 := hbound x hx δ hδ
  calc ‖centralFiniteDiff f x δ - ∇ f x‖ ≤ (L * Real.sqrt n / 2) * δ := by linarith
    _ ≤ max (L * Real.sqrt n / 2) 1 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.1.le

end FiniteDiffBounds

/-! ### 4. Sharpness counterexample: `C¹` without locally Lipschitz gradient -/

section CuspExample

/-- Scalar cusp objective `f(x) = (2/3) * √(x^3)` for `x ≥ 0` and `-(2/3) * √((-x)^3)` for
`x < 0` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cuspC1Example (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 then (2 / 3 : ℝ) * Real.sqrt (x 0 ^ 3)
  else -(2 / 3 : ℝ) * Real.sqrt ((-x 0) ^ 3)

/-- Definitional equality unfolding `cuspC1Example`. -/
lemma cuspC1Example_def (x : EuclideanSpace ℝ (Fin 1)) :
    cuspC1Example x =
      if 0 ≤ x 0 then (2 / 3 : ℝ) * Real.sqrt (x 0 ^ 3)
      else -(2 / 3 : ℝ) * Real.sqrt ((-x 0) ^ 3) :=
  rfl

private noncomputable def cuspScalar (t : ℝ) : ℝ :=
  if 0 ≤ t then (2 / 3 : ℝ) * Real.sqrt (t ^ 3)
  else -(2 / 3 : ℝ) * Real.sqrt ((-t) ^ 3)

private noncomputable def cuspScalarDeriv (t : ℝ) : ℝ :=
  Real.sqrt |t|

private lemma cuspScalar_eq_pos {t : ℝ} (ht : 0 < t) :
    cuspScalar t = (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) := by
  rw [cuspScalar, ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le]
  norm_num

private lemma cuspScalar_eq_neg {t : ℝ} (ht : t < 0) :
    cuspScalar t = -(2 / 3 : ℝ) * (-t) ^ (3 / 2 : ℝ) := by
  rw [cuspScalar, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt ht)), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (-t) 3, ← Real.rpow_mul (neg_pos.mpr ht).le]
  norm_num

private lemma hasDerivAt_cuspScalar (t : ℝ) :
    HasDerivAt cuspScalar (cuspScalarDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : cuspScalar =ᶠ[𝓝 t] fun s : ℝ ↦ -(2 / 3 : ℝ) * (-s) ^ (3 / 2 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact cuspScalar_eq_neg hs
    have h_inner : HasDerivAt (fun s : ℝ ↦ (-s) ^ (3 / 2 : ℝ))
        (-(3 / 2 : ℝ) * (-t) ^ (1 / 2 : ℝ)) t := by
      have hd := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
        (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)
      have hfn : (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) ∘ Neg.neg = fun s : ℝ ↦ (-s) ^ (3 / 2 : ℝ) := rfl
      have hval : (3 / 2 : ℝ) * (-t) ^ ((3 / 2 : ℝ) - 1) * (-1) =
          -(3 / 2 : ℝ) * (-t) ^ (1 / 2 : ℝ) := by
        norm_num
      rwa [hfn, hval] at hd
    have h_full : HasDerivAt (fun s : ℝ ↦ -(2 / 3 : ℝ) * (-s) ^ (3 / 2 : ℝ))
        (cuspScalarDeriv t) t := by
      convert h_inner.const_mul (-(2 / 3 : ℝ)) using 1
      rw [cuspScalarDeriv, abs_of_neg ht, Real.sqrt_eq_rpow]
      ring
    exact h_full.congr_of_eventuallyEq h_ev
  · rw [cuspScalarDeriv, abs_zero, Real.sqrt_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [cuspScalar, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_zero, mul_zero, zero_add, sub_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < (3 / 2 * c) ^ 2 by positivity)]
      with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hsqrt_le : Real.sqrt |h| ≤ (3 / 2 : ℝ) * c := by
      calc Real.sqrt |h| ≤ Real.sqrt ((3 / 2 * c) ^ 2) := Real.sqrt_le_sqrt hh.le
        _ = 3 / 2 * c := Real.sqrt_sq (by positivity)
    have hcusp_abs : |cuspScalar h| = (2 / 3 : ℝ) * |h| * Real.sqrt |h| := by
      by_cases hh0 : 0 ≤ h
      · rw [cuspScalar, ite_eq_left_iff.mpr (fun hn ↦ absurd hh0 hn),
          abs_of_nonneg (by positivity), abs_of_nonneg hh0,
          show h ^ 3 = h ^ 2 * h by ring, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh0]
        ring
      · push Not at hh0
        have hneg : 0 ≤ -h := neg_nonneg.mpr hh0.le
        rw [cuspScalar, ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_le_of_gt hh0)),
          abs_mul, abs_of_neg (by norm_num),
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg hh0,
          show (-h) ^ 3 = (-h) ^ 2 * (-h) by ring, Real.sqrt_mul (sq_nonneg (-h)),
          Real.sqrt_sq hneg]
        ring
    change ‖cuspScalar h‖ ≤ c * ‖h‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hcusp_abs]
    calc (2 / 3 : ℝ) * |h| * Real.sqrt |h|
        ≤ (2 / 3 : ℝ) * |h| * (3 / 2 * c) := by gcongr
      _ = c * |h| := by ring
  · have h_ev : cuspScalar =ᶠ[𝓝 t] fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ (3 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact cuspScalar_eq_pos hs
    have h_inner : HasDerivAt (fun s : ℝ ↦ s ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) t := by
      have hd := Real.hasDerivAt_rpow_const (x := t) (p := (3 / 2 : ℝ)) (Or.inl ht.ne')
      simpa only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using hd
    have h_full : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ (3 / 2 : ℝ))
        (cuspScalarDeriv t) t := by
      convert h_inner.const_mul (2 / 3 : ℝ) using 1
      rw [cuspScalarDeriv, abs_of_pos ht, Real.sqrt_eq_rpow]
      ring
    exact h_full.congr_of_eventuallyEq h_ev

/-- `cuspC1Example` is `C¹` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem cuspC1Example_contDiff : ContDiff ℝ 1 cuspC1Example := by
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : cuspC1Example = cuspScalar ∘ proj := rfl
  have hcd_scalar : ContDiff ℝ 1 cuspScalar := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_cuspScalar t).differentiableAt, ?_⟩
    have hderiv_eq : deriv cuspScalar = cuspScalarDeriv :=
      funext fun t ↦ (hasDerivAt_cuspScalar t).deriv
    rw [hderiv_eq]
    exact Real.continuous_sqrt.comp continuous_abs
  rw [hcomp]
  exact hcd_scalar.comp proj.contDiff

/-- Exact gradient of `cuspC1Example` at every `x : EuclideanSpace ℝ (Fin 1)`:
`∇ cuspC1Example x = Real.sqrt |x 0| • EuclideanSpace.single 0 (1 : ℝ)`. -/
theorem cuspC1Example_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ cuspC1Example x = Real.sqrt |x 0| • EuclideanSpace.single 0 (1 : ℝ) := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hd : HasDerivAt cuspScalar (Real.sqrt |x 0|) (x 0) := hasDerivAt_cuspScalar (x 0)
  have hfderiv : HasFDerivAt cuspC1Example (Real.sqrt |x 0| • π₀) x := by
    change HasFDerivAt (cuspScalar ∘ π₀) (Real.sqrt |x 0| • π₀) x
    exact hd.comp_hasFDerivAt x π₀.hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (Real.sqrt |x 0| • EuclideanSpace.single 0 (1 : ℝ)) = Real.sqrt |x 0| • π₀ := by
    ext v
    simp [π₀, EuclideanSpace.inner_single_left]
  exact (hasFDerivAt_iff_hasGradientAt.mp (hdual ▸ hfderiv)).gradient.trans (by
    rw [LinearIsometryEquiv.symm_apply_apply])

/-- Coordinate expression `(∇ cuspC1Example x) 0 = Real.sqrt |x 0|`. -/
@[simp, grind =]
theorem cuspC1Example_gradient_apply (x : EuclideanSpace ℝ (Fin 1)) :
    (∇ cuspC1Example x) 0 = Real.sqrt |x 0| := by
  rw [cuspC1Example_gradient, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one]

/-- At `0`, `∇ cuspC1Example 0 = 0`. -/
@[simp]
theorem cuspC1Example_gradient_zero : ∇ cuspC1Example 0 = 0 := by
  rw [cuspC1Example_gradient]
  simp

/-- The gradient of `cuspC1Example` is not locally Lipschitz continuous around `0`. -/
theorem cuspC1Example_not_locally_lipschitz_gradient :
    ¬ ∃ U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), ∃ L > 0,
      ∀ u ∈ U, ∀ v ∈ U, ‖∇ cuspC1Example u - ∇ cuspC1Example v‖ ≤ L * ‖u - v‖ := by
  rintro ⟨U, hU, L, hL, hlip⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let t : ℝ := min (r / 2) (1 / (4 * L ^ 2))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have ht_le_inv : t ≤ 1 / (4 * L ^ 2) := min_le_right _ _
  let u : EuclideanSpace ℝ (Fin 1) := t • EuclideanSpace.single 0 (1 : ℝ)
  have hu_mem : u ∈ U := hrU <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      norm_single_one, mul_one]
    exact ht_lt_r
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := mem_of_mem_nhds hU
  have hineq := hlip u hu_mem 0 h0_mem
  have hgrad_norm : ‖∇ cuspC1Example u - ∇ cuspC1Example 0‖ = Real.sqrt t := by
    rw [cuspC1Example_gradient_zero, sub_zero, cuspC1Example_gradient]
    simp only [u, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one,
      abs_of_nonneg ht_pos.le]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), norm_single_one, mul_one]
  have hu_norm : ‖u - 0‖ = t := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_single_one, mul_one]
  rw [hgrad_norm, hu_norm] at hineq
  have hsqrt_le : Real.sqrt t ≤ 1 / (2 * L) := by
    calc Real.sqrt t ≤ Real.sqrt (1 / (4 * L ^ 2)) := Real.sqrt_le_sqrt ht_le_inv
      _ = Real.sqrt ((1 / (2 * L)) ^ 2) := by congr 1; ring
      _ = 1 / (2 * L) := Real.sqrt_sq (by positivity)
  have hprod_le : L * t ≤ Real.sqrt t / 2 := by
    have hmul : L * Real.sqrt t ≤ 1 / 2 := by
      calc L * Real.sqrt t ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hsqrt_le hL.le
        _ = 1 / 2 := by field_simp [hL.ne']
    calc L * t = L * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht_pos.le]
      _ = (L * Real.sqrt t) * Real.sqrt t := by ring
      _ ≤ (1 / 2) * Real.sqrt t := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg t)
      _ = Real.sqrt t / 2 := by ring
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  linarith

/-- `cuspC1Example` does not belong to `IsC11`. -/
theorem cuspC1Example_not_isC11 : ¬ IsC11 cuspC1Example :=
  fun h ↦ cuspC1Example_not_locally_lipschitz_gradient
    ((isC11_iff_locally_lipschitz_gradient.mp h).2 0)

/-- At `0`, `forwardFiniteDiff cuspC1Example 0 δ 0 = (2 / 3) * √δ` for `δ > 0`. -/
theorem cuspC1Example_forwardFiniteDiff_zero {δ : ℝ} (hδ : 0 < δ) :
    forwardFiniteDiff cuspC1Example 0 δ 0 = (2 / 3 : ℝ) * Real.sqrt δ := by
  rw [forwardFiniteDiff_apply]
  have h0 : cuspC1Example 0 = 0 := by simp [cuspC1Example]
  have hδv : (0 + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = δ := by simp
  have hval : cuspC1Example (0 + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      (2 / 3 : ℝ) * Real.sqrt (δ ^ 3) := by
    rw [cuspC1Example, hδv, ite_eq_left_iff.mpr (fun h ↦ absurd hδ.le h)]
  rw [hval, h0, sub_zero]
  have hsqrt : Real.sqrt (δ ^ 3) = δ * Real.sqrt δ := by
    rw [show δ ^ 3 = δ ^ 2 * δ by ring, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  rw [hsqrt]
  field_simp [hδ.ne']

/-- At `0`, `centralFiniteDiff cuspC1Example 0 δ 0 = (2 / 3) * √δ` for `δ > 0`. -/
theorem cuspC1Example_centralFiniteDiff_zero {δ : ℝ} (hδ : 0 < δ) :
    centralFiniteDiff cuspC1Example 0 δ 0 = (2 / 3 : ℝ) * Real.sqrt δ := by
  rw [centralFiniteDiff_apply]
  have hδp : (0 + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = δ := by simp
  have hδm : (0 - δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -δ := by simp
  have hvalp : cuspC1Example (0 + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      (2 / 3 : ℝ) * Real.sqrt (δ ^ 3) := by
    rw [cuspC1Example, hδp, ite_eq_left_iff.mpr (fun h ↦ absurd hδ.le h)]
  have hvalm : cuspC1Example (0 - δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      -(2 / 3 : ℝ) * Real.sqrt (δ ^ 3) := by
    rw [cuspC1Example, hδm,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (neg_lt_zero.mpr hδ))), neg_neg]
  rw [hvalp, hvalm]
  have hsqrt : Real.sqrt (δ ^ 3) = δ * Real.sqrt δ := by
    rw [show δ ^ 3 = δ ^ 2 * δ by ring, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  rw [hsqrt]
  field_simp [hδ.ne']
  ring

/-- Counterexample witness showing `centralFiniteDiff cuspC1Example 0 δ 0 ≠ 4 * Real.sqrt δ / 3`
for every `δ > 0`, with explicit evaluation `2 / 3` at `δ = 1`. -/
theorem centralFiniteDiff_cuspC1Example_zero_ne_four_thirds :
    centralFiniteDiff cuspC1Example 0 1 0 = 2 / 3 ∧
      ∀ {δ : ℝ}, 0 < δ → centralFiniteDiff cuspC1Example 0 δ 0 ≠ 4 * Real.sqrt δ / 3 := by
  refine ⟨?_, fun {δ} hδ heq ↦ ?_⟩
  · simpa using cuspC1Example_centralFiniteDiff_zero zero_lt_one
  · rw [cuspC1Example_centralFiniteDiff_zero hδ] at heq
    have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    linarith

private lemma norm_euclidean_fin_one (w : EuclideanSpace ℝ (Fin 1)) :
    ‖w‖ = |w 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma tendsto_two_div_three_sqrt_atTop :
    Tendsto (fun δ : ℝ ↦ 2 / (3 * Real.sqrt δ)) (𝓝[>] 0) atTop := by
  have hsqrt_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < 3 * Real.sqrt δ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    positivity
  have hsqrt_tendsto : Tendsto (fun δ : ℝ ↦ 3 * Real.sqrt δ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hsqrt_pos⟩
    have hcont : Continuous (fun δ : ℝ ↦ 3 * Real.sqrt δ) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun δ : ℝ ↦ (3 * Real.sqrt δ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto
  have hmul := hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  simpa [div_eq_mul_inv] using hmul

/-- Along `δ → 0⁺`, `‖forwardFiniteDiff cuspC1Example 0 δ - ∇ cuspC1Example 0‖ / δ → ∞`. -/
theorem tendsto_norm_forwardFiniteDiff_cuspC1Example_div :
    Tendsto (fun δ : ℝ ↦ ‖forwardFiniteDiff cuspC1Example 0 δ - ∇ cuspC1Example 0‖ / δ)
      (𝓝[>] 0) atTop := by
  refine tendsto_two_div_three_sqrt_atTop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [cuspC1Example_gradient_zero, sub_zero, norm_euclidean_fin_one,
    cuspC1Example_forwardFiniteDiff_zero hδ, abs_of_nonneg (by positivity)]
  have hsq_pos : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  calc 2 / (3 * Real.sqrt δ)
      = ((2 / 3 : ℝ) * Real.sqrt δ) / (Real.sqrt δ * Real.sqrt δ) := by field_simp [hsq_pos]
    _ = ((2 / 3 : ℝ) * Real.sqrt δ) / δ := by rw [Real.mul_self_sqrt hδ.le]

/-- Along `δ → 0⁺`, `‖centralFiniteDiff cuspC1Example 0 δ - ∇ cuspC1Example 0‖ / δ → ∞`. -/
theorem tendsto_norm_centralFiniteDiff_cuspC1Example_div :
    Tendsto (fun δ : ℝ ↦ ‖centralFiniteDiff cuspC1Example 0 δ - ∇ cuspC1Example 0‖ / δ)
      (𝓝[>] 0) atTop := by
  refine tendsto_two_div_three_sqrt_atTop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [cuspC1Example_gradient_zero, sub_zero, norm_euclidean_fin_one,
    cuspC1Example_centralFiniteDiff_zero hδ, abs_of_nonneg (by positivity)]
  have hsq_pos : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  calc 2 / (3 * Real.sqrt δ)
      = ((2 / 3 : ℝ) * Real.sqrt δ) / (Real.sqrt δ * Real.sqrt δ) := by field_simp [hsq_pos]
    _ = ((2 / 3 : ℝ) * Real.sqrt δ) / δ := by rw [Real.mul_self_sqrt hδ.le]

private lemma not_isLocalGradApprox_of_tendsto_div_atTop {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n))
    (htop : Tendsto (fun δ : ℝ ↦ ‖G x δ - ∇ f x‖ / δ) (𝓝[>] 0) atTop) :
    ¬ IsLocalGradApprox f G := by
  intro hloc
  obtain ⟨C, _, hC⟩ := hloc.exists_bound_at x zero_lt_one
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖G x δ - ∇ f x‖ / δ ≤ C := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
    exact hC δ hδ
  have hgt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C < ‖G x δ - ∇ f x‖ / δ :=
    (tendsto_atTop.mp htop (C + 1)).mono fun _ h ↦ by linarith
  obtain ⟨δ, h1, h2⟩ := (hle.and hgt).exists
  linarith

/-- `forwardFiniteDiff cuspC1Example` is not a local gradient approximation of `∇ cuspC1Example`.
-/
theorem cuspC1Example_not_isLocalGradApprox_forward :
    ¬ IsLocalGradApprox cuspC1Example (forwardFiniteDiff cuspC1Example) :=
  not_isLocalGradApprox_of_tendsto_div_atTop 0 tendsto_norm_forwardFiniteDiff_cuspC1Example_div

/-- `centralFiniteDiff cuspC1Example` is not a local gradient approximation of `∇ cuspC1Example`.
-/
theorem cuspC1Example_not_isLocalGradApprox_central :
    ¬ IsLocalGradApprox cuspC1Example (centralFiniteDiff cuspC1Example) :=
  not_isLocalGradApprox_of_tendsto_div_atTop 0 tendsto_norm_centralFiniteDiff_cuspC1Example_div

end CuspExample

end Papers.arxiv_2311_16850
