/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Glendinning, S. John Hogan, Martin
   Homer, Mike R. Jeffrey, Robert Szalai, "Uncountably many cases of Filippov's sewed focus",
   arXiv:2306.09743v1, https://arxiv.org/abs/2306.09743v1, DOI:
   https://doi.org/10.1007/s00332-023-09910-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Piecewise-Smooth Systems and Filippov's Sewed Focus

Foundational definitions, regularity orders, Filippov type 3 / sewed-focus conditions, crossing
trajectories, periodic orbits, and finite- vs. infinite-time origin-approach predicates for planar
piecewise-smooth differential equations with switching manifold `Σ = {(x, y) | y = 0}`.

## Main declarations

* `PlanarSwitchedField`: planar piecewise vector field `(P⁺, Q⁺)` on `y > 0` and `(P⁻, Q⁻)`
  on `y < 0`, with time-reversal involution `timeReverse` and switching manifold
  `switchingManifold`.
* `IsCkStarOn`, `IsCkStarNearOrigin`, `IsCkStarNearSigma`,
  `IsComegaStarNearOrigin`: `C^k_*` (`1 ≤ k ≤ ∞`) and `C^ω_*` regularity classes.
* `IsType3SingularityAt`, `IsType3Singularity`, `IsIsolatedType3Origin`,
  `IsForwardSewedFocus`, `IsSewedFocus`, `IsForwardSewedFocusStrong`,
  `IsSewedFocusStrong`: type 3 singularity and sewed-focus predicates (Eq. (2),
  Eq. (3), Eq. (4), Eq. (5)).
* `IsUpperOrbitArc`, `IsLowerOrbitArc`, `IsPiecewiseCrossingSol`,
  `IsPeriodicCrossingOrbit`, `ReachesOriginInFiniteTimeOn`,
  `ApproachesOriginInInfiniteTimeOn`: crossing solutions, periodic orbits, and finite/infinite
  approach-time notions.
* Intended-domain witnesses (`harmonicSewedFocusField`, `cubicSewedFocusField`,
  `nonSewedFocusParallelField`) checking `IsSewedFocusStrong`, non-strong `IsForwardSewedFocus`,
  periodic orbits, and failure when `P⁺, P⁻` share the same sign.

## Source correspondence

* Section 1 (Eq. (1), Eq. (2), Eq. (3), Eq. (4),
  Eq. (5)) of `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

/-! ### 1. Planar Piecewise Vector Fields and Regularity Classes -/

/-- A planar piecewise-smooth differential equation (Eq. (1)) across the horizontal
switching line `y = 0`, specified by upper components `(pPlus, qPlus)` and lower components
`(pMinus, qMinus)`. -/
@[ext]
structure PlanarSwitchedField where
  /-- Horizontal component in the upper half-plane `y > 0`. -/
  pPlus : ℝ × ℝ → ℝ
  /-- Vertical component in the upper half-plane `y > 0`. -/
  qPlus : ℝ × ℝ → ℝ
  /-- Horizontal component in the lower half-plane `y < 0`. -/
  pMinus : ℝ × ℝ → ℝ
  /-- Vertical component in the lower half-plane `y < 0`. -/
  qMinus : ℝ × ℝ → ℝ

/-- The switching manifold `Σ = {(x, y) ∈ ℝ² | y = 0}`. -/
def switchingManifold : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 = 0}

@[simp, grind =]
theorem mem_switchingManifold_iff {z : ℝ × ℝ} : z ∈ switchingManifold ↔ z.2 = 0 := Iff.rfl

namespace PlanarSwitchedField

/-- The upper half-plane vector field `(P⁺, Q⁺)`. -/
def upperVec (F : PlanarSwitchedField) (z : ℝ × ℝ) : ℝ × ℝ := (F.pPlus z, F.qPlus z)

/-- The lower half-plane vector field `(P⁻, Q⁻)`. -/
def lowerVec (F : PlanarSwitchedField) (z : ℝ × ℝ) : ℝ × ℝ := (F.pMinus z, F.qMinus z)

/-- Time-reversed planar piecewise vector field `(-P⁺, -Q⁺, -P⁻, -Q⁻)`. -/
def timeReverse (F : PlanarSwitchedField) : PlanarSwitchedField where
  pPlus z := -F.pPlus z
  qPlus z := -F.qPlus z
  pMinus z := -F.pMinus z
  qMinus z := -F.qMinus z

@[simp]
theorem upperVec_apply (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.upperVec z = (F.pPlus z, F.qPlus z) := rfl

@[simp]
theorem lowerVec_apply (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.lowerVec z = (F.pMinus z, F.qMinus z) := rfl

@[simp]
theorem timeReverse_pPlus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.timeReverse.pPlus z = -F.pPlus z := rfl

@[simp]
theorem timeReverse_qPlus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.timeReverse.qPlus z = -F.qPlus z := rfl

@[simp]
theorem timeReverse_pMinus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.timeReverse.pMinus z = -F.pMinus z := rfl

@[simp]
theorem timeReverse_qMinus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.timeReverse.qMinus z = -F.qMinus z := rfl

@[simp]
theorem timeReverse_upperVec (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.timeReverse.upperVec z = -F.upperVec z := rfl

@[simp]
theorem timeReverse_lowerVec (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.timeReverse.lowerVec z = -F.lowerVec z := rfl

@[simp]
theorem timeReverse_timeReverse (F : PlanarSwitchedField) :
    F.timeReverse.timeReverse = F := by
  ext z <;> simp

end PlanarSwitchedField

/-- `F` is `C^k_*` (`k : ℕ∞ω`) on a planar set `U` when both `upperVec` and `lowerVec` are `C^k`
on `U`. -/
def IsCkStarOn (U : Set (ℝ × ℝ)) (k : ℕ∞ω) (F : PlanarSwitchedField) : Prop :=
  ContDiffOn ℝ k F.upperVec U ∧ ContDiffOn ℝ k F.lowerVec U

/-- Explicit defining formula for `IsCkStarOn`. -/
theorem isCkStarOn_def (U : Set (ℝ × ℝ)) (k : ℕ∞ω) (F : PlanarSwitchedField) :
    IsCkStarOn U k F = (ContDiffOn ℝ k F.upperVec U ∧ ContDiffOn ℝ k F.lowerVec U) := rfl

@[simp, grind =]
theorem isCkStarOn_iff {U : Set (ℝ × ℝ)} {k : ℕ∞ω} {F : PlanarSwitchedField} :
    IsCkStarOn U k F ↔ ContDiffOn ℝ k F.upperVec U ∧ ContDiffOn ℝ k F.lowerVec U := Iff.rfl

/-- `F` is locally `C^k_*` near the origin `O = (0, 0)`. -/
def IsCkStarNearOrigin (k : ℕ∞ω) (F : PlanarSwitchedField) : Prop :=
  ∃ U ∈ 𝓝 ((0, 0) : ℝ × ℝ), IsOpen U ∧ IsCkStarOn U k F

/-- `F` is `C^k_*` on an open neighborhood of the entire switching manifold `Σ = {y = 0}`. -/
def IsCkStarNearSigma (k : ℕ∞ω) (F : PlanarSwitchedField) : Prop :=
  ∃ U : Set (ℝ × ℝ), switchingManifold ⊆ U ∧ IsOpen U ∧ IsCkStarOn U k F

/-- `F` is `C^ω_*` (real-analytic) at the origin `O = (0, 0)`. -/
def IsComegaStarNearOrigin (F : PlanarSwitchedField) : Prop :=
  AnalyticAt ℝ F.upperVec (0, 0) ∧ AnalyticAt ℝ F.lowerVec (0, 0)

theorem IsCkStarOn.of_le {U : Set (ℝ × ℝ)} {k m : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarOn U k F) (hm : m ≤ k) : IsCkStarOn U m F :=
  ⟨hF.1.of_le hm, hF.2.of_le hm⟩

theorem IsCkStarOn.mono {U V : Set (ℝ × ℝ)} {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarOn U k F) (hVU : V ⊆ U) : IsCkStarOn V k F :=
  ⟨hF.1.mono hVU, hF.2.mono hVU⟩

theorem IsCkStarOn.timeReverse {U : Set (ℝ × ℝ)} {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarOn U k F) : IsCkStarOn U k F.timeReverse := by
  have hu : F.timeReverse.upperVec = -F.upperVec := funext F.timeReverse_upperVec
  have hl : F.timeReverse.lowerVec = -F.lowerVec := funext F.timeReverse_lowerVec
  exact ⟨hu ▸ hF.1.neg, hl ▸ hF.2.neg⟩

theorem IsCkStarNearOrigin.of_le {k m : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarNearOrigin k F) (hm : m ≤ k) : IsCkStarNearOrigin m F :=
  let ⟨U, hU, hUo, hUk⟩ := hF
  ⟨U, hU, hUo, hUk.of_le hm⟩

theorem IsCkStarNearOrigin.timeReverse {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarNearOrigin k F) : IsCkStarNearOrigin k F.timeReverse :=
  let ⟨U, hU, hUo, hUk⟩ := hF
  ⟨U, hU, hUo, hUk.timeReverse⟩

theorem IsCkStarNearSigma.isCkStarNearOrigin {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarNearSigma k F) : IsCkStarNearOrigin k F :=
  let ⟨U, hU, hUo, hUk⟩ := hF
  ⟨U, hUo.mem_nhds (hU rfl), hUo, hUk⟩

theorem IsCkStarNearSigma.of_le {k m : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarNearSigma k F) (hm : m ≤ k) : IsCkStarNearSigma m F :=
  let ⟨U, hU, hUo, hUk⟩ := hF
  ⟨U, hU, hUo, hUk.of_le hm⟩

theorem IsCkStarNearSigma.timeReverse {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarNearSigma k F) : IsCkStarNearSigma k F.timeReverse :=
  let ⟨U, hU, hUo, hUk⟩ := hF
  ⟨U, hU, hUo, hUk.timeReverse⟩

/-- On finite-dimensional `ℝ × ℝ`, `IsCkStarNearOrigin ω F` coincides with `IsComegaStarNearOrigin`.
-/
theorem isCkStarNearOrigin_omega_iff {F : PlanarSwitchedField} :
    IsCkStarNearOrigin ω F ↔ IsComegaStarNearOrigin F := by
  constructor
  · rintro ⟨U, hU, hUo, hU1, hU2⟩
    have hu : AnalyticOnNhd ℝ F.upperVec U :=
      hUo.analyticOn_iff_analyticOnNhd.mp
        ((contDiffOn_omega_iff_analyticOn hUo.uniqueDiffOn).mp hU1)
    have hl : AnalyticOnNhd ℝ F.lowerVec U :=
      hUo.analyticOn_iff_analyticOnNhd.mp
        ((contDiffOn_omega_iff_analyticOn hUo.uniqueDiffOn).mp hU2)
    exact ⟨hu (0, 0) (mem_of_mem_nhds hU), hl (0, 0) (mem_of_mem_nhds hU)⟩
  · rintro ⟨hu, hl⟩
    obtain ⟨U₁, hU₁n, hU₁a⟩ := hu.exists_mem_nhds_analyticOnNhd
    obtain ⟨U₂, hU₂n, hU₂a⟩ := hl.exists_mem_nhds_analyticOnNhd
    obtain ⟨V₁, hV₁sub, hV₁o, hV₁m⟩ := mem_nhds_iff.mp (inter_mem hU₁n hU₂n)
    refine ⟨V₁, hV₁o.mem_nhds hV₁m, hV₁o, ?_, ?_⟩
    · exact (contDiffOn_omega_iff_analyticOn hV₁o.uniqueDiffOn).mpr
        ((hU₁a.mono (hV₁sub.trans inter_subset_left)).analyticOn)
    · exact (contDiffOn_omega_iff_analyticOn hV₁o.uniqueDiffOn).mpr
        ((hU₂a.mono (hV₁sub.trans inter_subset_right)).analyticOn)

/-! ### 2. Type 3 Singularities and Filippov's Sewed Focus (Eqs. (2)–(5)) -/

/-- `(x₀, 0) ∈ Σ` is a Filippov type 3 singularity Eq. (2) when `P^±(x₀, 0) ≠ 0` and
`Q^+(x₀, 0) = Q^-(x₀, 0) = 0`. -/
def IsType3SingularityAt (F : PlanarSwitchedField) (x₀ : ℝ) : Prop :=
  F.pPlus (x₀, 0) ≠ 0 ∧ F.pMinus (x₀, 0) ≠ 0 ∧ F.qPlus (x₀, 0) = 0 ∧ F.qMinus (x₀, 0) = 0

/-- The origin `O = (0, 0)` is a Filippov type 3 singularity Eq. (2). -/
def IsType3Singularity (F : PlanarSwitchedField) : Prop :=
  IsType3SingularityAt F 0

/-- The origin `O = (0, 0)` is an isolated type 3 singularity on `Σ`. -/
def IsIsolatedType3Origin (F : PlanarSwitchedField) : Prop :=
  IsType3Singularity F ∧
    ∃ δ > 0, ∀ x ∈ Metric.ball (0 : ℝ) δ, x ≠ 0 → ¬ IsType3SingularityAt F x

/-- Forward-time sewed focus (Eq. (3) and Eq. (4)): `P⁺(0, 0) > 0`, `P⁻(0, 0) < 0`,
`Q^±(0, 0) = 0`, and `x Q^±(x, 0) < 0` on a punctured neighborhood of `0`. -/
def IsForwardSewedFocus (F : PlanarSwitchedField) : Prop :=
  0 < F.pPlus (0, 0) ∧ F.pMinus (0, 0) < 0 ∧ F.qPlus (0, 0) = 0 ∧ F.qMinus (0, 0) = 0 ∧
    ∃ V ∈ 𝓝 (0 : ℝ), ∀ x ∈ V, x ≠ 0 → x * F.qPlus (x, 0) < 0 ∧ x * F.qMinus (x, 0) < 0

/-- Filippov's sewed focus up to time reversal: either `F` or `F.timeReverse` satisfies the
forward-time sewed-focus conditions Eqs. (3)–(4). -/
def IsSewedFocus (F : PlanarSwitchedField) : Prop :=
  IsForwardSewedFocus F ∨ IsForwardSewedFocus F.timeReverse

/-- Strong forward-time sewed focus (Eq. (3) and Eq. (5)): `P⁺(0, 0) > 0`,
`P⁻(0, 0) < 0`, `Q^±(0, 0) = 0`, and `Q^±_x(0, 0) < 0`. -/
def IsForwardSewedFocusStrong (F : PlanarSwitchedField) : Prop :=
  0 < F.pPlus (0, 0) ∧ F.pMinus (0, 0) < 0 ∧ F.qPlus (0, 0) = 0 ∧ F.qMinus (0, 0) = 0 ∧
    deriv (fun x ↦ F.qPlus (x, 0)) 0 < 0 ∧ deriv (fun x ↦ F.qMinus (x, 0)) 0 < 0

/-- Strong sewed focus up to time reversal. -/
def IsSewedFocusStrong (F : PlanarSwitchedField) : Prop :=
  IsForwardSewedFocusStrong F ∨ IsForwardSewedFocusStrong F.timeReverse

/-- Explicit defining formula for `IsForwardSewedFocus`. -/
theorem isForwardSewedFocus_def (F : PlanarSwitchedField) :
    IsForwardSewedFocus F =
      (0 < F.pPlus (0, 0) ∧ F.pMinus (0, 0) < 0 ∧ F.qPlus (0, 0) = 0 ∧
        F.qMinus (0, 0) = 0 ∧
        ∃ V ∈ 𝓝 (0 : ℝ), ∀ x ∈ V, x ≠ 0 → x * F.qPlus (x, 0) < 0 ∧ x * F.qMinus (x, 0) < 0) :=
  rfl

/-- Explicit defining formula for `IsSewedFocus`. -/
theorem isSewedFocus_def (F : PlanarSwitchedField) :
    IsSewedFocus F = (IsForwardSewedFocus F ∨ IsForwardSewedFocus F.timeReverse) := rfl

/-- Explicit defining formula for `IsForwardSewedFocusStrong`. -/
theorem isForwardSewedFocusStrong_def (F : PlanarSwitchedField) :
    IsForwardSewedFocusStrong F =
      (0 < F.pPlus (0, 0) ∧ F.pMinus (0, 0) < 0 ∧ F.qPlus (0, 0) = 0 ∧
        F.qMinus (0, 0) = 0 ∧
        deriv (fun x ↦ F.qPlus (x, 0)) 0 < 0 ∧ deriv (fun x ↦ F.qMinus (x, 0)) 0 < 0) := rfl

/-- Explicit defining formula for `IsSewedFocusStrong`. -/
theorem isSewedFocusStrong_def (F : PlanarSwitchedField) :
    IsSewedFocusStrong F =
      (IsForwardSewedFocusStrong F ∨ IsForwardSewedFocusStrong F.timeReverse) := rfl

@[simp, grind =]
theorem isType3SingularityAt_timeReverse_iff {F : PlanarSwitchedField} {x₀ : ℝ} :
    IsType3SingularityAt F.timeReverse x₀ ↔ IsType3SingularityAt F x₀ := by
  simp [IsType3SingularityAt]

@[simp, grind =]
theorem isType3Singularity_timeReverse_iff {F : PlanarSwitchedField} :
    IsType3Singularity F.timeReverse ↔ IsType3Singularity F :=
  isType3SingularityAt_timeReverse_iff

@[simp, grind =]
theorem isIsolatedType3Origin_timeReverse_iff {F : PlanarSwitchedField} :
    IsIsolatedType3Origin F.timeReverse ↔ IsIsolatedType3Origin F := by
  simp [IsIsolatedType3Origin]

@[simp, grind =]
theorem isSewedFocus_timeReverse_iff {F : PlanarSwitchedField} :
    IsSewedFocus F.timeReverse ↔ IsSewedFocus F := by
  simp [IsSewedFocus, or_comm]

theorem IsForwardSewedFocus.isType3Singularity {F : PlanarSwitchedField}
    (hF : IsForwardSewedFocus F) : IsType3Singularity F :=
  ⟨hF.1.ne', hF.2.1.ne, hF.2.2.1, hF.2.2.2.1⟩

theorem IsSewedFocus.isType3Singularity {F : PlanarSwitchedField} (hF : IsSewedFocus F) :
    IsType3Singularity F := by
  rcases hF with hf | hr
  · exact hf.isType3Singularity
  · exact isType3Singularity_timeReverse_iff.mp hr.isType3Singularity

theorem IsForwardSewedFocus.isIsolatedType3Origin {F : PlanarSwitchedField}
    (hF : IsForwardSewedFocus F) : IsIsolatedType3Origin F := by
  refine ⟨hF.isType3Singularity, ?_⟩
  obtain ⟨V, hV, hVneg⟩ := hF.2.2.2.2
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, hδ, fun x hx hne hT3 ↦ ?_⟩
  have hxq := (hVneg x (hsub hx) hne).1
  rw [hT3.2.2.1, mul_zero] at hxq
  exact lt_irrefl 0 hxq

theorem IsSewedFocus.isIsolatedType3Origin {F : PlanarSwitchedField} (hF : IsSewedFocus F) :
    IsIsolatedType3Origin F := by
  rcases hF with hf | hr
  · exact hf.isIsolatedType3Origin
  · exact isIsolatedType3Origin_timeReverse_iff.mp hr.isIsolatedType3Origin

private lemma eventually_mul_neg_of_zero_of_deriv_neg {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hdneg : deriv g 0 < 0) :
    ∃ V ∈ 𝓝 (0 : ℝ), ∀ x ∈ V, x ≠ 0 → x * g x < 0 := by
  have hdiff : DifferentiableAt ℝ g 0 := by
    by_contra hnd
    rw [deriv_zero_of_not_differentiableAt hnd] at hdneg
    exact lt_irrefl 0 hdneg
  have hslope : Tendsto (fun x : ℝ ↦ g x / x) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).congr fun x ↦ ?_
    simp [slope_def_field, hg0]
  have hlt : ∀ᶠ x in 𝓝[≠] (0 : ℝ), g x / x < 0 :=
    hslope.eventually (gt_mem_nhds hdneg)
  have hV : {x : ℝ | x ≠ 0 → g x / x < 0} ∈ 𝓝 (0 : ℝ) :=
    eventually_nhdsWithin_iff.mp hlt
  refine ⟨{x : ℝ | x ≠ 0 → g x / x < 0}, hV, fun x hx hne ↦ ?_⟩
  have hdiv : g x / x < 0 := hx hne
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hne
  calc
    x * g x = x ^ 2 * (g x / x) := by field_simp [hne]
    _ < 0 := mul_neg_of_pos_of_neg hx2 hdiv

/-- The strong non-degeneracy condition Eq. (5) implies the local sign condition
Eq. (4) and hence defines a forward sewed focus. -/
theorem IsForwardSewedFocusStrong.isForwardSewedFocus {F : PlanarSwitchedField}
    (hF : IsForwardSewedFocusStrong F) : IsForwardSewedFocus F := by
  obtain ⟨V₁, hV₁, hq1⟩ := eventually_mul_neg_of_zero_of_deriv_neg hF.2.2.1 hF.2.2.2.2.1
  obtain ⟨V₂, hV₂, hq2⟩ := eventually_mul_neg_of_zero_of_deriv_neg hF.2.2.2.1 hF.2.2.2.2.2
  exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, V₁ ∩ V₂, inter_mem hV₁ hV₂,
    fun x hx hne ↦ ⟨hq1 x hx.1 hne, hq2 x hx.2 hne⟩⟩

/-- Strong sewed focuses are sewed focuses. -/
theorem IsSewedFocusStrong.isSewedFocus {F : PlanarSwitchedField}
    (hF : IsSewedFocusStrong F) : IsSewedFocus F :=
  hF.elim (fun h ↦ Or.inl h.isForwardSewedFocus) (fun h ↦ Or.inr h.isForwardSewedFocus)

/-! ### 3. Crossing Trajectories, Periodic Orbits, and Approach Time -/

/-- A trajectory `γ` on `[a, b]` (`a < b`) is an upper half-plane crossing arc when it starts
and ends on `Σ = {y = 0}`, stays strictly in `y > 0` on `(a, b)`, and solves `γ' = upperVec γ`
on `(a, b)`. -/
def IsUpperOrbitArc (F : PlanarSwitchedField) (a b : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧
    (∀ t ∈ Ioo a b, 0 < (γ t).2 ∧ HasDerivAt γ (F.upperVec (γ t)) t) ∧
    (γ a).2 = 0 ∧ (γ b).2 = 0

/-- A trajectory `γ` on `[a, b]` (`a < b`) is a lower half-plane crossing arc when it starts
and ends on `Σ = {y = 0}`, stays strictly in `y < 0` on `(a, b)`, and solves `γ' = lowerVec γ`
on `(a, b)`. -/
def IsLowerOrbitArc (F : PlanarSwitchedField) (a b : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧
    (∀ t ∈ Ioo a b, (γ t).2 < 0 ∧ HasDerivAt γ (F.lowerVec (γ t)) t) ∧
    (γ a).2 = 0 ∧ (γ b).2 = 0

/-- A continuous curve `γ : ℝ → ℝ × ℝ` is a piecewise crossing solution of Eq. (1)
on `I ⊆ ℝ` when it solves `γ' = upperVec γ` wherever `y > 0`, solves `γ' = lowerVec γ` wherever
`y < 0`, and has no sliding on `Σ \ {(0, 0)}` (every nonzero hit on `y = 0` is isolated in `I`).
-/
def IsPiecewiseCrossingSol (F : PlanarSwitchedField) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn γ I ∧
    (∀ t ∈ I, 0 < (γ t).2 → HasDerivWithinAt γ (F.upperVec (γ t)) I t) ∧
    (∀ t ∈ I, (γ t).2 < 0 → HasDerivWithinAt γ (F.lowerVec (γ t)) I t) ∧
    (∀ t ∈ I, (γ t).2 = 0 → γ t ≠ (0, 0) →
      ∃ ε > 0, ∀ s ∈ I, s ≠ t → |s - t| < ε → (γ s).2 ≠ 0)

/-- Time-reversing a piecewise crossing solution yields a piecewise crossing solution of
`F.timeReverse` on `-I`. -/
theorem IsPiecewiseCrossingSol.comp_neg {F : PlanarSwitchedField} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPiecewiseCrossingSol F I γ) :
    IsPiecewiseCrossingSol F.timeReverse (Neg.neg ⁻¹' I) (fun t ↦ γ (-t)) := by
  refine ⟨hγ.1.comp continuous_neg.continuousOn (fun _ ht ↦ ht), ?_, ?_, ?_⟩
  · intro t ht hy
    have hd : HasDerivWithinAt (fun s ↦ γ (-s)) ((-1 : ℝ) • F.upperVec (γ (-t)))
        (Neg.neg ⁻¹' I) t :=
      HasDerivWithinAt.scomp t (hγ.2.1 (-t) ht hy)
        ((hasDerivAt_neg t).hasDerivWithinAt (s := Neg.neg ⁻¹' I)) (fun _ hs ↦ hs)
    simpa [PlanarSwitchedField.timeReverse, PlanarSwitchedField.upperVec] using hd
  · intro t ht hy
    have hd : HasDerivWithinAt (fun s ↦ γ (-s)) ((-1 : ℝ) • F.lowerVec (γ (-t)))
        (Neg.neg ⁻¹' I) t :=
      HasDerivWithinAt.scomp t (hγ.2.2.1 (-t) ht hy)
        ((hasDerivAt_neg t).hasDerivWithinAt (s := Neg.neg ⁻¹' I)) (fun _ hs ↦ hs)
    simpa [PlanarSwitchedField.timeReverse, PlanarSwitchedField.lowerVec] using hd
  · intro t ht hy hne
    obtain ⟨ε, hε, hloc⟩ := hγ.2.2.2 (-t) ht hy hne
    refine ⟨ε, hε, fun s hs hst hdist ↦ hloc (-s) hs (fun h ↦ hst (neg_inj.mp h)) ?_⟩
    rw [show (-s) - (-t) = -(s - t) by ring, abs_neg]
    exact hdist

/-- `(x₀, 0)` lies on a nonconstant periodic crossing orbit of `F`. -/
def IsPeriodicCrossingOrbit (F : PlanarSwitchedField) (x₀ : ℝ) : Prop :=
  ∃ T > 0, ∃ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F univ γ ∧
    γ 0 = (x₀, 0) ∧ (∀ t, γ (t + T) = γ t) ∧ ¬ (∀ t, γ t = γ 0)

/-- `(x₀, 0)` lies on a nonconstant periodic crossing orbit of `F` contained inside `U`. -/
def IsPeriodicCrossingOrbitWithin (F : PlanarSwitchedField) (U : Set (ℝ × ℝ))
    (x₀ : ℝ) : Prop :=
  ∃ T > 0, ∃ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F univ γ ∧
    γ 0 = (x₀, 0) ∧ (∀ t, γ (t + T) = γ t) ∧ (∀ t, γ t ∈ U) ∧ ¬ (∀ t, γ t = γ 0)

theorem IsPeriodicCrossingOrbitWithin.isPeriodicCrossingOrbit {F : PlanarSwitchedField}
    {U : Set (ℝ × ℝ)} {x₀ : ℝ} (h : IsPeriodicCrossingOrbitWithin F U x₀) :
    IsPeriodicCrossingOrbit F x₀ :=
  let ⟨T, hT, γ, hsol, h0, hper, _, hnc⟩ := h
  ⟨T, hT, γ, hsol, h0, hper, hnc⟩

/-- `z₀` reaches the origin `(0, 0)` in finite forward time along a piecewise crossing solution
remaining inside `U`. -/
def ReachesOriginInFiniteTimeOn (F : PlanarSwitchedField) (U : Set (ℝ × ℝ))
    (z₀ : ℝ × ℝ) : Prop :=
  ∃ T ≥ 0, ∃ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F (Icc 0 T) γ ∧
    γ 0 = z₀ ∧ γ T = (0, 0) ∧ ∀ t ∈ Icc 0 T, γ t ∈ U

/-- Every nonzero point in `U` approaches `(0, 0)` in infinite forward time inside `W`: it admits
a global forward solution on `[0, ∞)` staying in `W \ {(0, 0)}` and converging to `(0, 0)`, and
no piecewise crossing solution inside `W` starting at `z₀` can hit `(0, 0)` in finite time. -/
def ApproachesOriginInInfiniteTimeOn (F : PlanarSwitchedField) (U W : Set (ℝ × ℝ)) : Prop :=
  ∀ z₀ ∈ U, z₀ ≠ (0, 0) →
    (∃ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F (Ici 0) γ ∧ γ 0 = z₀ ∧
      (∀ t ≥ 0, γ t ∈ W ∧ γ t ≠ (0, 0)) ∧ Tendsto γ atTop (𝓝 (0, 0))) ∧
    (∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F (Icc 0 T) γ → γ 0 = z₀ →
      (∀ t ∈ Icc 0 T, γ t ∈ W) → γ T ≠ (0, 0))

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Harmonic sewed centre `(P⁺, Q⁺) = (1, -2x)`, `(P⁻, Q⁻) = (-1, -2x)`. -/
def harmonicSewedFocusField : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := -2 * z.1
  pMinus _ := -1
  qMinus z := -2 * z.1

/-- Cubic sewed focus `(P⁺, Q⁺) = (1, -x³)`, `(P⁻, Q⁻) = (-1, -x³)` satisfying Eq. (4)
without Eq. (5). -/
def cubicSewedFocusField : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := -(z.1 ^ 3)
  pMinus _ := -1
  qMinus z := -(z.1 ^ 3)

/-- Parallel crossing field `(1, -2x)` on both half-planes, failing Eq. (3). -/
def nonSewedFocusParallelField : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := -2 * z.1
  pMinus _ := 1
  qMinus z := -2 * z.1

private noncomputable def harmonicCycle (t : ℝ) : ℝ × ℝ :=
  if t - 4 * (⌊t / 4⌋ : ℝ) ≤ 2 then
    (1 - (t - 4 * (⌊t / 4⌋ : ℝ)), (1 - (t - 4 * (⌊t / 4⌋ : ℝ))) ^ 2 - 1)
  else
    ((t - 4 * (⌊t / 4⌋ : ℝ)) - 3, 1 - ((t - 4 * (⌊t / 4⌋ : ℝ)) - 3) ^ 2)

private lemma floor_div_four_eq {t : ℝ} {m : ℤ}
    (h1 : 4 * (m : ℝ) ≤ t) (h2 : t < 4 * ((m : ℝ) + 1)) :
    ⌊t / 4⌋ = m :=
  Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma harmonicCycle_lower {t : ℝ} {m : ℤ}
    (h1 : 4 * (m : ℝ) ≤ t) (h2 : t ≤ 4 * (m : ℝ) + 2) :
    harmonicCycle t = (1 - (t - 4 * (m : ℝ)), (1 - (t - 4 * (m : ℝ))) ^ 2 - 1) := by
  have hfl : ⌊t / 4⌋ = m := floor_div_four_eq h1 (by linarith)
  have hle : t - 4 * (m : ℝ) ≤ 2 := by linarith
  simp [harmonicCycle, hfl, hle]

private lemma harmonicCycle_upper {t : ℝ} {m : ℤ}
    (h1 : 4 * (m : ℝ) + 2 < t) (h2 : t < 4 * ((m : ℝ) + 1)) :
    harmonicCycle t = ((t - 4 * (m : ℝ)) - 3, 1 - ((t - 4 * (m : ℝ)) - 3) ^ 2) := by
  have hfl : ⌊t / 4⌋ = m := floor_div_four_eq (by linarith) h2
  have hgt : ¬ t - 4 * (m : ℝ) ≤ 2 := by linarith
  simp [harmonicCycle, hfl, hgt]

private lemma harmonicCycle_add_four (t : ℝ) : harmonicCycle (t + 4) = harmonicCycle t := by
  have hfl : ⌊(t + 4) / 4⌋ = ⌊t / 4⌋ + 1 := by
    rw [show (t + 4) / 4 = t / 4 + 1 by ring, Int.floor_add_one]
  have hsub : (t + 4) - 4 * ((⌊(t + 4) / 4⌋ : ℤ) : ℝ) = t - 4 * (⌊t / 4⌋ : ℝ) := by
    rw [hfl]
    push_cast
    ring
  simp only [harmonicCycle, hsub]

private lemma continuousAt_harmonicCycle_mul_four (m : ℤ) :
    ContinuousAt harmonicCycle (4 * (m : ℝ)) := by
  have hval : harmonicCycle (4 * (m : ℝ)) = (1, 0) := by
    rw [harmonicCycle_lower le_rfl (by linarith)]
    ring_nf
  have hcr : ContinuousWithinAt harmonicCycle (Ici (4 * (m : ℝ))) (4 * (m : ℝ)) := by
    have hfn : ContinuousWithinAt
        (fun s : ℝ ↦ (1 - (s - 4 * (m : ℝ)), (1 - (s - 4 * (m : ℝ))) ^ 2 - 1))
        (Ici (4 * (m : ℝ))) (4 * (m : ℝ)) := by fun_prop
    refine hfn.congr_of_eventuallyEq ?_ (by rw [hval]; simp)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : 4 * (m : ℝ) < 4 * (m : ℝ) + 2))]
      with s hs1 hs2
    exact harmonicCycle_lower hs1 hs2.le
  have hcl : ContinuousWithinAt harmonicCycle (Iio (4 * (m : ℝ))) (4 * (m : ℝ)) := by
    have hfn : ContinuousWithinAt
        (fun s : ℝ ↦ ((s - 4 * ((m - 1 : ℤ) : ℝ)) - 3,
          1 - ((s - 4 * ((m - 1 : ℤ) : ℝ)) - 3) ^ 2))
        (Iio (4 * (m : ℝ))) (4 * (m : ℝ)) := by fun_prop
    refine hfn.congr_of_eventuallyEq ?_ (by rw [hval]; push_cast; ring_nf)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds
        (by push_cast; linarith : 4 * ((m - 1 : ℤ) : ℝ) + 2 < 4 * (m : ℝ)))]
      with s hs1 hs2
    have hs1_lt : s < 4 * (m : ℝ) := mem_Iio.mp hs1
    have hs1' : s < 4 * (((m - 1 : ℤ) : ℝ) + 1) := by push_cast; linarith [hs1_lt]
    exact harmonicCycle_upper hs2 hs1'
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hcl, hcr.mono Ioi_subset_Ici_self⟩

private lemma continuousAt_harmonicCycle (t : ℝ) : ContinuousAt harmonicCycle t := by
  let m : ℤ := ⌊t / 4⌋
  have hge : 4 * (m : ℝ) ≤ t := by linarith [Int.floor_le (t / 4)]
  have hlt : t < 4 * ((m : ℝ) + 1) := by linarith [Int.lt_floor_add_one (t / 4)]
  rcases eq_or_lt_of_le hge with h0 | h0
  · exact h0 ▸ continuousAt_harmonicCycle_mul_four m
  · rcases lt_trichotomy t (4 * (m : ℝ) + 2) with h2 | h2 | h2
    · refine (by fun_prop : ContinuousAt
          (fun s : ℝ ↦ (1 - (s - 4 * (m : ℝ)), (1 - (s - 4 * (m : ℝ))) ^ 2 - 1)) t).congr ?_
      filter_upwards [Ioo_mem_nhds h0 h2] with s hs
      exact (harmonicCycle_lower hs.1.le hs.2.le).symm
    · have hval : harmonicCycle t = (-1, 0) := by
        rw [harmonicCycle_lower hge h2.le, h2]
        ring_nf
      have hcl : ContinuousWithinAt harmonicCycle (Iic t) t := by
        have hfn : ContinuousWithinAt
            (fun s : ℝ ↦ (1 - (s - 4 * (m : ℝ)), (1 - (s - 4 * (m : ℝ))) ^ 2 - 1))
            (Iic t) t := by fun_prop
        refine hfn.congr_of_eventuallyEq ?_ (by rw [hval, h2]; ring_nf)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : 4 * (m : ℝ) < t))]
          with s hs1 hs2
        exact harmonicCycle_lower hs2.le (hs1.trans h2.le)
      have hcr : ContinuousWithinAt harmonicCycle (Ioi t) t := by
        have hfn : ContinuousWithinAt
            (fun s : ℝ ↦ ((s - 4 * (m : ℝ)) - 3, 1 - ((s - 4 * (m : ℝ)) - 3) ^ 2))
            (Ioi t) t := by fun_prop
        refine hfn.congr_of_eventuallyEq ?_ (by rw [hval, h2]; ring_nf)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs1 hs2
        exact harmonicCycle_upper (h2 ▸ hs1) hs2
      exact continuousAt_iff_continuous_left'_right'.mpr ⟨hcl.mono Iio_subset_Iic_self, hcr⟩
    · refine (by fun_prop : ContinuousAt
          (fun s : ℝ ↦ ((s - 4 * (m : ℝ)) - 3, 1 - ((s - 4 * (m : ℝ)) - 3) ^ 2)) t).congr ?_
      filter_upwards [Ioo_mem_nhds h2 hlt] with s hs
      exact (harmonicCycle_upper hs.1 hs.2).symm

private lemma isPiecewiseCrossingSol_harmonicCycle :
    IsPiecewiseCrossingSol harmonicSewedFocusField univ harmonicCycle := by
  refine ⟨fun t _ ↦ (continuousAt_harmonicCycle t).continuousWithinAt, ?_, ?_, ?_⟩
  · intro t _ hy
    let m : ℤ := ⌊t / 4⌋
    have hge : 4 * (m : ℝ) ≤ t := by linarith [Int.floor_le (t / 4)]
    have hlt : t < 4 * ((m : ℝ) + 1) := by linarith [Int.lt_floor_add_one (t / 4)]
    have hgt2 : 4 * (m : ℝ) + 2 < t := by
      by_contra hle
      rw [harmonicCycle_lower hge (not_lt.mp hle)] at hy
      nlinarith
    have hev : harmonicCycle =ᶠ[𝓝 t] fun s : ℝ ↦
        ((s - 4 * (m : ℝ)) - 3, 1 - ((s - 4 * (m : ℝ)) - 3) ^ 2) := by
      filter_upwards [Ioo_mem_nhds hgt2 hlt] with s hs
      exact harmonicCycle_upper hs.1 hs.2
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 4 * (m : ℝ)) - 3) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const (4 * (m : ℝ))).sub_const 3
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - ((s - 4 * (m : ℝ)) - 3) ^ 2)
        (-2 * ((t - 4 * (m : ℝ)) - 3)) t := by
      have hp := (hd1.pow 2).const_sub 1
      convert hp using 1
      ring
    have hval := harmonicCycle_upper hgt2 hlt
    have hd := (hd1.prodMk hd2).congr_of_eventuallyEq hev
    rw [hval, hasDerivWithinAt_univ]
    simpa [PlanarSwitchedField.upperVec, harmonicSewedFocusField] using hd
  · intro t _ hy
    let m : ℤ := ⌊t / 4⌋
    have hge : 4 * (m : ℝ) ≤ t := by linarith [Int.floor_le (t / 4)]
    have hlt : t < 4 * ((m : ℝ) + 1) := by linarith [Int.lt_floor_add_one (t / 4)]
    have hle2 : t ≤ 4 * (m : ℝ) + 2 := by
      by_contra hgt
      rw [harmonicCycle_upper (not_le.mp hgt) hlt] at hy
      nlinarith
    have hgt0 : 4 * (m : ℝ) < t := by
      refine lt_of_le_of_ne hge fun h0 ↦ ?_
      have hy' := hy
      rw [harmonicCycle_lower hge hle2, ← h0] at hy'
      norm_num at hy'
    have hlt2 : t < 4 * (m : ℝ) + 2 := by
      refine lt_of_le_of_ne hle2 fun h2 ↦ ?_
      have hy' := hy
      rw [harmonicCycle_lower hge hle2, h2] at hy'
      norm_num at hy'
    have hev : harmonicCycle =ᶠ[𝓝 t] fun s : ℝ ↦
        (1 - (s - 4 * (m : ℝ)), (1 - (s - 4 * (m : ℝ))) ^ 2 - 1) := by
      filter_upwards [Ioo_mem_nhds hgt0 hlt2] with s hs
      exact harmonicCycle_lower hs.1.le hs.2.le
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - (s - 4 * (m : ℝ))) (-1) t := by
      simpa using ((hasDerivAt_id t).sub_const (4 * (m : ℝ))).const_sub 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - (s - 4 * (m : ℝ))) ^ 2 - 1)
        (-2 * (1 - (t - 4 * (m : ℝ)))) t := by
      have hp := (hd1.pow 2).sub_const 1
      convert hp using 1
      ring
    have hval := harmonicCycle_lower hge hle2
    have hd := (hd1.prodMk hd2).congr_of_eventuallyEq hev
    rw [hval, hasDerivWithinAt_univ]
    simpa [PlanarSwitchedField.lowerVec, harmonicSewedFocusField] using hd
  · intro t _ hy _
    let m : ℤ := ⌊t / 4⌋
    have hge : 4 * (m : ℝ) ≤ t := by linarith [Int.floor_le (t / 4)]
    have hlt : t < 4 * ((m : ℝ) + 1) := by linarith [Int.lt_floor_add_one (t / 4)]
    have hhit : t = 4 * (m : ℝ) ∨ t = 4 * (m : ℝ) + 2 := by
      rcases le_or_gt t (4 * (m : ℝ) + 2) with hle | hgt
      · rw [harmonicCycle_lower hge hle] at hy
        rcases sq_eq_one_iff.mp (by linarith : (1 - (t - 4 * (m : ℝ))) ^ 2 = 1) with h | h
        · left; linarith
        · right; linarith
      · rw [harmonicCycle_upper hgt hlt] at hy
        rcases sq_eq_one_iff.mp (by linarith : ((t - 4 * (m : ℝ)) - 3) ^ 2 = 1) with h | h
        · linarith
        · right; linarith
    refine ⟨1, zero_lt_one, fun s _ hst hdist ↦ ?_⟩
    have := abs_lt.mp hdist
    rcases hhit with ht0 | ht2
    · rcases lt_or_gt_of_ne hst with hs | hs
      · have hs1 : 4 * ((m - 1 : ℤ) : ℝ) + 2 < s := by push_cast; linarith [ht0]
        have hs2 : s < 4 * (((m - 1 : ℤ) : ℝ) + 1) := by push_cast; linarith [ht0]
        rw [harmonicCycle_upper hs1 hs2]
        push_cast
        nlinarith [ht0]
      · rw [harmonicCycle_lower (by linarith [ht0]) (by linarith [ht0])]
        nlinarith [ht0]
    · rcases lt_or_gt_of_ne hst with hs | hs
      · rw [harmonicCycle_lower (by linarith [ht2]) (by linarith [ht2])]
        nlinarith [ht2]
      · rw [harmonicCycle_upper (by linarith [ht2]) (by linarith [ht2])]
        nlinarith [ht2]

/-- Active witness: `harmonicSewedFocusField` is `C^ω_*`, a strong sewed focus, and admits
a periodic crossing orbit through `(1, 0)` (in fact `(x₀, 0)` for every `x₀ > 0`). -/
theorem harmonicSewedFocusField_witness :
    IsCkStarNearSigma ω harmonicSewedFocusField ∧
    IsSewedFocusStrong harmonicSewedFocusField ∧
    IsPeriodicCrossingOrbit harmonicSewedFocusField 1 := by
  refine ⟨⟨univ, subset_univ _, isOpen_univ, ?_⟩, Or.inl ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact contDiffOn_const.prodMk (contDiffOn_const.mul contDiffOn_fst)
    · exact contDiffOn_const.prodMk (contDiffOn_const.mul contDiffOn_fst)
  · have hq : (fun x : ℝ ↦ harmonicSewedFocusField.qPlus (x, 0)) = fun x ↦ -2 * x := rfl
    have hqm : (fun x : ℝ ↦ harmonicSewedFocusField.qMinus (x, 0)) = fun x ↦ -2 * x := rfl
    have hd : deriv (fun x : ℝ ↦ -2 * x) 0 = -2 := by
      simp
    refine ⟨by simp [harmonicSewedFocusField], by simp [harmonicSewedFocusField],
      by simp [harmonicSewedFocusField], by simp [harmonicSewedFocusField], ?_, ?_⟩
    · rw [hq, hd]; norm_num
    · rw [hqm, hd]; norm_num
  · refine ⟨4, by norm_num, harmonicCycle, isPiecewiseCrossingSol_harmonicCycle, ?_,
      harmonicCycle_add_four, fun hall ↦ ?_⟩
    · have h0 := harmonicCycle_lower (t := 0) (m := 0) (by norm_num) (by norm_num)
      simpa using h0
    · have h1 := congrArg Prod.fst (hall 1)
      have h0v : (harmonicCycle 0).1 = 1 := by
        have h0 := harmonicCycle_lower (t := 0) (m := 0) (by norm_num) (by norm_num)
        simp [h0]
      have h1v : (harmonicCycle 1).1 = 0 := by
        have h1' := harmonicCycle_lower (t := 1) (m := 0) (by norm_num) (by norm_num)
        simp [h1']
      rw [h1v, h0v] at h1
      norm_num at h1

/-- Active non-strong witness: `cubicSewedFocusField` is `C^ω_*` and satisfies
`IsForwardSewedFocus`, even though `Q^±_x(0, 0) = 0` so `IsSewedFocusStrong` fails. -/
theorem cubicSewedFocusField_witness :
    IsCkStarNearSigma ω cubicSewedFocusField ∧
    IsForwardSewedFocus cubicSewedFocusField ∧
    ¬ IsSewedFocusStrong cubicSewedFocusField := by
  refine ⟨⟨univ, subset_univ _, isOpen_univ, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact contDiffOn_const.prodMk ((contDiffOn_fst.pow 3).neg)
    · exact contDiffOn_const.prodMk ((contDiffOn_fst.pow 3).neg)
  · refine ⟨by simp [cubicSewedFocusField], by simp [cubicSewedFocusField],
      by simp [cubicSewedFocusField], by simp [cubicSewedFocusField], univ, univ_mem,
      fun x _ hne ↦ ?_⟩
    have h4 : 0 < x ^ 4 := by positivity
    simp only [cubicSewedFocusField]
    exact ⟨by ring_nf; linarith, by ring_nf; linarith⟩
  · have hq : (fun x : ℝ ↦ cubicSewedFocusField.qPlus (x, 0)) = fun x ↦ -(x ^ 3) := rfl
    have hd : deriv (fun x : ℝ ↦ -(x ^ 3)) 0 = 0 := by
      simp
    rintro (h | h)
    · have hneg := h.2.2.2.2.1
      rw [hq, hd] at hneg
      exact lt_irrefl 0 hneg
    · have hneg := h.2.2.2.2.1
      have hqr : (fun x : ℝ ↦ cubicSewedFocusField.timeReverse.qPlus (x, 0)) =
          fun x ↦ x ^ 3 := by
        ext x; simp [cubicSewedFocusField]
      have hdr : deriv (fun x : ℝ ↦ x ^ 3) 0 = 0 := by
        simp
      rw [hqr, hdr] at hneg
      exact lt_irrefl 0 hneg

/-- Negative witness: when `P⁺(0, 0) = P⁻(0, 0) = 1`, `IsSewedFocus` fails. -/
theorem not_isSewedFocus_nonSewedFocusParallelField :
    ¬ IsSewedFocus nonSewedFocusParallelField := by
  rintro (h | h)
  · have h1 := h.1; have h2 := h.2.1
    simp [nonSewedFocusParallelField] at h1 h2
    linarith
  · have h1 := h.1; have h2 := h.2.1
    simp [nonSewedFocusParallelField] at h1 h2
    linarith

end Papers.arxiv_2306_09743
