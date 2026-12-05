module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Obid Sh.
   Karshiboev, "The phase transition for the three-state SOS model with one-level competing
   interactions on the binary tree", arXiv:2307.02235 (v1), https://arxiv.org/abs/2307.02235.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02235.GibbsSpecification
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Invariant Set and Ferromagnetic Phase Transitions on the Binary Tree

This module formalizes Section 4 of Muzaffar M. Rahmatullaev and Obid Sh. Karshiboev,
*The phase transition for the three-state SOS model with one-level competing interactions on the
binary tree* (`arXiv:2307.02235v1`):

1. **Dynamical system, invariant set `I`, and 1D reduction** (eqs. `\eqref{eq7}`–`\eqref{f}`):
   Antiferromagnetic phase predicate `IsAntiferromagneticPhase` using Mathlib's
   `Function.IsPeriodicPt` and `Function.IsFixedPt`, invariance of
   `invariantSet := {x : ℝ × ℝ | x.2 = 1}` under `treeRecursionMap θ θ₁`, positivity
   preservation on `(0, ∞)²`, and reduction of `F` on `I` to `invariantMap θ θ₁ : ℝ → ℝ`.
2. **Boundary behavior, asymptotics, differentiability, and fixed-point existence** (Section 4):
   Positivity `invariantMap_zero_pos`, continuity `continuousOn_invariantMap`, explicit quotient
   derivative `hasDerivAt_invariantMap` on `[0, ∞)`, upper boundedness
   `bddAbove_image_invariantMap`, asymptotic limit `tendsto_invariantMap_atTop` (`1 / θ²`), and
   `exists_pos_fixedPoint_invariantMap`.
3. **Ferromagnetic phase transition theorem and parameter witnesses** (Theorem 1 `\label{thm3}`,
   Remark 2 `\label{rk2}`, Figure 2, and Remark 3 `\label{rk11}`):
   When `u^* > 0` is a fixed point of `invariantMap θ θ₁` with `deriv (invariantMap θ θ₁) u^* > 1`,
   `invariantMap θ θ₁` admits at least three distinct positive fixed points `0 < u₁ < u^* < u₃`
   (`exists_three_fixedPoints_invariantMap`), inducing three pairwise distinct infinite-volume DLR
   Gibbs probability measures on `BinaryTreeVertex → SOSState` (`exists_three_ferromagnetic_phases`,
   proven non-vacuous by `exists_witness_three_ferromagnetic_phases`). We also verify nonemptiness
   of the regime `f'(u^*) > 1` at `(1/5, 1/2)` (`exists_witness_ferromagnetic_phase_transition`)
   and prove both forms of Remark 3: a coexisting fixed point with `f'(u₁) ≤ 1` at `(1/5, 1/2)`
   (`exists_multiple_fixedPoints_with_deriv_le_one`) and existence of parameters `(θ, θ₁)` with
   multiple positive fixed points where *every* fixed point satisfies `f'(u) ≤ 1`
   (`exists_params_multiple_fixedPoints_forall_deriv_le_one`).

## Main declarations

- `IsAntiferromagneticPhase`, `invariantSet`, `mem_invariantSet_iff`, `invariantMapNum`,
  `invariantMapDen`, `invariantMap`, `treeRecursionMap_on_invariantSet`,
  `iterate_treeRecursionMap_on_invariantSet`, `isFixedPt_on_invariantSet_iff`.
- `hasDerivAt_invariantMap`, `deriv_invariantMap_eq`, `continuousOn_invariantMap`,
  `tendsto_invariantMap_atTop`, `bddAbove_image_invariantMap`,
  `exists_pos_fixedPoint_invariantMap`.
- `exists_three_fixedPoints_invariantMap`, `exists_three_ferromagnetic_phases`,
  `exists_witness_three_ferromagnetic_phases`: Theorem 1.
- `exists_witness_ferromagnetic_phase_transition`, `exists_multiple_fixedPoints_with_deriv_le_one`,
  `exists_params_multiple_fixedPoints_forall_deriv_le_one`: Remarks 2 and 3.

## Source correspondence

- Section 4 (`\label{tigm}`, eqs. `\eqref{eq7}`–`\eqref{f}`): `IsAntiferromagneticPhase`,
  `invariantSet`, `invariantMap`, `treeRecursionMap_on_invariantSet`, `tendsto_invariantMap_atTop`,
  `exists_pos_fixedPoint_invariantMap`.
- Theorem 1: `exists_three_fixedPoints_invariantMap`,
  `exists_three_ferromagnetic_phases`, `exists_witness_three_ferromagnetic_phases`.
- Remark 2 (`\label{rk2}`, Figure 2) & Remark 3:
  `exists_witness_ferromagnetic_phase_transition`,
  `exists_multiple_fixedPoints_with_deriv_le_one`,
  `exists_params_multiple_fixedPoints_forall_deriv_le_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_02235

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Topology

section InvariantSetAndMap

public section

/-- An antiferromagnetic phase of `treeRecursionMap θ θ₁` is a positive two-periodic point
`x ∈ (0, ∞)²` (`Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x`) that is not a fixed point
(`¬ Function.IsFixedPt (treeRecursionMap θ θ₁) x`). -/
def IsAntiferromagneticPhase (θ θ₁ : ℝ) (x : ℝ × ℝ) : Prop :=
  0 < x.1 ∧ 0 < x.2 ∧ Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x ∧
    ¬ Function.IsFixedPt (treeRecursionMap θ θ₁) x

theorem isAntiferromagneticPhase_iff (θ θ₁ : ℝ) (x : ℝ × ℝ) :
    IsAntiferromagneticPhase θ θ₁ x ↔
      0 < x.1 ∧ 0 < x.2 ∧ Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x ∧
        ¬ Function.IsFixedPt (treeRecursionMap θ θ₁) x := by
  rw [IsAntiferromagneticPhase]

/-- The invariant line `I = {(u, v) ∈ ℝ² : v = 1}` (eq. `\eqref{I}`). -/
def invariantSet : Set (ℝ × ℝ) :=
  {x | x.2 = 1}

@[simp, grind =]
theorem mem_invariantSet_iff {x : ℝ × ℝ} : x ∈ invariantSet ↔ x.2 = 1 := by
  rw [invariantSet]
  rfl

/-- Numerator `u² + 4 θ θ₁ u + 2 θ² (θ₁² + 1)` of the 1D restriction `f(u)` (eq. `\eqref{f}`). -/
def invariantMapNum (θ θ₁ u : ℝ) : ℝ :=
  u ^ 2 + 4 * θ * θ₁ * u + 2 * θ ^ 2 * (θ₁ ^ 2 + 1)

theorem invariantMapNum_def (θ θ₁ u : ℝ) :
    invariantMapNum θ θ₁ u = u ^ 2 + 4 * θ * θ₁ * u + 2 * θ ^ 2 * (θ₁ ^ 2 + 1) := by
  rw [invariantMapNum]

/-- Denominator `θ² u² + 2 θ θ₁ (θ² + 1) u + θ⁴ + 2 θ² θ₁² + 1` of `f(u)` (eq. `\eqref{f}`). -/
def invariantMapDen (θ θ₁ u : ℝ) : ℝ :=
  θ ^ 2 * u ^ 2 + 2 * θ * θ₁ * (θ ^ 2 + 1) * u + θ ^ 4 + 2 * θ ^ 2 * θ₁ ^ 2 + 1

theorem invariantMapDen_def (θ θ₁ u : ℝ) :
    invariantMapDen θ θ₁ u =
      θ ^ 2 * u ^ 2 + 2 * θ * θ₁ * (θ ^ 2 + 1) * u + θ ^ 4 + 2 * θ ^ 2 * θ₁ ^ 2 + 1 := by
  rw [invariantMapDen]

/-- The 1D restriction `f(u) = f(u, θ, θ₁)` (eq. `\eqref{f}`) of `treeRecursionMap θ θ₁` to
`invariantSet`. -/
noncomputable def invariantMap (θ θ₁ u : ℝ) : ℝ :=
  invariantMapNum θ θ₁ u / invariantMapDen θ θ₁ u

theorem invariantMap_def (θ θ₁ u : ℝ) :
    invariantMap θ θ₁ u = invariantMapNum θ θ₁ u / invariantMapDen θ θ₁ u := by
  rw [invariantMap]

theorem invariantMapNum_pos {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu : 0 ≤ u) :
    0 < invariantMapNum θ θ₁ u := by
  rw [invariantMapNum_def]
  positivity

theorem invariantMapDen_pos {θ θ₁ u : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁) (hu : 0 ≤ u) :
    0 < invariantMapDen θ θ₁ u := by
  rw [invariantMapDen_def]
  positivity

theorem invariantMap_pos {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu : 0 ≤ u) :
    0 < invariantMap θ θ₁ u := by
  rw [invariantMap_def]
  exact div_pos (invariantMapNum_pos hθ hθ₁ hu) (invariantMapDen_pos hθ.le hθ₁.le hu)

theorem invariantMap_zero_pos {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) :
    0 < invariantMap θ θ₁ 0 :=
  invariantMap_pos hθ hθ₁ le_rfl

/-- Positivity preservation of `treeRecursionMap θ θ₁` on `(0, ∞)²`. -/
theorem treeRecursionMap_pos {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) :
    0 < (treeRecursionMap θ θ₁ x).1 ∧ 0 < (treeRecursionMap θ θ₁ x).2 := by
  rcases x with ⟨u, v⟩
  rw [treeRecursionMap_def]
  have hden : 0 < 1 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
      θ ^ 2 * u ^ 2 + 2 * θ ^ 3 * θ₁ * u * v + θ ^ 4 * v ^ 2 := by positivity
  refine ⟨div_pos ?_ hden, div_pos ?_ hden⟩ <;> positivity

/-- Exact reduction `F(u, 1) = (f(u), 1)` on the invariant set `I`
(eqs. `\eqref{I}`–`\eqref{f}`). -/
theorem treeRecursionMap_on_invariantSet {θ θ₁ u : ℝ} (hden : invariantMapDen θ θ₁ u ≠ 0) :
    treeRecursionMap θ θ₁ (u, 1) = (invariantMap θ θ₁ u, 1) := by
  rw [treeRecursionMap_def, invariantMap_def, invariantMapNum_def, invariantMapDen_def,
    Prod.mk.injEq]
  constructor
  · congr 1 <;> ring
  · rw [div_eq_one_iff_eq]
    · ring
    · convert hden using 1
      rw [invariantMapDen_def]
      ring

theorem mapsTo_treeRecursionMap_invariantSet {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) :
    Set.MapsTo (treeRecursionMap θ θ₁)
      (invariantSet ∩ {x | 0 ≤ x.1}) (invariantSet ∩ {x | 0 ≤ x.1}) := by
  rintro ⟨u, v⟩ ⟨hv, hu⟩
  simp only [mem_invariantSet_iff] at hv
  subst hv
  rw [treeRecursionMap_on_invariantSet (invariantMapDen_pos hθ.le hθ₁.le hu).ne']
  exact ⟨rfl, (invariantMap_pos hθ hθ₁ hu).le⟩

theorem iterate_treeRecursionMap_on_invariantSet {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 ≤ u) (n : ℕ) :
    (treeRecursionMap θ θ₁)^[n] (u, 1) = ((invariantMap θ θ₁)^[n] u, 1) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      treeRecursionMap_on_invariantSet (invariantMapDen_pos hθ.le hθ₁.le hu).ne',
      ih (invariantMap_pos hθ hθ₁ hu).le]

theorem isFixedPt_on_invariantSet_iff {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu : 0 ≤ u) :
    Function.IsFixedPt (treeRecursionMap θ θ₁) (u, 1) ↔
      Function.IsFixedPt (invariantMap θ θ₁) u := by
  simp [Function.IsFixedPt,
    treeRecursionMap_on_invariantSet (invariantMapDen_pos hθ.le hθ₁.le hu).ne']

end

end InvariantSetAndMap

section AnalysisAndFixedPoints

public section

/-- Exact derivative formula for `invariantMap θ θ₁` at any `u ≥ 0`. -/
theorem hasDerivAt_invariantMap {θ θ₁ u : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁) (hu : 0 ≤ u) :
    HasDerivAt (invariantMap θ θ₁)
      (((2 * u + 4 * θ * θ₁) * invariantMapDen θ θ₁ u -
        invariantMapNum θ θ₁ u * (2 * θ ^ 2 * u + 2 * θ * θ₁ * (θ ^ 2 + 1))) /
        (invariantMapDen θ θ₁ u) ^ 2) u := by
  have hnum : HasDerivAt (invariantMapNum θ θ₁) (2 * u + 4 * θ * θ₁) u := by
    have h1 := ((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul (4 * θ * θ₁))).add_const
      (2 * θ ^ 2 * (θ₁ ^ 2 + 1))
    convert h1 using 1
    · ext x; simp [invariantMapNum_def]
    · ring
  have hden : HasDerivAt (invariantMapDen θ θ₁)
      (2 * θ ^ 2 * u + 2 * θ * θ₁ * (θ ^ 2 + 1)) u := by
    have h1 := (((((hasDerivAt_pow 2 u).const_mul (θ ^ 2)).add
      ((hasDerivAt_id u).const_mul (2 * θ * θ₁ * (θ ^ 2 + 1)))).add_const (θ ^ 4)).add_const
      (2 * θ ^ 2 * θ₁ ^ 2)).add_const 1
    convert h1 using 1
    · ext x; simp [invariantMapDen_def]
    · ring
  have hq : HasDerivAt (fun x ↦ invariantMapNum θ θ₁ x / invariantMapDen θ θ₁ x)
      (((2 * u + 4 * θ * θ₁) * invariantMapDen θ θ₁ u -
        invariantMapNum θ θ₁ u * (2 * θ ^ 2 * u + 2 * θ * θ₁ * (θ ^ 2 + 1))) /
        (invariantMapDen θ θ₁ u) ^ 2) u :=
    hnum.div hden (invariantMapDen_pos hθ hθ₁ hu).ne'
  convert hq using 1
  ext x
  exact (invariantMap_def θ θ₁ x).symm

theorem deriv_invariantMap_eq {θ θ₁ u : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁) (hu : 0 ≤ u) :
    deriv (invariantMap θ θ₁) u =
      ((2 * u + 4 * θ * θ₁) * invariantMapDen θ θ₁ u -
        invariantMapNum θ θ₁ u * (2 * θ ^ 2 * u + 2 * θ * θ₁ * (θ ^ 2 + 1))) /
        (invariantMapDen θ θ₁ u) ^ 2 :=
  (hasDerivAt_invariantMap hθ hθ₁ hu).deriv

theorem continuousOn_invariantMap {θ θ₁ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁) :
    ContinuousOn (invariantMap θ θ₁) (Set.Ici 0) :=
  fun _ hu ↦ (hasDerivAt_invariantMap hθ hθ₁ hu).continuousAt.continuousWithinAt

/-- Finite asymptotic limit `lim_{u → +∞} f(u) = 1 / θ² < +∞` (Section 4, line 281). -/
theorem tendsto_invariantMap_atTop {θ θ₁ : ℝ} (hθ : 0 < θ) :
    Tendsto (invariantMap θ θ₁) atTop (𝓝 (1 / θ ^ 2)) := by
  let numS : ℝ → ℝ := fun u ↦ 1 + 4 * θ * θ₁ * u⁻¹ + 2 * θ ^ 2 * (θ₁ ^ 2 + 1) * (u ^ 2)⁻¹
  let denS : ℝ → ℝ := fun u ↦
    θ ^ 2 + 2 * θ * θ₁ * (θ ^ 2 + 1) * u⁻¹ + (θ ^ 4 + 2 * θ ^ 2 * θ₁ ^ 2 + 1) * (u ^ 2)⁻¹
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv.pow 2
  have hnumS : Tendsto numS atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (hinv.const_mul (4 * θ * θ₁))).add
      (hinv2.const_mul (2 * θ ^ 2 * (θ₁ ^ 2 + 1)))
    simpa [numS] using h
  have hdenS : Tendsto denS atTop (𝓝 (θ ^ 2)) := by
    have h := ((tendsto_const_nhds (x := θ ^ 2)).add
        (hinv.const_mul (2 * θ * θ₁ * (θ ^ 2 + 1)))).add
      (hinv2.const_mul (θ ^ 4 + 2 * θ ^ 2 * θ₁ ^ 2 + 1))
    simpa [denS] using h
  have hdiv : Tendsto (fun u ↦ numS u / denS u) atTop (𝓝 (1 / θ ^ 2)) :=
    hnumS.div hdenS (pow_ne_zero 2 hθ.ne')
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [invariantMap_def, invariantMapNum_def, invariantMapDen_def]
  dsimp only [numS, denS]
  field_simp [hu.ne']
  ring

/-- Explicit uniform upper bound for `invariantMap θ θ₁` on `[0, ∞)` (Section 4, line 281). -/
theorem invariantMap_le_on_Ici {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu : 0 ≤ u) :
    invariantMap θ θ₁ u ≤ 1 / θ ^ 2 + 2 + 2 * θ ^ 2 * (θ₁ ^ 2 + 1) := by
  let B : ℝ := 1 / θ ^ 2 + 2 + 2 * θ ^ 2 * (θ₁ ^ 2 + 1)
  have hden : 0 < invariantMapDen θ θ₁ u := invariantMapDen_pos hθ.le hθ₁.le hu
  rw [invariantMap_def, div_le_iff₀ hden]
  rw [invariantMapNum_def, invariantMapDen_def]
  have h1 : 1 ≤ B * θ ^ 2 := by
    dsimp only [B]
    have h0 : 0 ≤ 2 * θ ^ 2 + 2 * θ ^ 4 * (θ₁ ^ 2 + 1) := by positivity
    calc
      (1 : ℝ) ≤ 1 + (2 * θ ^ 2 + 2 * θ ^ 4 * (θ₁ ^ 2 + 1)) := le_add_of_nonneg_right h0
      _ = (1 / θ ^ 2 + 2 + 2 * θ ^ 2 * (θ₁ ^ 2 + 1)) * θ ^ 2 := by
        field_simp [hθ.ne']
        ring
  have h2 : 4 * θ * θ₁ ≤ B * (2 * θ * θ₁ * (θ ^ 2 + 1)) := by
    have hB2 : 2 ≤ B := by
      have hpos : 0 ≤ 1 / θ ^ 2 + 2 * θ ^ 2 * (θ₁ ^ 2 + 1) := by positivity
      dsimp only [B]
      linarith
    have hlin : 2 * θ * θ₁ ≤ 2 * θ * θ₁ * (θ ^ 2 + 1) :=
      le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg θ])
    nlinarith [mul_nonneg hθ.le hθ₁.le]
  have h3 : 2 * θ ^ 2 * (θ₁ ^ 2 + 1) ≤ B * (θ ^ 4 + 2 * θ ^ 2 * θ₁ ^ 2 + 1) := by
    have hBc : 2 * θ ^ 2 * (θ₁ ^ 2 + 1) ≤ B := by
      have hpos : 0 ≤ 1 / θ ^ 2 + 2 := by positivity
      dsimp only [B]
      linarith
    have hd1 : 1 ≤ θ ^ 4 + 2 * θ ^ 2 * θ₁ ^ 2 + 1 := by
      have hpos : 0 ≤ θ ^ 4 + 2 * θ ^ 2 * θ₁ ^ 2 := by positivity
      linarith
    nlinarith
  nlinarith [sq_nonneg u]

theorem bddAbove_image_invariantMap {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) :
    BddAbove (invariantMap θ θ₁ '' Set.Ici 0) :=
  ⟨1 / θ ^ 2 + 2 + 2 * θ ^ 2 * (θ₁ ^ 2 + 1), by
    rintro y ⟨u, hu, rfl⟩
    exact invariantMap_le_on_Ici hθ hθ₁ hu⟩

/-- Asymptotic upper bound: for `u ≥ 1`, `f(u)` is bounded above by a constant depending only on
`(θ, θ₁)`, so `f(u) < u` for sufficiently large `u`. -/
theorem exists_gt_invariantMap_lt {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (a : ℝ) :
    ∃ M > a, 0 < M ∧ invariantMap θ θ₁ M < M := by
  let B : ℝ := 1 / θ ^ 2 + 2 + 2 * θ ^ 2 * (θ₁ ^ 2 + 1)
  refine ⟨max (max (a + 1) 1) (B + 1), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (lt_add_one a) (le_trans (le_max_left (a + 1) 1) (le_max_left _ _))
  · exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right (a + 1) 1) (le_max_left _ _))
  · set M := max (max (a + 1) 1) (B + 1)
    have hM0 : 0 < M :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right (a + 1) 1) (le_max_left _ _))
    have hleB : invariantMap θ θ₁ M ≤ B := invariantMap_le_on_Ici hθ hθ₁ hM0.le
    have hBM : B < M := lt_of_lt_of_le (lt_add_one B) (le_max_right _ _)
    exact lt_of_le_of_lt hleB hBM

/-- Existence of at least one positive fixed point `u^* > 0` of `f(u)` on `I` (Section 4). -/
theorem exists_pos_fixedPoint_invariantMap {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) :
    ∃ uStar > 0, invariantMap θ θ₁ uStar = uStar := by
  obtain ⟨M, _, hM0, hMM⟩ := exists_gt_invariantMap_lt hθ hθ₁ 0
  let g : ℝ → ℝ := fun u ↦ invariantMap θ θ₁ u - u
  have hg_cont : ContinuousOn g (Set.Icc 0 M) :=
    ((continuousOn_invariantMap hθ.le hθ₁.le).mono Set.Icc_subset_Ici_self).sub continuousOn_id
  have hg0 : 0 < g 0 := by
    simp only [g, sub_zero]
    exact invariantMap_zero_pos hθ hθ₁
  have hgM : g M < 0 := sub_lt_zero.mpr hMM
  obtain ⟨u, huIcc, hgu⟩ := intermediate_value_Icc' hM0.le hg_cont ⟨hgM.le, hg0.le⟩
  have hu0 : u ≠ 0 := fun h ↦ hg0.ne' (h ▸ hgu)
  refine ⟨u, lt_of_le_of_ne huIcc.1 hu0.symm, sub_eq_zero.mp hgu⟩

end

end AnalysisAndFixedPoints

section FerromagneticPhaseTransition

public section

/-- **Theorem 1, dynamical statement**: if `u^* > 0` is a fixed point of
`invariantMap θ θ₁` with `deriv (invariantMap θ θ₁) u^* > 1`, then `invariantMap θ θ₁` has at
least three distinct positive fixed points `0 < u₁ < u^* < u₃`. -/
theorem exists_three_fixedPoints_invariantMap {θ θ₁ uStar : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (huStar : 0 < uStar) (hfix : invariantMap θ θ₁ uStar = uStar)
    (hderiv : 1 < deriv (invariantMap θ θ₁) uStar) :
    ∃ u₁ u₃ : ℝ,
      0 < u₁ ∧ u₁ < uStar ∧ uStar < u₃ ∧
      invariantMap θ θ₁ u₁ = u₁ ∧ invariantMap θ θ₁ u₃ = u₃ := by
  let g : ℝ → ℝ := fun u ↦ invariantMap θ θ₁ u - u
  have hguStar : g uStar = 0 := sub_eq_zero.mpr hfix
  have hg_deriv : HasDerivAt g (deriv (invariantMap θ θ₁) uStar - 1) uStar := by
    have hf := hasDerivAt_invariantMap hθ.le hθ₁.le huStar.le
    rw [← deriv_invariantMap_eq hθ.le hθ₁.le huStar.le] at hf
    exact hf.sub (hasDerivAt_id uStar)
  let c : ℝ := deriv (invariantMap θ θ₁) uStar - 1
  have hc : 0 < c := sub_pos.mpr hderiv
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds] at hg_deriv
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_deriv (c / 2) (half_pos hc)
  let r : ℝ := min (uStar / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos huStar) (half_pos hδ_pos)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hr_lt_uStar : r < uStar := lt_of_le_of_lt (min_le_left _ _) (half_lt_self huStar)
  let a : ℝ := uStar - r
  have ha_pos : 0 < a := sub_pos.mpr hr_lt_uStar
  have hga : g a < 0 := by
    have ht0 : (-r : ℝ) ≠ 0 := neg_ne_zero.mpr hr_pos.ne'
    have htd : dist (-r) (0 : ℝ) < δ := by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ
    have hslope := hδ ht0 htd
    rw [Real.dist_eq, abs_lt] at hslope
    have hpos_slope : 0 < (-r)⁻¹ • (g (uStar + -r) - g uStar) := by linarith [hslope.1]
    rw [smul_eq_mul, hguStar, sub_zero, ← sub_eq_add_neg] at hpos_slope
    have hmul := mul_lt_mul_of_neg_left hpos_slope (neg_lt_zero.mpr hr_pos)
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul] at hmul
    exact hmul
  have hg_cont_left : ContinuousOn g (Set.Icc 0 a) :=
    ((continuousOn_invariantMap hθ.le hθ₁.le).mono Set.Icc_subset_Ici_self).sub continuousOn_id
  have hg0 : 0 < g 0 := by
    simp only [g, sub_zero]
    exact invariantMap_zero_pos hθ hθ₁
  obtain ⟨u₁, hu₁Icc, hgu₁⟩ := intermediate_value_Icc' ha_pos.le hg_cont_left ⟨hga.le, hg0.le⟩
  have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁Icc.1 (fun h ↦ hg0.ne' (h ▸ hgu₁))
  have hu₁_lt : u₁ < uStar := lt_of_le_of_lt hu₁Icc.2 (sub_lt_self uStar hr_pos)
  let b : ℝ := uStar + r
  have hb_gt : uStar < b := lt_add_of_pos_right uStar hr_pos
  have hgb : 0 < g b := by
    have ht0 : r ≠ 0 := hr_pos.ne'
    have htd : dist r (0 : ℝ) < δ := by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ
    have hslope := hδ ht0 htd
    rw [Real.dist_eq, abs_lt] at hslope
    have hpos_slope : 0 < r⁻¹ • (g (uStar + r) - g uStar) := by linarith [hslope.1]
    rw [smul_eq_mul, hguStar, sub_zero] at hpos_slope
    have hmul := mul_lt_mul_of_pos_left hpos_slope hr_pos
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
    exact hmul
  obtain ⟨M, hbM, hM0, hMM⟩ := exists_gt_invariantMap_lt hθ hθ₁ b
  have hgM : g M < 0 := sub_lt_zero.mpr hMM
  have hg_cont_right : ContinuousOn g (Set.Icc b M) := by
    refine ((continuousOn_invariantMap hθ.le hθ₁.le).mono ?_).sub continuousOn_id
    intro x hx
    exact le_trans (le_trans huStar.le hb_gt.le) hx.1
  obtain ⟨u₃, hu₃Icc, hgu₃⟩ := intermediate_value_Icc' hbM.le hg_cont_right ⟨hgM.le, hgb.le⟩
  have hu₃_gt : uStar < u₃ := lt_of_lt_of_le hb_gt hu₃Icc.1
  exact ⟨u₁, u₃, hu₁_pos, hu₁_lt, hu₃_gt, sub_eq_zero.mp hgu₁, sub_eq_zero.mp hgu₃⟩

/-- **Theorem 1, infinite-volume DLR Gibbs-measure phase transition**:
if `u^* > 0` is a fixed point of `invariantMap θ θ₁` with `deriv (invariantMap θ θ₁) u^* > 1`,
then `treeRecursionMap θ θ₁` admits three distinct positive fixed points `x₁, x₂, x₃ ∈ I` and
the three-state SOS model on the binary tree admits three pairwise distinct infinite-volume DLR
Gibbs probability measures `μ₁, μ₂, μ₃` (`IsVolDLRCompatible (sosVolKernel 1 (log θ) (log θ₁))`),
whose ball-cylinder marginals equal `boundaryLawGibbsPMF` and whose root spin-probability ratios
equal `x₁, x₂, x₃`. -/
theorem exists_three_ferromagnetic_phases {θ θ₁ uStar : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (huStar : 0 < uStar) (hfix : invariantMap θ θ₁ uStar = uStar)
    (hderiv : 1 < deriv (invariantMap θ θ₁) uStar) :
    ∃ (x₁ x₂ x₃ : ℝ × ℝ) (μ₁ μ₂ μ₃ : ProbabilityMeasure (BinaryTreeVertex → SOSState)),
      x₁ ∈ invariantSet ∧ x₂ ∈ invariantSet ∧ x₃ ∈ invariantSet ∧
      0 < x₁.1 ∧ 0 < x₂.1 ∧ 0 < x₃.1 ∧
      x₁.1 < x₂.1 ∧ x₂.1 < x₃.1 ∧
      Function.IsFixedPt (treeRecursionMap θ θ₁) x₁ ∧
      Function.IsFixedPt (treeRecursionMap θ θ₁) x₂ ∧
      Function.IsFixedPt (treeRecursionMap θ θ₁) x₃ ∧
      IsVolDLRCompatible (sosVolKernel 1 (Real.log θ) (Real.log θ₁))
        (μ₁ : Measure (BinaryTreeVertex → SOSState)) ∧
      IsVolDLRCompatible (sosVolKernel 1 (Real.log θ) (Real.log θ₁))
        (μ₂ : Measure (BinaryTreeVertex → SOSState)) ∧
      IsVolDLRCompatible (sosVolKernel 1 (Real.log θ) (Real.log θ₁))
        (μ₃ : Measure (BinaryTreeVertex → SOSState)) ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ₁ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          boundaryLawGibbsPMF θ θ₁ x₁.1 x₁.2 m τ) ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ₂ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          boundaryLawGibbsPMF θ θ₁ x₂.1 x₂.2 m τ) ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ₃ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          boundaryLawGibbsPMF θ θ₁ x₃.1 x₃.2 m τ) ∧
      ((μ₁ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) /
          (μ₁ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x₁.1 ∧
        (μ₁ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) /
          (μ₁ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x₁.2) ∧
      ((μ₂ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) /
          (μ₂ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x₂.1 ∧
        (μ₂ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) /
          (μ₂ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x₂.2) ∧
      ((μ₃ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) /
          (μ₃ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x₃.1 ∧
        (μ₃ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) /
          (μ₃ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x₃.2) ∧
      μ₁ ≠ μ₂ ∧ μ₂ ≠ μ₃ ∧ μ₁ ≠ μ₃ := by
  obtain ⟨u₁, u₃, hu₁, hu₁_lt, hu₃_gt, hfix₁, hfix₃⟩ :=
    exists_three_fixedPoints_invariantMap hθ hθ₁ huStar hfix hderiv
  have hu₃ : 0 < u₃ := lt_trans huStar hu₃_gt
  have hF₁ : Function.IsFixedPt (treeRecursionMap θ θ₁) (u₁, 1) :=
    (isFixedPt_on_invariantSet_iff hθ hθ₁ hu₁.le).mpr hfix₁
  have hF₂ : Function.IsFixedPt (treeRecursionMap θ θ₁) (uStar, 1) :=
    (isFixedPt_on_invariantSet_iff hθ hθ₁ huStar.le).mpr hfix
  have hF₃ : Function.IsFixedPt (treeRecursionMap θ θ₁) (u₃, 1) :=
    (isFixedPt_on_invariantSet_iff hθ hθ₁ hu₃.le).mpr hfix₃
  obtain ⟨μ₁, hDLR₁, hcyl₁, hu₁_r, hv₁_r⟩ :=
    exists_boundaryLawInfiniteGibbsMeasure hθ hθ₁ hu₁ zero_lt_one hF₁
  obtain ⟨μ₂, hDLR₂, hcyl₂, hu₂_r, hv₂_r⟩ :=
    exists_boundaryLawInfiniteGibbsMeasure hθ hθ₁ huStar zero_lt_one hF₂
  obtain ⟨μ₃, hDLR₃, hcyl₃, hu₃_r, hv₃_r⟩ :=
    exists_boundaryLawInfiniteGibbsMeasure hθ hθ₁ hu₃ zero_lt_one hF₃
  have hne₁₂ : μ₁ ≠ μ₂ := boundaryLawInfiniteGibbs_ne_of_ne hu₁_r hv₁_r hu₂_r hv₂_r
    (fun h ↦ hu₁_lt.ne (congrArg Prod.fst h))
  have hne₂₃ : μ₂ ≠ μ₃ := boundaryLawInfiniteGibbs_ne_of_ne hu₂_r hv₂_r hu₃_r hv₃_r
    (fun h ↦ hu₃_gt.ne (congrArg Prod.fst h))
  have hne₁₃ : μ₁ ≠ μ₃ := boundaryLawInfiniteGibbs_ne_of_ne hu₁_r hv₁_r hu₃_r hv₃_r
    (fun h ↦ (lt_trans hu₁_lt hu₃_gt).ne (congrArg Prod.fst h))
  exact ⟨(u₁, 1), (uStar, 1), (u₃, 1), μ₁, μ₂, μ₃,
    rfl, rfl, rfl, hu₁, huStar, hu₃, hu₁_lt, hu₃_gt,
    hF₁, hF₂, hF₃, hDLR₁, hDLR₂, hDLR₃, hcyl₁, hcyl₂, hcyl₃,
    ⟨hu₁_r, hv₁_r⟩, ⟨hu₂_r, hv₂_r⟩, ⟨hu₃_r, hv₃_r⟩, hne₁₂, hne₂₃, hne₁₃⟩

end

end FerromagneticPhaseTransition

section ParameterWitnesses

public section

/-- **Remark 2 (`\label{rk2}`, Figure 2)**: at `(θ, θ₁) = (1/5, 1/2)`, there exists a positive
fixed point `u^* ∈ (1/2, 1)` of `invariantMap (1/5) (1/2)` satisfying `f'(u^*) > 1`, so the
ferromagnetic phase-transition regime of Theorem 1 is nonempty. -/
theorem exists_witness_ferromagnetic_phase_transition :
    ∃ uStar ∈ Set.Ioo (1 / 2 : ℝ) 1,
      invariantMap (1 / 5) (1 / 2) uStar = uStar ∧
      1 < deriv (invariantMap (1 / 5) (1 / 2)) uStar := by
  have hθ : (0 : ℝ) < 1 / 5 := by norm_num
  have hθ₁ : (0 : ℝ) < 1 / 2 := by norm_num
  let g : ℝ → ℝ := fun u ↦ invariantMap (1 / 5) (1 / 2) u - u
  have hg_half : g (1 / 2) < 0 := by
    norm_num [g, invariantMap_def, invariantMapNum_def, invariantMapDen_def]
  have hg_one : 0 < g 1 := by
    norm_num [g, invariantMap_def, invariantMapNum_def, invariantMapDen_def]
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) :=
    ((continuousOn_invariantMap hθ.le hθ₁.le).mono
      (fun (x : ℝ) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) ↦ le_trans (by norm_num) hx.1)).sub
      continuousOn_id
  obtain ⟨uStar, huIcc, hguStar⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hg_cont ⟨hg_half.le, hg_one.le⟩
  have hu_ne_half : uStar ≠ 1 / 2 := fun h ↦ hg_half.ne (h ▸ hguStar)
  have hu_ne_one : uStar ≠ 1 := fun h ↦ hg_one.ne' (h ▸ hguStar)
  have hu_lo : (1 / 2 : ℝ) < uStar := lt_of_le_of_ne huIcc.1 hu_ne_half.symm
  have hu_hi : uStar < 1 := lt_of_le_of_ne huIcc.2 hu_ne_one
  refine ⟨uStar, ⟨hu_lo, hu_hi⟩, sub_eq_zero.mp hguStar, ?_⟩
  have hu0 : 0 ≤ uStar := le_trans (by norm_num) huIcc.1
  rw [deriv_invariantMap_eq hθ.le hθ₁.le hu0]
  have hden_sq : 0 < (invariantMapDen (1 / 5) (1 / 2) uStar) ^ 2 :=
    sq_pos_of_pos (invariantMapDen_pos hθ.le hθ₁.le hu0)
  rw [one_lt_div hden_sq, invariantMapNum_def, invariantMapDen_def]
  have hu2_lo : (1 / 4 : ℝ) ≤ uStar ^ 2 := by nlinarith
  have hu2_hi : uStar ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg uStar, sq_nonneg (uStar ^ 2)]

/-- Non-vacuity witness for **Theorem 1**: at `(θ, θ₁) = (1/5, 1/2)`, there
exist three pairwise distinct infinite-volume DLR Gibbs probability measures for
`sosVolKernel 1 (log (1/5)) (log (1/2))`. -/
theorem exists_witness_three_ferromagnetic_phases :
    ∃ (μ₁ μ₂ μ₃ : ProbabilityMeasure (BinaryTreeVertex → SOSState)),
      IsVolDLRCompatible (sosVolKernel 1 (Real.log (1 / 5)) (Real.log (1 / 2)))
        (μ₁ : Measure (BinaryTreeVertex → SOSState)) ∧
      IsVolDLRCompatible (sosVolKernel 1 (Real.log (1 / 5)) (Real.log (1 / 2)))
        (μ₂ : Measure (BinaryTreeVertex → SOSState)) ∧
      IsVolDLRCompatible (sosVolKernel 1 (Real.log (1 / 5)) (Real.log (1 / 2)))
        (μ₃ : Measure (BinaryTreeVertex → SOSState)) ∧
      μ₁ ≠ μ₂ ∧ μ₂ ≠ μ₃ ∧ μ₁ ≠ μ₃ := by
  obtain ⟨uStar, huStarIoo, hfix, hderiv⟩ := exists_witness_ferromagnetic_phase_transition
  have huStar : 0 < uStar := lt_trans (by norm_num) huStarIoo.1
  obtain ⟨_, _, _, μ₁, μ₂, μ₃, hrest⟩ :=
    exists_three_ferromagnetic_phases (by norm_num) (by norm_num) huStar hfix hderiv
  rcases hrest with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hDLR₁, hDLR₂, hDLR₃, _, _, _, _, _, _, hne₁₂, hne₂₃, hne₁₃⟩
  exact ⟨μ₁, μ₂, μ₃, hDLR₁, hDLR₂, hDLR₃, hne₁₂, hne₂₃, hne₁₃⟩

/-- **Remark 3**: `f'(u*) > 1` is only a sufficient condition for multiple
fixed points; at `(θ, θ₁) = (1/5, 1/2)`, the lower positive fixed point `u₁ ∈ (0, 3/10)` satisfies
`f'(u₁) ≤ 1`, even though `invariantMap (1/5) (1/2)` has three distinct positive fixed points. -/
theorem exists_multiple_fixedPoints_with_deriv_le_one :
    ∃ u₁ u₂ u₃ : ℝ,
      0 < u₁ ∧ u₁ < u₂ ∧ u₂ < u₃ ∧
      invariantMap (1 / 5) (1 / 2) u₁ = u₁ ∧
      invariantMap (1 / 5) (1 / 2) u₂ = u₂ ∧
      invariantMap (1 / 5) (1 / 2) u₃ = u₃ ∧
      deriv (invariantMap (1 / 5) (1 / 2)) u₁ ≤ 1 := by
  have hθ : (0 : ℝ) < 1 / 5 := by norm_num
  have hθ₁ : (0 : ℝ) < 1 / 2 := by norm_num
  let g : ℝ → ℝ := fun u ↦ invariantMap (1 / 5) (1 / 2) u - u
  have hg_zero : 0 < g 0 := by
    norm_num [g, invariantMap_def, invariantMapNum_def, invariantMapDen_def]
  have hg_three_tenths : g (3 / 10) < 0 := by
    norm_num [g, invariantMap_def, invariantMapNum_def, invariantMapDen_def]
  have hg_cont : ContinuousOn g (Set.Icc 0 (3 / 10)) :=
    ((continuousOn_invariantMap hθ.le hθ₁.le).mono Set.Icc_subset_Ici_self).sub continuousOn_id
  obtain ⟨u₁, hu₁Icc, hgu₁⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 3 / 10) hg_cont
      ⟨hg_three_tenths.le, hg_zero.le⟩
  have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁Icc.1 (fun h ↦ hg_zero.ne' (h ▸ hgu₁))
  have hu₁_lt : u₁ < 3 / 10 := lt_of_le_of_ne hu₁Icc.2 (fun h ↦ hg_three_tenths.ne (h ▸ hgu₁))
  obtain ⟨u₂, hu₂Ioo, hfix₂, hderiv₂⟩ := exists_witness_ferromagnetic_phase_transition
  have hu₂_pos : 0 < u₂ := lt_trans (by norm_num) hu₂Ioo.1
  obtain ⟨_, u₃, _, _, hu₂_lt_u₃, _, hfix₃⟩ :=
    exists_three_fixedPoints_invariantMap hθ hθ₁ hu₂_pos hfix₂ hderiv₂
  refine ⟨u₁, u₂, u₃, hu₁_pos, lt_trans hu₁_lt (lt_trans (by norm_num) hu₂Ioo.1), hu₂_lt_u₃,
    sub_eq_zero.mp hgu₁, hfix₂, hfix₃, ?_⟩
  rw [deriv_invariantMap_eq hθ.le hθ₁.le hu₁_pos.le]
  have hden_sq : 0 < (invariantMapDen (1 / 5) (1 / 2) u₁) ^ 2 :=
    sq_pos_of_pos (invariantMapDen_pos hθ.le hθ₁.le hu₁_pos.le)
  rw [div_le_one hden_sq, invariantMapNum_def, invariantMapDen_def]
  have hu₁_le : u₁ ≤ 3 / 10 := hu₁Icc.2
  have hu₁_ge : 0 ≤ u₁ := hu₁Icc.1
  nlinarith [sq_nonneg u₁, sq_nonneg (3 / 10 - u₁)]

/-- **Remark 3 (`\label{rk11}`, tangent-bifurcation strengthening)**: there exist parameters
`θ, θ₁ > 0` for which `invariantMap θ θ₁` admits multiple distinct positive fixed points
`0 < u₁ < u₂`, yet *every* non-negative fixed point satisfies `f'(u) ≤ 1`. -/
theorem exists_params_multiple_fixedPoints_forall_deriv_le_one :
    ∃ θ θ₁ u₁ u₂ : ℝ,
      0 < θ ∧ 0 < θ₁ ∧ 0 < u₁ ∧ u₁ < u₂ ∧
      invariantMap θ θ₁ u₁ = u₁ ∧ invariantMap θ θ₁ u₂ = u₂ ∧
      ∀ u ≥ 0, invariantMap θ θ₁ u = u → deriv (invariantMap θ θ₁) u ≤ 1 := by
  let θ₁ : ℝ := 1 / 2
  have hθ₁ : 0 < θ₁ := by norm_num [θ₁]
  let g : ℝ → ℝ → ℝ := fun θ u ↦ invariantMap θ θ₁ u - u
  have hg_cont_joint :
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
        (Set.Icc (1 / 5 : ℝ) (1 / 4) ×ˢ Set.Icc (0 : ℝ) 1) := by
    rintro ⟨θ, u⟩ ⟨hθ_mem, hu_mem⟩
    have hden_pos : 0 < invariantMapDen θ θ₁ u :=
      invariantMapDen_pos (le_trans (by norm_num) hθ_mem.1) hθ₁.le hu_mem.1
    have hnum_c : Continuous (fun p : ℝ × ℝ ↦ invariantMapNum p.1 θ₁ p.2) := by
      simp_rw [invariantMapNum_def]
      fun_prop
    have hden_c : Continuous (fun p : ℝ × ℝ ↦ invariantMapDen p.1 θ₁ p.2) := by
      simp_rw [invariantMapDen_def]
      fun_prop
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ g p.1 p.2) (θ, u) := by
      change ContinuousAt
        (fun p : ℝ × ℝ ↦ invariantMapNum p.1 θ₁ p.2 / invariantMapDen p.1 θ₁ p.2 - p.2) (θ, u)
      exact (hnum_c.continuousAt.div hden_c.continuousAt hden_pos.ne').sub continuousAt_snd
    exact hc.continuousWithinAt
  let m : ℝ → ℝ := fun θ ↦ sInf ((fun u ↦ g θ u) '' Set.Icc (0 : ℝ) 1)
  have hm_attains :
      ∀ θ ∈ Set.Icc (1 / 5 : ℝ) (1 / 4),
        ∃ u ∈ Set.Icc (0 : ℝ) 1, g θ u = m θ ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1, m θ ≤ g θ v := by
    intro θ hθ_mem
    have hgc : ContinuousOn (g θ) (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_invariantMap (le_trans (by norm_num) hθ_mem.1) hθ₁.le).mono
        Set.Icc_subset_Ici_self |>.sub continuousOn_id
    obtain ⟨u, hu_mem, hu_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), by norm_num⟩ hgc
    have hm_le : ∀ v ∈ Set.Icc (0 : ℝ) 1, m θ ≤ g θ v := fun v hv ↦ by
      refine csInf_le ?_ ⟨v, hv, rfl⟩
      exact ⟨g θ u, by rintro _ ⟨w, hw, rfl⟩; exact hu_min hw⟩
    have hle_m : g θ u ≤ m θ := by
      refine le_csInf (⟨g θ 0, 0, by norm_num, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hu_min hw
    exact ⟨u, hu_mem, le_antisymm hle_m (hm_le u hu_mem), hm_le⟩
  have hm_cont : ContinuousOn m (Set.Icc (1 / 5 : ℝ) (1 / 4)) := by
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont_joint
    rw [Metric.continuousOn_iff]
    intro θ₀ hθ₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun θ hθ_mem hdist ↦ ?_⟩
    obtain ⟨u₀, hu₀, hgu₀, hm₀_le⟩ := hm_attains θ₀ hθ₀
    obtain ⟨u, hu, hgu, hm_le⟩ := hm_attains θ hθ_mem
    have hd₁ : dist (θ, u₀) (θ₀, u₀) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hdist
    have hd₂ : dist (θ₀, u) (θ, u) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq, abs_sub_comm] using hdist
    have h1 := hδ (θ, u₀) ⟨hθ_mem, hu₀⟩ (θ₀, u₀) ⟨hθ₀, hu₀⟩ hd₁
    have h2 := hδ (θ₀, u) ⟨hθ₀, hu⟩ (θ, u) ⟨hθ_mem, hu⟩ hd₂
    dsimp only at h1 h2
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    constructor
    · linarith [hm₀_le u hu, hgu, h2.2]
    · linarith [hm_le u₀ hu₀, hgu₀, h1.2]
  have hm_lo : m (1 / 5) ≤ 0 := by
    obtain ⟨_, _, _, hle⟩ := hm_attains (1 / 5) (by norm_num)
    have hg_half : g (1 / 5) (1 / 2) < 0 := by
      norm_num [g, θ₁, invariantMap_def, invariantMapNum_def, invariantMapDen_def]
    exact le_trans (hle (1 / 2) (by norm_num)) hg_half.le
  have hm_hi : 0 ≤ m (1 / 4) := by
    obtain ⟨u, hu_mem, hgu, _⟩ := hm_attains (1 / 4) (by norm_num)
    have hden_pos : 0 < invariantMapDen (1 / 4) θ₁ u :=
      invariantMapDen_pos (by norm_num) hθ₁.le hu_mem.1
    have hdiff : 0 < invariantMapNum (1 / 4) θ₁ u - u * invariantMapDen (1 / 4) θ₁ u := by
      rw [invariantMapNum_def, invariantMapDen_def]
      dsimp only [θ₁]
      have hu0 : 0 ≤ u := hu_mem.1
      have hu1 : u ≤ 1 := hu_mem.2
      have hcu : u ^ 3 ≤ u ^ 2 := by nlinarith
      nlinarith [sq_nonneg (u - 137 / 344), sq_nonneg u]
    have hpos_g : 0 < g (1 / 4) u := by
      dsimp only [g]
      rw [invariantMap_def, sub_pos, lt_div_iff₀ hden_pos]
      linarith
    linarith
  obtain ⟨θc, hθc_mem, hm_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4) hm_cont ⟨hm_lo, hm_hi⟩
  have hθc_pos : 0 < θc := lt_of_lt_of_le (by norm_num) hθc_mem.1
  have hθc_lt1 : θc < 1 := lt_of_le_of_lt hθc_mem.2 (by norm_num)
  obtain ⟨u₁, hu₁_mem, hgu₁, hm_le⟩ := hm_attains θc hθc_mem
  have hgu₁_zero : g θc u₁ = 0 := hgu₁.trans hm_zero
  have hu₁_ne0 : u₁ ≠ 0 := by
    intro h0
    have hpos0 : 0 < g θc 0 := by
      simpa [g] using invariantMap_zero_pos hθc_pos hθ₁
    exact hpos0.ne' (h0 ▸ hgu₁_zero)
  have hu₁_ne1 : u₁ ≠ 1 := by
    intro h1
    have hP1 : 0 < invariantMapNum θc θ₁ 1 - 1 * invariantMapDen θc θ₁ 1 := by
      rw [invariantMapNum_def, invariantMapDen_def]
      have hfac :
          (1 ^ 2 + 4 * θc * θ₁ * 1 + 2 * θc ^ 2 * (θ₁ ^ 2 + 1)) -
            1 * (θc ^ 2 * 1 ^ 2 + 2 * θc * θ₁ * (θc ^ 2 + 1) * 1 +
              θc ^ 4 + 2 * θc ^ 2 * θ₁ ^ 2 + 1) =
            θc * (1 - θc) * (θc + 1) * (θc + 2 * θ₁) := by ring
      rw [hfac]
      have h1m : 0 < 1 - θc := sub_pos.mpr hθc_lt1
      positivity
    have hden1 : 0 < invariantMapDen θc θ₁ 1 := invariantMapDen_pos hθc_pos.le hθ₁.le zero_le_one
    have hg1 : 0 < g θc 1 := by
      dsimp only [g]
      rw [invariantMap_def, sub_pos, lt_div_iff₀ hden1]
      linarith
    exact hg1.ne' (h1 ▸ hgu₁_zero)
  have hu₁_lo : 0 < u₁ := lt_of_le_of_ne hu₁_mem.1 hu₁_ne0.symm
  have hu₁_hi : u₁ < 1 := lt_of_le_of_ne hu₁_mem.2 hu₁_ne1
  have hfix₁ : invariantMap θc θ₁ u₁ = u₁ := sub_eq_zero.mp hgu₁_zero
  have hlocMin : IsLocalMin (g θc) u₁ := by
    change ∀ᶠ v in 𝓝 u₁, g θc u₁ ≤ g θc v
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo.mem_nhds ⟨hu₁_lo, hu₁_hi⟩, fun v hv ↦ ?_⟩
    rw [hgu₁_zero, ← hm_zero]
    exact hm_le v ⟨hv.1.le, hv.2.le⟩
  have hg_deriv : HasDerivAt (g θc) (deriv (invariantMap θc θ₁) u₁ - 1) u₁ := by
    have hf := hasDerivAt_invariantMap hθc_pos.le hθ₁.le hu₁_lo.le
    rw [← deriv_invariantMap_eq hθc_pos.le hθ₁.le hu₁_lo.le] at hf
    exact hf.sub (hasDerivAt_id u₁)
  have hderiv₁_eq : deriv (invariantMap θc θ₁) u₁ = 1 :=
    sub_eq_zero.mp (hlocMin.hasDerivAt_eq_zero hg_deriv)
  let P : ℝ → ℝ := fun u ↦ invariantMapNum θc θ₁ u - u * invariantMapDen θc θ₁ u
  let Pd : ℝ → ℝ := fun u ↦
    (2 * u + 4 * θc * θ₁) -
      (invariantMapDen θc θ₁ u + u * (2 * θc ^ 2 * u + 2 * θc * θ₁ * (θc ^ 2 + 1)))
  have hPu₁ : P u₁ = 0 := by
    have hden := (invariantMapDen_pos hθc_pos.le hθ₁.le hu₁_lo.le).ne'
    dsimp only [P]
    rw [sub_eq_zero]
    rw [invariantMap_def, div_eq_iff hden] at hfix₁
    exact hfix₁
  have hPdu₁ : Pd u₁ = 0 := by
    have hD_pos : 0 < invariantMapDen θc θ₁ u₁ := invariantMapDen_pos hθc_pos.le hθ₁.le hu₁_lo.le
    have hd := deriv_invariantMap_eq hθc_pos.le hθ₁.le hu₁_lo.le
    rw [hderiv₁_eq, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 hD_pos.ne')] at hd
    have hN : invariantMapNum θc θ₁ u₁ = u₁ * invariantMapDen θc θ₁ u₁ := sub_eq_zero.mp hPu₁
    rw [hN] at hd
    have hfact : invariantMapDen θc θ₁ u₁ * Pd u₁ = 0 := by
      dsimp only [Pd]
      linarith
    exact (mul_eq_zero.mp hfact).resolve_left hD_pos.ne'
  let u₂ : ℝ := (-2 * θc ^ 3 * θ₁ - 2 * θc * θ₁ + 1) / θc ^ 2 - 2 * u₁
  have hP_fac : ∀ u : ℝ, P u = -θc ^ 2 * (u - u₁) ^ 2 * (u - u₂) := by
    intro u
    have hid :
        P u + θc ^ 2 * (u - u₁) ^ 2 * (u - u₂) = P u₁ + Pd u₁ * (u - u₁) := by
      dsimp only [P, Pd, u₂]
      simp only [invariantMapNum_def, invariantMapDen_def]
      field_simp [hθc_pos.ne']
      ring
    rw [hPu₁, hPdu₁, zero_mul, add_zero] at hid
    linarith
  have hP1 : 0 < P 1 := by
    dsimp only [P]
    rw [invariantMapNum_def, invariantMapDen_def]
    have hfac :
        (1 ^ 2 + 4 * θc * θ₁ * 1 + 2 * θc ^ 2 * (θ₁ ^ 2 + 1)) -
          1 * (θc ^ 2 * 1 ^ 2 + 2 * θc * θ₁ * (θc ^ 2 + 1) * 1 +
            θc ^ 4 + 2 * θc ^ 2 * θ₁ ^ 2 + 1) =
          θc * (1 - θc) * (θc + 1) * (θc + 2 * θ₁) := by ring
    rw [hfac]
    have h1m : 0 < 1 - θc := sub_pos.mpr hθc_lt1
    positivity
  have hu₂_gt1 : 1 < u₂ := by
    rw [hP_fac 1] at hP1
    have hpre : 0 < θc ^ 2 * (1 - u₁) ^ 2 :=
      mul_pos (sq_pos_of_pos hθc_pos) (sq_pos_of_pos (sub_pos.mpr hu₁_hi))
    have hneg : 1 - u₂ < 0 := by
      by_contra! hle
      have : -θc ^ 2 * (1 - u₁) ^ 2 * (1 - u₂) ≤ 0 := by nlinarith
      linarith
    linarith
  have hu₁_lt_u₂ : u₁ < u₂ := lt_trans hu₁_hi hu₂_gt1
  have hfix₂ : invariantMap θc θ₁ u₂ = u₂ := by
    have hden := (invariantMapDen_pos hθc_pos.le hθ₁.le (lt_trans hu₁_lo hu₁_lt_u₂).le).ne'
    have hPu₂ : P u₂ = 0 := by rw [hP_fac u₂]; ring
    rw [invariantMap_def, div_eq_iff hden]
    exact sub_eq_zero.mp hPu₂
  refine ⟨θc, θ₁, u₁, u₂, hθc_pos, hθ₁, hu₁_lo, hu₁_lt_u₂, hfix₁, hfix₂, ?_⟩
  intro u hu hfixu
  have hden_pos : 0 < invariantMapDen θc θ₁ u := invariantMapDen_pos hθc_pos.le hθ₁.le hu
  have hPu : P u = 0 := by
    dsimp only [P]
    rw [invariantMap_def, div_eq_iff hden_pos.ne'] at hfixu
    exact sub_eq_zero.mpr hfixu
  rw [hP_fac u] at hPu
  have hdisj : u = u₁ ∨ u = u₂ := by
    have hmul : (u - u₁) ^ 2 * (u - u₂) = 0 := by
      by_contra hne
      have hne0 : -θc ^ 2 * (u - u₁) ^ 2 * (u - u₂) ≠ 0 := by
        rw [mul_assoc]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hθc_pos.ne')) hne
      exact hne0 hPu
    rcases mul_eq_zero.mp hmul with hsq | hlin
    · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · exact Or.inr (sub_eq_zero.mp hlin)
  rcases hdisj with rfl | rfl
  · exact hderiv₁_eq.le
  · rw [deriv_invariantMap_eq hθc_pos.le hθ₁.le (lt_trans hu₁_lo hu₁_lt_u₂).le]
    have hden2 : 0 < invariantMapDen θc θ₁ u₂ :=
      invariantMapDen_pos hθc_pos.le hθ₁.le (lt_trans hu₁_lo hu₁_lt_u₂).le
    rw [div_le_one (sq_pos_of_pos hden2)]
    have hPu₂_num : invariantMapNum θc θ₁ u₂ = u₂ * invariantMapDen θc θ₁ u₂ := by
      rw [invariantMap_def, div_eq_iff hden2.ne'] at hfix₂
      exact hfix₂
    have hP_deriv : HasDerivAt P (Pd u₂) u₂ := by
      have hnum : HasDerivAt (invariantMapNum θc θ₁) (2 * u₂ + 4 * θc * θ₁) u₂ := by
        have h1 := ((hasDerivAt_pow 2 u₂).add
          ((hasDerivAt_id u₂).const_mul (4 * θc * θ₁))).add_const (2 * θc ^ 2 * (θ₁ ^ 2 + 1))
        convert h1 using 1
        · ext x; simp [invariantMapNum_def]
        · ring
      have hden : HasDerivAt (invariantMapDen θc θ₁)
          (2 * θc ^ 2 * u₂ + 2 * θc * θ₁ * (θc ^ 2 + 1)) u₂ := by
        have h1 := (((((hasDerivAt_pow 2 u₂).const_mul (θc ^ 2)).add
          ((hasDerivAt_id u₂).const_mul
            (2 * θc * θ₁ * (θc ^ 2 + 1)))).add_const (θc ^ 4)).add_const
          (2 * θc ^ 2 * θ₁ ^ 2)).add_const 1
        convert h1 using 1
        · ext x; simp [invariantMapDen_def]
        · ring
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u₂ := hasDerivAt_id u₂
      have hm := hid.mul hden
      convert hnum.sub hm using 1
      dsimp only [Pd]; ring
    have hfac_deriv :
        HasDerivAt (fun x ↦ -θc ^ 2 * (x - u₁) ^ 2 * (x - u₂))
          (-θc ^ 2 * (u₂ - u₁) ^ 2) u₂ := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u₂ := hasDerivAt_id u₂
      have hsq : HasDerivAt (fun x ↦ -θc ^ 2 * (x - u₁) ^ 2)
          (-θc ^ 2 * (2 * (u₂ - u₁) * 1)) u₂ := by
        convert ((hid.sub_const u₁).pow 2).const_mul (-θc ^ 2) using 1
        norm_num
      have hlin : HasDerivAt (fun x ↦ x - u₂) 1 u₂ := hid.sub_const u₂
      have hm := hsq.mul hlin
      convert hm using 1
      ring
    have hP_eq : P = fun x ↦ -θc ^ 2 * (x - u₁) ^ 2 * (x - u₂) := funext hP_fac
    rw [hP_eq] at hP_deriv
    have hPd_eq : Pd u₂ = -θc ^ 2 * (u₂ - u₁) ^ 2 := hP_deriv.unique hfac_deriv
    have hPd_neg : Pd u₂ < 0 := by
      rw [hPd_eq]
      have : 0 < θc ^ 2 * (u₂ - u₁) ^ 2 :=
        mul_pos (sq_pos_of_pos hθc_pos) (sq_pos_of_pos (sub_pos.mpr hu₁_lt_u₂))
      linarith
    have hrel :
        (2 * u₂ + 4 * θc * θ₁) * invariantMapDen θc θ₁ u₂ -
          invariantMapNum θc θ₁ u₂ * (2 * θc ^ 2 * u₂ + 2 * θc * θ₁ * (θc ^ 2 + 1)) -
          (invariantMapDen θc θ₁ u₂) ^ 2 =
          invariantMapDen θc θ₁ u₂ * Pd u₂ := by
      rw [hPu₂_num]
      dsimp only [Pd]
      ring
    have hneg_prod : invariantMapDen θc θ₁ u₂ * Pd u₂ < 0 := mul_neg_of_pos_of_neg hden2 hPd_neg
    linarith

end

end ParameterWitnesses

end Papers.arxiv_2307_02235
