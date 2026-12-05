module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Distances on the Real Line

Core definitions, geometric domains, directional and partial derivative operators, and
hypotheses for the necessary and sufficient conditions on distances on `ℝ` studied in
`arXiv:2305.13251v1`.

## Main declarations

- `IsDistance`, `IsDistance.toMetricSpace`, `isDistance_iff_exists_metricSpace`:
  distance functions on `ℝ × ℝ` and their exact equivalence with `MetricSpace ℝ`.
- `IsTranslationInvariant`, `evenExt`: translation invariance and even extension from `ℝ≥0`.
- `diagSet`, `upperHalfPlane`, `lowerHalfPlane`: the diagonal `Δ` and closed half-planes `X`, `Y`.
- `HasRightDirDerivAt`, `rightDirDeriv`, `partial1Pos`, `partial2Pos`, `partial1Neg`,
  `partial2Neg`: one-sided directional derivatives from the right.
- `partial1`, `partial2`, `crossPartial12`, `crossPartial21`: coordinate and cross partial
  derivatives, together with Clairaut symmetry for `C²` functions.
- `PosDefOffDiag`, `IsSymmetricDist`, `CrossPartialNonnegOn`, `MonotoneAwayFromDiag`,
  `HasAsymptoticDiffBound`, `GradTendstoZeroAtInf`, `HasEqualInfLimits`,
  `HasEqualInfLimitsFirst`: hypotheses H1, H2, H3/H3', H4A, H4B, H4C, H4D, and H4D'.
- `horizIntegral`, `vertIntegral`: the path integrals `G_{y,H}^z` and `G_{x,V}^y`.

## Source correspondence

- `DR.tex` lines 366–380 (Definition of distance, translation invariance, subadditivity).
- `DR.tex` lines 1296–1302 (`Δ`, `X`, `Y`, right directional derivatives, differentiability on `X`).
- `DR.tex` lines 1521–1696 (`G_{y,H}^z`, `G_{x,V}^y`, hypotheses H1–H4D').

## Formalization Notes

In `DR.tex` line 370, the triangle inequality is printed with a reversed inequality sign
(`d(x,y) + d(y,z) ≤ d(x,z)`), while all proofs and theorems in the paper use the standard
triangle inequality `d(x,z) ≤ d(x,y) + d(y,z)`. `IsDistance` uses the standard inequality.
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology
open scoped NNReal

/-! ### Distances on `ℝ` and `MetricSpace ℝ` bridge -/

/-- A function `d : ℝ × ℝ → ℝ` is a distance (metric) on `ℝ` if it is non-negative, vanishes
precisely on the diagonal, is symmetric, and satisfies the triangle inequality. -/
def IsDistance (d : ℝ × ℝ → ℝ) : Prop :=
  (∀ x y, 0 ≤ d (x, y)) ∧
  (∀ x y, d (x, y) = 0 ↔ x = y) ∧
  (∀ x y, d (x, y) = d (y, x)) ∧
  (∀ x y z, d (x, z) ≤ d (x, y) + d (y, z))

/-- Unfolding lemma for `IsDistance`. -/
theorem isDistance_iff (d : ℝ × ℝ → ℝ) :
    IsDistance d ↔
      (∀ x y, 0 ≤ d (x, y)) ∧
      (∀ x y, d (x, y) = 0 ↔ x = y) ∧
      (∀ x y, d (x, y) = d (y, x)) ∧
      (∀ x y z, d (x, z) ≤ d (x, y) + d (y, z)) := Iff.rfl

/-- Constructor for `IsDistance` omitting the redundant non-negativity axiom, which follows
from symmetry, vanishing on the diagonal, and the triangle inequality. -/
theorem isDistance_of_axioms {d : ℝ × ℝ → ℝ}
    (hself : ∀ x, d (x, x) = 0)
    (heq : ∀ x y, d (x, y) = 0 → x = y)
    (hsymm : ∀ x y, d (x, y) = d (y, x))
    (htri : ∀ x y z, d (x, z) ≤ d (x, y) + d (y, z)) :
    IsDistance d := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ⟨heq x y, fun h ↦ h ▸ hself x⟩, hsymm, htri⟩
  have h1 := htri x y x
  rw [hself x, hsymm y x] at h1
  linarith

namespace IsDistance

variable {d : ℝ × ℝ → ℝ}

/-- Distances are non-negative. -/
theorem nonneg (hd : IsDistance d) (x y : ℝ) : 0 ≤ d (x, y) := hd.1 x y

/-- Distance vanishes on the diagonal. -/
theorem self (hd : IsDistance d) (x : ℝ) : d (x, x) = 0 := (hd.2.1 x x).2 rfl

/-- Distance vanishes if and only if the two points coincide. -/
theorem eq_zero_iff (hd : IsDistance d) (x y : ℝ) : d (x, y) = 0 ↔ x = y := hd.2.1 x y

/-- Distance is strictly positive off the diagonal. -/
theorem pos_of_ne (hd : IsDistance d) {x y : ℝ} (h : x ≠ y) : 0 < d (x, y) :=
  lt_of_le_of_ne (hd.nonneg x y) (fun h0 ↦ h ((hd.eq_zero_iff x y).1 h0.symm))

/-- Distances are symmetric. -/
theorem symm (hd : IsDistance d) (x y : ℝ) : d (x, y) = d (y, x) := hd.2.2.1 x y

/-- Distances satisfy the triangle inequality. -/
theorem triangle (hd : IsDistance d) (x y z : ℝ) : d (x, z) ≤ d (x, y) + d (y, z) :=
  hd.2.2.2 x y z

/-- Reverse triangle inequality in the second argument: `|d(x, z) - d(x, y)| ≤ d(y, z)`. -/
theorem abs_sub_le (hd : IsDistance d) (x y z : ℝ) : |d (x, z) - d (x, y)| ≤ d (y, z) := by
  rw [abs_le]
  have h1 := hd.triangle x y z
  have h2 := hd.triangle x z y
  rw [hd.symm z y] at h2
  constructor <;> linarith

/-- Every `IsDistance d` induces a canonical Mathlib `MetricSpace ℝ` structure (not registered
as a global instance so as not to conflict with the standard Euclidean metric on `ℝ`). -/
@[instance_reducible]
noncomputable def toMetricSpace (hd : IsDistance d) : MetricSpace ℝ :=
  { dist := fun x y ↦ d (x, y)
    dist_self := hd.self
    dist_comm := hd.symm
    dist_triangle := hd.triangle
    eq_of_dist_eq_zero := fun h ↦ (hd.eq_zero_iff _ _).1 h }

/-- The distance function of `hd.toMetricSpace` agrees with `d`. -/
@[simp]
theorem dist_toMetricSpace (hd : IsDistance d) (x y : ℝ) :
    @dist ℝ hd.toMetricSpace.toDist x y = d (x, y) := by rfl

end IsDistance

/-- `IsDistance d` holds if and only if `d` is the distance function of a `MetricSpace ℝ`. -/
theorem isDistance_iff_exists_metricSpace (d : ℝ × ℝ → ℝ) :
    IsDistance d ↔ ∃ m : MetricSpace ℝ, ∀ x y, @dist ℝ m.toDist x y = d (x, y) := by
  constructor
  · intro hd
    exact ⟨hd.toMetricSpace, fun _ _ ↦ by rfl⟩
  · rintro ⟨m, hm⟩
    refine isDistance_of_axioms (fun x ↦ ?_) (fun x y h ↦ ?_) (fun x y ↦ ?_) (fun x y z ↦ ?_)
    · rw [← hm x x]; exact m.dist_self x
    · rw [← hm x y] at h; exact m.eq_of_dist_eq_zero h
    · rw [← hm x y, ← hm y x]; exact m.dist_comm x y
    · rw [← hm x z, ← hm x y, ← hm y z]; exact m.dist_triangle x y z

/-! ### Translation invariance and even extension -/

/-- A function `d : ℝ × ℝ → ℝ` is translation invariant if `d(x + z, y + z) = d(x, y)` for all
`x, y, z : ℝ`. -/
def IsTranslationInvariant (d : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, d (x + z, y + z) = d (x, y)

/-- Unfolding lemma for `IsTranslationInvariant`. -/
@[simp]
theorem isTranslationInvariant_iff (d : ℝ × ℝ → ℝ) :
    IsTranslationInvariant d ↔ ∀ x y z : ℝ, d (x + z, y + z) = d (x, y) := Iff.rfl

/-- Even extension of a function `g : ℝ≥0 → ℝ` to all of `ℝ`, defined by `x ↦ g ‖x‖₊`. -/
noncomputable def evenExt (g : ℝ≥0 → ℝ) (x : ℝ) : ℝ := g ‖x‖₊

/-- Evaluation formula for `evenExt`. -/
theorem evenExt_def (g : ℝ≥0 → ℝ) : evenExt g = fun x ↦ g ‖x‖₊ := by rfl

@[simp]
theorem evenExt_apply (g : ℝ≥0 → ℝ) (x : ℝ) : evenExt g x = g ‖x‖₊ := by rfl

theorem evenExt_neg (g : ℝ≥0 → ℝ) (x : ℝ) : evenExt g (-x) = evenExt g x := by
  simp [evenExt]

theorem evenExt_coe (g : ℝ≥0 → ℝ) (x : ℝ≥0) : evenExt g (x : ℝ) = g x := by
  simp [evenExt]

theorem evenExt_zero (g : ℝ≥0 → ℝ) : evenExt g 0 = g 0 := by
  simp [evenExt]

/-! ### Planar domains `Δ`, `X`, `Y` -/

/-- The diagonal `Δ = {(x, x) ∈ ℝ² | x ∈ ℝ}`. -/
def diagSet : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}

/-- The closed upper half-plane `X = {(x, y) ∈ ℝ² | x ≤ y}`. -/
def upperHalfPlane : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}

/-- The closed lower half-plane `Y = {(x, y) ∈ ℝ² | y ≤ x}`. -/
def lowerHalfPlane : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}

@[simp]
theorem mem_diagSet {p : ℝ × ℝ} : p ∈ diagSet ↔ p.1 = p.2 := Iff.rfl

theorem mem_compl_diagSet {p : ℝ × ℝ} : p ∈ diagSetᶜ ↔ p.1 ≠ p.2 := Iff.rfl

@[simp]
theorem mem_upperHalfPlane {p : ℝ × ℝ} : p ∈ upperHalfPlane ↔ p.1 ≤ p.2 := Iff.rfl

@[simp]
theorem mem_lowerHalfPlane {p : ℝ × ℝ} : p ∈ lowerHalfPlane ↔ p.2 ≤ p.1 := Iff.rfl

theorem swap_mem_upperHalfPlane_iff {p : ℝ × ℝ} :
    Prod.swap p ∈ upperHalfPlane ↔ p ∈ lowerHalfPlane := Iff.rfl

theorem swap_mem_lowerHalfPlane_iff {p : ℝ × ℝ} :
    Prod.swap p ∈ lowerHalfPlane ↔ p ∈ upperHalfPlane := Iff.rfl

/-- The diagonal `Δ` is closed in `ℝ × ℝ`. -/
theorem isClosed_diagSet : IsClosed diagSet :=
  isClosed_eq continuous_fst continuous_snd

/-- The off-diagonal set `ℝ² \ Δ` is open in `ℝ × ℝ`. -/
theorem isOpen_compl_diagSet : IsOpen diagSetᶜ :=
  isClosed_diagSet.isOpen_compl

/-- The closed upper half-plane `X` is convex. -/
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := by
  intro p hp q hq a b ha hb _
  change a * p.1 + b * q.1 ≤ a * p.2 + b * q.2
  have h1 : a * p.1 ≤ a * p.2 := mul_le_mul_of_nonneg_left hp ha
  have h2 : b * q.1 ≤ b * q.2 := mul_le_mul_of_nonneg_left hq hb
  linarith

/-- The closed lower half-plane `Y` is convex. -/
theorem convex_lowerHalfPlane : Convex ℝ lowerHalfPlane := by
  intro p hp q hq a b ha hb _
  change a * p.2 + b * q.2 ≤ a * p.1 + b * q.1
  have h1 : a * p.2 ≤ a * p.1 := mul_le_mul_of_nonneg_left hp ha
  have h2 : b * q.2 ≤ b * q.1 := mul_le_mul_of_nonneg_left hq hb
  linarith

/-- Every point of the open upper half-plane `{p | p.1 < p.2}` lies in `interior X`. -/
theorem mem_interior_upperHalfPlane_of_lt {p : ℝ × ℝ} (h : p.1 < p.2) :
    p ∈ interior upperHalfPlane :=
  mem_interior.2 ⟨{q : ℝ × ℝ | q.1 < q.2}, fun _ hq ↦ mem_upperHalfPlane.2 (le_of_lt hq),
    isOpen_lt continuous_fst continuous_snd, h⟩

/-- Every point of the open lower half-plane `{p | p.2 < p.1}` lies in `interior Y`. -/
theorem mem_interior_lowerHalfPlane_of_gt {p : ℝ × ℝ} (h : p.2 < p.1) :
    p ∈ interior lowerHalfPlane :=
  mem_interior.2 ⟨{q : ℝ × ℝ | q.2 < q.1}, fun _ hq ↦ mem_lowerHalfPlane.2 (le_of_lt hq),
    isOpen_lt continuous_snd continuous_fst, h⟩

/-- The interior of `X` contains `(0, 1)`, hence is nonempty. -/
theorem interior_upperHalfPlane_nonempty : (interior upperHalfPlane).Nonempty :=
  ⟨(0, 1), mem_interior_upperHalfPlane_of_lt (by norm_num)⟩

/-- The interior of `Y` contains `(1, 0)`, hence is nonempty. -/
theorem interior_lowerHalfPlane_nonempty : (interior lowerHalfPlane).Nonempty :=
  ⟨(1, 0), mem_interior_lowerHalfPlane_of_gt (by norm_num)⟩

/-- `X` has the unique-differentiability property at every point. -/
theorem uniqueDiffOn_upperHalfPlane : UniqueDiffOn ℝ upperHalfPlane :=
  uniqueDiffOn_convex convex_upperHalfPlane interior_upperHalfPlane_nonempty

/-- `Y` has the unique-differentiability property at every point. -/
theorem uniqueDiffOn_lowerHalfPlane : UniqueDiffOn ℝ lowerHalfPlane :=
  uniqueDiffOn_convex convex_lowerHalfPlane interior_lowerHalfPlane_nonempty

/-! ### Directional derivatives from the right -/

/-- `HasRightDirDerivAt d p v L` means that the right directional derivative
`lim_{h → 0⁺} (d(p + h • v) - d(p)) / h` exists and equals `L`. -/
def HasRightDirDerivAt (d : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) (L : ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ (d (p + h • v) - d p) / h) (𝓝[>] 0) (𝓝 L)

/-- Unfolding lemma for `HasRightDirDerivAt`. -/
theorem hasRightDirDerivAt_iff (d : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) (L : ℝ) :
    HasRightDirDerivAt d p v L ↔
      Tendsto (fun h : ℝ ↦ (d (p + h • v) - d p) / h) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- `HasRightDirDerivAt` is equivalent to `HasDerivWithinAt` of `h ↦ d(p + h • v)` on `(0, ∞)`
at `0`. -/
theorem hasRightDirDerivAt_iff_hasDerivWithinAt (d : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) (L : ℝ) :
    HasRightDirDerivAt d p v L ↔
      HasDerivWithinAt (fun h : ℝ ↦ d (p + h • v)) L (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, hasRightDirDerivAt_iff]
  have hnhds : (𝓝[Ioi (0 : ℝ) \ {0}] 0) = 𝓝[>] 0 := by
    simp [Set.sdiff_singleton_eq_self (mem_Ioi.not.2 (lt_irrefl (0 : ℝ)))]
  rw [hnhds]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [slope, vsub_eq_sub, div_eq_inv_mul]

/-- Value of the right directional derivative `∂_v⁺ d(p)`. -/
noncomputable def rightDirDeriv (d : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) : ℝ :=
  derivWithin (fun h : ℝ ↦ d (p + h • v)) (Ioi 0) 0

/-- Evaluation formula for `rightDirDeriv`. -/
theorem rightDirDeriv_def (d : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    rightDirDeriv d p v = derivWithin (fun h : ℝ ↦ d (p + h • v)) (Ioi 0) 0 := by rfl

/-- If `HasRightDirDerivAt d p v L`, then `rightDirDeriv d p v = L`. -/
theorem HasRightDirDerivAt.rightDirDeriv_eq {d : ℝ × ℝ → ℝ} {p v : ℝ × ℝ} {L : ℝ}
    (h : HasRightDirDerivAt d p v L) : rightDirDeriv d p v = L :=
  ((hasRightDirDerivAt_iff_hasDerivWithinAt d p v L).1 h).derivWithin
    (uniqueDiffWithinAt_Ioi (0 : ℝ))

/-- Uniqueness of right directional derivatives. -/
theorem HasRightDirDerivAt.unique {d : ℝ × ℝ → ℝ} {p v : ℝ × ℝ} {L₁ L₂ : ℝ}
    (h₁ : HasRightDirDerivAt d p v L₁) (h₂ : HasRightDirDerivAt d p v L₂) : L₁ = L₂ :=
  h₁.rightDirDeriv_eq.symm.trans h₂.rightDirDeriv_eq

/-- If `d` has Fréchet derivative `L` within a set `s` at `p` and `p + h • v ∈ s` for small
`h > 0`, then `HasRightDirDerivAt d p v (L v)`. -/
theorem hasRightDirDerivAt_of_hasFDerivWithinAt {d : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    {p v : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hd : HasFDerivWithinAt d L s p)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, p + h • v ∈ s) :
    HasRightDirDerivAt d p v (L v) := by
  rw [hasRightDirDerivAt_iff_hasDerivWithinAt]
  have hline : HasDerivWithinAt (fun h : ℝ ↦ p + h • v) v (Ioi 0) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ p + h • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add p
    exact h1.hasDerivWithinAt
  have hmap : MapsTo (fun h : ℝ ↦ p + h • v) (Ioi 0 ∩ {h | p + h • v ∈ s}) s :=
    fun _ hx ↦ hx.2
  have hline' : HasDerivWithinAt (fun h : ℝ ↦ p + h • v) v
      (Ioi 0 ∩ {h | p + h • v ∈ s}) 0 :=
    hline.mono inter_subset_left
  have hd0 : HasFDerivWithinAt d L s (p + (0 : ℝ) • v) := by simpa using hd
  have hcomp : HasDerivWithinAt (d ∘ fun h : ℝ ↦ p + h • v) (L v)
      (Ioi 0 ∩ {h | p + h • v ∈ s}) 0 :=
    hd0.comp_hasDerivWithinAt 0 hline' hmap
  exact hcomp.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hs)

/-- If `d` has Fréchet derivative `L` at `p`, then `HasRightDirDerivAt d p v (L v)` for every
direction `v`. -/
theorem hasRightDirDerivAt_of_hasFDerivAt {d : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} (hd : HasFDerivAt d L p) :
    HasRightDirDerivAt d p v (L v) :=
  hasRightDirDerivAt_of_hasFDerivWithinAt hd.hasFDerivWithinAt
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _)

/-- Positive first coordinate directional derivative `∂₁⁺ d(p)`. -/
noncomputable def partial1Pos (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  rightDirDeriv d p (1, 0)

/-- Positive second coordinate directional derivative `∂₂⁺ d(p)`. -/
noncomputable def partial2Pos (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  rightDirDeriv d p (0, 1)

/-- Negative first coordinate directional derivative `∂₁⁻ d(p)`, in direction `(-1, 0)`. -/
noncomputable def partial1Neg (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  rightDirDeriv d p (-1, 0)

/-- Negative second coordinate directional derivative `∂₂⁻ d(p)`, in direction `(0, -1)`. -/
noncomputable def partial2Neg (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  rightDirDeriv d p (0, -1)

@[simp]
theorem partial1Pos_apply (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partial1Pos d p = rightDirDeriv d p (1, 0) := by rfl

@[simp]
theorem partial2Pos_apply (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partial2Pos d p = rightDirDeriv d p (0, 1) := by rfl

@[simp]
theorem partial1Neg_apply (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partial1Neg d p = rightDirDeriv d p (-1, 0) := by rfl

@[simp]
theorem partial2Neg_apply (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partial2Neg d p = rightDirDeriv d p (0, -1) := by rfl

/-! ### Classical partial and cross partial derivatives -/

/-- First partial derivative `∂₁ d(x, y)`. -/
noncomputable def partial1 (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ d (s, p.2)) p.1

/-- Second partial derivative `∂₂ d(x, y)`. -/
noncomputable def partial2 (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ d (p.1, t)) p.2

/-- Cross partial derivative `∂₁₂ d(x, y) = ∂₂ (∂₁ d)(x, y)`. -/
noncomputable def crossPartial12 (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partial2 (partial1 d) p

/-- Swapped cross partial derivative `∂₂₁ d(x, y) = ∂₁ (∂₂ d)(x, y)`. -/
noncomputable def crossPartial21 (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partial1 (partial2 d) p

theorem partial1_def (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partial1 d p = deriv (fun s ↦ d (s, p.2)) p.1 := by rfl

theorem partial2_def (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partial2 d p = deriv (fun t ↦ d (p.1, t)) p.2 := by rfl

theorem crossPartial12_def (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    crossPartial12 d p = partial2 (partial1 d) p := by rfl

theorem crossPartial21_def (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    crossPartial21 d p = partial1 (partial2 d) p := by rfl

/-- If `d` is differentiable at `p`, then `partial1 d p = fderiv ℝ d p (1, 0)`. -/
theorem partial1_eq_fderiv {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ d p) :
    partial1 d p = fderiv ℝ d p (1, 0) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hcomp : HasDerivAt (fun s : ℝ ↦ d (s, p.2)) (fderiv ℝ d p (1, 0)) p.1 :=
    hd.hasFDerivAt.comp_hasDerivAt p.1 hline
  exact hcomp.deriv

/-- If `d` is differentiable at `p`, then `partial2 d p = fderiv ℝ d p (0, 1)`. -/
theorem partial2_eq_fderiv {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ d p) :
    partial2 d p = fderiv ℝ d p (0, 1) := by
  have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hcomp : HasDerivAt (fun t : ℝ ↦ d (p.1, t)) (fderiv ℝ d p (0, 1)) p.2 :=
    hd.hasFDerivAt.comp_hasDerivAt p.2 hline
  exact hcomp.deriv

/-- If `d` is `C²` at `p`, then `partial1 d` is `C¹` at `p` and agrees locally with
`q ↦ fderiv ℝ d q (1, 0)`. -/
theorem contDiffAt_one_partial1 {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : ContDiffAt ℝ 2 d p) :
    ContDiffAt ℝ 1 (partial1 d) p := by
  have hfd : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ d q (1, 0)) p :=
    (hd.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hd.eventually (by decide)] with q hq
  exact partial1_eq_fderiv (hq.differentiableAt (by norm_num))

/-- If `d` is `C²` at `p`, then `partial2 d` is `C¹` at `p` and agrees locally with
`q ↦ fderiv ℝ d q (0, 1)`. -/
theorem contDiffAt_one_partial2 {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : ContDiffAt ℝ 2 d p) :
    ContDiffAt ℝ 1 (partial2 d) p := by
  have hfd : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ d q (0, 1)) p :=
    (hd.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hd.eventually (by decide)] with q hq
  exact partial2_eq_fderiv (hq.differentiableAt (by norm_num))

/-- If `d` is `C²` at `p`, then `crossPartial12 d p = fderiv ℝ (fderiv ℝ d) p (0, 1) (1, 0)`. -/
theorem crossPartial12_eq_fderiv_fderiv {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : ContDiffAt ℝ 2 d p) :
    crossPartial12 d p = fderiv ℝ (fderiv ℝ d) p (0, 1) (1, 0) := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ d) p := hd.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ d) p := hfd.differentiableAt (by norm_num)
  have heq : partial1 d =ᶠ[𝓝 p] fun q ↦ fderiv ℝ d q (1, 0) := by
    filter_upwards [hd.eventually (by decide)] with q hq
    exact partial1_eq_fderiv (hq.differentiableAt (by norm_num))
  have hcomp : HasFDerivAt (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ d q))
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ d) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p hdiff.hasFDerivAt
  have hp1 : HasFDerivAt (partial1 d)
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ d) p)) p :=
    hcomp.congr_of_eventuallyEq heq
  rw [crossPartial12_def, partial2_eq_fderiv hp1.differentiableAt, hp1.fderiv]
  rfl

/-- If `d` is `C²` at `p`, then `crossPartial21 d p = fderiv ℝ (fderiv ℝ d) p (1, 0) (0, 1)`. -/
theorem crossPartial21_eq_fderiv_fderiv {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : ContDiffAt ℝ 2 d p) :
    crossPartial21 d p = fderiv ℝ (fderiv ℝ d) p (1, 0) (0, 1) := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ d) p := hd.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ d) p := hfd.differentiableAt (by norm_num)
  have heq : partial2 d =ᶠ[𝓝 p] fun q ↦ fderiv ℝ d q (0, 1) := by
    filter_upwards [hd.eventually (by decide)] with q hq
    exact partial2_eq_fderiv (hq.differentiableAt (by norm_num))
  have hcomp : HasFDerivAt (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (0, 1)) (fderiv ℝ d q))
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ d) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp p hdiff.hasFDerivAt
  have hp2 : HasFDerivAt (partial2 d)
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ d) p)) p :=
    hcomp.congr_of_eventuallyEq heq
  rw [crossPartial21_def, partial1_eq_fderiv hp2.differentiableAt, hp2.fderiv]
  rfl

/-- Clairaut/Schwarz symmetry of cross partial derivatives for `C²` functions on `ℝ × ℝ`. -/
theorem crossPartial12_eq_crossPartial21 {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : ContDiffAt ℝ 2 d p) :
    crossPartial12 d p = crossPartial21 d p := by
  rw [crossPartial12_eq_fderiv_fderiv hd, crossPartial21_eq_fderiv_fderiv hd]
  have hsymm : IsSymmSndFDerivAt ℝ d p := hd.isSymmSndFDerivAt (by simp)
  exact hsymm.eq (0, 1) (1, 0)

/-- Continuity of `crossPartial12 d` at any point where `d` is `C²`. -/
theorem continuousAt_crossPartial12 {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : ContDiffAt ℝ 2 d p) :
    ContinuousAt (crossPartial12 d) p := by
  have h2 : ContDiffAt ℝ 0 (fun q ↦ fderiv ℝ (fderiv ℝ d) q (0, 1) (1, 0)) p := by
    have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ d) p := hd.fderiv_right (by norm_num)
    have hfd2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ d)) p := hfd1.fderiv_right (by norm_num)
    exact (hfd2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine h2.continuousAt.congr ?_
  filter_upwards [hd.eventually (by decide)] with q hq
  exact (crossPartial12_eq_fderiv_fderiv hq).symm

/-! ### Hypotheses H1–H4D' and path integrals `G_{y,H}^z`, `G_{x,V}^y` -/

/-- Hypothesis H1: `d(x, y) > 0` for `x ≠ y` and `d(x, x) = 0` for all `x`. -/
def PosDefOffDiag (d : ℝ × ℝ → ℝ) : Prop :=
  (∀ x y, x ≠ y → 0 < d (x, y)) ∧ (∀ x, d (x, x) = 0)

@[simp]
theorem posDefOffDiag_iff (d : ℝ × ℝ → ℝ) :
    PosDefOffDiag d ↔ (∀ x y, x ≠ y → 0 < d (x, y)) ∧ (∀ x, d (x, x) = 0) := Iff.rfl

/-- Hypothesis H2: `d(x, y) = d(y, x)` for all `x, y : ℝ`. -/
def IsSymmetricDist (d : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, d (x, y) = d (y, x)

@[simp]
theorem isSymmetricDist_iff (d : ℝ × ℝ → ℝ) :
    IsSymmetricDist d ↔ ∀ x y : ℝ, d (x, y) = d (y, x) := Iff.rfl

/-- Hypothesis H3 / H3': `∂₁₂ d(p) ≥ 0` on a set `S ⊆ ℝ²`. -/
def CrossPartialNonnegOn (d : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, 0 ≤ crossPartial12 d p

@[simp]
theorem crossPartialNonnegOn_iff (d : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    CrossPartialNonnegOn d S ↔ ∀ p ∈ S, 0 ≤ crossPartial12 d p := Iff.rfl

/-- Hypothesis H4A: for every `a : ℝ`, `d(·, a)` is non-increasing on `(-∞, a)` and
non-decreasing on `(a, ∞)`. -/
def MonotoneAwayFromDiag (d : ℝ × ℝ → ℝ) : Prop :=
  ∀ a : ℝ, AntitoneOn (fun x ↦ d (x, a)) (Iio a) ∧ MonotoneOn (fun x ↦ d (x, a)) (Ioi a)

@[simp]
theorem monotoneAwayFromDiag_iff (d : ℝ × ℝ → ℝ) :
    MonotoneAwayFromDiag d ↔
      ∀ a : ℝ, AntitoneOn (fun x ↦ d (x, a)) (Iio a) ∧ MonotoneOn (fun x ↦ d (x, a)) (Ioi a) :=
  Iff.rfl

/-- Hypothesis H4B: for all `a < b`, both finite limits
`lim_{λ → +∞} (d(b, λ) - d(a, λ))` and `lim_{λ → -∞} (d(b, λ) - d(a, λ))` exist and satisfy
`lim_{λ → +∞} ≤ lim_{λ → -∞}`. -/
def HasAsymptoticDiffBound (d : ℝ × ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b →
    ∃ Lpos Lneg : ℝ,
      Tendsto (fun lam : ℝ ↦ d (b, lam) - d (a, lam)) atTop (𝓝 Lpos) ∧
      Tendsto (fun lam : ℝ ↦ d (b, lam) - d (a, lam)) atBot (𝓝 Lneg) ∧
      Lpos ≤ Lneg

@[simp]
theorem hasAsymptoticDiffBound_iff (d : ℝ × ℝ → ℝ) :
    HasAsymptoticDiffBound d ↔
      ∀ a b : ℝ, a < b →
        ∃ Lpos Lneg : ℝ,
          Tendsto (fun lam : ℝ ↦ d (b, lam) - d (a, lam)) atTop (𝓝 Lpos) ∧
          Tendsto (fun lam : ℝ ↦ d (b, lam) - d (a, lam)) atBot (𝓝 Lneg) ∧
          Lpos ≤ Lneg := Iff.rfl

/-- Hypothesis H4C: the gradient `∇ d(x, y)` tends to `0` as `(x, y) → ∞` outside the diagonal. -/
def GradTendstoZeroAtInf (d : ℝ × ℝ → ℝ) : Prop :=
  Tendsto (fderiv ℝ d) (cocompact (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ) (𝓝 0)

@[simp]
theorem gradTendstoZeroAtInf_iff (d : ℝ × ℝ → ℝ) :
    GradTendstoZeroAtInf d ↔
      Tendsto (fderiv ℝ d) (cocompact (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ) (𝓝 0) := Iff.rfl

/-- Hypothesis H4D: for every `c : ℝ`, `lim_{λ → -∞} d(c, λ) = lim_{λ → +∞} d(c, λ) ∈ ℝ`. -/
def HasEqualInfLimits (d : ℝ × ℝ → ℝ) : Prop :=
  ∀ c : ℝ, ∃ L : ℝ,
    Tendsto (fun lam : ℝ ↦ d (c, lam)) atBot (𝓝 L) ∧
    Tendsto (fun lam : ℝ ↦ d (c, lam)) atTop (𝓝 L)

@[simp]
theorem hasEqualInfLimits_iff (d : ℝ × ℝ → ℝ) :
    HasEqualInfLimits d ↔
      ∀ c : ℝ, ∃ L : ℝ,
        Tendsto (fun lam : ℝ ↦ d (c, lam)) atBot (𝓝 L) ∧
        Tendsto (fun lam : ℝ ↦ d (c, lam)) atTop (𝓝 L) := Iff.rfl

/-- Hypothesis H4D': for every `c : ℝ`, `lim_{λ → -∞} d(λ, c) = lim_{λ → +∞} d(λ, c) ∈ ℝ`. -/
def HasEqualInfLimitsFirst (d : ℝ × ℝ → ℝ) : Prop :=
  ∀ c : ℝ, ∃ L : ℝ,
    Tendsto (fun lam : ℝ ↦ d (lam, c)) atBot (𝓝 L) ∧
    Tendsto (fun lam : ℝ ↦ d (lam, c)) atTop (𝓝 L)

@[simp]
theorem hasEqualInfLimitsFirst_iff (d : ℝ × ℝ → ℝ) :
    HasEqualInfLimitsFirst d ↔
      ∀ c : ℝ, ∃ L : ℝ,
        Tendsto (fun lam : ℝ ↦ d (lam, c)) atBot (𝓝 L) ∧
        Tendsto (fun lam : ℝ ↦ d (lam, c)) atTop (𝓝 L) := Iff.rfl

/-- Horizontal path integral `G_{y,H}^z(λ) = ∫_y^z ∂₁ d(s, λ) ds`. -/
noncomputable def horizIntegral (d : ℝ × ℝ → ℝ) (y z lam : ℝ) : ℝ :=
  ∫ s in y..z, partial1 d (s, lam)

/-- Vertical path integral `G_{x,V}^y(λ) = ∫_x^y ∂₂ d(λ, s) ds`. -/
noncomputable def vertIntegral (d : ℝ × ℝ → ℝ) (x y lam : ℝ) : ℝ :=
  ∫ s in x..y, partial2 d (lam, s)

theorem horizIntegral_def (d : ℝ × ℝ → ℝ) (y z lam : ℝ) :
    horizIntegral d y z lam = ∫ s in y..z, partial1 d (s, lam) := by rfl

theorem vertIntegral_def (d : ℝ × ℝ → ℝ) (x y lam : ℝ) :
    vertIntegral d x y lam = ∫ s in x..y, partial2 d (lam, s) := by rfl

end Papers.arxiv_2305_13251

end
