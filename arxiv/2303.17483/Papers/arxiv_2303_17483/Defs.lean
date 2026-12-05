/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed Problems for the Nonlinear Telegraph Equation on the First Quadrant: Definitions

This module sets up the domain, quadrant partial derivatives, mixed boundary operators, classical
solution predicate, and energy definitions for the nonlinear telegraph equation in the first
quadrant `Q = (0, ∞) × (0, ∞)` and its closure `Q̄ = [0, ∞) × [0, ∞)`:
$$
  (\partial_t^2 - a^2 \partial_x^2) u(t, x) - f(t, x, u(t, x)) = F(t, x), \qquad (t, x) \in Q,
$$
with initial data $u(0, x) = \varphi(x)$, $\partial_t u(0, x) = \psi(x)$ ($x \ge 0$) and boundary
condition $B[u](t, 0) = \mu(t)$ ($t \ge 0$) for $B \in \{I, \partial_x\}$.

## Main declarations

* `Papers.arxiv_2303_17483.openQuadrant`, `Papers.arxiv_2303_17483.closedQuadrant`: the open
  first quadrant `(0, ∞) × (0, ∞)` and its closure `[0, ∞) × [0, ∞)` with `UniqueDiffOn` and
  closure/interior lemmas.
* `Papers.arxiv_2303_17483.partialT`, `Papers.arxiv_2303_17483.partialX`,
  `Papers.arxiv_2303_17483.partialTT`, `Papers.arxiv_2303_17483.partialXX`: quadrant-based
  first and second partial derivatives via `derivWithin · (Set.Ici 0)`, together with Fréchet
  derivative bridges on `closedQuadrant` and interior identifications with `deriv` and
  `iteratedDeriv 2`.
* `Papers.arxiv_2303_17483.BoundaryOp`, `Papers.arxiv_2303_17483.BoundaryOp.apply`:
  Dirichlet (`I`) and Neumann (`∂_x`) boundary operators at `x = 0`.
* `Papers.arxiv_2303_17483.IsClassicalMixedSol`: classical `C²(Q̄)` solution predicate for the
  mixed problem.
* `Papers.arxiv_2303_17483.HasCompactSupportOnNonneg`,
  `Papers.arxiv_2303_17483.Condition1`, `Papers.arxiv_2303_17483.potentialPrimitive`,
  `Papers.arxiv_2303_17483.telegraphEnergy`,
  `Papers.arxiv_2303_17483.telegraphInitialEnergy`,
  `Papers.arxiv_2303_17483.paperInitialEnergy`: regularity/compact-support conditions,
  potential primitive `G`, and energy `E`.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21):
  * Section 2, Eqs. (1)–(3): `openQuadrant`, `closedQuadrant`, `BoundaryOp`,
    `IsClassicalMixedSol`.
  * Section 4, Condition 1 and definitions of `G` and `E`:
    `HasCompactSupportOnNonneg`, `Condition1`, `potentialPrimitive`, `telegraphEnergy`,
    `telegraphInitialEnergy`, `paperInitialEnergy` (where `telegraphInitialEnergy` evaluates
    `telegraphEnergy` at `t = 0`, whereas `paperInitialEnergy` records the transposed-coefficient
    display in Section 4; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2303_17483

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-! ### 1. First Quadrant and Closure Geometry -/

section Quadrant

/-- The open first quadrant `Q = (0, ∞) × (0, ∞)` in `ℝ × ℝ`. -/
def openQuadrant : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)

/-- The closed first quadrant `Q̄ = [0, ∞) × [0, ∞)` in `ℝ × ℝ`. -/
def closedQuadrant : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)

/-- Definitional unfolding of `openQuadrant`. -/
theorem openQuadrant_def : openQuadrant = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  unfold openQuadrant; rfl

/-- Definitional unfolding of `closedQuadrant`. -/
theorem closedQuadrant_def : closedQuadrant = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
  unfold closedQuadrant; rfl

@[simp, grind =]
theorem mem_openQuadrant {p : ℝ × ℝ} : p ∈ openQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := by
  unfold openQuadrant; rfl

@[simp, grind =]
theorem mem_closedQuadrant {p : ℝ × ℝ} : p ∈ closedQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  unfold closedQuadrant; rfl

theorem openQuadrant_subset_closedQuadrant : openQuadrant ⊆ closedQuadrant :=
  Set.prod_mono Set.Ioi_subset_Ici_self Set.Ioi_subset_Ici_self

theorem isOpen_openQuadrant : IsOpen openQuadrant :=
  isOpen_Ioi.prod isOpen_Ioi

theorem isClosed_closedQuadrant : IsClosed closedQuadrant :=
  isClosed_Ici.prod isClosed_Ici

theorem convex_closedQuadrant : Convex ℝ closedQuadrant :=
  (convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ))

theorem uniqueDiffOn_closedQuadrant : UniqueDiffOn ℝ closedQuadrant :=
  (uniqueDiffOn_Ici (0 : ℝ)).prod (uniqueDiffOn_Ici (0 : ℝ))

theorem interior_closedQuadrant : interior closedQuadrant = openQuadrant := by
  rw [closedQuadrant_def, openQuadrant_def, interior_prod_eq, interior_Ici]

theorem closure_openQuadrant : closure openQuadrant = closedQuadrant := by
  rw [openQuadrant_def, closedQuadrant_def, closure_prod_eq, closure_Ioi]

theorem zero_mem_closedQuadrant : ((0 : ℝ), (0 : ℝ)) ∈ closedQuadrant :=
  ⟨le_rfl, le_rfl⟩

theorem mem_closure_interior_closedQuadrant {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) :
    p ∈ closure (interior closedQuadrant) := by
  rw [interior_closedQuadrant, closure_openQuadrant]
  exact hp

end Quadrant

/-! ### 2. Quadrant Partial Derivatives and `ContDiffOn` Bridges -/

section Partials

/-- First partial derivative of `u : ℝ × ℝ → ℝ` with respect to `t` within `[0, ∞)` at `(t, x)`. -/
noncomputable def partialT (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun s ↦ u (s, p.2)) (Set.Ici (0 : ℝ)) p.1

/-- First partial derivative of `u : ℝ × ℝ → ℝ` with respect to `x` within `[0, ∞)` at `(t, x)`. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun y ↦ u (p.1, y)) (Set.Ici (0 : ℝ)) p.2

/-- Second partial derivative `∂_t^2 u` within `[0, ∞)` at `(t, x)`. -/
noncomputable def partialTT (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun s ↦ partialT u (s, p.2)) (Set.Ici (0 : ℝ)) p.1

/-- Second partial derivative `∂_x^2 u` within `[0, ∞)` at `(t, x)`. -/
noncomputable def partialXX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun y ↦ partialX u (p.1, y)) (Set.Ici (0 : ℝ)) p.2

/-- Definitional unfolding of `partialT`. -/
theorem partialT_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT u p = derivWithin (fun s ↦ u (s, p.2)) (Set.Ici (0 : ℝ)) p.1 := by
  unfold partialT; rfl

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX u p = derivWithin (fun y ↦ u (p.1, y)) (Set.Ici (0 : ℝ)) p.2 := by
  unfold partialX; rfl

/-- Definitional unfolding of `partialTT`. -/
theorem partialTT_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialTT u p = derivWithin (fun s ↦ partialT u (s, p.2)) (Set.Ici (0 : ℝ)) p.1 := by
  unfold partialTT; rfl

/-- Definitional unfolding of `partialXX`. -/
theorem partialXX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX u p = derivWithin (fun y ↦ partialX u (p.1, y)) (Set.Ici (0 : ℝ)) p.2 := by
  unfold partialXX; rfl

@[simp]
theorem partialT_zero (p : ℝ × ℝ) : partialT (0 : ℝ × ℝ → ℝ) p = 0 := by
  simp [partialT_def]

@[simp]
theorem partialX_zero (p : ℝ × ℝ) : partialX (0 : ℝ × ℝ → ℝ) p = 0 := by
  simp [partialX_def]

@[simp]
theorem partialTT_zero (p : ℝ × ℝ) : partialTT (0 : ℝ × ℝ → ℝ) p = 0 := by
  simp [partialTT_def]

@[simp]
theorem partialXX_zero (p : ℝ × ℝ) : partialXX (0 : ℝ × ℝ → ℝ) p = 0 := by
  simp [partialXX_def]

@[simp]
theorem partialT_const (c : ℝ) (p : ℝ × ℝ) : partialT (fun _ ↦ c) p = 0 := by
  simp [partialT_def]

@[simp]
theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 := by
  simp [partialX_def]

@[simp]
theorem partialTT_const (c : ℝ) (p : ℝ × ℝ) : partialTT (fun _ ↦ c) p = 0 := by
  simp [partialTT_def]

@[simp]
theorem partialXX_const (c : ℝ) (p : ℝ × ℝ) : partialXX (fun _ ↦ c) p = 0 := by
  simp [partialXX_def]

@[simp]
theorem partialX_comp_fst (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ g q.1) p = 0 := by
  simp [partialX_def]

@[simp]
theorem partialXX_comp_fst (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX (fun q ↦ g q.1) p = 0 := by
  simp [partialXX_def]

@[simp]
theorem partialT_comp_snd (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialT (fun q ↦ g q.2) p = 0 := by
  simp [partialT_def]

@[simp]
theorem partialTT_comp_snd (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialTT (fun q ↦ g q.2) p = 0 := by
  simp [partialTT_def]

theorem partialT_eq_deriv_of_pos {u : ℝ × ℝ → ℝ} {t x : ℝ} (ht : 0 < t) :
    partialT u (t, x) = deriv (fun s ↦ u (s, x)) t := by
  rw [partialT_def]
  exact derivWithin_of_mem_nhds (Ici_mem_nhds ht)

theorem partialX_eq_deriv_of_pos {u : ℝ × ℝ → ℝ} {t x : ℝ} (hx : 0 < x) :
    partialX u (t, x) = deriv (fun y ↦ u (t, y)) x := by
  rw [partialX_def]
  exact derivWithin_of_mem_nhds (Ici_mem_nhds hx)

theorem partialTT_eq_iteratedDeriv_of_pos {u : ℝ × ℝ → ℝ} {t x : ℝ} (ht : 0 < t) :
    partialTT u (t, x) = iteratedDeriv 2 (fun s ↦ u (s, x)) t := by
  rw [partialTT_def, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : derivWithin (fun s ↦ partialT u (s, x)) (Set.Ici 0) t =
      deriv (fun s ↦ partialT u (s, x)) t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  rw [h1]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact partialT_eq_deriv_of_pos hs

theorem partialXX_eq_iteratedDeriv_of_pos {u : ℝ × ℝ → ℝ} {t x : ℝ} (hx : 0 < x) :
    partialXX u (t, x) = iteratedDeriv 2 (fun y ↦ u (t, y)) x := by
  rw [partialXX_def, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : derivWithin (fun y ↦ partialX u (t, y)) (Set.Ici 0) x =
      deriv (fun y ↦ partialX u (t, y)) x :=
    derivWithin_of_mem_nhds (Ici_mem_nhds hx)
  rw [h1]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact partialX_eq_deriv_of_pos hy

theorem partialT_eq_deriv_of_hasDerivAt {u : ℝ × ℝ → ℝ} {t x d : ℝ} (ht : 0 ≤ t)
    (h : HasDerivAt (fun s ↦ u (s, x)) d t) : partialT u (t, x) = d :=
  h.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)

theorem partialX_eq_deriv_of_hasDerivAt {u : ℝ × ℝ → ℝ} {t x d : ℝ} (hx : 0 ≤ x)
    (h : HasDerivAt (fun y ↦ u (t, y)) d x) : partialX u (t, x) = d :=
  h.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) x hx)

theorem partialT_congrOn {u v : ℝ × ℝ → ℝ} (heq : EqOn u v closedQuadrant)
    {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) : partialT u p = partialT v p := by
  refine derivWithin_congr (fun s hs ↦ heq ⟨hs, hp.2⟩) (heq hp)

theorem partialX_congrOn {u v : ℝ × ℝ → ℝ} (heq : EqOn u v closedQuadrant)
    {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) : partialX u p = partialX v p := by
  refine derivWithin_congr (fun y hy ↦ heq ⟨hp.1, hy⟩) (heq hp)

theorem partialTT_congrOn {u v : ℝ × ℝ → ℝ} (heq : EqOn u v closedQuadrant)
    {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) : partialTT u p = partialTT v p := by
  refine derivWithin_congr (fun s hs ↦ partialT_congrOn heq ⟨hs, hp.2⟩)
    (partialT_congrOn heq hp)

theorem partialXX_congrOn {u v : ℝ × ℝ → ℝ} (heq : EqOn u v closedQuadrant)
    {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) : partialXX u p = partialXX v p := by
  refine derivWithin_congr (fun y hy ↦ partialX_congrOn heq ⟨hp.1, hy⟩)
    (partialX_congrOn heq hp)

/-- Horizontal-slice differentiability within `[0, ∞)` for a `C¹` function on `closedQuadrant`. -/
theorem hasDerivWithinAt_partialT {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u closedQuadrant) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) :
    HasDerivWithinAt (fun s ↦ u (s, p.2))
      (fderivWithin ℝ u closedQuadrant p (1, 0)) (Set.Ici 0) p.1 := by
  have hfd : HasFDerivWithinAt u (fderivWithin ℝ u closedQuadrant p) closedQuadrant p :=
    (hu.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, p.2)) (1, 0) (Set.Ici 0) p.1 :=
    (hasDerivWithinAt_id p.1 (Set.Ici 0)).prodMk (hasDerivWithinAt_const p.1 (Set.Ici 0) p.2)
  exact hfd.comp_hasDerivWithinAt p.1 hline (fun s hs ↦ mem_closedQuadrant.mpr ⟨hs, hp.2⟩)

/-- Vertical-slice differentiability within `[0, ∞)` for a `C¹` function on `closedQuadrant`. -/
theorem hasDerivWithinAt_partialX {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u closedQuadrant) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) :
    HasDerivWithinAt (fun y ↦ u (p.1, y))
      (fderivWithin ℝ u closedQuadrant p (0, 1)) (Set.Ici 0) p.2 := by
  have hfd : HasFDerivWithinAt u (fderivWithin ℝ u closedQuadrant p) closedQuadrant p :=
    (hu.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) (0, 1) (Set.Ici 0) p.2 :=
    (hasDerivWithinAt_const p.2 (Set.Ici 0) p.1).prodMk (hasDerivWithinAt_id p.2 (Set.Ici 0))
  exact hfd.comp_hasDerivWithinAt p.2 hline (fun y hy ↦ mem_closedQuadrant.mpr ⟨hp.1, hy⟩)

/-- On `closedQuadrant`, `partialT` agrees with the Fréchet derivative evaluated on `(1, 0)`. -/
theorem partialT_eq_fderivWithin {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u closedQuadrant) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) :
    partialT u p = fderivWithin ℝ u closedQuadrant p (1, 0) :=
  (hasDerivWithinAt_partialT hu hp).derivWithin ((uniqueDiffOn_Ici 0) p.1 hp.1)

/-- On `closedQuadrant`, `partialX` agrees with the Fréchet derivative evaluated on `(0, 1)`. -/
theorem partialX_eq_fderivWithin {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u closedQuadrant) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) :
    partialX u p = fderivWithin ℝ u closedQuadrant p (0, 1) :=
  (hasDerivWithinAt_partialX hu hp).derivWithin ((uniqueDiffOn_Ici 0) p.2 hp.2)

/-- If `u` is `C^(n + 1)` on `closedQuadrant`, then `partialT u` is `C^n` on `closedQuadrant`. -/
theorem contDiffOn_partialT {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ (n + 1) u closedQuadrant) :
    ContDiffOn ℝ n (partialT u) closedQuadrant := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  have hfd : ContDiffOn ℝ n (fun p ↦ fderivWithin ℝ u closedQuadrant p (1, 0)) closedQuadrant :=
    (hu.fderivWithin uniqueDiffOn_closedQuadrant le_rfl).clm_apply contDiffOn_const
  exact hfd.congr fun p hp ↦ partialT_eq_fderivWithin (hu.of_le h1) hp

/-- If `u` is `C^(n + 1)` on `closedQuadrant`, then `partialX u` is `C^n` on `closedQuadrant`. -/
theorem contDiffOn_partialX {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ (n + 1) u closedQuadrant) :
    ContDiffOn ℝ n (partialX u) closedQuadrant := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  have hfd : ContDiffOn ℝ n (fun p ↦ fderivWithin ℝ u closedQuadrant p (0, 1)) closedQuadrant :=
    (hu.fderivWithin uniqueDiffOn_closedQuadrant le_rfl).clm_apply contDiffOn_const
  exact hfd.congr fun p hp ↦ partialX_eq_fderivWithin (hu.of_le h1) hp

theorem continuousOn_partialT {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u closedQuadrant) :
    ContinuousOn (partialT u) closedQuadrant := by
  have hu' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) u closedQuadrant := by simpa using hu
  exact (contDiffOn_partialT hu').continuousOn

theorem continuousOn_partialX {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u closedQuadrant) :
    ContinuousOn (partialX u) closedQuadrant := by
  have hu' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) u closedQuadrant := by simpa using hu
  exact (contDiffOn_partialX hu').continuousOn

/-- On `closedQuadrant`, `partialTT u p` equals the second Fréchet derivative at `(1, 0) (1, 0)`. -/
theorem partialTT_eq_fderivWithin {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u closedQuadrant) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) :
    partialTT u p =
      fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p (1, 0) (1, 0) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hfd1 : ContDiffOn ℝ 1 (fderivWithin ℝ u closedQuadrant) closedQuadrant :=
    hu.fderivWithin uniqueDiffOn_closedQuadrant (by norm_num)
  have hfd2 : HasFDerivWithinAt (fderivWithin ℝ u closedQuadrant)
      (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p) closedQuadrant p :=
    (hfd1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, p.2)) (1, 0) (Set.Ici 0) p.1 :=
    (hasDerivWithinAt_id p.1 (Set.Ici 0)).prodMk (hasDerivWithinAt_const p.1 (Set.Ici 0) p.2)
  have hcomp : HasDerivWithinAt (fun s ↦ fderivWithin ℝ u closedQuadrant (s, p.2) (1, 0))
      (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p (1, 0) (1, 0))
      (Set.Ici 0) p.1 := by
    simpa using (hfd2.comp_hasDerivWithinAt p.1 hline
      (fun s hs ↦ mem_closedQuadrant.mpr ⟨hs, hp.2⟩)).clm_apply
      (hasDerivWithinAt_const p.1 (Set.Ici 0) ((1 : ℝ), (0 : ℝ)))
  have hcongr : EqOn (fun s ↦ partialT u (s, p.2))
      (fun s ↦ fderivWithin ℝ u closedQuadrant (s, p.2) (1, 0)) (Set.Ici 0) :=
    fun s hs ↦ partialT_eq_fderivWithin (hu.of_le h12) ⟨hs, hp.2⟩
  exact (hcomp.congr hcongr (hcongr hp.1)).derivWithin ((uniqueDiffOn_Ici 0) p.1 hp.1)

/-- On `closedQuadrant`, `partialXX u p` equals the second Fréchet derivative at `(0, 1) (0, 1)`. -/
theorem partialXX_eq_fderivWithin {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u closedQuadrant) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) :
    partialXX u p =
      fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p (0, 1) (0, 1) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hfd1 : ContDiffOn ℝ 1 (fderivWithin ℝ u closedQuadrant) closedQuadrant :=
    hu.fderivWithin uniqueDiffOn_closedQuadrant (by norm_num)
  have hfd2 : HasFDerivWithinAt (fderivWithin ℝ u closedQuadrant)
      (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p) closedQuadrant p :=
    (hfd1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) (0, 1) (Set.Ici 0) p.2 :=
    (hasDerivWithinAt_const p.2 (Set.Ici 0) p.1).prodMk (hasDerivWithinAt_id p.2 (Set.Ici 0))
  have hcomp : HasDerivWithinAt (fun y ↦ fderivWithin ℝ u closedQuadrant (p.1, y) (0, 1))
      (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p (0, 1) (0, 1))
      (Set.Ici 0) p.2 := by
    simpa using (hfd2.comp_hasDerivWithinAt p.2 hline
      (fun y hy ↦ mem_closedQuadrant.mpr ⟨hp.1, hy⟩)).clm_apply
      (hasDerivWithinAt_const p.2 (Set.Ici 0) ((0 : ℝ), (1 : ℝ)))
  have hcongr : EqOn (fun y ↦ partialX u (p.1, y))
      (fun y ↦ fderivWithin ℝ u closedQuadrant (p.1, y) (0, 1)) (Set.Ici 0) :=
    fun y hy ↦ partialX_eq_fderivWithin (hu.of_le h12) ⟨hp.1, hy⟩
  exact (hcomp.congr hcongr (hcongr hp.2)).derivWithin ((uniqueDiffOn_Ici 0) p.2 hp.2)

theorem continuousOn_partialTT {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant) :
    ContinuousOn (partialTT u) closedQuadrant := by
  have h2 : ContDiffOn ℝ 0 (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant)
      closedQuadrant :=
    ((hu.fderivWithin uniqueDiffOn_closedQuadrant (by norm_num)).fderivWithin
      uniqueDiffOn_closedQuadrant le_rfl)
  have hc : ContinuousOn
      (fun p ↦ fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p (1, 0) (1, 0))
      closedQuadrant :=
    ((h2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)
  exact hc.congr fun p hp ↦ partialTT_eq_fderivWithin hu hp

theorem continuousOn_partialXX {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u closedQuadrant) :
    ContinuousOn (partialXX u) closedQuadrant := by
  have h2 : ContDiffOn ℝ 0 (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant)
      closedQuadrant :=
    ((hu.fderivWithin uniqueDiffOn_closedQuadrant (by norm_num)).fderivWithin
      uniqueDiffOn_closedQuadrant le_rfl)
  have hc : ContinuousOn
      (fun p ↦ fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant p (0, 1) (0, 1))
      closedQuadrant :=
    ((h2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)
  exact hc.congr fun p hp ↦ partialXX_eq_fderivWithin hu hp

end Partials

/-! ### 3. Boundary Operators and Classical Mixed Problem Solutions -/

section MixedProblem

/-- Boundary operator `B` at `x = 0`: either the identity `I` (Dirichlet) or `∂_x` (Neumann). -/
inductive BoundaryOp : Type
  | dirichlet
  | neumann
  deriving DecidableEq

/-- Application `B[u](t, 0)` of the boundary operator `B` at `(t, 0)`. -/
noncomputable def BoundaryOp.apply (B : BoundaryOp) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  match B with
  | .dirichlet => u (t, 0)
  | .neumann => partialX u (t, 0)

@[simp]
theorem BoundaryOp.apply_dirichlet (u : ℝ × ℝ → ℝ) (t : ℝ) :
    BoundaryOp.dirichlet.apply u t = u (t, 0) := by
  unfold BoundaryOp.apply; rfl

@[simp]
theorem BoundaryOp.apply_neumann (u : ℝ × ℝ → ℝ) (t : ℝ) :
    BoundaryOp.neumann.apply u t = partialX u (t, 0) := by
  unfold BoundaryOp.apply; rfl

/-- A function `u : ℝ × ℝ → ℝ` is a classical (`C²(Q̄)`) solution of the mixed problem on
`Q̄ = [0, ∞) × [0, ∞)` if `u ∈ C²(Q̄)`, `(∂_t² - a² ∂_x²) u - f(t, x, u) = F(t, x)` on
`Q = (0, ∞) × (0, ∞)`, `u(0, x) = φ(x)` and `∂_t u(0, x) = ψ(x)` on `[0, ∞)`, and
`B[u](t, 0) = μ(t)` on `[0, ∞)`. -/
def IsClassicalMixedSol (a : ℝ) (f : ℝ × ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (φ ψ μ : ℝ → ℝ) (B : BoundaryOp) (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u closedQuadrant ∧
    (∀ t > 0, ∀ x > 0,
      partialTT u (t, x) - a ^ 2 * partialXX u (t, x) - f (t, x) (u (t, x)) = F (t, x)) ∧
    (∀ x ≥ 0, u (0, x) = φ x ∧ partialT u (0, x) = ψ x) ∧
    (∀ t ≥ 0, B.apply u t = μ t)

/-- Definitional unfolding of `IsClassicalMixedSol`. -/
theorem isClassicalMixedSol_def (a : ℝ) (f : ℝ × ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (φ ψ μ : ℝ → ℝ) (B : BoundaryOp) (u : ℝ × ℝ → ℝ) :
    IsClassicalMixedSol a f F φ ψ μ B u =
      (ContDiffOn ℝ 2 u closedQuadrant ∧
        (∀ t > 0, ∀ x > 0,
          partialTT u (t, x) - a ^ 2 * partialXX u (t, x) - f (t, x) (u (t, x)) = F (t, x)) ∧
        (∀ x ≥ 0, u (0, x) = φ x ∧ partialT u (0, x) = ψ x) ∧
        (∀ t ≥ 0, B.apply u t = μ t)) := by
  unfold IsClassicalMixedSol; rfl

/-- Equivalence characterization of `IsClassicalMixedSol`. -/
@[simp, grind =]
theorem isClassicalMixedSol_iff {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {B : BoundaryOp} {u : ℝ × ℝ → ℝ} :
    IsClassicalMixedSol a f F φ ψ μ B u ↔
      ContDiffOn ℝ 2 u closedQuadrant ∧
        (∀ t > 0, ∀ x > 0,
          partialTT u (t, x) - a ^ 2 * partialXX u (t, x) - f (t, x) (u (t, x)) = F (t, x)) ∧
        (∀ x ≥ 0, u (0, x) = φ x ∧ partialT u (0, x) = ψ x) ∧
        (∀ t ≥ 0, B.apply u t = μ t) := by
  unfold IsClassicalMixedSol; rfl

theorem IsClassicalMixedSol.contDiffOn {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {B : BoundaryOp} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalMixedSol a f F φ ψ μ B u) :
    ContDiffOn ℝ 2 u closedQuadrant := (isClassicalMixedSol_iff.mp hu).1

theorem IsClassicalMixedSol.pde {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {B : BoundaryOp} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalMixedSol a f F φ ψ μ B u) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    partialTT u (t, x) - a ^ 2 * partialXX u (t, x) - f (t, x) (u (t, x)) = F (t, x) :=
  (isClassicalMixedSol_iff.mp hu).2.1 t ht x hx

theorem IsClassicalMixedSol.initial_val {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {B : BoundaryOp} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalMixedSol a f F φ ψ μ B u) {x : ℝ} (hx : 0 ≤ x) :
    u (0, x) = φ x := ((isClassicalMixedSol_iff.mp hu).2.2.1 x hx).1

theorem IsClassicalMixedSol.initial_deriv {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {B : BoundaryOp} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalMixedSol a f F φ ψ μ B u) {x : ℝ} (hx : 0 ≤ x) :
    partialT u (0, x) = ψ x := ((isClassicalMixedSol_iff.mp hu).2.2.1 x hx).2

theorem IsClassicalMixedSol.boundary {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {B : BoundaryOp} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalMixedSol a f F φ ψ μ B u) {t : ℝ} (ht : 0 ≤ t) :
    B.apply u t = μ t := (isClassicalMixedSol_iff.mp hu).2.2.2 t ht

end MixedProblem

/-! ### 4. Energy Regime, Potential Primitive, and Energy Functional -/

section EnergyDefs

/-- A function `φ : ℝ → ℝ` has compact support on `[0, ∞)` if it vanishes for all sufficiently
large `x ≥ R`. -/
def HasCompactSupportOnNonneg (φ : ℝ → ℝ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ x ≥ R, φ x = 0

/-- Definitional unfolding of `HasCompactSupportOnNonneg`. -/
theorem hasCompactSupportOnNonneg_def (φ : ℝ → ℝ) :
    HasCompactSupportOnNonneg φ = (∃ R : ℝ, 0 ≤ R ∧ ∀ x ≥ R, φ x = 0) := by
  unfold HasCompactSupportOnNonneg; rfl

@[simp, grind =]
theorem hasCompactSupportOnNonneg_iff {φ : ℝ → ℝ} :
    HasCompactSupportOnNonneg φ ↔ ∃ R : ℝ, 0 ≤ R ∧ ∀ x ≥ R, φ x = 0 := by
  unfold HasCompactSupportOnNonneg; rfl

/-- Equivalence between `HasCompactSupportOnNonneg φ` and topological `HasCompactSupport` of the
restriction `φ|_{[0, ∞)}`. -/
theorem hasCompactSupportOnNonneg_iff_hasCompactSupport {φ : ℝ → ℝ} :
    HasCompactSupportOnNonneg φ ↔ HasCompactSupport (fun x : Set.Ici (0 : ℝ) ↦ φ x) := by
  rw [hasCompactSupportOnNonneg_iff]
  constructor
  · rintro ⟨R, hR, hzero⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (K := (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc (0 : ℝ) R) ?_ ?_
    · exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    · intro x hx
      rw [Function.mem_support] at hx
      refine ⟨x.2, ?_⟩
      by_contra hlt
      exact hx (hzero x (le_of_not_ge hlt))
  · intro hcs
    have hK : IsCompact (tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x)) := hcs
    have hKbdd : BddAbove
        ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) '' tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x)) :=
      (hK.image continuous_subtype_val).bddAbove
    rcases ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ''
        tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x)).eq_empty_or_nonempty with hEmp | hNe
    · refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
      by_contra hne
      have hxK : (⟨x, hx⟩ : Set.Ici (0 : ℝ)) ∈ tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x) :=
        subset_tsupport _ (Function.mem_support.mpr hne)
      have : x ∈ (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ''
          tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x) := ⟨⟨x, hx⟩, hxK, rfl⟩
      rw [hEmp] at this
      exact this
    · refine ⟨max 0 (sSup ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ''
          tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x)) + 1), le_max_left _ _, fun x hx ↦ ?_⟩
      have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
      by_contra hne
      have hxK : (⟨x, hx0⟩ : Set.Ici (0 : ℝ)) ∈ tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x) :=
        subset_tsupport _ (Function.mem_support.mpr hne)
      have hxIm : x ∈ (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ''
          tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x) := ⟨⟨x, hx0⟩, hxK, rfl⟩
      have hle : x ≤ sSup ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ''
          tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x)) := le_csSup hKbdd hxIm
      have hgt : sSup ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ''
          tsupport (fun x : Set.Ici (0 : ℝ) ↦ φ x)) + 1 ≤ x := (le_max_right _ _).trans hx
      linarith

/-- Homogeneous energy-conservation structural assumption (`Condition 1`): vanishing forcing `F ≡ 0`
on `Q̄` and boundary datum `μ ≡ 0` on `[0, ∞)`, autonomous potential `f(t, x, z) = -g(z)` with
`g(0) = 0` and `g ∈ C¹(ℝ)`, and `φ, ψ ∈ C_c²([0, ∞))`. -/
def Condition1 (f : ℝ × ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ p ∈ closedQuadrant, F p = 0) ∧
    (∀ t ≥ 0, μ t = 0) ∧
    (∀ p ∈ closedQuadrant, ∀ z : ℝ, f p z = -g z) ∧
    g 0 = 0 ∧
    ContDiff ℝ 1 g ∧
    ContDiffOn ℝ 2 φ (Set.Ici 0) ∧
    HasCompactSupportOnNonneg φ ∧
    ContDiffOn ℝ 2 ψ (Set.Ici 0) ∧
    HasCompactSupportOnNonneg ψ

/-- Definitional unfolding of `Condition1`. -/
theorem condition1_def (f : ℝ × ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) (g : ℝ → ℝ) :
    Condition1 f F φ ψ μ g =
      ((∀ p ∈ closedQuadrant, F p = 0) ∧
        (∀ t ≥ 0, μ t = 0) ∧
        (∀ p ∈ closedQuadrant, ∀ z : ℝ, f p z = -g z) ∧
        g 0 = 0 ∧
        ContDiff ℝ 1 g ∧
        ContDiffOn ℝ 2 φ (Set.Ici 0) ∧
        HasCompactSupportOnNonneg φ ∧
        ContDiffOn ℝ 2 ψ (Set.Ici 0) ∧
        HasCompactSupportOnNonneg ψ) := by
  unfold Condition1; rfl

@[simp, grind =]
theorem condition1_iff {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ} :
    Condition1 f F φ ψ μ g ↔
      (∀ p ∈ closedQuadrant, F p = 0) ∧
        (∀ t ≥ 0, μ t = 0) ∧
        (∀ p ∈ closedQuadrant, ∀ z : ℝ, f p z = -g z) ∧
        g 0 = 0 ∧
        ContDiff ℝ 1 g ∧
        ContDiffOn ℝ 2 φ (Set.Ici 0) ∧
        HasCompactSupportOnNonneg φ ∧
        ContDiffOn ℝ 2 ψ (Set.Ici 0) ∧
        HasCompactSupportOnNonneg ψ := by
  unfold Condition1; rfl

theorem Condition1.F_eq_zero {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) : F p = 0 :=
  (condition1_iff.mp hc).1 p hp

theorem Condition1.mu_eq_zero {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) {t : ℝ} (ht : 0 ≤ t) : μ t = 0 :=
  (condition1_iff.mp hc).2.1 t ht

theorem Condition1.f_eq {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) {p : ℝ × ℝ} (hp : p ∈ closedQuadrant) (z : ℝ) :
    f p z = -g z :=
  (condition1_iff.mp hc).2.2.1 p hp z

theorem Condition1.g_zero {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) : g 0 = 0 :=
  (condition1_iff.mp hc).2.2.2.1

theorem Condition1.g_contDiff {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) : ContDiff ℝ 1 g :=
  (condition1_iff.mp hc).2.2.2.2.1

theorem Condition1.phi_contDiffOn {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) : ContDiffOn ℝ 2 φ (Set.Ici 0) :=
  (condition1_iff.mp hc).2.2.2.2.2.1

theorem Condition1.phi_compactSupport {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) : HasCompactSupportOnNonneg φ :=
  (condition1_iff.mp hc).2.2.2.2.2.2.1

theorem Condition1.psi_contDiffOn {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) : ContDiffOn ℝ 2 ψ (Set.Ici 0) :=
  (condition1_iff.mp hc).2.2.2.2.2.2.2.1

theorem Condition1.psi_compactSupport {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ}
    (hc : Condition1 f F φ ψ μ g) : HasCompactSupportOnNonneg ψ :=
  (condition1_iff.mp hc).2.2.2.2.2.2.2.2

/-- Potential primitive `G(z) = ∫₀^z g(ξ) dξ`. -/
noncomputable def potentialPrimitive (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..z, g ξ

/-- Definitional unfolding of `potentialPrimitive`. -/
theorem potentialPrimitive_def (g : ℝ → ℝ) (z : ℝ) :
    potentialPrimitive g z = ∫ ξ in (0 : ℝ)..z, g ξ := by
  unfold potentialPrimitive; rfl

@[simp]
theorem potentialPrimitive_zero (g : ℝ → ℝ) : potentialPrimitive g 0 = 0 := by
  simp [potentialPrimitive_def]

theorem hasDerivAt_potentialPrimitive {g : ℝ → ℝ} (hg : Continuous g) (z : ℝ) :
    HasDerivAt (potentialPrimitive g) (g z) z :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 z)
    (hg.stronglyMeasurableAtFilter volume (𝓝 z)) hg.continuousAt

/-- Energy `E(t)` of a function `u` at time `t ≥ 0`:
`∫₀^∞ (1/2 * ((∂_t u(t, x))² + a² * (∂_x u(t, x))²) + G(u(t, x))) dx`. -/
noncomputable def telegraphEnergy (a : ℝ) (G : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (1 / 2 * (partialT u (t, x) ^ 2 + a ^ 2 * partialX u (t, x) ^ 2) + G (u (t, x)))

/-- Definitional unfolding of `telegraphEnergy`. -/
theorem telegraphEnergy_def (a : ℝ) (G : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) :
    telegraphEnergy a G u t =
      ∫ x in Set.Ioi (0 : ℝ),
        (1 / 2 * (partialT u (t, x) ^ 2 + a ^ 2 * partialX u (t, x) ^ 2) + G (u (t, x))) := by
  unfold telegraphEnergy; rfl

/-- Initial energy `E(0)` computed from initial data `(φ, ψ)` in agreement with `telegraphEnergy`
at `t = 0`: `∫₀^∞ (1/2 * (ψ(x)² + a² * φ'(x)²) + G(φ(x))) dx`. -/
noncomputable def telegraphInitialEnergy (a : ℝ) (G φ ψ : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (1 / 2 * (ψ x ^ 2 + a ^ 2 * derivWithin φ (Set.Ici (0 : ℝ)) x ^ 2) + G (φ x))

/-- Definitional unfolding of `telegraphInitialEnergy`. -/
theorem telegraphInitialEnergy_def (a : ℝ) (G φ ψ : ℝ → ℝ) :
    telegraphInitialEnergy a G φ ψ =
      ∫ x in Set.Ioi (0 : ℝ),
        (1 / 2 * (ψ x ^ 2 + a ^ 2 * derivWithin φ (Set.Ici (0 : ℝ)) x ^ 2) + G (φ x)) := by
  unfold telegraphInitialEnergy; rfl

/-- Swapped initial energy expression appearing in the source preprint with `(φ'(x))²` and
`(ψ(x))²` interchanged: `∫₀^∞ (1/2 * (φ'(x)² + a² * ψ(x)²) + G(φ(x))) dx`. -/
noncomputable def paperInitialEnergy (a : ℝ) (G φ ψ : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (1 / 2 * (derivWithin φ (Set.Ici (0 : ℝ)) x ^ 2 + a ^ 2 * ψ x ^ 2) + G (φ x))

/-- Definitional unfolding of `paperInitialEnergy`. -/
theorem paperInitialEnergy_def (a : ℝ) (G φ ψ : ℝ → ℝ) :
    paperInitialEnergy a G φ ψ =
      ∫ x in Set.Ioi (0 : ℝ),
        (1 / 2 * (derivWithin φ (Set.Ici (0 : ℝ)) x ^ 2 + a ^ 2 * ψ x ^ 2) + G (φ x)) := by
  unfold paperInitialEnergy; rfl

/-- For any `C²(Q̄)` function matching `(φ, ψ)` at `t = 0`, `telegraphEnergy a G u 0` equals
`telegraphInitialEnergy a G φ ψ`. -/
theorem telegraphEnergy_zero_eq_telegraphInitialEnergy {a : ℝ} {G φ ψ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hinit : ∀ x ≥ 0, u (0, x) = φ x ∧ partialT u (0, x) = ψ x) :
    telegraphEnergy a G u 0 = telegraphInitialEnergy a G φ ψ := by
  rw [telegraphEnergy_def, telegraphInitialEnergy_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 ≤ x := le_of_lt hx
  have hpx : partialX u (0, x) = derivWithin φ (Set.Ici 0) x := by
    rw [partialX_def]
    exact derivWithin_congr (fun y hy ↦ (hinit y hy).1) (hinit x hx0).1
  rw [(hinit x hx0).2, (hinit x hx0).1, hpx]

end EnergyDefs

end Papers.arxiv_2303_17483
