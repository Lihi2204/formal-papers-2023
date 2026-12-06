module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Heavy-Ball Method on Convex `L`-Quadratically Upper Bounded Functions

This module formalizes Section 4.2 of Goujaud, Dieuleveut,
and Taylor, *On Fundamental Proof Structures in First-Order Optimization* (`arXiv:2310.02015`),
concerning the worst-case optimal Heavy-Ball algorithm on the class of convex
and `L`-quadratically upper bounded (`L-QG^+`) functions and its extension beyond the class of
`L`-smooth convex functions (`\mathcal{F}_{0,L}`).

On an arbitrary real inner product space `E`, we define the class `IsConvexQuadUpperBounded` of
convex `L-QG^+` pairs `(f, g)` around a minimizer `xStar`, prove the inclusion of differentiable
convex `L`-smooth functions into `IsConvexQuadUpperBounded`, derive the conjugate `L-QG^+`
interpolation inequality, formalize the Heavy-Ball recurrence `IsHeavyBallQGSeq` together with its
canonical constructor `heavyBallQGSeq`, two-term momentum form, and anchor identity, establish the
`L * ‖x 0 - xStar‖ ^ 2 / (2 * (T + 1))` worst-case convergence rate via an exact telescoping
Lyapunov function, and provide strict class-separation and trajectory witnesses on `ℝ` and
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2310_02015.IsConvexQuadUpperBounded`,
  `Papers.arxiv_2310_02015.isConvexQuadUpperBounded_def`,
  `Papers.arxiv_2310_02015.isConvexQuadUpperBounded_iff`:
  convex `L-QG^+` function class with supporting subgradient inequality and quadratic upper bound
  at `xStar`.
- `Papers.arxiv_2310_02015.isConvexQuadUpperBounded_of_convexOn_smooth`:
  inclusion of differentiable convex `L`-smooth functions with global minimizer `xStar`.
- `Papers.arxiv_2310_02015.sub_add_div_norm_sq_le_inner`:
  conjugate `L-QG^+` interpolation inequality.
- `Papers.arxiv_2310_02015.IsHeavyBallQGSeq`,
  `Papers.arxiv_2310_02015.isHeavyBallQGSeq_def`,
  `Papers.arxiv_2310_02015.isHeavyBallQGSeq_iff`,
  `Papers.arxiv_2310_02015.heavyBallQGSeq`,
  `Papers.arxiv_2310_02015.heavyBallQGSeq_zero`,
  `Papers.arxiv_2310_02015.heavyBallQGSeq_succ`,
  `Papers.arxiv_2310_02015.isHeavyBallQGSeq_heavyBallQGSeq`:
  Heavy-Ball recurrence and its canonical recursive realization.
- `Papers.arxiv_2310_02015.heavyBallQG_momentum_form`,
  `Papers.arxiv_2310_02015.heavyBallQG_anchor_eq`:
  equivalent two-term momentum form and exact anchor identity.
- `Papers.arxiv_2310_02015.hbLyapunov`, `Papers.arxiv_2310_02015.hbLyapunov_def`,
  `Papers.arxiv_2310_02015.hbLyapunov_zero_le`,
  `Papers.arxiv_2310_02015.hbLyapunov_succ_le`,
  `Papers.arxiv_2310_02015.hbLyapunov_le`,
  `Papers.arxiv_2310_02015.heavyBallQG_suboptimality_rate`:
  Lyapunov monotonicity and worst-case `O(1 / (T + 1))` convergence rate on convex `L-QG^+`.
- `Papers.arxiv_2310_02015.exists_convexQuadUpperBounded_not_smooth`,
  `Papers.arxiv_2310_02015.exists_heavyBallQG_nonsmooth_trajectory`,
  `Papers.arxiv_2310_02015.exists_heavyBallQG_euclidean_fin2_trajectory`:
  strict class separation and concrete Heavy-Ball trajectory witnesses on `ℝ` and `ℝ²`.

## Source correspondence

- `arxiv_version.tex` (`arXiv:2310.02015`), Section 4.2:
  - Eq. `(HB)`: `IsHeavyBallQGSeq`, `heavyBallQGSeq`, `heavyBallQG_momentum_form`,
    `heavyBallQG_anchor_eq`.
  - Convex `L-QG^+` class and worst-case guarantee (lines 399–407):
    `IsConvexQuadUpperBounded`, `isConvexQuadUpperBounded_of_convexOn_smooth`,
    `sub_add_div_norm_sq_le_inner`, `hbLyapunov`, `heavyBallQG_suboptimality_rate`.
  - Extension beyond `L`-smooth convex functions (lines 405–407):
    `exists_convexQuadUpperBounded_not_smooth`, `exists_heavyBallQG_nonsmooth_trajectory`,
    `exists_heavyBallQG_euclidean_fin2_trajectory`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Convex `L`-quadratically upper bounded (`L-QG^+`) functions -/

section ConvexQuadUpperBounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `f : E → ℝ` with subgradient selection `g : E → E` is convex and `L`-quadratically
upper bounded (`L-QG^+`) at `xStar : E` if `g` satisfies the global supporting hyperplane
inequality and `f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2` for all `x : E`. -/
@[nolint defsWithUnderscore]
def IsConvexQuadUpperBounded (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E) : Prop :=
  (∀ x y : E, f x + ⟪g x, y - x⟫_ℝ ≤ f y) ∧
    ∀ x : E, f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2

/-- Defining condition for `IsConvexQuadUpperBounded`. -/
theorem isConvexQuadUpperBounded_def (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E) :
    IsConvexQuadUpperBounded L f g xStar =
      ((∀ x y : E, f x + ⟪g x, y - x⟫_ℝ ≤ f y) ∧
        ∀ x : E, f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2) := by
  unfold IsConvexQuadUpperBounded
  rfl

/-- Characterization of `IsConvexQuadUpperBounded` as the conjunction of the global supporting
hyperplane inequality and the quadratic upper bound at `xStar`. -/
@[grind =]
theorem isConvexQuadUpperBounded_iff {L : ℝ} {f : E → ℝ} {g : E → E} {xStar : E} :
    IsConvexQuadUpperBounded L f g xStar ↔
      (∀ x y : E, f x + ⟪g x, y - x⟫_ℝ ≤ f y) ∧
        ∀ x : E, f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2 := by
  unfold IsConvexQuadUpperBounded
  rfl

/-- Every differentiable convex `L`-smooth function with global minimizer `xStar` belongs to
`IsConvexQuadUpperBounded L f g xStar`. -/
theorem isConvexQuadUpperBounded_of_convexOn_smooth {L : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hconv : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsmooth : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (hmin : IsMinOn f Set.univ xStar) :
    IsConvexQuadUpperBounded L f g xStar := by
  refine ⟨fun x y ↦ hconv.add_inner_le_of_hasFDerivAt (hderiv x) y, fun x ↦ ?_⟩
  have hgStar : g xStar = 0 := by
    let φ : ℝ → ℝ := fun t ↦ f (xStar + t • g xStar)
    have hloc : IsLocalMin φ 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa [φ] using hmin (Set.mem_univ _)
    have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • g xStar) (g xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g xStar)).const_add xStar
    have hd : HasDerivAt φ (‖g xStar‖ ^ 2) 0 := by
      have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • g xStar) := by
        simpa only [zero_smul, add_zero] using hderiv xStar
      simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hf0.comp_hasDerivAt 0 hpath
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hd))
  have hle := hsmooth xStar x
  rw [hgStar, inner_zero_left, add_zero] at hle
  linarith

/-- Conjugate `L-QG^+` interpolation inequality: if `0 < L` and
`IsConvexQuadUpperBounded L f g xStar`, then for every `x : E`,
`f x - f xStar + (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ`. -/
theorem sub_add_div_norm_sq_le_inner {L : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hL : 0 < L) (h : IsConvexQuadUpperBounded L f g xStar) (x : E) :
    f x - f xStar + (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ := by
  let y : E := xStar + (1 / L) • g x
  have h1 : f x + ⟪g x, y - x⟫_ℝ ≤ f y := h.1 x y
  have h2 : f y - f xStar ≤ (L / 2) * ‖y - xStar‖ ^ 2 := h.2 y
  have hy_sub : y - xStar = (1 / L) • g x := by simp [y]
  have hy_sub_x : y - x = (1 / L) • g x - (x - xStar) := by
    simp only [y]
    abel
  have hinner : ⟪g x, y - x⟫_ℝ = (1 / L) * ‖g x‖ ^ 2 - ⟪g x, x - xStar⟫_ℝ := by
    rw [hy_sub_x, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hLne : L ≠ 0 := hL.ne'
  have hnorm : (L / 2) * ‖y - xStar‖ ^ 2 = (1 / (2 * L)) * ‖g x‖ ^ 2 := by
    rw [hy_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L), mul_pow]
    field_simp [hLne]
  have htwo : (1 / L : ℝ) * ‖g x‖ ^ 2 - (1 / (2 * L)) * ‖g x‖ ^ 2 =
      (1 / (2 * L)) * ‖g x‖ ^ 2 := by
    field_simp [hLne]
    ring
  linarith

end ConvexQuadUpperBounded

/-! ### Heavy-Ball recurrence, momentum form, and anchor identity -/

section HeavyBallQG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate characterizing sequences generated by the Heavy-Ball recurrence on convex `L-QG^+`
functions: for every `t : ℕ`,
`x (t + 1) = ((t + 1) / (t + 2)) • x t + (1 / (t + 2)) • x 0 -`
`(1 / (t + 2)) • ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s)`. -/
@[nolint defsWithUnderscore]
def IsHeavyBallQGSeq (L : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∀ t : ℕ, x (t + 1) =
    (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) • x t +
      (1 / ((t + 2 : ℕ) : ℝ)) • x 0 -
      (1 / ((t + 2 : ℕ) : ℝ)) • ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s)

/-- Defining condition for `IsHeavyBallQGSeq`. -/
theorem isHeavyBallQGSeq_def (L : ℝ) (g : E → E) (x : ℕ → E) :
    IsHeavyBallQGSeq L g x =
      (∀ t : ℕ, x (t + 1) =
        (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) • x t +
          (1 / ((t + 2 : ℕ) : ℝ)) • x 0 -
          (1 / ((t + 2 : ℕ) : ℝ)) • ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s)) := by
  unfold IsHeavyBallQGSeq
  rfl

/-- Characterization of `IsHeavyBallQGSeq`. -/
@[grind =]
theorem isHeavyBallQGSeq_iff {L : ℝ} {g : E → E} {x : ℕ → E} :
    IsHeavyBallQGSeq L g x ↔
      ∀ t : ℕ, x (t + 1) =
        (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) • x t +
          (1 / ((t + 2 : ℕ) : ℝ)) • x 0 -
          (1 / ((t + 2 : ℕ) : ℝ)) • ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s) := by
  unfold IsHeavyBallQGSeq
  rfl

/-- Canonical state pair `(x_t, ∑_{s < t} (1 / L) • g (x_s))` constructed by structural recursion
on `ℕ`, whose first projection is `heavyBallQGSeq`. -/
@[nolint defsWithUnderscore]
noncomputable def heavyBallQGPair (L : ℝ) (g : E → E) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, 0)
  | t + 1 =>
    let p := heavyBallQGPair L g x₀ t
    let S' := p.2 + (1 / L) • g p.1
    let x' :=
      (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) • p.1 +
        (1 / ((t + 2 : ℕ) : ℝ)) • x₀ -
        (1 / ((t + 2 : ℕ) : ℝ)) • S'
    (x', S')

/-- Canonical Heavy-Ball sequence starting at `x₀ : E` with parameter `L : ℝ` and oracle
`g : E → E`. -/
@[nolint defsWithUnderscore]
noncomputable def heavyBallQGSeq (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) : E :=
  (heavyBallQGPair L g x₀ t).1

/-- Defining formula for `heavyBallQGSeq`. -/
theorem heavyBallQGSeq_def (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    heavyBallQGSeq L g x₀ t = (heavyBallQGPair L g x₀ t).1 := by
  unfold heavyBallQGSeq
  rfl

/-- Initial iterate of `heavyBallQGSeq`. -/
@[simp, grind =]
theorem heavyBallQGSeq_zero (L : ℝ) (g : E → E) (x₀ : E) :
    heavyBallQGSeq L g x₀ 0 = x₀ := by
  unfold heavyBallQGSeq heavyBallQGPair
  rfl

private lemma heavyBallQGPair_snd (L : ℝ) (g : E → E) (x₀ : E) :
    ∀ t : ℕ, (heavyBallQGPair L g x₀ t).2 =
      ∑ s ∈ Finset.range t, (1 / L) • g (heavyBallQGSeq L g x₀ s)
  | 0 => by simp [heavyBallQGPair]
  | t + 1 => by
    rw [Finset.sum_range_succ, ← heavyBallQGPair_snd L g x₀ t]
    rfl

/-- Successor iterate formula for `heavyBallQGSeq`. -/
@[simp, grind =]
theorem heavyBallQGSeq_succ (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    heavyBallQGSeq L g x₀ (t + 1) =
      (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) • heavyBallQGSeq L g x₀ t +
        (1 / ((t + 2 : ℕ) : ℝ)) • x₀ -
        (1 / ((t + 2 : ℕ) : ℝ)) •
          ∑ s ∈ Finset.range (t + 1), (1 / L) • g (heavyBallQGSeq L g x₀ s) := by
  have hsum := heavyBallQGPair_snd L g x₀ t
  change (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) • (heavyBallQGPair L g x₀ t).1 +
      (1 / ((t + 2 : ℕ) : ℝ)) • x₀ -
      (1 / ((t + 2 : ℕ) : ℝ)) • ((heavyBallQGPair L g x₀ t).2 +
        (1 / L) • g (heavyBallQGPair L g x₀ t).1) = _
  rw [hsum, ← heavyBallQGSeq_def L g x₀ t, ← Finset.sum_range_succ]

/-- The canonical sequence `heavyBallQGSeq L g x₀` satisfies `IsHeavyBallQGSeq L g`. -/
theorem isHeavyBallQGSeq_heavyBallQGSeq (L : ℝ) (g : E → E) (x₀ : E) :
    IsHeavyBallQGSeq L g (heavyBallQGSeq L g x₀) :=
  fun t ↦ heavyBallQGSeq_succ L g x₀ t

/-- Exact anchor identity for `IsHeavyBallQGSeq`: for every `t : ℕ`,
`(x 0 - xStar) - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s) =
 ((t : ℝ) + 2) • (x (t + 1) - xStar) - ((t : ℝ) + 1) • (x t - xStar)`. -/
theorem heavyBallQG_anchor_eq {L : ℝ} {g : E → E} {x : ℕ → E}
    (hx : IsHeavyBallQGSeq L g x) (xStar : E) (t : ℕ) :
    (x 0 - xStar) - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s) =
      ((t : ℝ) + 2) • (x (t + 1) - xStar) - ((t : ℝ) + 1) • (x t - xStar) := by
  have ht := hx t
  have hpos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have hne : ((t : ℝ) + 2) ≠ 0 := hpos.ne'
  have hmul :
      ((t : ℝ) + 2) • x (t + 1) =
        ((t : ℝ) + 1) • x t + x 0 - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s) := by
    rw [ht, smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
    push_cast
    have h1 : ((t : ℝ) + 2) * (((t : ℝ) + 1) / ((t : ℝ) + 2)) = (t : ℝ) + 1 := by
      field_simp [hne]
    have h2 : ((t : ℝ) + 2) * (1 / ((t : ℝ) + 2)) = 1 := by
      field_simp [hne]
    rw [h1, h2, one_smul, one_smul]
  have hstar : ((t : ℝ) + 2) • xStar - ((t : ℝ) + 1) • xStar = xStar := by
    rw [← sub_smul, show ((t : ℝ) + 2) - ((t : ℝ) + 1) = 1 by ring, one_smul]
  rw [smul_sub, smul_sub, hmul]
  calc
    (x 0 - xStar) - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s)
      = ((t : ℝ) + 1) • x t + x 0 - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s) -
          xStar - ((t : ℝ) + 1) • x t := by abel
    _ = ((t : ℝ) + 1) • x t + x 0 - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s) -
          (((t : ℝ) + 2) • xStar - ((t : ℝ) + 1) • xStar) - ((t : ℝ) + 1) • x t := by
        rw [hstar]
    _ = ((t : ℝ) + 1) • x t + x 0 - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s) -
          ((t : ℝ) + 2) • xStar - (((t : ℝ) + 1) • x t - ((t : ℝ) + 1) • xStar) := by abel

/-- Equivalent two-term Heavy-Ball momentum recurrence for `IsHeavyBallQGSeq`: for every `k : ℕ`,
`((k : ℝ) + 3) • (x (k + 2) - x (k + 1)) =
 ((k : ℝ) + 1) • (x (k + 1) - x k) - (1 / L) • g (x (k + 1))`. -/
theorem heavyBallQG_momentum_form {L : ℝ} {g : E → E} {x : ℕ → E}
    (hx : IsHeavyBallQGSeq L g x) (k : ℕ) :
    ((k : ℝ) + 3) • (x (k + 2) - x (k + 1)) =
      ((k : ℝ) + 1) • (x (k + 1) - x k) - (1 / L) • g (x (k + 1)) := by
  have ha1 := heavyBallQG_anchor_eq hx 0 k
  have ha2 := heavyBallQG_anchor_eq hx 0 (k + 1)
  simp only [sub_zero, Nat.cast_add, Nat.cast_one] at ha1 ha2
  have hsum :
      ∑ s ∈ Finset.range (k + 2), (1 / L) • g (x s) =
        (∑ s ∈ Finset.range (k + 1), (1 / L) • g (x s)) + (1 / L) • g (x (k + 1)) :=
    Finset.sum_range_succ _ (k + 1)
  have hdiff :
      ((k : ℝ) + 3) • x (k + 2) - ((k : ℝ) + 2) • x (k + 1) =
        (((k : ℝ) + 2) • x (k + 1) - ((k : ℝ) + 1) • x k) - (1 / L) • g (x (k + 1)) := by
    have h2 :
        ((k : ℝ) + 3) • x (k + 2) - ((k : ℝ) + 2) • x (k + 1) =
          x 0 - ∑ s ∈ Finset.range (k + 2), (1 / L) • g (x s) := by
      rw [show (k : ℝ) + 3 = (k : ℝ) + 1 + 2 by ring,
        show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring]
      exact ha2.symm
    rw [h2, hsum, ← ha1]
    abel
  have hc : ((k : ℝ) + 2) • x (k + 1) - ((k : ℝ) + 3) • x (k + 1) =
      ((k : ℝ) + 1) • x (k + 1) - ((k : ℝ) + 2) • x (k + 1) := by
    rw [← sub_smul, ← sub_smul]
    congr 1
    ring
  calc
    ((k : ℝ) + 3) • (x (k + 2) - x (k + 1))
      = (((k : ℝ) + 3) • x (k + 2) - ((k : ℝ) + 2) • x (k + 1)) +
          (((k : ℝ) + 2) • x (k + 1) - ((k : ℝ) + 3) • x (k + 1)) := by
        rw [smul_sub]
        abel
    _ = (((k : ℝ) + 2) • x (k + 1) - ((k : ℝ) + 1) • x k - (1 / L) • g (x (k + 1))) +
          (((k : ℝ) + 1) • x (k + 1) - ((k : ℝ) + 2) • x (k + 1)) := by
        rw [hdiff, hc]
    _ = ((k : ℝ) + 1) • (x (k + 1) - x k) - (1 / L) • g (x (k + 1)) := by
        rw [smul_sub]
        abel

/-! ### Lyapunov function and worst-case `O(1 / (T + 1))` convergence rate -/

/-- Exact Lyapunov potential for the Heavy-Ball method on convex `L-QG^+` functions:
`hbLyapunov L f g x xStar t =
 ‖(x 0 - xStar) - ∑ s < t + 1, (1 / L) • g (x s)‖ ^ 2 +
 (2 / L) * ((t : ℝ) + 1) * (f (x t) - f xStar)`. -/
@[nolint defsWithUnderscore]
noncomputable def hbLyapunov (L : ℝ) (f : E → ℝ) (g : E → E) (x : ℕ → E) (xStar : E) (t : ℕ) :
    ℝ :=
  ‖(x 0 - xStar) - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s)‖ ^ 2 +
    (2 / L) * ((t : ℝ) + 1) * (f (x t) - f xStar)

/-- Defining formula for `hbLyapunov`. -/
theorem hbLyapunov_def (L : ℝ) (f : E → ℝ) (g : E → E) (x : ℕ → E) (xStar : E) (t : ℕ) :
    hbLyapunov L f g x xStar t =
      ‖(x 0 - xStar) - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s)‖ ^ 2 +
        (2 / L) * ((t : ℝ) + 1) * (f (x t) - f xStar) := by
  unfold hbLyapunov
  rfl

/-- Base inequality at `t = 0`: `hbLyapunov L f g x xStar 0 ≤ ‖x 0 - xStar‖ ^ 2`. -/
theorem hbLyapunov_zero_le {L : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : IsConvexQuadUpperBounded L f g xStar) :
    hbLyapunov L f g x xStar 0 ≤ ‖x 0 - xStar‖ ^ 2 := by
  rw [hbLyapunov_def, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, mul_one]
  have hnorm :
      ‖(x 0 - xStar) - (1 / L) • g (x 0)‖ ^ 2 =
        ‖x 0 - xStar‖ ^ 2 - 2 * ⟪x 0 - xStar, (1 / L) • g (x 0)⟫_ℝ +
          ‖(1 / L) • g (x 0)‖ ^ 2 :=
    norm_sub_sq_real (x 0 - xStar) ((1 / L) • g (x 0))
  have hinner : ⟪x 0 - xStar, (1 / L) • g (x 0)⟫_ℝ = (1 / L) * ⟪g (x 0), x 0 - xStar⟫_ℝ := by
    rw [inner_smul_right, real_inner_comm]
  have hgnorm : ‖(1 / L) • g (x 0)‖ ^ 2 = (1 / L) ^ 2 * ‖g (x 0)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L), mul_pow]
  have hqg := sub_add_div_norm_sq_le_inner hL hf (x 0)
  have hqg_mul :
      (2 / L) * (f (x 0) - f xStar + (1 / (2 * L)) * ‖g (x 0)‖ ^ 2) ≤
        (2 / L) * ⟪g (x 0), x 0 - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hqg (by positivity)
  have hLne : L ≠ 0 := hL.ne'
  have hcoeff : (2 / L) * (1 / (2 * L)) = (1 / L) ^ 2 := by field_simp [hLne]
  have hcoeff2 : 2 * (1 / L) = 2 / L := by ring
  rw [hnorm, hinner, hgnorm, mul_add] at *
  rw [← mul_assoc (2 / L) (1 / (2 * L)) (‖g (x 0)‖ ^ 2), hcoeff] at hqg_mul
  rw [← mul_assoc 2 (1 / L), hcoeff2]
  linarith

/-- One-step monotonicity of the Lyapunov potential along `IsHeavyBallQGSeq`:
`hbLyapunov L f g x xStar (t + 1) ≤ hbLyapunov L f g x xStar t`. -/
theorem hbLyapunov_succ_le {L : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : IsConvexQuadUpperBounded L f g xStar)
    (hx : IsHeavyBallQGSeq L g x) (t : ℕ) :
    hbLyapunov L f g x xStar (t + 1) ≤ hbLyapunov L f g x xStar t := by
  let z : E := (x 0 - xStar) - ∑ s ∈ Finset.range (t + 1), (1 / L) • g (x s)
  have hz_succ :
      (x 0 - xStar) - ∑ s ∈ Finset.range (t + 2), (1 / L) • g (x s) =
        z - (1 / L) • g (x (t + 1)) := by
    simp only [z, Finset.sum_range_succ]
    abel
  have hz_anchor :
      z = (x (t + 1) - xStar) + ((t : ℝ) + 1) • (x (t + 1) - x t) := by
    have ha : z = ((t : ℝ) + 2) • (x (t + 1) - xStar) - ((t : ℝ) + 1) • (x t - xStar) :=
      heavyBallQG_anchor_eq hx xStar t
    rw [ha]
    have hsplit : ((t : ℝ) + 2) • (x (t + 1) - xStar) =
        (x (t + 1) - xStar) + ((t : ℝ) + 1) • (x (t + 1) - xStar) := by
      have h1 : (t : ℝ) + 2 = 1 + ((t : ℝ) + 1) := by ring
      rw [h1, add_smul, one_smul]
    rw [hsplit, smul_sub, smul_sub, smul_sub]
    abel
  have hnorm :
      ‖z - (1 / L) • g (x (t + 1))‖ ^ 2 =
        ‖z‖ ^ 2 - (2 / L) * ⟪g (x (t + 1)), z⟫_ℝ + (1 / L) ^ 2 * ‖g (x (t + 1))‖ ^ 2 := by
    rw [norm_sub_sq_real z ((1 / L) • g (x (t + 1))), inner_smul_right, real_inner_comm,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L), mul_pow]
    ring
  have hinner_decomp :
      ⟪g (x (t + 1)), z⟫_ℝ =
        ⟪g (x (t + 1)), x (t + 1) - xStar⟫_ℝ +
          ((t : ℝ) + 1) * ⟪g (x (t + 1)), x (t + 1) - x t⟫_ℝ := by
    rw [hz_anchor, inner_add_right, inner_smul_right]
  have hqg := sub_add_div_norm_sq_le_inner hL hf (x (t + 1))
  have hconv_step : f (x (t + 1)) - f (x t) ≤ ⟪g (x (t + 1)), x (t + 1) - x t⟫_ℝ := by
    have hc := hf.1 (x (t + 1)) (x t)
    have hneg : ⟪g (x (t + 1)), x t - x (t + 1)⟫_ℝ = -⟪g (x (t + 1)), x (t + 1) - x t⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have ht1_nonneg : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
  have h2L_nonneg : (0 : ℝ) ≤ 2 / L := by positivity
  have hcomb :
      (f (x (t + 1)) - f xStar + (1 / (2 * L)) * ‖g (x (t + 1))‖ ^ 2) +
          ((t : ℝ) + 1) * (f (x (t + 1)) - f (x t)) ≤
        ⟪g (x (t + 1)), z⟫_ℝ := by
    rw [hinner_decomp]
    nlinarith [mul_le_mul_of_nonneg_left hconv_step ht1_nonneg]
  have hcomb_mul := mul_le_mul_of_nonneg_left hcomb h2L_nonneg
  have hLne : L ≠ 0 := hL.ne'
  have hcoeff : (2 / L) * (1 / (2 * L)) = (1 / L) ^ 2 := by field_simp [hLne]
  rw [hbLyapunov_def, hbLyapunov_def, hz_succ, hnorm]
  change ‖z‖ ^ 2 - (2 / L) * ⟪g (x (t + 1)), z⟫_ℝ + (1 / L) ^ 2 * ‖g (x (t + 1))‖ ^ 2 +
      (2 / L) * (((t + 1 : ℕ) : ℝ) + 1) * (f (x (t + 1)) - f xStar) ≤
    ‖z‖ ^ 2 + (2 / L) * ((t : ℝ) + 1) * (f (x t) - f xStar)
  push_cast
  nlinarith

/-- Global Lyapunov upper bound: for every `T : ℕ`,
`hbLyapunov L f g x xStar T ≤ ‖x 0 - xStar‖ ^ 2`. -/
theorem hbLyapunov_le {L : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : IsConvexQuadUpperBounded L f g xStar)
    (hx : IsHeavyBallQGSeq L g x) :
    ∀ T : ℕ, hbLyapunov L f g x xStar T ≤ ‖x 0 - xStar‖ ^ 2
  | 0 => hbLyapunov_zero_le hL hf
  | T + 1 => (hbLyapunov_succ_le hL hf hx T).trans (hbLyapunov_le hL hf hx T)

/-- Worst-case convergence rate of the Heavy-Ball method on convex
`L`-quadratically upper bounded (`L-QG^+`) functions: for every `T : ℕ`,
`f (x T) - f xStar ≤ L * ‖x 0 - xStar‖ ^ 2 / (2 * ((T : ℝ) + 1))`. -/
theorem heavyBallQG_suboptimality_rate {L : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : IsConvexQuadUpperBounded L f g xStar)
    (hx : IsHeavyBallQGSeq L g x) (T : ℕ) :
    f (x T) - f xStar ≤ L * ‖x 0 - xStar‖ ^ 2 / (2 * ((T : ℝ) + 1)) := by
  have hlyap := hbLyapunov_le hL hf hx T
  rw [hbLyapunov_def] at hlyap
  have hnorm_nonneg :
      0 ≤ ‖(x 0 - xStar) - ∑ s ∈ Finset.range (T + 1), (1 / L) • g (x s)‖ ^ 2 :=
    sq_nonneg _
  have hscaled : (2 / L) * ((T : ℝ) + 1) * (f (x T) - f xStar) ≤ ‖x 0 - xStar‖ ^ 2 := by
    linarith
  have hden_pos : (0 : ℝ) < 2 * ((T : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hscaled hL.le
  have hLne : L ≠ 0 := hL.ne'
  have hsimp : L * ((2 / L) * ((T : ℝ) + 1) * (f (x T) - f xStar)) =
      (f (x T) - f xStar) * (2 * ((T : ℝ) + 1)) := by
    field_simp [hLne]
  linarith

end HeavyBallQG

/-! ### Strict class separation and concrete trajectory witnesses -/

section Witnesses

/-- Nondifferentiable hinge function `x ↦ max 0 (x - 1 / 2)` on `ℝ`, witnessing that the convex
`1-QG^+` class strictly contains `1`-smooth (indeed all `L`-smooth) convex functions. -/
private noncomputable def hingeObj (x : ℝ) : ℝ := max 0 (x - 1 / 2)

/-- Subgradient selection for `hingeObj`. -/
private noncomputable def hingeSubgrad (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

private lemma isConvexQuadUpperBounded_hingeObj :
    IsConvexQuadUpperBounded 1 hingeObj hingeSubgrad 0 := by
  rw [isConvexQuadUpperBounded_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [hingeObj, hingeSubgrad, RCLike.inner_apply, conj_trivial]
    split_ifs with hx
    · rw [max_eq_left (by linarith : x - 1 / 2 ≤ 0)]
      simp
    · push Not at hx
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ x - 1 / 2)]
      have hle : y - 1 / 2 ≤ max 0 (y - 1 / 2) := le_max_right 0 (y - 1 / 2)
      linarith
  · simp only [hingeObj, sub_zero, Real.norm_eq_abs, sq_abs]
    rw [max_eq_left (by norm_num : (0 : ℝ) - 1 / 2 ≤ 0), sub_zero]
    refine max_le (by positivity) ?_
    nlinarith [sq_nonneg (x - 1)]

private lemma not_differentiableAt_hingeObj : ¬ DifferentiableAt ℝ hingeObj (1 / 2) := by
  intro hd
  have hc : HasDerivAt hingeObj (deriv hingeObj (1 / 2)) (1 / 2) := hd.hasDerivAt
  have hleft : HasDerivWithinAt hingeObj 0 (Set.Iic (1 / 2)) (1 / 2) := by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Iic (1 / 2)) (1 / 2) :=
      hasDerivWithinAt_const (1 / 2) (Set.Iic (1 / 2)) (0 : ℝ)
    refine hconst.congr (fun x hx ↦ ?_) ?_
    · exact max_eq_left (by linarith [Set.mem_Iic.mp hx])
    · exact max_eq_left (by norm_num)
  have hright : HasDerivWithinAt hingeObj 1 (Set.Ici (1 / 2)) (1 / 2) := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ x - 1 / 2) 1 (Set.Ici (1 / 2)) (1 / 2) :=
      (hasDerivWithinAt_id (1 / 2) (Set.Ici (1 / 2))).sub_const (1 / 2)
    refine hlin.congr (fun x hx ↦ ?_) ?_
    · exact max_eq_right (by linarith [Set.mem_Ici.mp hx])
    · exact max_eq_right (by norm_num)
  have hc0 : deriv hingeObj (1 / 2) = 0 :=
    (uniqueDiffWithinAt_Iic (1 / 2)).eq_deriv (Set.Iic (1 / 2)) (hc.hasDerivWithinAt) hleft
  have hc1 : deriv hingeObj (1 / 2) = 1 :=
    (uniqueDiffWithinAt_Ici (1 / 2)).eq_deriv (Set.Ici (1 / 2)) (hc.hasDerivWithinAt) hright
  linarith

/-- Strict inclusion of `L`-smooth convex functions in the convex `L-QG^+` class: there exist
`f, g : ℝ → ℝ` satisfying `IsConvexQuadUpperBounded 1 f g 0` such that `f` is not differentiable
at `1 / 2` (and hence is not `L`-smooth for any `L : ℝ`). -/
theorem exists_convexQuadUpperBounded_not_smooth :
    ∃ f g : ℝ → ℝ,
      IsConvexQuadUpperBounded 1 f g 0 ∧
        ¬ DifferentiableAt ℝ f (1 / 2) ∧
        ∀ (L : ℝ) (g' : ℝ → ℝ),
          ¬ ((∀ x : ℝ, HasFDerivAt f (innerSL ℝ (g' x)) x) ∧
              ∀ x y : ℝ, f y ≤ f x + ⟪g' x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) := by
  refine ⟨hingeObj, hingeSubgrad, isConvexQuadUpperBounded_hingeObj,
    not_differentiableAt_hingeObj, fun _ g' h ↦ ?_⟩
  exact not_differentiableAt_hingeObj (h.1 (1 / 2)).differentiableAt

/-- Concrete Heavy-Ball trajectory witness on the nondifferentiable convex `1-QG^+` hinge function
starting at `x₀ = 1`, verifying `x 0 = 1`, `x 1 = 1 / 2`, `x 2 = 0`, and the worst-case bound
at every `T : ℕ`. -/
theorem exists_heavyBallQG_nonsmooth_trajectory :
    ∃ (f g : ℝ → ℝ) (x : ℕ → ℝ),
      IsConvexQuadUpperBounded 1 f g 0 ∧
        ¬ DifferentiableAt ℝ f (1 / 2) ∧
        IsHeavyBallQGSeq 1 g x ∧
        x 0 = 1 ∧ x 1 = 1 / 2 ∧ x 2 = 0 ∧
        ∀ T : ℕ, f (x T) - f 0 ≤ 1 / (2 * ((T : ℝ) + 1)) := by
  let x : ℕ → ℝ := heavyBallQGSeq 1 hingeSubgrad 1
  have hx : IsHeavyBallQGSeq 1 hingeSubgrad x :=
    isHeavyBallQGSeq_heavyBallQGSeq 1 hingeSubgrad 1
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 1 / 2 := by
    have h := heavyBallQGSeq_succ 1 hingeSubgrad 1 0
    change x 1 = (((0 + 1 : ℕ) : ℝ) / ((0 + 2 : ℕ) : ℝ)) • x 0 +
      (1 / ((0 + 2 : ℕ) : ℝ)) • 1 -
      (1 / ((0 + 2 : ℕ) : ℝ)) • ∑ s ∈ Finset.range (0 + 1), (1 / 1 : ℝ) • hingeSubgrad (x s) at h
    rw [h, Finset.sum_range_one, hx0]
    norm_num [hingeSubgrad]
  have hx2 : x 2 = 0 := by
    have h := heavyBallQGSeq_succ 1 hingeSubgrad 1 1
    change x 2 = (((1 + 1 : ℕ) : ℝ) / ((1 + 2 : ℕ) : ℝ)) • x 1 +
      (1 / ((1 + 2 : ℕ) : ℝ)) • 1 -
      (1 / ((1 + 2 : ℕ) : ℝ)) • ∑ s ∈ Finset.range (1 + 1), (1 / 1 : ℝ) • hingeSubgrad (x s) at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_one, hx0, hx1]
    norm_num [hingeSubgrad]
  refine ⟨hingeObj, hingeSubgrad, x, isConvexQuadUpperBounded_hingeObj,
    not_differentiableAt_hingeObj, hx, hx0, hx1, hx2, fun T ↦ ?_⟩
  have hrate := heavyBallQG_suboptimality_rate zero_lt_one isConvexQuadUpperBounded_hingeObj hx T
  rw [hx0, sub_zero, Real.norm_eq_abs, abs_one, one_pow, mul_one] at hrate
  exact hrate

/-- Concrete two-dimensional Heavy-Ball witness on `EuclideanSpace ℝ (Fin 2)` for the anisotropic
convex `2-QG^+` quadratic `f (u, v) = u ^ 2 + (1 / 2) * v ^ 2`, verifying the first two iterates
from `x₀ = (1, 1)` and the worst-case suboptimality bound `2 / ((T : ℝ) + 1)`. -/
theorem exists_heavyBallQG_euclidean_fin2_trajectory :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsConvexQuadUpperBounded 2 f g 0 ∧
        IsHeavyBallQGSeq 2 g x ∧
        x 0 = WithLp.toLp 2 ![1, 1] ∧
        x 1 = WithLp.toLp 2 ![1 / 2, 3 / 4] ∧
        ∀ T : ℕ, f (x T) - f 0 ≤ 2 / ((T : ℝ) + 1) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0 ^ 2 + (1 / 2) * v 1 ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![2 * v 0, v 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hqg : IsConvexQuadUpperBounded 2 f g 0 := by
    rw [isConvexQuadUpperBounded_iff]
    refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
    · have hinner : ⟪g u, v - u⟫_ℝ = 2 * u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [g]
        ring
      simp only [f]
      rw [hinner]
      nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
    · have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [f, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, sub_zero]
      rw [hnorm]
      nlinarith [sq_nonneg (v 1)]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := heavyBallQGSeq 2 g x₀
  have hx : IsHeavyBallQGSeq 2 g x := isHeavyBallQGSeq_heavyBallQGSeq 2 g x₀
  have hx0 : x 0 = x₀ := rfl
  have hx1 : x 1 = WithLp.toLp 2 ![1 / 2, 3 / 4] := by
    have h := heavyBallQGSeq_succ 2 g x₀ 0
    change x 1 = (((0 + 1 : ℕ) : ℝ) / ((0 + 2 : ℕ) : ℝ)) • x 0 +
      (1 / ((0 + 2 : ℕ) : ℝ)) • x₀ -
      (1 / ((0 + 2 : ℕ) : ℝ)) • ∑ s ∈ Finset.range (0 + 1), (1 / 2 : ℝ) • g (x s) at h
    rw [h, Finset.sum_range_one, hx0]
    ext i
    fin_cases i <;> simp [x₀, g] ; norm_num
  have hx0_norm : ‖x₀ - 0‖ ^ 2 = 2 := by
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [x₀]
    norm_num
  refine ⟨f, g, x, hqg, hx, hx0, hx1, fun T ↦ ?_⟩
  have hrate := heavyBallQG_suboptimality_rate zero_lt_two hqg hx T
  rw [hx0, hx0_norm] at hrate
  have hsim : (2 : ℝ) * 2 / (2 * ((T : ℝ) + 1)) = 2 / ((T : ℝ) + 1) := by
    have hTne : (T : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hTne]
  linarith

end Witnesses

end Papers.arxiv_2310_02015
