module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Maximum Modulus Principle and Square Domains in the Complex Plane

This module formalizes the complex-analytic and geometric domain foundations for rootfinding of
analytic functions on square domains in the complex plane:

1. **Maximum modulus principle on compact sets and domains**:
   - `Complex.exists_mem_frontier_isMaxOn_norm_of_isCompact`: for any nonempty compact set
     `D ⊆ ℂ` and any `f : ℂ → ℂ` continuous on `D` and complex differentiable on `interior D`,
     `‖f ·‖` attains its maximum over `D` at a boundary point in `frontier D`.
   - `Complex.not_isMaxOn_norm_of_mem_interior` and
     `Complex.exists_mem_frontier_isMaxOn_norm_and_lt_of_nonconstant`: when `interior D` is
     nonempty and preconnected, `D ⊆ closure (interior D)`, and `f` is nonconstant on `D`, no
     interior point maximizes `‖f ·‖` on `D` and every interior value is strictly dominated by a
     boundary value.
   - `Complex.exists_mem_frontier_isMaxOn_norm_sub_eval` and
     `Complex.norm_sub_eval_le_of_frontier_le`: polynomial approximation error `‖f z - p.eval z‖`
     on a compact set `D` attains its maximum on `frontier D`, so uniform boundary bounds extend
     automatically across `D`.

2. **Axis-aligned square domains, affine scaling, and dyadic subdivision**:
   - `Complex.squareDomain`, `Complex.unitSquare`, `Complex.extendedSquareDomain`, and
     `Complex.squareAffine`: closed squares centered at `z₀` of side length `2 * l`, the reference
     square `Ω = [-1, 1] ×ℂ [-1, 1]`, open `δ`-extended squares of side length
     `2 * l * (1 + δ)`, and the affine map `w ↦ l * w + z₀`.
   - Compactness, closedness, convexity, preconnectedness, interior, closure-of-interior, and
     boundary characterizations (`Complex.isClosed_squareDomain`,
     `Complex.isCompact_squareDomain`, `Complex.squareDomain_nonempty`,
     `Complex.convex_squareDomain`, `Complex.isPreconnected_squareDomain`,
     `Complex.interior_squareDomain`, `Complex.interior_squareDomain_nonempty`,
     `Complex.convex_interior_squareDomain`, `Complex.isPreconnected_interior_squareDomain`,
     `Complex.closure_interior_squareDomain`, `Complex.mem_frontier_squareDomain_iff`), together
     with affine bijections (`Complex.bijOn_squareAffine_unitSquare`,
     `Complex.bijOn_squareAffine_interior_unitSquare`,
     `Complex.bijOn_squareAffine_frontier_unitSquare`,
     `Complex.bijOn_squareAffine_extendedSquareDomain`) and regularity transfer
     (`Complex.continuousOn_comp_squareAffine`,
     `Complex.differentiableOn_interior_unitSquare_comp_squareAffine`).
   - `Complex.subSquareCenter` and `Complex.squareDomain_eq_iUnion_subSquare`: adaptive
     four-subsquare dyadic subdivision of `squareDomain z₀ l` into four congruent squares of
     half-side `l / 2`, plus the concrete non-vacuity witness
     `Complex.exists_mem_frontier_unitSquare_isMaxOn_sq_add_one`.

## Main declarations

- `Complex.exists_mem_frontier_isMaxOn_norm_of_isCompact`
- `Complex.not_isMaxOn_norm_of_mem_interior`
- `Complex.exists_mem_frontier_isMaxOn_norm_and_lt_of_nonconstant`
- `Complex.exists_mem_frontier_isMaxOn_norm_sub_eval`
- `Complex.norm_sub_eval_le_of_frontier_le`
- `Complex.squareDomain`, `Complex.unitSquare`, `Complex.extendedSquareDomain`
- `Complex.squareAffine`, `Complex.re_squareAffine`, `Complex.im_squareAffine`,
  `Complex.squareAffine_injective`
- `Complex.isClosed_squareDomain`, `Complex.isCompact_squareDomain`,
  `Complex.interior_squareDomain`, `Complex.closure_interior_squareDomain`,
  `Complex.mem_frontier_squareDomain_iff`
- `Complex.bijOn_squareAffine_unitSquare`, `Complex.bijOn_squareAffine_interior_unitSquare`,
  `Complex.bijOn_squareAffine_frontier_unitSquare`,
  `Complex.bijOn_squareAffine_extendedSquareDomain`
- `Complex.continuousOn_comp_squareAffine`,
  `Complex.differentiableOn_interior_unitSquare_comp_squareAffine`
- `Complex.subSquareCenter`, `Complex.squareDomain_eq_iUnion_subSquare`
- `Complex.exists_mem_frontier_unitSquare_isMaxOn_sq_add_one`

## Source correspondence

- `\label{thm:max}` (`main.tex`, lines 270–273):
  `Complex.exists_mem_frontier_isMaxOn_norm_of_isCompact`,
  `Complex.not_isMaxOn_norm_of_mem_interior`,
  `Complex.exists_mem_frontier_isMaxOn_norm_and_lt_of_nonconstant`.
- `\label{sec:algorithm}`, `\label{alg:nadap_root}`
  (`main.tex`, lines 1031–1188):
  `Complex.squareDomain`, `Complex.unitSquare`, `Complex.extendedSquareDomain`,
  `Complex.squareAffine`, `Complex.exists_mem_frontier_isMaxOn_norm_sub_eval`,
  `Complex.norm_sub_eval_le_of_frontier_le`, `Complex.bijOn_squareAffine_unitSquare`,
  `Complex.bijOn_squareAffine_extendedSquareDomain`,
  `Complex.continuousOn_comp_squareAffine`,
  `Complex.differentiableOn_interior_unitSquare_comp_squareAffine`.
- `\label{sec:adap}`, `\label{alg:adap_root}`
  (`main.tex`, lines 1234–1299 and 1754–1756):
  `Complex.subSquareCenter`, `Complex.squareDomain_eq_iUnion_subSquare`.

## Formalization Notes

None.
-/

public section

namespace Complex

/-! ### Maximum modulus principle on compact domains -/

/-- If `D ⊆ ℂ` is nonempty and compact, and `f : ℂ → ℂ` is continuous on `D` and complex
differentiable on `interior D`, then `‖f ·‖` attains its maximum on `D` at some point of
`frontier D`. -/
theorem exists_mem_frontier_isMaxOn_norm_of_isCompact {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsCompact D) (hne : D.Nonempty) (hcont : ContinuousOn f D)
    (hdiff : DifferentiableOn ℂ f (interior D)) :
    ∃ z ∈ frontier D, IsMaxOn (fun w ↦ ‖f w‖) D z := by
  obtain ⟨w, hwD, hle⟩ := hD.exists_isMaxOn hne hcont.norm
  have hw_union : w ∈ interior D ∪ frontier D := by
    rwa [← hD.isClosed.closure_eq, closure_eq_interior_union_frontier] at hwD
  rcases hw_union with hw_int | hw_front
  · have hint_ne : interior D ≠ Set.univ :=
      ne_top_of_le_ne_top hD.ne_univ interior_subset
    obtain ⟨z, hz_int, hzw⟩ := exists_mem_frontier_infDist_compl_eq_dist hw_int hint_ne
    have hball_sub : Metric.ball w (dist z w) ⊆ interior D := by
      rw [dist_comm, ← hzw]
      exact Metric.ball_infDist_compl_subset
    have hcl_sub : closure (Metric.ball w (dist z w)) ⊆ D :=
      (closure_mono (hball_sub.trans interior_subset)).trans_eq hD.isClosed.closure_eq
    have hd : DiffContOnCl ℂ f (Metric.ball w (dist z w)) :=
      ⟨hdiff.mono hball_sub, hcont.mono hcl_sub⟩
    have hnorm_eq : ‖f z‖ = ‖f w‖ :=
      norm_eq_norm_of_isMaxOn_of_ball_subset hd
        (hle.of_subset (hball_sub.trans interior_subset)) Set.Subset.rfl
    exact ⟨z, frontier_interior_subset hz_int, fun ζ hζ ↦ (hle hζ).out.trans_eq hnorm_eq.symm⟩
  · exact ⟨w, hw_front, hle⟩

/-- If `interior D` is preconnected, `D ⊆ closure (interior D)`, and `f : ℂ → ℂ` is continuous on
`D`, complex differentiable on `interior D`, and nonconstant on `D`, then `‖f ·‖` cannot attain
its maximum over `D` at any point `w ∈ interior D`. -/
theorem not_isMaxOn_norm_of_mem_interior {D : Set ℂ} {f : ℂ → ℂ}
    (hconn : IsPreconnected (interior D)) (hcl : D ⊆ closure (interior D))
    (hcont : ContinuousOn f D) (hdiff : DifferentiableOn ℂ f (interior D))
    (hnc : ¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) D)
    {w : ℂ} (hw : w ∈ interior D) :
    ¬ IsMaxOn (fun ζ ↦ ‖f ζ‖) D w := by
  intro hw_max
  have heq_int : Set.EqOn f (Function.const ℂ (f w)) (interior D) :=
    eqOn_of_isPreconnected_of_isMaxOn_norm hconn isOpen_interior hdiff hw
      (hw_max.of_subset interior_subset)
  exact hnc ⟨f w, heq_int.of_subset_closure hcont continuousOn_const interior_subset hcl⟩

/-- On a compact set `D ⊆ ℂ` with nonempty preconnected interior satisfying
`D ⊆ closure (interior D)`, the modulus of any nonconstant function `f : ℂ → ℂ` continuous on `D`
and complex differentiable on `interior D` attains its maximum on `frontier D` and strictly
exceeds its value at every interior point. -/
theorem exists_mem_frontier_isMaxOn_norm_and_lt_of_nonconstant {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsCompact D) (hconn : IsPreconnected (interior D))
    (hine : (interior D).Nonempty) (hcl : D ⊆ closure (interior D))
    (hcont : ContinuousOn f D) (hdiff : DifferentiableOn ℂ f (interior D))
    (hnc : ¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) D) :
    (∃ z ∈ frontier D, IsMaxOn (fun w ↦ ‖f w‖) D z) ∧
      ∀ w ∈ interior D, ∃ z ∈ frontier D, ‖f w‖ < ‖f z‖ := by
  obtain ⟨z, hz_front, hz_max⟩ :=
    exists_mem_frontier_isMaxOn_norm_of_isCompact hD (hine.mono interior_subset) hcont hdiff
  refine ⟨⟨z, hz_front, hz_max⟩, fun w hw ↦ ⟨z, hz_front, ?_⟩⟩
  refine lt_of_le_of_ne (hz_max (interior_subset hw)) fun h_eq ↦ ?_
  refine not_isMaxOn_norm_of_mem_interior hconn hcl hcont hdiff hnc hw ?_
  intro ζ hζ
  exact (hz_max hζ).out.trans_eq h_eq.symm

/-- For any nonempty compact set `D ⊆ ℂ`, polynomial `p : Polynomial ℂ`, and `f : ℂ → ℂ`
continuous on `D` and complex differentiable on `interior D`, the approximation error
`z ↦ ‖f z - p.eval z‖` attains its maximum over `D` on `frontier D`. -/
theorem exists_mem_frontier_isMaxOn_norm_sub_eval {D : Set ℂ} {f : ℂ → ℂ}
    (p : Polynomial ℂ) (hD : IsCompact D) (hne : D.Nonempty)
    (hcont : ContinuousOn f D) (hdiff : DifferentiableOn ℂ f (interior D)) :
    ∃ ζ ∈ frontier D, IsMaxOn (fun z ↦ ‖f z - p.eval z‖) D ζ :=
  exists_mem_frontier_isMaxOn_norm_of_isCompact hD hne
    (hcont.sub p.differentiableOn.continuousOn) (hdiff.sub p.differentiableOn)

/-- If `D ⊆ ℂ` is compact, `f : ℂ → ℂ` is continuous on `D` and complex differentiable on
`interior D`, and a polynomial `p : Polynomial ℂ` approximates `f` within `ε` on `frontier D`,
then `‖f z - p.eval z‖ ≤ ε` for every `z ∈ D`. -/
theorem norm_sub_eval_le_of_frontier_le {D : Set ℂ} {f : ℂ → ℂ} {ε : ℝ}
    (p : Polynomial ℂ) (hD : IsCompact D) (hcont : ContinuousOn f D)
    (hdiff : DifferentiableOn ℂ f (interior D))
    (hbound : ∀ ζ ∈ frontier D, ‖f ζ - p.eval ζ‖ ≤ ε) :
    ∀ z ∈ D, ‖f z - p.eval z‖ ≤ ε := by
  intro z hz
  obtain ⟨ζ, hζ_front, hζ_max⟩ :=
    exists_mem_frontier_isMaxOn_norm_sub_eval p hD ⟨z, hz⟩ hcont hdiff
  exact (hζ_max hz).out.trans (hbound ζ hζ_front)

/-! ### Square domains, extended squares, and affine scaling -/

/-- The closed axis-aligned square domain in `ℂ` centered at `z₀` with side length `2 * l`
(half-side `l`), consisting of all `z : ℂ` with `|z.re - z₀.re| ≤ l` and
`|z.im - z₀.im| ≤ l`. -/
def squareDomain (z₀ : ℂ) (l : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - z₀.re| ≤ l ∧ |z.im - z₀.im| ≤ l}

theorem squareDomain_def (z₀ : ℂ) (l : ℝ) :
    squareDomain z₀ l = {z : ℂ | |z.re - z₀.re| ≤ l ∧ |z.im - z₀.im| ≤ l} := by
  rfl

@[simp, grind =]
theorem mem_squareDomain_iff {z₀ : ℂ} {l : ℝ} {z : ℂ} :
    z ∈ squareDomain z₀ l ↔ |z.re - z₀.re| ≤ l ∧ |z.im - z₀.im| ≤ l := by
  rfl

/-- The reference closed square `Ω = squareDomain 0 1` in `ℂ` centered at the origin with side
length `2`. -/
def unitSquare : Set ℂ :=
  squareDomain 0 1

theorem unitSquare_def : unitSquare = squareDomain 0 1 := by
  rfl

@[simp, grind =]
theorem mem_unitSquare_iff {z : ℂ} :
    z ∈ unitSquare ↔ |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  simp [unitSquare_def]

/-- The open `δ`-extended square domain around `squareDomain z₀ l` of side length
`2 * l * (1 + δ)`, consisting of all `z : ℂ` with `|z.re - z₀.re| < l * (1 + δ)` and
`|z.im - z₀.im| < l * (1 + δ)`. -/
def extendedSquareDomain (z₀ : ℂ) (l δ : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - z₀.re| < l * (1 + δ) ∧ |z.im - z₀.im| < l * (1 + δ)}

theorem extendedSquareDomain_def (z₀ : ℂ) (l δ : ℝ) :
    extendedSquareDomain z₀ l δ =
      {z : ℂ | |z.re - z₀.re| < l * (1 + δ) ∧ |z.im - z₀.im| < l * (1 + δ)} := by
  rfl

@[simp, grind =]
theorem mem_extendedSquareDomain_iff {z₀ : ℂ} {l δ : ℝ} {z : ℂ} :
    z ∈ extendedSquareDomain z₀ l δ ↔
      |z.re - z₀.re| < l * (1 + δ) ∧ |z.im - z₀.im| < l * (1 + δ) := by
  rfl

/-- Characterization of membership in the `δ`-extension of the reference square `unitSquare`. -/
theorem mem_extendedSquareDomain_zero_one_iff {δ : ℝ} {z : ℂ} :
    z ∈ extendedSquareDomain 0 1 δ ↔ |z.re| < 1 + δ ∧ |z.im| < 1 + δ := by
  simp

/-- Every open `δ`-extended square domain is open in `ℂ`. -/
theorem isOpen_extendedSquareDomain (z₀ : ℂ) (l δ : ℝ) :
    IsOpen (extendedSquareDomain z₀ l δ) := by
  have hre : IsOpen {z : ℂ | |z.re - z₀.re| < l * (1 + δ)} :=
    isOpen_lt ((continuous_re.sub continuous_const).abs) continuous_const
  have him : IsOpen {z : ℂ | |z.im - z₀.im| < l * (1 + δ)} :=
    isOpen_lt ((continuous_im.sub continuous_const).abs) continuous_const
  exact hre.inter him

/-- When `0 < l` and `0 < δ`, the closed square `squareDomain z₀ l` is contained in its open
`δ`-extension `extendedSquareDomain z₀ l δ`. -/
theorem squareDomain_subset_extendedSquareDomain {z₀ : ℂ} {l δ : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) :
    squareDomain z₀ l ⊆ extendedSquareDomain z₀ l δ := by
  intro z hz
  have hlt : l < l * (1 + δ) := by linarith [mul_pos hl hδ]
  exact ⟨hz.1.trans_lt hlt, hz.2.trans_lt hlt⟩

/-- The affine scaling-and-translation map `w ↦ l * w + z₀` sending `unitSquare` to
`squareDomain z₀ l`. -/
def squareAffine (z₀ : ℂ) (l : ℝ) (w : ℂ) : ℂ :=
  (l : ℂ) * w + z₀

theorem squareAffine_def (z₀ : ℂ) (l : ℝ) :
    squareAffine z₀ l = fun w ↦ (l : ℂ) * w + z₀ := by
  rfl

@[simp, grind =]
theorem squareAffine_apply (z₀ : ℂ) (l : ℝ) (w : ℂ) :
    squareAffine z₀ l w = (l : ℂ) * w + z₀ := by
  rfl

/-- Real part of `squareAffine z₀ l w`. -/
theorem re_squareAffine (z₀ : ℂ) (l : ℝ) (w : ℂ) :
    (squareAffine z₀ l w).re = l * w.re + z₀.re := by
  simp

/-- Imaginary part of `squareAffine z₀ l w`. -/
theorem im_squareAffine (z₀ : ℂ) (l : ℝ) (w : ℂ) :
    (squareAffine z₀ l w).im = l * w.im + z₀.im := by
  simp

/-- For `l ≠ 0`, the affine map `squareAffine z₀ l` is injective on `ℂ`. -/
theorem squareAffine_injective {z₀ : ℂ} {l : ℝ} (hl : l ≠ 0) :
    Function.Injective (squareAffine z₀ l) := by
  intro w₁ w₂ h
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl
  exact mul_left_cancel₀ hl' (add_right_cancel h)

/-! ### Topological and geometric properties of `squareDomain` -/

private lemma squareDomain_eq_reProdIm (z₀ : ℂ) (l : ℝ) :
    squareDomain z₀ l =
      Set.Icc (z₀.re - l) (z₀.re + l) ×ℂ Set.Icc (z₀.im - l) (z₀.im + l) := by
  ext z
  simp only [mem_squareDomain_iff, mem_reProdIm, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every closed square domain `squareDomain z₀ l` is closed in `ℂ`. -/
theorem isClosed_squareDomain (z₀ : ℂ) (l : ℝ) : IsClosed (squareDomain z₀ l) := by
  rw [squareDomain_eq_reProdIm]
  exact isClosed_Icc.reProdIm isClosed_Icc

/-- Every closed square domain `squareDomain z₀ l` is compact in `ℂ`. -/
theorem isCompact_squareDomain (z₀ : ℂ) (l : ℝ) : IsCompact (squareDomain z₀ l) := by
  rw [squareDomain_eq_reProdIm]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- When `0 ≤ l`, the square domain `squareDomain z₀ l` is nonempty (containing its center
`z₀`). -/
theorem squareDomain_nonempty {z₀ : ℂ} {l : ℝ} (hl : 0 ≤ l) :
    (squareDomain z₀ l).Nonempty :=
  ⟨z₀, by simp [hl]⟩

/-- Every square domain `squareDomain z₀ l` is convex over `ℝ`. -/
theorem convex_squareDomain (z₀ : ℂ) (l : ℝ) : Convex ℝ (squareDomain z₀ l) := by
  rw [squareDomain_eq_reProdIm]
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage equivRealProdLm.toLinearMap

/-- Every square domain `squareDomain z₀ l` is preconnected. -/
theorem isPreconnected_squareDomain (z₀ : ℂ) (l : ℝ) : IsPreconnected (squareDomain z₀ l) :=
  (convex_squareDomain z₀ l).isPreconnected

/-- The interior of `squareDomain z₀ l` is the open square defined by strict coordinate bounds
`|z.re - z₀.re| < l` and `|z.im - z₀.im| < l`. -/
theorem interior_squareDomain (z₀ : ℂ) (l : ℝ) :
    interior (squareDomain z₀ l) = {z : ℂ | |z.re - z₀.re| < l ∧ |z.im - z₀.im| < l} := by
  rw [squareDomain_eq_reProdIm, interior_reProdIm, interior_Icc, interior_Icc]
  ext z
  simp only [mem_reProdIm, Set.mem_Ioo, Set.mem_ofPred_eq, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For `0 < l`, the interior of `squareDomain z₀ l` is nonempty (containing `z₀`). -/
theorem interior_squareDomain_nonempty {z₀ : ℂ} {l : ℝ} (hl : 0 < l) :
    (interior (squareDomain z₀ l)).Nonempty := by
  refine ⟨z₀, ?_⟩
  rw [interior_squareDomain]
  simp [hl]

/-- The interior of `squareDomain z₀ l` is convex over `ℝ`. -/
theorem convex_interior_squareDomain (z₀ : ℂ) (l : ℝ) :
    Convex ℝ (interior (squareDomain z₀ l)) :=
  (convex_squareDomain z₀ l).interior

/-- The interior of `squareDomain z₀ l` is preconnected. -/
theorem isPreconnected_interior_squareDomain (z₀ : ℂ) (l : ℝ) :
    IsPreconnected (interior (squareDomain z₀ l)) :=
  (convex_interior_squareDomain z₀ l).isPreconnected

/-- For `0 < l`, `squareDomain z₀ l` equals the closure of its interior. -/
theorem closure_interior_squareDomain {z₀ : ℂ} {l : ℝ} (hl : 0 < l) :
    closure (interior (squareDomain z₀ l)) = squareDomain z₀ l := by
  have hne_re : z₀.re - l ≠ z₀.re + l := by linarith
  have hne_im : z₀.im - l ≠ z₀.im + l := by linarith
  rw [squareDomain_eq_reProdIm, interior_reProdIm, interior_Icc, interior_Icc, closure_reProdIm,
    closure_Ioo hne_re, closure_Ioo hne_im]

/-- A point `z : ℂ` lies on `frontier (squareDomain z₀ l)` if and only if it lies in the square
and at least one of `|z.re - z₀.re|` or `|z.im - z₀.im|` equals `l`. -/
theorem mem_frontier_squareDomain_iff {z₀ : ℂ} {l : ℝ} {z : ℂ} :
    z ∈ frontier (squareDomain z₀ l) ↔
      (|z.re - z₀.re| = l ∧ |z.im - z₀.im| ≤ l) ∨
        (|z.re - z₀.re| ≤ l ∧ |z.im - z₀.im| = l) := by
  rw [(isClosed_squareDomain z₀ l).frontier_eq, Set.mem_sdiff, interior_squareDomain,
    mem_squareDomain_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hre, him⟩, hnot⟩
    rcases lt_or_eq_of_le hre with hre_lt | hre_eq
    · refine Or.inr ⟨hre, le_antisymm him (not_lt.mp fun him_lt ↦ hnot ⟨hre_lt, him_lt⟩)⟩
    · exact Or.inl ⟨hre_eq, him⟩
  · rintro (⟨hre_eq, him⟩ | ⟨hre, him_eq⟩)
    · exact ⟨⟨hre_eq.le, him⟩, fun ⟨hre_lt, _⟩ ↦ hre_lt.ne hre_eq⟩
    · exact ⟨⟨hre, him_eq.le⟩, fun ⟨_, him_lt⟩ ↦ him_lt.ne him_eq⟩

/-! ### Affine bijections and analyticity transfer -/

private lemma abs_sub_squareAffine_re {z₀ : ℂ} {l : ℝ} (hl : 0 < l) (w : ℂ) :
    |(squareAffine z₀ l w).re - z₀.re| = l * |w.re| := by
  rw [re_squareAffine, add_sub_cancel_right, abs_mul, abs_of_pos hl]

private lemma abs_sub_squareAffine_im {z₀ : ℂ} {l : ℝ} (hl : 0 < l) (w : ℂ) :
    |(squareAffine z₀ l w).im - z₀.im| = l * |w.im| := by
  rw [im_squareAffine, add_sub_cancel_right, abs_mul, abs_of_pos hl]

/-- For `0 < l`, `squareAffine z₀ l w` lies in `squareDomain z₀ l` if and only if `w` lies in
`unitSquare`. -/
theorem squareAffine_mem_squareDomain_iff {z₀ : ℂ} {l : ℝ} (hl : 0 < l) {w : ℂ} :
    squareAffine z₀ l w ∈ squareDomain z₀ l ↔ w ∈ unitSquare := by
  simp only [mem_squareDomain_iff, mem_unitSquare_iff, abs_sub_squareAffine_re hl,
    abs_sub_squareAffine_im hl, mul_le_iff_le_one_right hl]

/-- For `0 < l`, `squareAffine z₀ l w` lies in `interior (squareDomain z₀ l)` if and only if `w`
lies in `interior unitSquare`. -/
theorem squareAffine_mem_interior_squareDomain_iff {z₀ : ℂ} {l : ℝ} (hl : 0 < l) {w : ℂ} :
    squareAffine z₀ l w ∈ interior (squareDomain z₀ l) ↔ w ∈ interior unitSquare := by
  rw [unitSquare_def, interior_squareDomain, interior_squareDomain]
  simp only [Set.mem_ofPred_eq, zero_re, sub_zero, zero_im, abs_sub_squareAffine_re hl,
    abs_sub_squareAffine_im hl, mul_lt_iff_lt_one_right hl]

/-- For `0 < l`, `squareAffine z₀ l w` lies on `frontier (squareDomain z₀ l)` if and only if `w`
lies on `frontier unitSquare`. -/
theorem squareAffine_mem_frontier_squareDomain_iff {z₀ : ℂ} {l : ℝ} (hl : 0 < l) {w : ℂ} :
    squareAffine z₀ l w ∈ frontier (squareDomain z₀ l) ↔ w ∈ frontier unitSquare := by
  have heq_iff : ∀ a : ℝ, l * a = l ↔ a = 1 := fun a ↦ by
    calc
      l * a = l ↔ l * a = l * 1 := by rw [mul_one]
      _ ↔ a = 1 := mul_right_inj' hl.ne'
  rw [unitSquare_def, mem_frontier_squareDomain_iff, mem_frontier_squareDomain_iff]
  simp only [zero_re, sub_zero, zero_im, abs_sub_squareAffine_re hl, abs_sub_squareAffine_im hl,
    heq_iff, mul_le_iff_le_one_right hl]

/-- For `0 < l`, `squareAffine z₀ l w` lies in `extendedSquareDomain z₀ l δ` if and only if `w`
lies in `extendedSquareDomain 0 1 δ`. -/
theorem squareAffine_mem_extendedSquareDomain_iff {z₀ : ℂ} {l δ : ℝ} (hl : 0 < l) {w : ℂ} :
    squareAffine z₀ l w ∈ extendedSquareDomain z₀ l δ ↔ w ∈ extendedSquareDomain 0 1 δ := by
  rw [mem_extendedSquareDomain_iff, mem_extendedSquareDomain_zero_one_iff,
    abs_sub_squareAffine_re hl, abs_sub_squareAffine_im hl, mul_lt_mul_iff_right₀ hl,
    mul_lt_mul_iff_right₀ hl]

private lemma bijOn_squareAffine_of_iff {z₀ : ℂ} {l : ℝ} {s t : Set ℂ} (hl : l ≠ 0)
    (hiff : ∀ w, squareAffine z₀ l w ∈ t ↔ w ∈ s) :
    Set.BijOn (squareAffine z₀ l) s t := by
  refine ⟨fun w hw ↦ (hiff w).mpr hw, (squareAffine_injective hl).injOn, fun z hz ↦ ?_⟩
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl
  have hw : squareAffine z₀ l ((z - z₀) / (l : ℂ)) = z := by
    simp [squareAffine_apply, mul_div_cancel₀ _ hl']
  exact ⟨(z - z₀) / (l : ℂ), (hiff _).mp (hw.symm ▸ hz), hw⟩

/-- For `0 < l`, `squareAffine z₀ l` maps `unitSquare` bijectively onto `squareDomain z₀ l`. -/
theorem bijOn_squareAffine_unitSquare {z₀ : ℂ} {l : ℝ} (hl : 0 < l) :
    Set.BijOn (squareAffine z₀ l) unitSquare (squareDomain z₀ l) :=
  bijOn_squareAffine_of_iff hl.ne' fun _ ↦ squareAffine_mem_squareDomain_iff hl

/-- For `0 < l`, `squareAffine z₀ l` maps `interior unitSquare` bijectively onto
`interior (squareDomain z₀ l)`. -/
theorem bijOn_squareAffine_interior_unitSquare {z₀ : ℂ} {l : ℝ} (hl : 0 < l) :
    Set.BijOn (squareAffine z₀ l) (interior unitSquare) (interior (squareDomain z₀ l)) :=
  bijOn_squareAffine_of_iff hl.ne' fun _ ↦ squareAffine_mem_interior_squareDomain_iff hl

/-- For `0 < l`, `squareAffine z₀ l` maps `frontier unitSquare` bijectively onto
`frontier (squareDomain z₀ l)`. -/
theorem bijOn_squareAffine_frontier_unitSquare {z₀ : ℂ} {l : ℝ} (hl : 0 < l) :
    Set.BijOn (squareAffine z₀ l) (frontier unitSquare) (frontier (squareDomain z₀ l)) :=
  bijOn_squareAffine_of_iff hl.ne' fun _ ↦ squareAffine_mem_frontier_squareDomain_iff hl

/-- For `0 < l`, `squareAffine z₀ l` maps `extendedSquareDomain 0 1 δ` bijectively onto
`extendedSquareDomain z₀ l δ`. -/
theorem bijOn_squareAffine_extendedSquareDomain {z₀ : ℂ} {l δ : ℝ} (hl : 0 < l) :
    Set.BijOn (squareAffine z₀ l) (extendedSquareDomain 0 1 δ) (extendedSquareDomain z₀ l δ) :=
  bijOn_squareAffine_of_iff hl.ne' fun _ ↦ squareAffine_mem_extendedSquareDomain_iff hl

/-- For `0 < l`, precomposing a function continuous on `squareDomain z₀ l` with
`squareAffine z₀ l` yields a function continuous on `unitSquare`. -/
theorem continuousOn_comp_squareAffine {z₀ : ℂ} {l : ℝ} {f : ℂ → ℂ}
    (hl : 0 < l) (hcont : ContinuousOn f (squareDomain z₀ l)) :
    ContinuousOn (fun w ↦ f (squareAffine z₀ l w)) unitSquare := by
  have haff : Continuous (squareAffine z₀ l) :=
    (continuous_const.mul continuous_id).add continuous_const
  exact hcont.comp haff.continuousOn (bijOn_squareAffine_unitSquare hl).mapsTo

/-- For `0 < l`, precomposing a function complex differentiable on `interior (squareDomain z₀ l)`
with `squareAffine z₀ l` yields a function complex differentiable on `interior unitSquare`. -/
theorem differentiableOn_interior_unitSquare_comp_squareAffine {z₀ : ℂ} {l : ℝ} {f : ℂ → ℂ}
    (hl : 0 < l) (hdiff : DifferentiableOn ℂ f (interior (squareDomain z₀ l))) :
    DifferentiableOn ℂ (fun w ↦ f (squareAffine z₀ l w)) (interior unitSquare) := by
  have haff : Differentiable ℂ (squareAffine z₀ l) :=
    (differentiable_id.const_mul (l : ℂ)).add_const z₀
  exact hdiff.comp haff.differentiableOn (bijOn_squareAffine_interior_unitSquare hl).mapsTo

/-! ### Adaptive dyadic four-subsquare subdivision -/

/-- Center of the `q`-th quadrant subsquare in the four-way dyadic subdivision of
`squareDomain z₀ l`, offset from `z₀` by `±(l / 2)` in each coordinate. -/
noncomputable def subSquareCenter (z₀ : ℂ) (l : ℝ) (q : Bool × Bool) : ℂ :=
  ⟨z₀.re + (if q.1 then l / 2 else -(l / 2)), z₀.im + (if q.2 then l / 2 else -(l / 2))⟩

theorem subSquareCenter_def (z₀ : ℂ) (l : ℝ) (q : Bool × Bool) :
    subSquareCenter z₀ l q =
      ⟨z₀.re + (if q.1 then l / 2 else -(l / 2)),
        z₀.im + (if q.2 then l / 2 else -(l / 2))⟩ := by
  rfl

@[simp, grind =]
theorem re_subSquareCenter (z₀ : ℂ) (l : ℝ) (q : Bool × Bool) :
    (subSquareCenter z₀ l q).re = z₀.re + (if q.1 then l / 2 else -(l / 2)) := by
  rfl

@[simp, grind =]
theorem im_subSquareCenter (z₀ : ℂ) (l : ℝ) (q : Bool × Bool) :
    (subSquareCenter z₀ l q).im = z₀.im + (if q.2 then l / 2 else -(l / 2)) := by
  rfl

/-- For `0 ≤ l`, each dyadic subsquare center `subSquareCenter z₀ l q` lies inside
`squareDomain z₀ l`. -/
theorem subSquareCenter_mem_squareDomain {z₀ : ℂ} {l : ℝ} (hl : 0 ≤ l) (q : Bool × Bool) :
    subSquareCenter z₀ l q ∈ squareDomain z₀ l := by
  have hcoord : ∀ b : Bool, |(if b then l / 2 else -(l / 2))| ≤ l := by
    rintro (_ | _) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_le] <;>
      exact ⟨by linarith, by linarith⟩
  simpa only [mem_squareDomain_iff, re_subSquareCenter, im_subSquareCenter,
    add_sub_cancel_left] using ⟨hcoord q.1, hcoord q.2⟩

private lemma abs_sub_le_iff_exists_bool (x x₀ l : ℝ) :
    |x - x₀| ≤ l ↔ ∃ b : Bool, |x - (x₀ + (if b then l / 2 else -(l / 2)))| ≤ l / 2 := by
  constructor
  · intro hx
    rw [abs_le] at hx
    rcases le_total 0 (x - x₀) with hnonneg | hnonpos
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte, abs_le]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, abs_le]
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨(_ | _), hb⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_le] at hb
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp only [↓reduceIte, abs_le] at hb
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Each of the four dyadic subsquares `squareDomain (subSquareCenter z₀ l q) (l / 2)` is a
subset of `squareDomain z₀ l`. -/
theorem subSquare_subset_squareDomain (z₀ : ℂ) (l : ℝ) (q : Bool × Bool) :
    squareDomain (subSquareCenter z₀ l q) (l / 2) ⊆ squareDomain z₀ l := by
  intro z hz
  exact ⟨(abs_sub_le_iff_exists_bool z.re z₀.re l).mpr ⟨q.1, hz.1⟩,
    (abs_sub_le_iff_exists_bool z.im z₀.im l).mpr ⟨q.2, hz.2⟩⟩

/-- Every square domain `squareDomain z₀ l` is the union of its four congruent dyadic subsquares
`squareDomain (subSquareCenter z₀ l q) (l / 2)` of half-side `l / 2`. -/
theorem squareDomain_eq_iUnion_subSquare (z₀ : ℂ) (l : ℝ) :
    squareDomain z₀ l = ⋃ q : Bool × Bool, squareDomain (subSquareCenter z₀ l q) (l / 2) := by
  ext z
  simp only [mem_squareDomain_iff, Set.mem_iUnion, Prod.exists, re_subSquareCenter,
    im_subSquareCenter]
  rw [abs_sub_le_iff_exists_bool z.re z₀.re l, abs_sub_le_iff_exists_bool z.im z₀.im l]
  exact ⟨fun ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ ↦ ⟨b₁, b₂, hb₁, hb₂⟩,
    fun ⟨b₁, b₂, hb₁, hb₂⟩ ↦ ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩⟩

/-! ### Concrete non-vacuity witness -/

/-- Non-vacuity witness on the reference square `unitSquare`: the nonconstant polynomial function
`z ↦ z ^ 2 + 1` satisfies all hypotheses of
`exists_mem_frontier_isMaxOn_norm_and_lt_of_nonconstant`, so `w ↦ ‖w ^ 2 + 1‖` attains its
maximum over `unitSquare` on `frontier unitSquare` and strictly exceeds its value at every point
of `interior unitSquare`. -/
theorem exists_mem_frontier_unitSquare_isMaxOn_sq_add_one :
    (∃ z ∈ frontier unitSquare, IsMaxOn (fun w : ℂ ↦ ‖w ^ 2 + 1‖) unitSquare z) ∧
      ∀ w ∈ interior unitSquare, ∃ z ∈ frontier unitSquare, ‖w ^ 2 + 1‖ < ‖z ^ 2 + 1‖ := by
  refine exists_mem_frontier_isMaxOn_norm_and_lt_of_nonconstant
    (unitSquare_def ▸ isCompact_squareDomain 0 1)
    (unitSquare_def ▸ isPreconnected_interior_squareDomain 0 1)
    (unitSquare_def ▸ interior_squareDomain_nonempty zero_lt_one)
    ?_
    (((continuous_id.pow 2).add continuous_const).continuousOn)
    (((differentiable_id.pow 2).add_const 1).differentiableOn)
    ?_
  · rw [unitSquare_def, closure_interior_squareDomain zero_lt_one]
  · rintro ⟨c, hc⟩
    have h0 : (0 : ℂ) ^ 2 + 1 = c := hc (by simp)
    have h1 : (1 : ℂ) ^ 2 + 1 = c := hc (by simp)
    have hne : ((0 : ℂ) ^ 2 + 1) ≠ ((1 : ℂ) ^ 2 + 1) := by norm_num
    exact hne (h0.trans h1.symm)

end Complex

end
