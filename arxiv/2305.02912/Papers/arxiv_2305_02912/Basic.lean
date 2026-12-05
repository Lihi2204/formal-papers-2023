module
/- Source paper attribution (adapted work):
   Authors: Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Title: "On the Combined Inverse-Square Effect of Multiple Point Sources in Multidimensional
   Space", arXiv:2305.02912 (v1), https://arxiv.org/abs/2305.02912v1.
   Copyright © 2023 Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
   from the source preprint; nothing herein implies author or licensor endorsement. -/

public import PaperLib.Analysis.PotentialTheory.PointSourcePotential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PaperLib.Analysis.Calculus.VectorCalculus.Operators

/-!
# Combined Inverse-Square Effect of Point Sources in Euclidean Space

This file formalizes the problem setup, regularity, coordinate partial derivatives, Laplacian
formula, decay at infinity, and local non-constancy of the combined inverse-square effect of
finitely many weighted point sources in `EuclideanSpace ℝ (Fin D)` from Keaton Coletti, Pawel
Kalczynski, and Zvi Drezner, *On the Combined Inverse-Square Effect of Multiple Point Sources in
Multidimensional Space* (`arXiv:2305.02912v1`), instantiating the potential-theory and
vector-calculus library API inside `namespace Papers.arxiv_2305_02912`.

## Main declarations

- Coordinate norms & potential: `norm_sq_eq_sum_coord`, `norm_sub_sq_eq_sum_coord`,
  `inverseSquareEffect`, `inverseSquareEffect_def`, `inverseSquareEffect_eq_sum_coord`,
  `inverseSquareEffect_empty`, `inverseSquareEffect_zero_weight`, `inverseSquareEffect_reindex`,
  `inverseSquareEffect_single_index`, `inverseSquareEffect_sum_elim`,
  `inverseSquareEffect_add_weight`, `inverseSquareEffect_smul_weight`,
  `inverseSquareEffect_nonneg`, `inverseSquareEffect_pos`.
- Regularity: `ne_source_of_mem_of_disjoint`, `contDiffAt_inverseSquareEffect`,
  `contDiffOn_inverseSquareEffect`, `continuousAt_inverseSquareEffect`,
  `continuousOn_inverseSquareEffect`.
- Partial derivatives & Laplacian: `partialDeriv`, `partialDeriv_def`, `partialDeriv_const`,
  `partialDeriv_congr_of_eventuallyEq`, `secondPartialDeriv`, `secondPartialDeriv_def`,
  `secondPartialDeriv_const`, `secondPartialDeriv_congr_of_eventuallyEq`,
  `secondPartialDeriv_eq_partialDeriv_partialDeriv`, `sum_secondPartialDeriv_eq_laplacian`,
  `partialDeriv_inverseSquareEffect`, `secondPartialDeriv_inverseSquareEffect_simplified`,
  `secondPartialDeriv_inverseSquareEffect`, `laplacian_inverseSquareEffect`.
- Decay & non-constancy: `tendsto_inverseSquareEffect_cocompact`,
  `not_eventuallyEq_const_inverseSquareEffect`, `exists_ne_inverseSquareEffect_of_isOpen`,
  `not_eqOn_const_inverseSquareEffect_of_isOpen`, `nonempty_and_pos_dim_of_nonconstant`.

## Source correspondence

- Section 2, Problem Statement, Eq. `\label{obj}` (line 84): `inverseSquareEffect`,
  `inverseSquareEffect_eq_sum_coord`.
- Section 3, regularity and coordinate derivative computations (lines 98–118, Eq.
  `\label{laplace}`): `contDiffOn_inverseSquareEffect`, `partialDeriv_inverseSquareEffect`,
  `secondPartialDeriv_inverseSquareEffect`, `laplacian_inverseSquareEffect`.

## Formalization Notes

None in the scope of this module.
-/

namespace Papers.arxiv_2305_02912

public section

open Filter InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology ContDiff

variable {D : ℕ}

/-! ### Euclidean Coordinate Squared Norms and Combined Inverse-Square Effect -/

section Objective

/-- Squared Euclidean norm of `x : EuclideanSpace ℝ (Fin D)` as a sum of coordinate squares. -/
theorem norm_sq_eq_sum_coord (x : EuclideanSpace ℝ (Fin D)) :
    ‖x‖ ^ 2 = ∑ k : Fin D, (x.ofLp k) ^ 2 :=
  EuclideanSpace.norm_sq_eq_sum_coord x

/-- Squared Euclidean distance `‖x - y‖ ^ 2` as a sum of squared coordinate differences. -/
theorem norm_sub_sq_eq_sum_coord (x y : EuclideanSpace ℝ (Fin D)) :
    ‖x - y‖ ^ 2 = ∑ k : Fin D, (x.ofLp k - y.ofLp k) ^ 2 :=
  EuclideanSpace.norm_sub_sq_eq_sum_coord x y

/-- Combined inverse-square effect `∑ i, w i / ‖x - S i‖ ^ 2` of weighted point sources. -/
noncomputable abbrev inverseSquareEffect {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  InnerProductSpace.pointSourcePotential S w x

/-- Definitional expansion of `inverseSquareEffect`. -/
theorem inverseSquareEffect_def {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect S w x = ∑ i, w i / ‖x - S i‖ ^ 2 :=
  InnerProductSpace.pointSourcePotential_def S w x

/-- Coordinate-sum expansion of `inverseSquareEffect`. -/
theorem inverseSquareEffect_eq_sum_coord {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect S w x = ∑ i, w i / ∑ k : Fin D, (x.ofLp k - (S i).ofLp k) ^ 2 :=
  EuclideanSpace.pointSourcePotential_eq_sum_coord S w x

/-- Over an empty index type, `inverseSquareEffect` vanishes identically. -/
@[grind =]
theorem inverseSquareEffect_empty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect S w x = 0 :=
  InnerProductSpace.pointSourcePotential_empty S w x

/-- With zero weights, `inverseSquareEffect` vanishes identically. -/
@[grind =]
theorem inverseSquareEffect_zero_weight {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect S 0 x = 0 :=
  InnerProductSpace.pointSourcePotential_zero_weight S x

/-- Reindexing the source family along an equivalence preserves `inverseSquareEffect`. -/
theorem inverseSquareEffect_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (S : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect (S ∘ e) (w ∘ e) x = inverseSquareEffect S w x :=
  InnerProductSpace.pointSourcePotential_reindex e S w x

/-- Over a unique index type, `inverseSquareEffect` reduces to a single source term. -/
@[grind =]
theorem inverseSquareEffect_single_index {ι : Type*} [Fintype ι] [Unique ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect S w x = w default / ‖x - S default‖ ^ 2 :=
  InnerProductSpace.pointSourcePotential_single_index S w x

/-- Splitting a disjoint-union source family splits `inverseSquareEffect` into two sums. -/
@[grind =]
theorem inverseSquareEffect_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (S₁ : ι₁ → EuclideanSpace ℝ (Fin D)) (S₂ : ι₂ → EuclideanSpace ℝ (Fin D))
    (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect (Sum.elim S₁ S₂) (Sum.elim w₁ w₂) x =
      inverseSquareEffect S₁ w₁ x + inverseSquareEffect S₂ w₂ x :=
  InnerProductSpace.pointSourcePotential_sum_elim S₁ S₂ w₁ w₂ x

/-- `inverseSquareEffect` is additive in the source weight vector. -/
theorem inverseSquareEffect_add_weight {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (w₁ w₂ : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect S (w₁ + w₂) x = inverseSquareEffect S w₁ x + inverseSquareEffect S w₂ x :=
  InnerProductSpace.pointSourcePotential_add_weight S w₁ w₂ x

/-- `inverseSquareEffect` is homogeneous with respect to scalar multiplication of weights. -/
theorem inverseSquareEffect_smul_weight {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (c : ℝ) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    inverseSquareEffect S (c • w) x = c * inverseSquareEffect S w x :=
  InnerProductSpace.pointSourcePotential_smul_weight S c w x

/-- Nonnegative source weights yield a nonnegative `inverseSquareEffect` everywhere. -/
theorem inverseSquareEffect_nonneg {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin D)) : 0 ≤ inverseSquareEffect S w x :=
  InnerProductSpace.pointSourcePotential_nonneg hw x

/-- Strictly positive weights on a nonempty family yield `0 < inverseSquareEffect S w x`. -/
theorem inverseSquareEffect_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) : 0 < inverseSquareEffect S w x :=
  InnerProductSpace.pointSourcePotential_pos hw hx

end Objective

/-! ### Smoothness and Continuity Away from Point Sources -/

section Regularity

/-- Any point `x ∈ s` in a set disjoint from `Set.range S` is distinct from every `S i`. -/
theorem ne_source_of_mem_of_disjoint {ι : Type*} {S : ι → EuclideanSpace ℝ (Fin D)}
    {s : Set (EuclideanSpace ℝ (Fin D))} {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ s)
    (hs : Disjoint s (Set.range S)) (i : ι) : x ≠ S i :=
  InnerProductSpace.ne_source_of_mem_of_disjoint hx hs i

/-- Away from all point sources, `inverseSquareEffect S w` is `Cⁿ` at `x`. -/
theorem contDiffAt_inverseSquareEffect {ι : Type*} [Fintype ι] {n : WithTop ℕ∞}
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x ≠ S i) : ContDiffAt ℝ n (inverseSquareEffect S w) x :=
  InnerProductSpace.contDiffAt_pointSourcePotential hx

/-- On any set `s` disjoint from `Set.range S`, `inverseSquareEffect S w` is `Cⁿ`. -/
theorem contDiffOn_inverseSquareEffect {ι : Type*} [Fintype ι] {n : WithTop ℕ∞}
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {s : Set (EuclideanSpace ℝ (Fin D))}
    (hs : Disjoint s (Set.range S)) : ContDiffOn ℝ n (inverseSquareEffect S w) s :=
  InnerProductSpace.contDiffOn_pointSourcePotential hs

/-- Away from all point sources, `inverseSquareEffect S w` is continuous at `x`. -/
theorem continuousAt_inverseSquareEffect {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x ≠ S i) : ContinuousAt (inverseSquareEffect S w) x :=
  InnerProductSpace.continuousAt_pointSourcePotential hx

/-- On any set `s` disjoint from `Set.range S`, `inverseSquareEffect S w` is continuous. -/
theorem continuousOn_inverseSquareEffect {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {s : Set (EuclideanSpace ℝ (Fin D))}
    (hs : Disjoint s (Set.range S)) : ContinuousOn (inverseSquareEffect S w) s :=
  InnerProductSpace.continuousOn_pointSourcePotential hs

end Regularity

/-! ### Coordinate Partial Derivatives and Laplacian -/

section Calculus

/-- The `k`-th first-order coordinate partial derivative `∂f/∂x_k`. -/
noncomputable abbrev partialDeriv (k : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  EuclideanSpace.coordPartialDeriv k f x

/-- Definitional expansion of `partialDeriv`. -/
theorem partialDeriv_def (k : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv k f x = fderiv ℝ f x (EuclideanSpace.single k 1) :=
  EuclideanSpace.coordPartialDeriv_def k f x

/-- The coordinate partial derivative of a constant function vanishes. -/
theorem partialDeriv_const (k : Fin D) (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv k (fun _ ↦ c) x = 0 :=
  EuclideanSpace.coordPartialDeriv_const k c x

/-- `partialDeriv` depends only on the germ of `f` at `x`. -/
theorem partialDeriv_congr_of_eventuallyEq (k : Fin D) {f₁ f₂ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (h : f₁ =ᶠ[𝓝 x] f₂) : partialDeriv k f₁ x =
      partialDeriv k f₂ x :=
  EuclideanSpace.coordPartialDeriv_congr_of_eventuallyEq h

/-- The unmixed `k`-th second-order coordinate partial derivative `∂²f/∂x_k²`. -/
@[expose] noncomputable def secondPartialDeriv (k : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single k 1, EuclideanSpace.single k 1]

/-- Definitional expansion of `secondPartialDeriv`. -/
theorem secondPartialDeriv_def (k : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    secondPartialDeriv k f x =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single k 1, EuclideanSpace.single k 1] := rfl

/-- The unmixed second coordinate partial derivative of a constant function vanishes. -/
@[simp]
theorem secondPartialDeriv_const (k : Fin D) (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    secondPartialDeriv k (fun _ ↦ c) x = 0 := by
  simp [secondPartialDeriv_def, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]

/-- `secondPartialDeriv` depends only on the germ of `f` at `x`. -/
theorem secondPartialDeriv_congr_of_eventuallyEq (k : Fin D) {f₁ f₂ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (h : f₁ =ᶠ[𝓝 x] f₂) :
    secondPartialDeriv k f₁ x = secondPartialDeriv k f₂ x := by
  simp only [secondPartialDeriv_def, h.iteratedFDeriv ℝ 2 |>.eq_of_nhds]

/-- For `C²` functions at `x`, `secondPartialDeriv k f x = partialDeriv k (partialDeriv k f) x`. -/
theorem secondPartialDeriv_eq_partialDeriv_partialDeriv (k : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) :
    secondPartialDeriv k f x = partialDeriv k (partialDeriv k f) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [secondPartialDeriv_def, partialDeriv_def]
  have hfun : partialDeriv k f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1) :=
    funext (partialDeriv_def k f)
  rw [hfun, iteratedFDeriv_two_apply,
    fderiv_clm_apply hf' (differentiableAt_const (EuclideanSpace.single k 1))]
  simp

/-- The sum of the unmixed second coordinate partial derivatives equals the Laplacian `Δ f x`. -/
theorem sum_secondPartialDeriv_eq_laplacian (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ∑ k : Fin D, secondPartialDeriv k f x = Δ f x := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin D) ℝ)) x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, secondPartialDeriv_def]

/-- First coordinate partial derivative of `inverseSquareEffect` away from the sources. -/
theorem partialDeriv_inverseSquareEffect {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x ≠ S i) (k : Fin D) :
    partialDeriv k (inverseSquareEffect S w) x =
      ∑ i, (-2 * (x.ofLp k - (S i).ofLp k) * w i) / (‖x - S i‖ ^ 2) ^ 2 :=
  EuclideanSpace.coordPartialDeriv_pointSourcePotential hx k

/-- Simplified formula for the unmixed second coordinate partial derivative of
`inverseSquareEffect` away from the sources. -/
theorem secondPartialDeriv_inverseSquareEffect_simplified {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x ≠ S i) (k : Fin D) :
    secondPartialDeriv k (inverseSquareEffect S w) x =
      ∑ i, (-2 * w i * ‖x - S i‖ ^ 2 + 8 * (x.ofLp k - (S i).ofLp k) ^ 2 * w i) /
        ‖x - S i‖ ^ 6 := by
  rw [secondPartialDeriv_def, EuclideanSpace.iteratedFDeriv_two_pointSourcePotential_apply hx k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne_norm : ‖x - S i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i))
  field_simp

/-- Unmixed second coordinate partial derivative of `inverseSquareEffect` over
`(‖x - S_i‖ ^ 2) ^ 4`. -/
theorem secondPartialDeriv_inverseSquareEffect {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x ≠ S i) (k : Fin D) :
    secondPartialDeriv k (inverseSquareEffect S w) x =
      ∑ i, (-2 * w i * (‖x - S i‖ ^ 2) ^ 2 +
        8 * (x.ofLp k - (S i).ofLp k) ^ 2 * w i * ‖x - S i‖ ^ 2) / (‖x - S i‖ ^ 2) ^ 4 :=
  EuclideanSpace.iteratedFDeriv_two_pointSourcePotential_apply hx k

/-- Laplacian of `inverseSquareEffect` away from the sources. -/
theorem laplacian_inverseSquareEffect {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x ≠ S i) :
    Δ (inverseSquareEffect S w) x =
      ∑ i, ((8 - 2 * (D : ℝ)) * w i) / (‖x - S i‖ ^ 2) ^ 2 :=
  EuclideanSpace.laplacian_pointSourcePotential_fin hx

end Calculus

/-! ### Decay at Infinity and Local Non-Constancy -/

section DecayAndNonConstancy

/-- `inverseSquareEffect S w` tends to `0` along the cocompact filter. -/
theorem tendsto_inverseSquareEffect_cocompact {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) :
    Filter.Tendsto (inverseSquareEffect S w)
      (Filter.cocompact (EuclideanSpace ℝ (Fin D))) (𝓝 0) :=
  InnerProductSpace.tendsto_pointSourcePotential_cocompact S w

/-- With positive weights and `Nonempty ι`, `inverseSquareEffect S w` is not locally constant. -/
theorem not_eventuallyEq_const_inverseSquareEffect {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) (c : ℝ) :
    ¬ (inverseSquareEffect S w =ᶠ[𝓝 x] fun _ ↦ c) :=
  InnerProductSpace.not_eventuallyEq_const_pointSourcePotential hw hx c

/-- On any nonempty open set disjoint from `Set.range S`, `inverseSquareEffect S w` takes two
distinct values. -/
theorem exists_ne_inverseSquareEffect_of_isOpen {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {Ω : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hdisj : Disjoint Ω (Set.range S)) :
    ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y :=
  InnerProductSpace.exists_ne_pointSourcePotential_of_isOpen hw hΩ hne hdisj

/-- On any nonempty open set disjoint from `Set.range S`, `inverseSquareEffect S w` is not
constant on `Ω`. -/
theorem not_eqOn_const_inverseSquareEffect_of_isOpen {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {Ω : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hdisj : Disjoint Ω (Set.range S)) (c : ℝ) :
    ¬ Set.EqOn (inverseSquareEffect S w) (fun _ ↦ c) Ω := by
  intro hconst
  obtain ⟨x, hxΩ, y, hyΩ, hne_val⟩ := exists_ne_inverseSquareEffect_of_isOpen hw hΩ hne hdisj
  exact hne_val ((hconst hxΩ).trans (hconst hyΩ).symm)

/-- Non-constancy of `inverseSquareEffect S w` on `Ω` implies `Nonempty ι`, `0 < D`, and
`Ω.Nonempty`. -/
theorem nonempty_and_pos_dim_of_nonconstant {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y) :
    Nonempty ι ∧ 0 < D ∧ Ω.Nonempty :=
  EuclideanSpace.nonempty_and_pos_dim_of_nonconstant_pointSourcePotential hnc

end DecayAndNonConstancy

end

end Papers.arxiv_2305_02912
