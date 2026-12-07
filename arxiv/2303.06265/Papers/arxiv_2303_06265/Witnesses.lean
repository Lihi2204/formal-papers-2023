module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v2 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Papers.arxiv_2303_06265.Defs

import PaperLib.Analysis.Convex.BoundaryC1
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2303_06265.C11Boundary

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2303.06265v2`)

This file provides unconditional, non-degenerate joint-hypothesis witnesses on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms for the headline theorems of
Azagra–Cappello–Hajłasz (`arXiv:2303.06265v2`) that carry local geometric or analytic predicates:

1. **Unit closed ball** (`Papers.arxiv_2303_06265.witness_unitClosedBall_c11`):
   `K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` is a compact and closed convex body
   whose frontier is a convex hypersurface with locally $C^{1,1}$ graph representation,
   satisfying `K = ballUnionBody K 1` and containing no affine line.
2. **Symmetric unit cube** (`Papers.arxiv_2303_06265.witness_symmUnitCube_not_c11`):
   `Q = Convex.symmUnitCube 2` is a compact convex body whose frontier is a convex hypersurface
   that fails to have locally $C^{1,1}$ graph representation (exhibiting two distinct inward unit
   normals at the corner `(1, 1)`) and contains no affine line.
3. **Euclidean norm** (`Papers.arxiv_2303_06265.witness_norm_not_c11Loc_essentiallyCoercive`):
   `f x = ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is globally convex and essentially coercive, yet fails
   to be $C^{1,1}_{\mathrm{loc}}$ on both `Set.univ` and the open convex ball
   `U = Metric.ball 0 2`, and `graphOn U f` contains no affine line.
4. **Squared Euclidean norm** (`Papers.arxiv_2303_06265.witness_normSq_c11_secondOrderTaylor`,
   `Papers.arxiv_2303_06265.witness_normSq_coercive_secondDiff_and_ball`):
   `q x = ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` is globally convex, globally $C^{1,1}$, locally
   $C^{1,1}$ on `Metric.ball 0 2`, admits the second-order Alexandrov Taylor expansion at `0`
   with Hessian `2 • I₂`, is coercive with uniform quadratic second-difference bound `2 * ‖h‖ ^ 2`,
   has a line-free closed convex epigraph, touches `(fun x ↦ ‖x‖ - 1 / 4)` from above at
   `(1 / 2, 0)`, and pairs with nested closed balls `closedBall 0 1 ⊆ closedBall 0 2`.

## Main declarations

* `Papers.arxiv_2303_06265.witness_unitClosedBall_c11`
* `Papers.arxiv_2303_06265.witness_symmUnitCube_not_c11`
* `Papers.arxiv_2303_06265.witness_norm_not_c11Loc_essentiallyCoercive`
* `Papers.arxiv_2303_06265.witness_normSq_c11_secondOrderTaylor`
* `Papers.arxiv_2303_06265.witness_normSq_coercive_secondDiff_and_ball`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):

* Theorem `\label{T1}`, Lemma `\label{T3}`, and Remark `\label{R2}`:
  `Papers.arxiv_2303_06265.witness_unitClosedBall_c11`.
* Lemma `\label{T5}`, Theorem `\label{global theorem for coercive}`, and Lemma
  `\label{regularity of convex envelope}`:
  `Papers.arxiv_2303_06265.witness_normSq_coercive_secondDiff_and_ball`.
* Corollary `\label{corollary for convex hypersurfaces}`:
  `Papers.arxiv_2303_06265.witness_symmUnitCube_not_c11`.
* Theorems `\label{global theorem}`, and
  `\label{global theorem for arbitrary U}`:
  `Papers.arxiv_2303_06265.witness_norm_not_c11Loc_essentiallyCoercive`.
* Theorem `\label{T8}`, Proposition `\label{T17}`, Lemma `\label{T11}`, and Lemma `\label{T19}`:
  `Papers.arxiv_2303_06265.witness_normSq_c11_secondOrderTaylor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal

private lemma not_containsLine_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Bornology.IsBounded S) : ¬ ContainsLine S := by
  rintro ⟨x₀, v, hv, hmem⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R : ℝ := max C 0 + 1
  let t : ℝ := (R + ‖x₀‖) / ‖v‖
  have ht_nn : 0 ≤ t := by positivity
  have hnorm_tv : ‖t • v‖ = R + ‖x₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, div_mul_cancel₀ _ hv_pos.ne']
  have htri : ‖t • v‖ - ‖x₀‖ ≤ ‖x₀ + t • v‖ := by
    have h := norm_sub_norm_le (t • v) (-x₀)
    simpa [sub_neg_eq_add, add_comm, norm_neg] using h
  have hle : ‖x₀ + t • v‖ ≤ C := hC (x₀ + t • v) (hmem t)
  linarith [le_max_left C 0]

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` for Theorem `\label{T1}`,
Lemma `\label{T3}`, and Remark `\label{R2}`: the unit closed ball is a compact and closed convex
body whose frontier is a convex hypersurface with locally $C^{1,1}$ graph representation,
satisfying `K = ballUnionBody K 1` and containing no affine line. -/
theorem witness_unitClosedBall_c11 :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsConvexBody K ∧ IsClosedConvexBody K ∧ IsConvexHypersurface (frontier K) ∧
      K = ballUnionBody K 1 ∧ HasC11LocGraph (frontier K) ∧ ¬ ContainsLine K := by
  intro K
  have hK : IsConvexBody K := isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hKcl : IsClosedConvexBody K := IsConvexBody.isClosedConvexBody hK
  have hKhyp : IsConvexHypersurface (frontier K) := hKcl.isConvexHypersurface_frontier
  have hKeq : K = ballUnionBody K 1 :=
    le_antisymm (closedBall_subset_ballUnionBody subset_rfl) (ballUnionBody_subset K 1)
  have hKc11 : HasC11LocGraph (frontier K) :=
    hasC11LocGraph_frontier_of_ballUnionBody_eq hK zero_lt_one hKeq
  have hKline : ¬ ContainsLine K := not_containsLine_of_isBounded Metric.isBounded_closedBall
  exact ⟨hK, hKcl, hKhyp, hKeq, hKc11, hKline⟩

private lemma isInwardSupportingNormal_symmUnitCube_corner (i : Fin 2) :
    (interior (Convex.symmUnitCube 2)).IsInwardSupportingNormal
      (WithLp.toLp 2 ![(1 : ℝ), 1]) (-EuclideanSpace.single i 1) := by
  have hQcl : IsClosedConvexBody (Convex.symmUnitCube 2) :=
    IsConvexBody.isClosedConvexBody (isConvexBody_symmUnitCube 2)
  rw [isInwardSupportingNormal_interior_iff hQcl]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [norm_neg, PiLp.norm_single, norm_one]
  · rw [inner_neg_left, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul, PiLp.sub_apply, neg_sub, sub_nonneg]
    have hzi : |z i| ≤ 1 := (mem_symmUnitCube_iff.mp hz) i
    have hpi : (![(1 : ℝ), 1]) i = 1 := by
      fin_cases i <;> rfl
    rw [hpi]
    exact (abs_le.mp hzi).2

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` for Corollary
`\label{corollary for convex hypersurfaces}`: the symmetric unit cube `Convex.symmUnitCube 2` is a
compact convex body whose frontier is a convex hypersurface failing `HasC11LocGraph` (having
multiple inward unit normals at `(1, 1)`) and containing no affine line. -/
theorem witness_symmUnitCube_not_c11 :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Convex.symmUnitCube 2
    IsConvexBody Q ∧ IsConvexHypersurface (frontier Q) ∧
      ¬ HasC11LocGraph (frontier Q) ∧ ¬ ContainsLine (frontier Q) := by
  intro Q
  have hQ : IsConvexBody Q := isConvexBody_symmUnitCube 2
  have hQcl : IsClosedConvexBody Q := IsConvexBody.isClosedConvexBody hQ
  have hQhyp : IsConvexHypersurface (frontier Q) := hQcl.isConvexHypersurface_frontier
  have hQ_not_c11 : ¬ HasC11LocGraph (frontier Q) := by
    intro hC11
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    have hpQ : p ∈ Q := mem_symmUnitCube_iff.mpr fun i ↦ by
      fin_cases i <;> simp [p]
    have hp_not_int : p ∉ interior Q := by
      intro hp_int
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      let z : EuclideanSpace ℝ (Fin 2) := p + (r / 2) • EuclideanSpace.single 0 1
      have hz_ball : z ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hr), PiLp.norm_single, norm_one, mul_one]
        linarith
      have hzQ : z ∈ Q := interior_subset (hball hz_ball)
      have hz0 : |z 0| ≤ 1 := (mem_symmUnitCube_iff.mp hzQ) 0
      have hz0_val : z 0 = 1 + r / 2 := by
        simp [z, p]
      linarith [(abs_le.mp hz0).2]
    have hp_fr : p ∈ frontier Q := by
      rw [hQcl.frontier_eq_diff_interior]
      exact ⟨hpQ, hp_not_int⟩
    have huniq := hasUniqueInwardNormal_of_hasC11LocGraph hQcl hC11 hp_fr
    have hn0 := isInwardSupportingNormal_symmUnitCube_corner 0
    have hn1 := isInwardSupportingNormal_symmUnitCube_corner 1
    have heq : (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        -EuclideanSpace.single 1 1 := huniq.unique hn0 hn1
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp at hcoord
  have hQline : ¬ ContainsLine (frontier Q) := by
    refine not_containsLine_of_isBounded (hQ.isBounded.subset ?_)
    rw [hQcl.frontier_eq_diff_interior]
    exact Set.sdiff_subset
  exact ⟨hQ, hQhyp, hQ_not_c11, hQline⟩

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` for Theorems `\label{global theorem}`,
and `\label{global theorem for arbitrary U}`: the
Euclidean norm is globally convex and essentially coercive, fails `IsC11LocOn` on both `Set.univ`
and `Metric.ball 0 2`, and its graph over `Metric.ball 0 2` contains no affine line. -/
theorem witness_norm_not_c11Loc_essentiallyCoercive :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    ConvexOn ℝ Set.univ f ∧ ¬ IsC11LocOn Set.univ f ∧ IsEssentiallyCoercive f ∧
      IsOpen U ∧ Convex ℝ U ∧ ConvexOn ℝ U f ∧ ¬ IsC11LocOn U f ∧ ¬ ContainsLine (graphOn U f) := by
  intro f U
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_univ_norm
  have hf_not_c11_U : ¬ IsC11LocOn U f := by
    intro hU_c11
    have hdiff : DifferentiableAt ℝ f 0 :=
      hU_c11.differentiableAt (Metric.mem_ball_self two_pos)
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀
    have hγ : DifferentiableAt ℝ γ 0 :=
      differentiableAt_id.smul_const e₀
    have hdiff0 : DifferentiableAt ℝ f (γ 0) := by
      simpa [γ] using hdiff
    have hcomp : DifferentiableAt ℝ (f ∘ γ) 0 :=
      hdiff0.comp 0 hγ
    have hfun : f ∘ γ = (abs : ℝ → ℝ) := by
      ext t
      simp [f, γ, norm_smul, Real.norm_eq_abs, he₀]
    rw [hfun] at hcomp
    exact not_continuousAt_gradient_abs_zero.2.1 hcomp
  have hf_not_c11_univ : ¬ IsC11LocOn Set.univ f := fun hUniv ↦
    hf_not_c11_U (hUniv.mono Metric.isOpen_ball (Set.subset_univ U))
  have hf_coerc : IsEssentiallyCoercive f := by
    refine ⟨0, ?_⟩
    rw [tendsto_cocompact_iff_norm_atTop]
    intro M
    refine ⟨M, fun x hx ↦ ?_⟩
    simpa [f] using hx
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conv : Convex ℝ U := convex_ball 0 2
  have hf_conv_U : ConvexOn ℝ U f := hf_conv.subset (Set.subset_univ U) hU_conv
  have hline : ¬ ContainsLine (graphOn U f) := by
    rintro ⟨p₀, w, hw, hmem⟩
    have hp₀_snd : p₀.snd = f p₀.fst := by
      simpa using (hmem 0).2
    have hp₁_snd : p₀.snd + w.snd = f (p₀.fst + w.fst) := by
      simpa using (hmem 1).2
    have hwfst_ne : w.fst ≠ 0 := by
      intro hwfst0
      rw [hwfst0, add_zero] at hp₁_snd
      have hwsnd0 : w.snd = 0 := by linarith
      exact hw (WithLp.ofLp_injective 2 (Prod.ext hwfst0 hwsnd0))
    exact not_containsLine_of_isBounded Metric.isBounded_ball
      ⟨p₀.fst, w.fst, hwfst_ne, fun t ↦ (hmem t).1⟩
  exact ⟨hf_conv, hf_not_c11_univ, hf_coerc, hU_open, hU_conv, hf_conv_U, hf_not_c11_U, hline⟩

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` for Theorem `\label{T8}`,
Proposition `\label{T17}`, Lemma `\label{T11}`, and Lemma `\label{T19}`: the squared norm
`q x = ‖x‖ ^ 2` is globally convex, globally $C^{1,1}$, locally $C^{1,1}$ on `Metric.ball 0 2`,
and satisfies `HasSecondOrderTaylorAt q 0 (2 • 1)`. -/
theorem witness_normSq_c11_secondOrderTaylor :
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    ConvexOn ℝ Set.univ q ∧ IsC11On Set.univ q ∧ IsC11LocOn (Metric.ball 0 2) q ∧
      HasSecondOrderTaylorAt q 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro q
  have hq_conv : ConvexOn ℝ Set.univ q :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ q x = (2 : ℝ) • innerSL ℝ x := fun x ↦ by
    rw [two_smul ℝ, ← two_smul ℕ]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv
  have hq_c11 : IsC11On Set.univ q := by
    refine isC11On_iff.mpr ⟨isOpen_univ, (contDiff_norm_sq ℝ).contDiffOn, 2, ?_⟩
    rw [lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hfd x, hfd y, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos two_pos]
    have hle : ‖innerSL ℝ (x - y)‖ ≤ ‖x - y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_innerSL_le (𝕜 := ℝ)) (norm_nonneg _)).trans_eq
          (one_mul _))
    exact mul_le_mul_of_nonneg_left hle two_pos.le
  have hq_c11_loc : IsC11LocOn (Metric.ball 0 2) q :=
    (hq_c11.mono Metric.isOpen_ball (Set.subset_univ _)).isC11LocOn
  have hq_taylor :
      HasSecondOrderTaylorAt q 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hasSecondOrderTaylorAt_iff]
    refine ⟨(hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 2))).differentiableAt,
      Matrix.IsSymm.smul Matrix.isSymm_one 2, ?_⟩
    have hfd0 : fderiv ℝ q 0 = 0 := by
      rw [hfd 0, map_zero, smul_zero]
    have hquad : ∀ y : EuclideanSpace ℝ (Fin 2),
        ⟪((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin y, y⟫_ℝ = 2 * ‖y‖ ^ 2 := by
      intro y
      rw [inner_toEuclideanLin_eq_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, ← star_trivial y.ofLp,
        ← EuclideanSpace.inner_eq_star_dotProduct]
      simp
    have hzero : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (q y - q 0 - fderiv ℝ q 0 (y - 0) -
          (1 / 2 : ℝ) * ⟪((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (y - 0),
            y - 0⟫_ℝ) / ‖y - 0‖ ^ 2) = fun _ ↦ 0 := by
      ext y
      rw [sub_zero, hfd0, zero_apply, hquad y]
      simp only [q, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      ring
    rw [hzero]
    exact tendsto_const_nhds
  exact ⟨hq_conv, hq_c11, hq_c11_loc, hq_taylor⟩

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` for Lemma `\label{T5}`, Theorem
`\label{global theorem for coercive}`, Lemma `\label{regularity of convex envelope}`, Remark
`\label{R2}`, Lemma `\label{T19}`, and Lemma `\label{T11}`: `q x = ‖x‖ ^ 2` is continuous, convex,
coercive with uniform quadratic second-difference bound `2 * ‖h‖ ^ 2`, has a line-free closed
convex epigraph, touches `fun x ↦ ‖x‖ - 1 / 4` from above at `(1 / 2, 0)`, and pairs with
nested closed balls `closedBall 0 1 ⊆ closedBall 0 2`. -/
theorem witness_normSq_coercive_secondDiff_and_ball :
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    Continuous q ∧ ConvexOn ℝ Set.univ q ∧
      Filter.Tendsto q (Filter.cocompact _) Filter.atTop ∧
      (∀ R > 0, ∃ C > 0, ∀ x ∈ Metric.ball 0 R, ∀ h ∈ Metric.ball 0 R,
        q (x + h) + q (x - h) - 2 * q x ≤ C * ‖h‖ ^ 2) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 2), q x₀ < 4) ∧
      IsClosedConvexBody (epigraphOn Set.univ q) ∧
      ¬ ContainsLine (epigraphOn Set.univ q) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ - 1 / 4 ≤ q x) ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ - 1 / 4 = q x) ∧
      IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro q
  have hq_cont : Continuous q := continuous_norm.pow 2
  have hq_conv : ConvexOn ℝ Set.univ q := convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hq_coerc : Filter.Tendsto q (Filter.cocompact _) Filter.atTop := by
    rw [tendsto_cocompact_iff_norm_atTop]
    intro M
    refine ⟨max M 1, fun x hx ↦ ?_⟩
    have h1 : 1 ≤ ‖x‖ := (le_max_right M 1).trans hx
    have hM : M ≤ ‖x‖ := (le_max_left M 1).trans hx
    change M ≤ ‖x‖ ^ 2
    nlinarith
  have hq_diff : ∀ R > 0, ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        q (x + h) + q (x - h) - 2 * q x ≤ C * ‖h‖ ^ 2 := by
    intro _ _
    refine ⟨2, two_pos, fun x _ h _ ↦ ?_⟩
    dsimp only [q]
    rw [norm_add_sq_real, norm_sub_sq_real]
    linarith
  have hq_sub : ∃ x₀ : EuclideanSpace ℝ (Fin 2), q x₀ < 4 := ⟨0, by norm_num [q]⟩
  have hq_epi : IsClosedConvexBody (epigraphOn Set.univ q) :=
    isClosedConvexBody_epigraphOn_univ hq_conv hq_cont
  have hq_noline : ¬ ContainsLine (epigraphOn Set.univ q) := by
    rintro ⟨p₀, w, hw, hline⟩
    let x₀ := p₀.fst; let y₀ := p₀.snd; let v := w.fst; let a := w.snd
    have hle : ∀ t : ℝ, ‖x₀ + t • v‖ ^ 2 ≤ y₀ + t * a := fun t ↦ by
      simpa [x₀, y₀, v, a, q, smul_eq_mul] using (hline t).2
    by_cases hv : v = 0
    · have ha : a ≠ 0 := fun ha0 ↦ hw (WithLp.ofLp_injective 2 (Prod.ext hv ha0))
      have hbad := hle ((‖x₀‖ ^ 2 - y₀ - 1) / a)
      rw [hv, smul_zero, add_zero, div_mul_cancel₀ _ ha] at hbad
      linarith
    · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      let T : ℝ := (|a| + 2 * |⟪x₀, v⟫_ℝ| + |y₀| + 1) / ‖v‖ ^ 2 + 1
      have hT_ge1 : 1 ≤ T := le_add_of_nonneg_left (by positivity)
      have hbad := hle T
      have hexp : ‖x₀ + T • v‖ ^ 2 =
          ‖x₀‖ ^ 2 + 2 * T * ⟪x₀, v⟫_ℝ + T ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ T)]
        ring
      rw [hexp] at hbad
      have hT_sq : T * (T * ‖v‖ ^ 2) ≥ T * (|a| + 2 * |⟪x₀, v⟫_ℝ| + |y₀| + 1) := by
        have hmul := (div_le_iff₀ hv_pos).mp (show (|a| + 2 * |⟪x₀, v⟫_ℝ| + |y₀| + 1) /
          ‖v‖ ^ 2 ≤ T by linarith)
        nlinarith
      have hT0 : 0 ≤ T := by linarith
      have h1 : T * |a| ≥ T * a := mul_le_mul_of_nonneg_left (le_abs_self a) hT0
      have h2 : T * |⟪x₀, v⟫_ℝ| ≥ -(T * ⟪x₀, v⟫_ℝ) := by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left (neg_le_abs ⟪x₀, v⟫_ℝ) hT0
      have h3 : T * |y₀| ≥ y₀ := (le_abs_self y₀).trans
        (by simpa using mul_le_mul_of_nonneg_right hT_ge1 (abs_nonneg y₀))
      nlinarith [sq_nonneg ‖x₀‖]
  have htouch_le : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ - 1 / 4 ≤ q x := fun x ↦ by
    dsimp only [q]
    nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  have htouch_eq : ∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ - 1 / 4 = q x := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    have hx₀_sq : ‖x₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    have hx₀ : ‖x₀‖ = 1 / 2 := by nlinarith [norm_nonneg x₀]
    exact ⟨x₀, by dsimp only [q]; rw [hx₀]; norm_num⟩
  exact ⟨hq_cont, hq_conv, hq_coerc, hq_diff, hq_sub, hq_epi, hq_noline, htouch_le, htouch_eq,
    isConvexBody_closedBall 0 two_pos, Metric.closedBall_subset_closedBall one_le_two⟩

end Papers.arxiv_2303_06265
