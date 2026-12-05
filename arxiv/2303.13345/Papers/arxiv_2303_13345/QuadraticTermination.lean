module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexian Liu, Yan Ni, Hongwei Liu, Wumei Sun,
   "A new subspace minimization conjugate gradient method for unconstrained minimization",
   arXiv:2303.13345, https://arxiv.org/abs/2303.13345. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13345.Defs
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2303_13345.Projection

/-!
# Two-Dimensional Quadratic Finite Termination of the Projected SMCG Method

Proof of the two-dimensional SPD quadratic finite termination theorem (`\label{thm:Thorem1}` and
Remark `ProSMCG.tex:405-407`) without line searches after step `0`, including the missing
non-collinearity check `0 < smcgDelta g₂ s₁` via 2D orthogonal-complement dimension, together
with an explicit `EuclideanSpace ℝ (Fin 2)` counterexample to the literal `d_0 = -α_0 g_0` typo in
`\label{thm:Thorem1}`.

## Main declarations

- `Papers.arxiv_2303_13345.hasGradientAt_smcgQuadratic`: gradient `A x + b` of
  `Optimization.quadraticEnergy A (-b)`.
- `Papers.arxiv_2303_13345.exactLineSearch_of_isMinOn_cauchyStep`: variational exact Cauchy
  step implies orthogonality `⟪g (x₀ + α₀ • d₀), d₀⟫_ℝ = 0` and `α₀ ≠ 0`.
- `Papers.arxiv_2303_13345.cauchyStep_isMinOn`: the explicit Cauchy stepsize
  `‖g₀‖^2 / ⟪g₀, A g₀⟫_ℝ` globally minimizes the quadratic energy along `-g₀`.
- `Papers.arxiv_2303_13345.quadratic_two_dim_finite_termination`: finite termination in at most
  three steps (`g (x j) = 0` for some `j ≤ 3`) on `EuclideanSpace ℝ (Fin 2)` for SPD `A` with
  `d 0 = -g (x 0)`, exact Cauchy step at `0`, and `α 1 = α 2 = 1`, `τ = 1`.
- `Papers.arxiv_2303_13345.quadratic_two_dim_finite_termination_of_isMinOn`: corollary taking a
  variational exact line-search step `IsMinOn` at `k = 0`.
- `Papers.arxiv_2303_13345.not_quadratic_finite_termination_literal_d0`: concrete counterexample
  in `EuclideanSpace ℝ (Fin 2)` showing the literal typo `d 0 = -α 0 • g (x 0)` fails to
  terminate by step `3`.

## Source correspondence

Read against `ProSMCG.tex` (arXiv:2303.13345v1):
- `\label{thm:Thorem1}` (`ProSMCG.tex:359-403`), Remark (`ProSMCG.tex:405-407`).

## Formalization Notes

- `\label{thm:Thorem1}` (`ProSMCG.tex:360`): the literal hypothesis `d_0 = -α_0 g_0` gives
  `x_1 = x_0 - α_0^2 g_0` under `\eqref{eq:CGform}` and fails finite termination
  (`not_quadratic_finite_termination_literal_d0`). With `d_0 = -g_0` (`s_0 = -α_0 g_0`), exact
  Cauchy step at `k = 0`, and unit steps `α_1 = α_2 = 1` (as used in the proof lines `366-399`),
  termination holds (`quadratic_two_dim_finite_termination`), after supplying the missing proof that
  `0 < smcgDelta g₂ s₁` and noting the minor `‖g_1‖^2` typo at `ProSMCG.tex:392`.
-/

namespace Papers.arxiv_2303_13345

open scoped InnerProductSpace RealInnerProductSpace Matrix

public section

section CauchyHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient of `fun y ↦ Optimization.quadraticEnergy A (-b) y` is `A x + b` whenever `A` is
SPD. -/
theorem hasGradientAt_smcgQuadratic {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x : E) :
    HasGradientAt (fun y ↦ Optimization.quadraticEnergy A (-b) y) (A x + b) x := by
  simpa [sub_neg_eq_add] using Optimization.hasGradientAt_quadraticEnergy hA.isSelfAdjoint (-b) x

/-- Any exact global minimizer `α₀` of `t ↦ quadraticEnergy A (-b) (x₀ + t • d₀)` along
`d₀ = -(A x₀ + b)` satisfies `α₀ ≠ 0` and `⟪A (x₀ + α₀ • d₀) + b, d₀⟫_ℝ = 0` whenever
`A x₀ + b ≠ 0`. -/
theorem exactLineSearch_of_isMinOn_cauchyStep {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ d₀ : E) {α₀ : ℝ} (hd₀ : d₀ = -(A x₀ + b))
    (hmin : IsMinOn (fun t : ℝ ↦ Optimization.quadraticEnergy A (-b) (x₀ + t • d₀))
      Set.univ α₀) :
    A x₀ + b ≠ 0 → α₀ ≠ 0 ∧ ⟪A (x₀ + α₀ • d₀) + b, d₀⟫_ℝ = 0 := by
  intro hg₀
  set g₀ := A x₀ + b
  have hg₀_pos : 0 < ‖g₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg₀)
  have hd₀_ne : d₀ ≠ 0 := by
    rw [hd₀, neg_ne_zero]
    exact hg₀
  have hd₀A : 0 < ⟪d₀, A d₀⟫_ℝ := hA.inner_pos hd₀_ne
  have hres : Optimization.linearResidual A (-b) x₀ = -g₀ := by
    rw [Optimization.linearResidual_def]
    simp only [g₀]
    abel
  let tStar : ℝ := ‖g₀‖ ^ 2 / ⟪d₀, A d₀⟫_ℝ
  have hle : Optimization.quadraticEnergy A (-b) (x₀ + α₀ • d₀) ≤
      Optimization.quadraticEnergy A (-b) (x₀ + tStar • d₀) := hmin (Set.mem_univ tStar)
  rw [Optimization.quadraticEnergy_add hA.isSelfAdjoint (-b) x₀ (α₀ • d₀),
    Optimization.quadraticEnergy_add hA.isSelfAdjoint (-b) x₀ (tStar • d₀), hres] at hle
  have hgd : ⟪-g₀, d₀⟫_ℝ = ‖g₀‖ ^ 2 := by
    rw [hd₀, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  have h1 : ⟪-g₀, α₀ • d₀⟫_ℝ = α₀ * ‖g₀‖ ^ 2 := by
    rw [inner_smul_right, hgd]
  have h2 : ⟪-g₀, tStar • d₀⟫_ℝ = tStar * ‖g₀‖ ^ 2 := by
    rw [inner_smul_right, hgd]
  have hA1 : ⟪α₀ • d₀, A (α₀ • d₀)⟫_ℝ = α₀ ^ 2 * ⟪d₀, A d₀⟫_ℝ := by
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hA2 : ⟪tStar • d₀, A (tStar • d₀)⟫_ℝ = tStar ^ 2 * ⟪d₀, A d₀⟫_ℝ := by
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  rw [h1, h2, hA1, hA2] at hle
  have htStar_mul : tStar * ⟪d₀, A d₀⟫_ℝ = ‖g₀‖ ^ 2 := div_mul_cancel₀ _ hd₀A.ne'
  have hsq_le : (α₀ - tStar) ^ 2 * ⟪d₀, A d₀⟫_ℝ ≤ 0 := by
    rw [← htStar_mul] at hle
    linarith
  have hsq_nonneg : 0 ≤ (α₀ - tStar) ^ 2 * ⟪d₀, A d₀⟫_ℝ :=
    mul_nonneg (sq_nonneg _) hd₀A.le
  have hsq_zero : (α₀ - tStar) ^ 2 * ⟪d₀, A d₀⟫_ℝ = 0 := le_antisymm hsq_le hsq_nonneg
  have hα_eq : α₀ = tStar := by
    rcases mul_eq_zero.mp hsq_zero with hdiff | hpos
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    · exact absurd hpos hd₀A.ne'
  have htStar_ne : tStar ≠ 0 := ne_of_gt (div_pos hg₀_pos hd₀A)
  refine ⟨hα_eq.symm ▸ htStar_ne, ?_⟩
  have hgrad_eq : A (x₀ + α₀ • d₀) + b = g₀ + α₀ • A d₀ := by
    rw [map_add, map_smul]
    simp only [g₀]
    abel
  rw [hgrad_eq, inner_add_left, inner_smul_left]
  simp only [conj_trivial]
  have hgd_eq : ⟪g₀, d₀⟫_ℝ = -‖g₀‖ ^ 2 := by
    rw [hd₀, inner_neg_right, real_inner_self_eq_norm_sq]
  have hAd_eq : ⟪A d₀, d₀⟫_ℝ = ⟪d₀, A d₀⟫_ℝ := real_inner_comm d₀ (A d₀)
  rw [hgd_eq, hAd_eq, hα_eq, htStar_mul]
  ring

/-- The Cauchy stepsize `‖A x₀ + b‖^2 / ⟪A x₀ + b, A (A x₀ + b)⟫_ℝ` globally minimizes
`t ↦ Optimization.quadraticEnergy A (-b) (x₀ + t • (-(A x₀ + b)))`. -/
theorem cauchyStep_isMinOn {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) :
    IsMinOn (fun t : ℝ ↦ Optimization.quadraticEnergy A (-b) (x₀ + t • (-(A x₀ + b))))
      Set.univ (‖A x₀ + b‖ ^ 2 / ⟪A x₀ + b, A (A x₀ + b)⟫_ℝ) := by
  set g₀ := A x₀ + b
  intro t _
  change Optimization.quadraticEnergy A (-b) (x₀ + (‖g₀‖ ^ 2 / ⟪g₀, A g₀⟫_ℝ) • (-g₀)) ≤
    Optimization.quadraticEnergy A (-b) (x₀ + t • (-g₀))
  have hres : Optimization.linearResidual A (-b) x₀ = -g₀ := by
    rw [Optimization.linearResidual_def]
    simp only [g₀]
    abel
  rw [Optimization.quadraticEnergy_add hA.isSelfAdjoint (-b) x₀
      ((‖g₀‖ ^ 2 / ⟪g₀, A g₀⟫_ℝ) • (-g₀)),
    Optimization.quadraticEnergy_add hA.isSelfAdjoint (-b) x₀ (t • (-g₀)), hres]
  by_cases hg₀ : g₀ = 0
  · simp [hg₀]
  · have hgA : 0 < ⟪g₀, A g₀⟫_ℝ := hA.inner_pos hg₀
    have hneg_inner : ⟪-g₀, -g₀⟫_ℝ = ‖g₀‖ ^ 2 := by
      rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    have hneg_A : ⟪-g₀, A (-g₀)⟫_ℝ = ⟪g₀, A g₀⟫_ℝ := by
      rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
    simp only [inner_smul_right, inner_smul_left, map_smul, conj_trivial, hneg_inner, hneg_A]
    set αStar := ‖g₀‖ ^ 2 / ⟪g₀, A g₀⟫_ℝ
    have hα_mul : αStar * ⟪g₀, A g₀⟫_ℝ = ‖g₀‖ ^ 2 := div_mul_cancel₀ _ hgA.ne'
    have hdiff : 0 ≤ (t - αStar) ^ 2 * ⟪g₀, A g₀⟫_ℝ := mul_nonneg (sq_nonneg _) hgA.le
    rw [← hα_mul]
    linarith

end CauchyHelpers

section TwoDimTermination

private theorem collinear_of_inner_zero_two {u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : ⟪v, u⟫_ℝ = 0) (huw : ⟪w, u⟫_ℝ = 0) :
    ∃ c : ℝ, w = c • v := by
  have hu_coord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hv_coord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have huv_eq : v 0 * u 0 + v 1 * u 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at huv
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using huv
  have huw_eq : w 0 * u 0 + w 1 * u 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at huw
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using huw
  rcases hu_coord with hu0 | hu1
  · have hv1 : v 1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at huv_eq
      rcases mul_eq_zero.mp huv_eq with hv0 | hu0'
      · rcases hv_coord with h' | h'
        · exact h' hv0
        · exact h' h0
      · exact hu0 hu0'
    refine ⟨w 1 / v 1, ?_⟩
    have hcross : w 0 * v 1 * u 0 = w 1 * v 0 * u 0 := by
      linear_combination (v 1) * huw_eq - (w 1) * huv_eq
    have hcross' : w 0 * v 1 = w 1 * v 0 := mul_right_cancel₀ hu0 hcross
    ext i
    fin_cases i
    · change w 0 = (w 1 / v 1) * v 0
      calc w 0 = w 0 * v 1 / v 1 := by field_simp [hv1]
        _ = w 1 * v 0 / v 1 := by rw [hcross']
        _ = w 1 / v 1 * v 0 := by ring
    · change w 1 = (w 1 / v 1) * v 1
      field_simp [hv1]
  · have hv0 : v 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at huv_eq
      rcases mul_eq_zero.mp huv_eq with hv1 | hu1'
      · rcases hv_coord with h' | h'
        · exact h' h0
        · exact h' hv1
      · exact hu1 hu1'
    refine ⟨w 0 / v 0, ?_⟩
    have hcross : w 1 * v 0 * u 1 = w 0 * v 1 * u 1 := by
      linear_combination (v 0) * huw_eq - (w 0) * huv_eq
    have hcross' : w 1 * v 0 = w 0 * v 1 := mul_right_cancel₀ hu1 hcross
    ext i
    fin_cases i
    · change w 0 = (w 0 / v 0) * v 0
      field_simp [hv0]
    · change w 1 = (w 0 / v 0) * v 1
      calc w 1 = w 1 * v 0 / v 0 := by field_simp [hv0]
        _ = w 0 * v 1 / v 0 := by rw [hcross']
        _ = w 0 / v 0 * v 1 := by ring

/-- Two-dimensional quadratic finite termination (`\label{thm:Thorem1}` + Remark
`ProSMCG.tex:405-407`): for `A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)` SPD and
`q(x) = Optimization.quadraticEnergy A (-b) x` (gradient `g(x) = A x + b`), the projected SMCG
iteration with `d 0 = -g (x 0)`, exact Cauchy step at `0`, `α 1 = α 2 = 1`, and `τ = 1` satisfies
`g (x j) = 0` for some `j ≤ 3`. -/
theorem quadratic_two_dim_finite_termination
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : Optimization.IsSPD A) (b : EuclideanSpace ℝ (Fin 2))
    {x d : ℕ → EuclideanSpace ℝ (Fin 2)} {α : ℕ → ℝ}
    (hstep : ∀ k < 3, x (k + 1) = x k + α k • d k)
    (hd0 : d 0 = -(A (x 0) + b))
    (hα0 : A (x 0) + b ≠ 0 → α 0 ≠ 0 ∧ ⟪A (x 0 + α 0 • d 0) + b, d 0⟫_ℝ = 0)
    (hα1 : α 1 = 1) (hα2 : α 2 = 1)
    (hd1 : d 1 = smcgDir0 (A (x 1) + b) (x 1 - x 0) ((A (x 1) + b) - (A (x 0) + b)) 1)
    (hd2 : d 2 = smcgDir0 (A (x 2) + b) (x 2 - x 1) ((A (x 2) + b) - (A (x 1) + b)) 1) :
    A (x 0) + b = 0 ∨ A (x 1) + b = 0 ∨ A (x 2) + b = 0 ∨ A (x 3) + b = 0 := by
  by_cases hg0 : A (x 0) + b = 0
  · exact Or.inl hg0
  by_cases hg1 : A (x 1) + b = 0
  · exact Or.inr (Or.inl hg1)
  by_cases hg2 : A (x 2) + b = 0
  · exact Or.inr (Or.inr (Or.inl hg2))
  right; right; right
  set g0 := A (x 0) + b
  set g1 := A (x 1) + b
  set g2 := A (x 2) + b
  set s0 := x 1 - x 0
  set y0 := g1 - g0
  set s1 := x 2 - x 1
  set y1 := g2 - g1
  have hx1 : x 1 = x 0 + α 0 • d 0 := hstep 0 (by omega)
  have hx2 : x 2 = x 1 + α 1 • d 1 := hstep 1 (by omega)
  have hx3 : x 3 = x 2 + α 2 • d 2 := hstep 2 (by omega)
  obtain ⟨hα0_ne, hg1_d0⟩ := hα0 hg0
  rw [← hx1] at hg1_d0
  have hs0_eq : s0 = α 0 • d 0 := by
    simp only [s0, hx1]
    abel
  have hs0_ne : s0 ≠ 0 := by
    rw [hs0_eq, hd0]
    exact smul_ne_zero hα0_ne (neg_ne_zero.mpr hg0)
  have hg1_s0 : ⟪g1, s0⟫_ℝ = 0 := by
    rw [hs0_eq, inner_smul_right, hg1_d0, mul_zero]
  have hy0_eq : y0 = A s0 := by
    simp only [y0, g1, g0, s0, map_sub]
    abel
  have hs0_y0_pos : 0 < ⟪s0, y0⟫_ℝ := by
    rw [hy0_eq]
    exact hA.inner_pos hs0_ne
  have hs0_y0_ne : ⟪s0, y0⟫_ℝ ≠ 0 := hs0_y0_pos.ne'
  obtain ⟨_, _, hd1_hs⟩ := smcgDir0_exact_line_search_hs (τ := 1) hg1 hs0_ne hs0_y0_ne hg1_s0
  have hs1_eq_d1 : s1 = d 1 := by
    simp only [s1, hx2, hα1, one_smul]
    abel
  have hs1_expr : s1 = -g1 + (⟪g1, y0⟫_ℝ / ⟪s0, y0⟫_ℝ) • s0 := by
    rw [hs1_eq_d1, hd1, hd1_hs]
  have hs1_ne : s1 ≠ 0 := by
    intro hs1_0
    have hinner : ⟪g1, s1⟫_ℝ = -‖g1‖ ^ 2 := by
      rw [hs1_expr, inner_add_right, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hg1_s0, mul_zero, add_zero]
    rw [hs1_0, inner_zero_right] at hinner
    have hg1_pos : 0 < ‖g1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg1)
    linarith
  have hs1_y0 : ⟪s1, y0⟫_ℝ = 0 := by
    rw [hs1_expr, inner_add_left, inner_neg_left, inner_smul_left]
    simp only [conj_trivial]
    field_simp [hs0_y0_ne]
    ring
  have hy1_eq : y1 = A s1 := by
    simp only [y1, g2, g1, s1, map_sub]
    abel
  have hy1_ne : y1 ≠ 0 := by
    rw [hy1_eq]
    intro hAs1
    exact hs1_ne (hA.injective (hAs1.trans (map_zero A).symm))
  have hs1_y1_pos : 0 < ⟪s1, y1⟫_ℝ := by
    rw [hy1_eq]
    exact hA.inner_pos hs1_ne
  have hs1_y1_ne : ⟪s1, y1⟫_ℝ ≠ 0 := hs1_y1_pos.ne'
  have hy1_s0 : ⟪y1, s0⟫_ℝ = 0 := by
    rw [hy1_eq, ← hA.inner_symm s1 s0, ← hy0_eq, hs1_y0]
  have hg2_s0 : ⟪g2, s0⟫_ℝ = 0 := by
    have hg2_eq : g2 = g1 + y1 := by
      simp only [y1]
      abel
    rw [hg2_eq, inner_add_left, hg1_s0, hy1_s0, add_zero]
  have hΔ2_pos : 0 < smcgDelta g2 s1 := by
    by_contra hle
    push Not at hle
    have hΔ2_zero : smcgDelta g2 s1 = 0 := le_antisymm hle (smcgDelta_nonneg g2 s1)
    let w : EuclideanSpace ℝ (Fin 2) := ‖g2‖ ^ 2 • s1 - ⟪g2, s1⟫_ℝ • g2
    have hw_sq : ‖w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm g2 s1]
      rw [smcgDelta_def] at hΔ2_zero
      linear_combination (‖g2‖ ^ 2) * hΔ2_zero
    have hw_zero : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
    have hg2_sq_ne : ‖g2‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg2))
    have hs1_col : s1 = (⟪g2, s1⟫_ℝ / ‖g2‖ ^ 2) • g2 := by
      have hsub : ‖g2‖ ^ 2 • s1 = ⟪g2, s1⟫_ℝ • g2 := sub_eq_zero.mp hw_zero
      calc s1 = (‖g2‖ ^ 2)⁻¹ • (‖g2‖ ^ 2 • s1) := by
            rw [smul_smul, inv_mul_cancel₀ hg2_sq_ne, one_smul]
        _ = (‖g2‖ ^ 2)⁻¹ • (⟪g2, s1⟫_ℝ • g2) := by rw [hsub]
        _ = (⟪g2, s1⟫_ℝ / ‖g2‖ ^ 2) • g2 := by
            rw [smul_smul, div_eq_inv_mul, mul_comm (‖g2‖ ^ 2)⁻¹]
    have hs1_s0 : ⟪s1, s0⟫_ℝ = 0 := by
      rw [hs1_col, inner_smul_left]
      simp only [conj_trivial, hg2_s0, mul_zero]
    have hv1_zero : ⟪g1, y0⟫_ℝ / ⟪s0, y0⟫_ℝ = 0 := by
      rw [hs1_expr, inner_add_left, inner_neg_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hg1_s0, neg_zero, zero_add] at hs1_s0
      simp only [conj_trivial] at hs1_s0
      have hs0_sq_ne : ‖s0‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hs0_ne))
      exact (mul_eq_zero.mp hs1_s0).resolve_right hs0_sq_ne
    have hg1_As0 : ⟪A s0, g1⟫_ℝ = 0 := by
      have hg1_y0 : ⟪g1, y0⟫_ℝ = 0 := by
        by_contra hne
        exact (div_ne_zero hne hs0_y0_ne) hv1_zero
      rw [real_inner_comm g1 (A s0), ← hy0_eq, hg1_y0]
    have hs0_g1 : ⟪s0, g1⟫_ℝ = 0 := by
      rw [real_inner_comm g1 s0, hg1_s0]
    obtain ⟨μ, hAs0_col⟩ := collinear_of_inner_zero_two hg1 hs0_ne hs0_g1 hg1_As0
    have hg0_col : g0 = (-(α 0)⁻¹) • s0 := by
      have hs0_g0 : s0 = (-(α 0)) • g0 := by
        rw [hs0_eq, hd0, smul_neg, neg_smul]
      rw [hs0_g0, smul_smul]
      have hmul : -(α 0)⁻¹ * -(α 0) = 1 := by
        field_simp [hα0_ne]
      rw [hmul, one_smul]
    have hg1_col : g1 = (-(α 0)⁻¹ + μ) • s0 := by
      have hg1_eq : g1 = g0 + A s0 := by
        rw [← hy0_eq]
        simp only [y0]
        abel
      rw [hg1_eq, hg0_col, hAs0_col, add_smul]
    have hs0_sq_ne : ‖s0‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hs0_ne))
    have hcoeff : -(α 0)⁻¹ + μ = 0 := by
      have h0 : ⟪g1, s0⟫_ℝ = (-(α 0)⁻¹ + μ) * ‖s0‖ ^ 2 := by
        rw [hg1_col, inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
      rw [hg1_s0] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hs0_sq_ne
    apply hg1
    rw [hg1_col, hcoeff, zero_smul]
  obtain ⟨a, ha_eq⟩ := collinear_of_inner_zero_two hs0_ne hg2 hg2_s0 hy1_s0
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hy1_ne
    rw [ha_eq, ha0, zero_smul]
  have hg2_s1_ne : ⟪g2, s1⟫_ℝ ≠ 0 := by
    intro h0
    apply hs1_y1_ne
    rw [ha_eq, inner_smul_right, real_inner_comm g2 s1, h0, mul_zero]
  have hg2_y1 : ⟪g2, y1⟫_ℝ = a * ‖g2‖ ^ 2 := by
    rw [ha_eq, inner_smul_right, real_inner_self_eq_norm_sq]
  have hs1_y1_eq : ⟪s1, y1⟫_ℝ = a * ⟪g2, s1⟫_ℝ := by
    rw [ha_eq, inner_smul_right, real_inner_comm g2 s1]
  have hy1_sq : ‖y1‖ ^ 2 = a ^ 2 * ‖g2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ha_eq, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  have hg2_sq_ne : ‖g2‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg2))
  have hu2 : smcgU g2 s1 y1 = 0 := by
    rw [smcgU_def, hg2_y1, hs1_y1_eq]
    field_simp [ha_ne, hg2_s1_ne, hg2_sq_ne, hΔ2_pos.ne']
    ring
  have hv2 : smcgV g2 s1 y1 1 = -1 / a := by
    rw [smcgV_def, hg2_y1, hs1_y1_eq, hy1_sq]
    field_simp [ha_ne, hg2_s1_ne, hΔ2_pos.ne']
    ring
  have hd2_eq : d 2 = (-1 / a) • s1 := by
    rw [hd2, smcgDir0_def, hu2, hv2, zero_smul, zero_add]
  have hx3_eq : x 3 = x 2 + (-1 / a) • s1 := by
    rw [hx3, hα2, one_smul, hd2_eq]
  change A (x 3) + b = 0
  calc A (x 3) + b = (A (x 2) + b) + (-1 / a) • A s1 := by
        rw [hx3_eq, map_add, map_smul]
        abel
    _ = g2 + (-1 / a) • y1 := by rw [← hy1_eq]
    _ = g2 + (-1 / a) • (a • g2) := by rw [ha_eq]
    _ = (1 + (-1 / a) * a) • g2 := by rw [smul_smul, add_smul, one_smul]
    _ = 0 := by
        have hzero : 1 + (-1 / a) * a = 0 := by
          field_simp [ha_ne]
          ring
        rw [hzero, zero_smul]

/-- Variational exact-line-search corollary of `quadratic_two_dim_finite_termination`: assuming
`IsMinOn` along `d 0 = -(A (x 0) + b)` at step `0` yields finite termination by step `3`. -/
theorem quadratic_two_dim_finite_termination_of_isMinOn
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : Optimization.IsSPD A) (b : EuclideanSpace ℝ (Fin 2))
    {x d : ℕ → EuclideanSpace ℝ (Fin 2)} {α : ℕ → ℝ}
    (hstep : ∀ k < 3, x (k + 1) = x k + α k • d k)
    (hd0 : d 0 = -(A (x 0) + b))
    (hmin0 : IsMinOn (fun t : ℝ ↦ Optimization.quadraticEnergy A (-b) (x 0 + t • d 0))
      Set.univ (α 0))
    (hα1 : α 1 = 1) (hα2 : α 2 = 1)
    (hd1 : d 1 = smcgDir0 (A (x 1) + b) (x 1 - x 0) ((A (x 1) + b) - (A (x 0) + b)) 1)
    (hd2 : d 2 = smcgDir0 (A (x 2) + b) (x 2 - x 1) ((A (x 2) + b) - (A (x 1) + b)) 1) :
    A (x 0) + b = 0 ∨ A (x 1) + b = 0 ∨ A (x 2) + b = 0 ∨ A (x 3) + b = 0 :=
  quadratic_two_dim_finite_termination hA b hstep hd0
    (exactLineSearch_of_isMinOn_cauchyStep hA b (x 0) (d 0) hd0 hmin0)
    hα1 hα2 hd1 hd2

end TwoDimTermination

section Theorem1Counterexample

private def erratumMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 3) else 0

private theorem erratumMat_posDef : erratumMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [erratumMat]
  · have hval : star x ⬝ᵥ erratumMat *ᵥ x = (x 0) ^ 2 + 3 * (x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        erratumMat, Matrix.of_apply]
      norm_num
      ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0)]

/-- Concrete `EuclideanSpace ℝ (Fin 2)` counterexample refuting the literal typo `d 0 = -α₀ g₀`
in `\label{thm:Thorem1}` (`ProSMCG.tex:360`): with `A = diag(1, 3)`, `b = (1, 1)`, `x₀ = (0, 0)`,
and the Cauchy exact stepsize `α₀ = ‖g₀‖^2 / ⟪g₀, A g₀⟫_ℝ = 1/2`, taking `d₀ = -(α₀) • g₀` gives
`x₁ = (-1/4, -1/4)` and non-degenerate SMCG iterates with `g (x j) ≠ 0` for all `j ≤ 3`. -/
theorem not_quadratic_finite_termination_literal_d0 :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2))
      (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ),
      Optimization.IsSPD A ∧
      (∀ k < 3, x (k + 1) = x k + α k • d k) ∧
      α 0 = ‖A (x 0) + b‖ ^ 2 / ⟪A (x 0) + b, A (A (x 0) + b)⟫_ℝ ∧
      d 0 = -(α 0) • (A (x 0) + b) ∧
      α 1 = 1 ∧ α 2 = 1 ∧
      d 1 = smcgDir0 (A (x 1) + b) (x 1 - x 0) ((A (x 1) + b) - (A (x 0) + b)) 1 ∧
      d 2 = smcgDir0 (A (x 2) + b) (x 2 - x 1) ((A (x 2) + b) - (A (x 1) + b)) 1 ∧
      (∀ j ≤ 3, A (x j) + b ≠ 0) := by
  let A := erratumMat.toEuclideanLin.toContinuousLinearMap
  have hA : Optimization.IsSPD A := Optimization.isSPD_toEuclideanCLM_of_posDef erratumMat_posDef
  let mk2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a c ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then a else c
  have hmk2_A : ∀ p q : ℝ, A (mk2 p q) = mk2 p (3 * q) := by
    intro p q
    ext i
    fin_cases i <;>
    · simp only [A, erratumMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, mk2, WithLp.equiv_symm_apply]
      norm_num
  have hmk2_add : ∀ a c r s : ℝ, mk2 a c + mk2 r s = mk2 (a + r) (c + s) := by
    intro a c r s
    ext i
    fin_cases i <;>
    · simp only [PiLp.add_apply, mk2, WithLp.equiv_symm_apply]
      norm_num
  have hmk2_sub : ∀ a c r s : ℝ, mk2 a c - mk2 r s = mk2 (a - r) (c - s) := by
    intro a c r s
    ext i
    fin_cases i <;>
    · simp only [PiLp.sub_apply, mk2, WithLp.equiv_symm_apply]
      norm_num
  have hmk2_smul : ∀ t p q : ℝ, t • mk2 p q = mk2 (t * p) (t * q) := by
    intro t p q
    ext i
    fin_cases i <;>
    · simp only [PiLp.smul_apply, smul_eq_mul, mk2, WithLp.equiv_symm_apply]
      norm_num
  have hmk2_cong : ∀ {a₁ c₁ a₂ c₂ : ℝ}, a₁ = a₂ → c₁ = c₂ → mk2 a₁ c₁ = mk2 a₂ c₂ := by
    rintro a₁ c₁ a₂ c₂ rfl rfl
    rfl
  have hmk2_inner : ∀ p q r s : ℝ, ⟪mk2 p q, mk2 r s⟫_ℝ = p * r + q * s := by
    intro p q r s
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [mk2]
    ring
  have hmk2_sq : ∀ p q : ℝ, ‖mk2 p q‖ ^ 2 = p ^ 2 + q ^ 2 := by
    intro p q
    rw [← real_inner_self_eq_norm_sq, hmk2_inner]
    ring
  have hmk2_ne : ∀ p q : ℝ, p ≠ 0 ∨ q ≠ 0 → mk2 p q ≠ 0 := by
    intro p q hpq h0
    rcases hpq with hp | hq
    · apply hp
      have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simpa [mk2] using hval
    · apply hq
      have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      simpa [mk2] using hval
  let b : EuclideanSpace ℝ (Fin 2) := mk2 1 1
  let x0 : EuclideanSpace ℝ (Fin 2) := mk2 0 0
  let d0 : EuclideanSpace ℝ (Fin 2) := mk2 (-1 / 2) (-1 / 2)
  let x1 : EuclideanSpace ℝ (Fin 2) := mk2 (-1 / 4) (-1 / 4)
  let d1 : EuclideanSpace ℝ (Fin 2) := mk2 (-1) 0
  let x2 : EuclideanSpace ℝ (Fin 2) := mk2 (-5 / 4) (-1 / 4)
  let d2 : EuclideanSpace ℝ (Fin 2) := mk2 (1 / 4) (-1 / 4)
  let x3 : EuclideanSpace ℝ (Fin 2) := mk2 (-1) (-1 / 2)
  let x : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | _ => x3
  let d : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => d0
    | 1 => d1
    | _ => d2
  let α : ℕ → ℝ
    | 0 => (1 / 2 : ℝ)
    | _ => 1
  have hg0 : A (x 0) + b = mk2 1 1 := by
    change A (mk2 0 0) + mk2 1 1 = mk2 1 1
    rw [hmk2_A, hmk2_add]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hAg0 : A (A (x 0) + b) = mk2 1 3 := by
    rw [hg0, hmk2_A]
    exact hmk2_cong rfl (by norm_num)
  have hg1 : A (x 1) + b = mk2 (3 / 4) (1 / 4) := by
    change A (mk2 (-1 / 4) (-1 / 4)) + mk2 1 1 = mk2 (3 / 4) (1 / 4)
    rw [hmk2_A, hmk2_add]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hg2 : A (x 2) + b = mk2 (-1 / 4) (1 / 4) := by
    change A (mk2 (-5 / 4) (-1 / 4)) + mk2 1 1 = mk2 (-1 / 4) (1 / 4)
    rw [hmk2_A, hmk2_add]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hg3 : A (x 3) + b = mk2 0 (-1 / 2) := by
    change A (mk2 (-1) (-1 / 2)) + mk2 1 1 = mk2 0 (-1 / 2)
    rw [hmk2_A, hmk2_add]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hα0_eq : α 0 = ‖A (x 0) + b‖ ^ 2 / ⟪A (x 0) + b, A (A (x 0) + b)⟫_ℝ := by
    rw [hAg0, hg0, hmk2_sq, hmk2_inner]
    change (1 / 2 : ℝ) = _
    norm_num
  have hd0_eq : d 0 = -(α 0) • (A (x 0) + b) := by
    rw [hg0]
    change mk2 (-1 / 2) (-1 / 2) = -(1 / 2 : ℝ) • mk2 1 1
    rw [hmk2_smul]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hs0 : x 1 - x 0 = mk2 (-1 / 4) (-1 / 4) := by
    change mk2 (-1 / 4) (-1 / 4) - mk2 0 0 = mk2 (-1 / 4) (-1 / 4)
    rw [hmk2_sub]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hy0 : (A (x 1) + b) - (A (x 0) + b) = mk2 (-1 / 4) (-3 / 4) := by
    rw [hg1, hg0, hmk2_sub]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hd1_eq :
      d 1 = smcgDir0 (A (x 1) + b) (x 1 - x 0) ((A (x 1) + b) - (A (x 0) + b)) 1 := by
    rw [smcgDir0_def, hy0, hg1, hs0]
    have hu1 :
        smcgU (mk2 (3 / 4) (1 / 4)) (mk2 (-1 / 4) (-1 / 4)) (mk2 (-1 / 4) (-3 / 4)) = -2 := by
      rw [smcgU_def, smcgDelta_def]
      simp only [hmk2_sq, hmk2_inner]
      norm_num
    have hv1 :
        smcgV (mk2 (3 / 4) (1 / 4)) (mk2 (-1 / 4) (-1 / 4)) (mk2 (-1 / 4) (-3 / 4)) 1 = -2 := by
      rw [smcgV_def, smcgDelta_def]
      simp only [hmk2_sq, hmk2_inner]
      norm_num
    rw [hu1, hv1, hmk2_smul, hmk2_smul, hmk2_add]
    change mk2 (-1) 0 = _
    exact hmk2_cong (by norm_num) (by norm_num)
  have hs1 : x 2 - x 1 = mk2 (-1) 0 := by
    change mk2 (-5 / 4) (-1 / 4) - mk2 (-1 / 4) (-1 / 4) = mk2 (-1) 0
    rw [hmk2_sub]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hy1 : (A (x 2) + b) - (A (x 1) + b) = mk2 (-1) 0 := by
    rw [hg2, hg1, hmk2_sub]
    exact hmk2_cong (by norm_num) (by norm_num)
  have hd2_eq :
      d 2 = smcgDir0 (A (x 2) + b) (x 2 - x 1) ((A (x 2) + b) - (A (x 1) + b)) 1 := by
    rw [smcgDir0_def, hy1, hg2, hs1]
    have hu2 : smcgU (mk2 (-1 / 4) (1 / 4)) (mk2 (-1) 0) (mk2 (-1) 0) = -1 := by
      rw [smcgU_def, smcgDelta_def]
      simp only [hmk2_sq, hmk2_inner]
      norm_num
    have hv2 : smcgV (mk2 (-1 / 4) (1 / 4)) (mk2 (-1) 0) (mk2 (-1) 0) 1 = 0 := by
      rw [smcgV_def, smcgDelta_def]
      simp only [hmk2_sq, hmk2_inner]
      norm_num
    rw [hu2, hv2, hmk2_smul, hmk2_smul, hmk2_add]
    change mk2 (1 / 4) (-1 / 4) = _
    exact hmk2_cong (by norm_num) (by norm_num)
  refine ⟨A, b, x, d, α, hA, ?_, hα0_eq, hd0_eq, rfl, rfl, hd1_eq, hd2_eq, ?_⟩
  · intro k hk
    interval_cases k
    · change x1 = x0 + (1 / 2 : ℝ) • d0
      dsimp only [x0, x1, d0]
      rw [hmk2_smul, hmk2_add]
      exact hmk2_cong (by norm_num) (by norm_num)
    · change x2 = x1 + (1 : ℝ) • d1
      dsimp only [x1, x2, d1]
      rw [hmk2_smul, hmk2_add]
      exact hmk2_cong (by norm_num) (by norm_num)
    · change x3 = x2 + (1 : ℝ) • d2
      dsimp only [x2, x3, d2]
      rw [hmk2_smul, hmk2_add]
      exact hmk2_cong (by norm_num) (by norm_num)
  · intro j hj
    interval_cases j
    · rw [hg0]
      exact hmk2_ne 1 1 (Or.inl (by norm_num))
    · rw [hg1]
      exact hmk2_ne (3 / 4) (1 / 4) (Or.inl (by norm_num))
    · rw [hg2]
      exact hmk2_ne (-1 / 4) (1 / 4) (Or.inl (by norm_num))
    · rw [hg3]
      exact hmk2_ne 0 (-1 / 2) (Or.inr (by norm_num))

end Theorem1Counterexample

end

end Papers.arxiv_2303_13345
