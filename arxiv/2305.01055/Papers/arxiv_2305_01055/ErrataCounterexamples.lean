module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01055.BoundedHessian
public import Papers.arxiv_2305_01055.Convergence
public import Papers.arxiv_2305_01055.Counterexamples

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.Gradient

/-!
# Additional Counterexamples (`arXiv:2305.01055v2`)

This module formalizes compiling counterexamples under all standing assumptions for:
1. Section 5 Example 2 ($\frac{1}{2} d_C(x)^2$ failing `ContDiff ℝ 2` /
   `\label{bounded_hessian_assumption}` on compact empty, nonconvex, and convex sets).
2. Section 6 `General APO` stationary-step `0 / 0` doubling and `\label{rem:1902}` omitting
   $x_{t+1} \ne x_t$.
3. Section 7 `\label{thm:3}` Milestone 3 (`\eqref{eq:1086}`, `\eqref{eq:49}`) and Milestone 4
   (`\eqref{eq:15}`, `\eqref{eq:1030}`, `\eqref{eq:1050}`).

All declarations live strictly in `namespace Papers.«arxiv-2305.01055»` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.01055».erratum_sq_dist_not_c2_counterexample`: disproof of `C^2` /
  `HasBoundedHessian` regularity for $\frac{1}{2} d_C^2$ on compact sets (Section 5 Example 2).
- `Papers.«arxiv-2305.01055».generalAPOUnguarded`,
  `Papers.«arxiv-2305.01055».erratum_generalAPO_stationary_counterexample`: unguarded `General APO`
  counterexample with $\beta_t = 2^t$ divergence on a stationary trajectory, alongside stabilization
  of guarded `generalAPO`.
- `Papers.«arxiv-2305.01055».erratum_milestone3_and_4_counterexamples`: concrete counterexamples for
  Milestone 3 `\eqref{eq:1086}`, `\eqref{eq:49}`, and Milestone 4 `\eqref{eq:15}` /
  `\eqref{eq:1030}` / `\eqref{eq:1050}`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`) and `README.md#formalization-notes`:
- Milestone 3 and Milestone 4 (`\label{thm:3}`) `v2` repairs:
  `erratum_milestone3_and_4_counterexamples`.
- Historical `v1` counterexamples (already resolved/removed in `v2`):
  `erratum_sq_dist_not_c2_counterexample`, `generalAPOUnguarded`,
  `erratum_generalAPO_stationary_counterexample`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

private lemma one_toEuclideanLin {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (one_mulVec v.ofLp)

private lemma gramMinEig_one_fin2 : gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  obtain ⟨u, hu, heq⟩ := exists_unit_norm_sq_eq_gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rw [← heq, one_toEuclideanLin, hu, one_pow]

/-! ### 1. Section 5 Example 2: Squared Distance Function Regularity Counterexamples -/

/-- Counterexample for Section 5 Example 2 (`main.tex` L1511, L1526–1533):
1. On $C = \emptyset$, the nearest-point minimizer set is empty.
2. On the compact nonconvex set $C_1 = \{-e_0, e_0\} \subset \mathbb{R}$,
   $\frac{1}{2} d_{C_1}(t e_0)^2 = \frac{1}{2}(1 - |t|)^2$ for $t \in [-1, 1]$, which is not
   differentiable at $0$.
3. On the compact convex set $C_2 = \overline{B}(0, 1) \subset \mathbb{R}$,
   $\frac{1}{2} d_{C_2}^2$ is $C^1$ with $1$-Lipschitz gradient (`[B17]` Example 5.5) and
   $\nabla(\frac{1}{2} d_{C_2}^2)(t e_0) = \max(0, t - 1) e_0$ for $t \ge 0$, yet this gradient is
   not differentiable at $e_0$, so $\frac{1}{2} d_{C_2}^2 \notin C^2(\mathbb{R})$. -/
theorem erratum_sq_dist_not_c2_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let C₁ : Set (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
    let C₂ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    (IsCompact (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      {y ∈ (∅ : Set (EuclideanSpace ℝ (Fin 1))) | ‖y - 0‖ = Metric.infDist 0 ∅} = ∅) ∧
    (IsCompact C₁ ∧ C₁.Nonempty ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        VariationalAnalysis.halfInfDistSq C₁ (t • e₀) = (1 / 2 : ℝ) * (1 - |t|) ^ 2) ∧
      ¬ DifferentiableAt ℝ (VariationalAnalysis.halfInfDistSq C₁) 0) ∧
    (IsCompact C₂ ∧ C₂.Nonempty ∧ IsClosed C₂ ∧ Convex ℝ C₂ ∧
      ContDiff ℝ 1 (VariationalAnalysis.halfInfDistSq C₂) ∧
      LipschitzWith 1 (gradient (VariationalAnalysis.halfInfDistSq C₂)) ∧
      (∀ t : ℝ, 0 ≤ t →
        gradient (VariationalAnalysis.halfInfDistSq C₂) (t • e₀) = max 0 (t - 1) • e₀) ∧
      ¬ DifferentiableAt ℝ (gradient (VariationalAnalysis.halfInfDistSq C₂)) e₀ ∧
      ¬ ContDiff ℝ 2 (VariationalAnalysis.halfInfDistSq C₂)) := by
  intro e₀ C₁ C₂
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hpart1 : IsCompact (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      {y ∈ (∅ : Set (EuclideanSpace ℝ (Fin 1))) | ‖y - 0‖ = Metric.infDist 0 ∅} = ∅ :=
    ⟨isCompact_empty, by ext y; simp⟩
  have hC₁_comp : IsCompact C₁ :=
    (Set.Finite.insert (-e₀) (Set.finite_singleton e₀)).isCompact
  have hC₁_ne : C₁.Nonempty := ⟨-e₀, Set.mem_insert (-e₀) {e₀}⟩
  have hC₁_dist : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      VariationalAnalysis.halfInfDistSq C₁ (t • e₀) = (1 / 2 : ℝ) * (1 - |t|) ^ 2 := by
    intro t ht
    rw [VariationalAnalysis.halfInfDistSq_def]
    have hde : dist (t • e₀) e₀ = 1 - t := by
      rw [dist_eq_norm, show t • e₀ - e₀ = (t - 1) • e₀ by module, norm_smul,
        Real.norm_eq_abs, he0_norm, mul_one, abs_of_nonpos (by linarith [ht.2])]
      ring
    have hdneg : dist (t • e₀) (-e₀) = 1 + t := by
      rw [dist_eq_norm, show t • e₀ - -e₀ = (t + 1) • e₀ by module, norm_smul,
        Real.norm_eq_abs, he0_norm, mul_one, abs_of_nonneg (by linarith [ht.1])]
      ring
    have hinf : Metric.infDist (t • e₀) C₁ = 1 - |t| := by
      refine le_antisymm ?_ ((Metric.le_infDist hC₁_ne).mpr fun y hy ↦ ?_)
      · rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
          exact (Metric.infDist_le_dist_of_mem (Set.mem_insert_of_mem (-e₀) rfl)).trans_eq hde
        · rw [abs_of_neg ht0, show 1 - -t = 1 + t by ring]
          exact (Metric.infDist_le_dist_of_mem (Set.mem_insert (-e₀) {e₀})).trans_eq hdneg
      · rcases hy with rfl | hy
        · rw [hdneg]
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]; linarith
          · rw [abs_of_neg ht0]; ring_nf; exact le_rfl
        · rw [Set.mem_singleton_iff.mp hy, hde]
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]
          · rw [abs_of_neg ht0]; linarith
    rw [hinf]
  have hC₁_not_diff : ¬ DifferentiableAt ℝ (VariationalAnalysis.halfInfDistSq C₁) 0 := by
    intro hdiff
    have hdiff0 : DifferentiableAt ℝ (VariationalAnalysis.halfInfDistSq C₁) ((0 : ℝ) • e₀) := by
      simpa only [zero_smul] using hdiff
    have hline : DifferentiableAt ℝ
        (fun t : ℝ ↦ VariationalAnalysis.halfInfDistSq C₁ (t • e₀)) 0 :=
      show DifferentiableAt ℝ
          (VariationalAnalysis.halfInfDistSq C₁ ∘ fun t : ℝ ↦ t • e₀) 0 from
        hdiff0.comp 0 (differentiableAt_id.smul_const e₀)
    have hsum : DifferentiableAt ℝ (fun t : ℝ ↦
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * t ^ 2 - VariationalAnalysis.halfInfDistSq C₁ (t • e₀)) 0 :=
      ((differentiableAt_const _).add
        ((differentiableAt_id.pow 2).const_mul (1 / 2 : ℝ))).sub hline
    have hev : (fun t : ℝ ↦
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * t ^ 2 - VariationalAnalysis.halfInfDistSq C₁ (t • e₀))
        =ᶠ[𝓝 (0 : ℝ)] abs := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with t ht
      rw [hC₁_dist t ⟨ht.1.le, ht.2.le⟩, ← sq_abs t]
      ring
    exact not_differentiableAt_abs_zero (hsum.congr_of_eventuallyEq hev.symm)
  have hC₂_comp : IsCompact C₂ := isCompact_closedBall 0 1
  have hC₂_ne : C₂.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hC₂_closed : IsClosed C₂ := Metric.isClosed_closedBall
  have hC₂_conv : Convex ℝ C₂ := convex_closedBall 0 1
  have hC₂_cd1 := contDiff_one_halfInfDistSq_of_isClosed_convex hC₂_ne hC₂_closed hC₂_conv
  have hC₂_lip :=
    lipschitzWith_one_gradient_halfInfDistSq_of_isClosed_convex hC₂_ne hC₂_closed hC₂_conv
  have hC₂_grad : ∀ t : ℝ, 0 ≤ t →
      gradient (VariationalAnalysis.halfInfDistSq C₂) (t • e₀) = max 0 (t - 1) • e₀ := by
    intro t ht
    rw [gradient_halfInfDistSq_of_isClosed_convex hC₂_ne hC₂_closed hC₂_conv]
    let p : EuclideanSpace ℝ (Fin 1) := min t 1 • e₀
    have hp_mem : p ∈ C₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_min ht zero_le_one), he0_norm, mul_one]
      exact min_le_right t 1
    have hp_cone : ∀ y ∈ C₂, ⟪t • e₀ - p, y - p⟫_ℝ ≤ 0 := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rcases le_total t 1 with ht1 | h1t
      · have hp_eq : p = t • e₀ := by dsimp [p]; rw [min_eq_left ht1]
        rw [hp_eq, sub_self, inner_zero_left]
      · have hp_eq : p = e₀ := by dsimp [p]; rw [min_eq_right h1t, one_smul]
        rw [hp_eq, show t • e₀ - e₀ = (t - 1) • e₀ by module, inner_smul_left,
          RCLike.conj_to_real, inner_sub_right, real_inner_self_eq_norm_sq, he0_norm, one_pow]
        have hcs : ⟪e₀, y⟫_ℝ ≤ 1 :=
          (real_inner_le_norm e₀ y).trans (by rw [he0_norm, one_mul]; exact hy)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1t) (by linarith)
    have hunp : t • e₀ ∈ Metric.unpSet C₂ := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hC₂_ne hC₂_closed hC₂_conv]; trivial
    have hp_proj : p = Metric.nearestPointProj C₂ (t • e₀) :=
      Metric.eq_nearestPointProj_of_mem_unpSet hunp
        ((Metric.mem_metricProjSet_iff_inner_le_zero hC₂_conv).2 ⟨hp_mem, hp_cone⟩)
    rw [← hp_proj]
    dsimp only [p]
    rw [← sub_smul]
    congr 1
    rcases le_total t 1 with ht1 | h1t
    · rw [min_eq_left ht1, sub_self, max_eq_left (sub_nonpos.mpr ht1)]
    · rw [min_eq_right h1t, max_eq_right (sub_nonneg.mpr h1t)]
  have hC₂_not_diff :
      ¬ DifferentiableAt ℝ (gradient (VariationalAnalysis.halfInfDistSq C₂)) e₀ := by
    intro hdiff
    let f : ℝ → ℝ := fun t ↦ ⟪e₀, gradient (VariationalAnalysis.halfInfDistSq C₂) ((1 + t) • e₀)⟫_ℝ
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (1 + t) • e₀) 0 :=
      ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).smul_const e₀
    have hg0 : DifferentiableAt ℝ (gradient (VariationalAnalysis.halfInfDistSq C₂))
        ((1 + (0 : ℝ)) • e₀) := by
      simpa using hdiff
    have hgrad_line : DifferentiableAt ℝ
        (fun t : ℝ ↦ gradient (VariationalAnalysis.halfInfDistSq C₂) ((1 + t) • e₀)) 0 :=
      show DifferentiableAt ℝ
          (gradient (VariationalAnalysis.halfInfDistSq C₂) ∘ fun t : ℝ ↦ (1 + t) • e₀) 0 from
        hg0.comp 0 hline
    have hcomp : DifferentiableAt ℝ f 0 :=
      show DifferentiableAt ℝ (innerSL ℝ e₀ ∘
          fun t : ℝ ↦ gradient (VariationalAnalysis.halfInfDistSq C₂) ((1 + t) • e₀)) 0 from
        (innerSL ℝ e₀).differentiableAt.comp 0 hgrad_line
    have hdiff_abs_expr : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * f t - t) 0 :=
      (hcomp.const_mul 2).sub differentiableAt_id
    have hev : (fun t : ℝ ↦ 2 * f t - t) =ᶠ[𝓝 (0 : ℝ)] abs := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      dsimp only [f]
      rw [hC₂_grad (1 + t) (by linarith [mem_Ioi.mp ht]), inner_smul_right,
        real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one, add_sub_cancel_left]
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [max_eq_right ht0, abs_of_nonneg ht0]; ring
      · rw [max_eq_left ht0.le, abs_of_neg ht0]; ring
    exact not_differentiableAt_abs_zero (hdiff_abs_expr.congr_of_eventuallyEq hev.symm)
  have hC₂_not_c2 : ¬ ContDiff ℝ 2 (VariationalAnalysis.halfInfDistSq C₂) := by
    intro hc2
    have hf2 := ((hc2.contDiffAt (x := e₀)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
    let toDualSymm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.toLinearIsometry
    have hgrad_eq : gradient (VariationalAnalysis.halfInfDistSq C₂) =
        fun z ↦ toDualSymm (fderiv ℝ (VariationalAnalysis.halfInfDistSq C₂) z) := rfl
    rw [hgrad_eq] at hC₂_not_diff
    exact hC₂_not_diff (toDualSymm.toContinuousLinearMap.differentiableAt.comp e₀ hf2)
  exact ⟨hpart1, ⟨hC₁_comp, hC₁_ne, hC₁_dist, hC₁_not_diff⟩,
    ⟨hC₂_comp, hC₂_ne, hC₂_closed, hC₂_conv, hC₂_cd1, hC₂_lip, hC₂_grad,
      hC₂_not_diff, hC₂_not_c2⟩⟩

/-! ### 2. Section 6 `General APO`: Stationary-Step `0 / 0` Doubling Counterexample -/

/-- Unguarded transcription of `\label{general_beta_oracle}` (`main.tex` L1957–1980), where
`xNext = xCurr` updates only `ζNext, ξNext` and falls through to
`ρ_t = -(2 * (g xNext - g xCurr)) / ‖xNext - xCurr‖ ^ 2` (`0 / 0 = 0` under totalized division)
and `else (2 * β, ζNext, ξNext)`. -/
def generalAPOUnguarded {n : ℕ} [NeZero n] (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n))
    (β ζCurr ξCurr ε : ℝ) : ℝ × ℝ × ℝ :=
  let ζNext := if xNext = xCurr then ζCurr
    else max ζCurr
      (‖gradient h xNext + gradient φ xNext - gradient h xCurr - gradient φ xCurr‖ ^ 2 /
        ‖xNext - xCurr‖ ^ 2)
  let ξNext := if xNext = xCurr then ξCurr
    else max ξCurr (‖gradient φ xNext - gradient φ xCurr‖ ^ 2 / ‖xNext - xCurr‖ ^ 2)
  let σTilde := gramMinEig MBarNext
  if σTilde = 0 then
    (β, ζNext, ξNext)
  else
    let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr β
    let ρ_t := -(2 * (g xNext - g xCurr)) / ‖xNext - xCurr‖ ^ 2
    if (1 / 4 : ℝ) * ρ_t > (8 * (ζNext + ξNext + ε)) / (β * σTilde) then
      (β, ζNext, ξNext)
    else
      (2 * β, ζNext, ξNext)

theorem generalAPOUnguarded_def {n : ℕ} [NeZero n] (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n))
    (β ζCurr ξCurr ε : ℝ) :
    generalAPOUnguarded h φ MBarNext yNext zCurr xCurr xNext β ζCurr ξCurr ε =
      (let ζNext := if xNext = xCurr then ζCurr
        else max ζCurr
          (‖gradient h xNext + gradient φ xNext - gradient h xCurr - gradient φ xCurr‖ ^ 2 /
            ‖xNext - xCurr‖ ^ 2)
       let ξNext := if xNext = xCurr then ξCurr
        else max ξCurr (‖gradient φ xNext - gradient φ xCurr‖ ^ 2 / ‖xNext - xCurr‖ ^ 2)
       let σTilde := gramMinEig MBarNext
       if σTilde = 0 then
         (β, ζNext, ξNext)
       else
         let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr β
         let ρ_t := -(2 * (g xNext - g xCurr)) / ‖xNext - xCurr‖ ^ 2
         if (1 / 4 : ℝ) * ρ_t > (8 * (ζNext + ξNext + ε)) / (β * σTilde) then
           (β, ζNext, ξNext)
         else
           (2 * β, ζNext, ξNext)) := by rfl

/-- Counterexample showing that the unguarded `General APO` (`main.tex` L1957–1980)
doubles $\beta_t = 2^t$ forever on a stationary bounded `IsMetaISADRun` trajectory with
$\tilde{\sigma} = 1$, falsifying `\label{general_beta_oracle_fulfills_requirements}` and showing
`\label{rem:1902}` (L1989) omits $x_{t+1} \ne x_t$, whereas guarded `generalAPO` yields a valid
`IsGeneralISADRun` with constant $\beta_t \equiv 1$ fulfilling `IsAdaptivePenaltySeq`. -/
theorem erratum_generalAPO_stationary_counterexample :
    let MBar : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let xStat : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let yStat := witnessY
    let zStat := witnessZ
    let βUnguarded : ℕ → ℝ := fun t ↦ (2 : ℝ) ^ t
    let βGuarded : ℕ → ℝ := fun _ ↦ 1
    ContDiff ℝ 2 witnessH ∧ HasBoundedHessian 1 witnessH ∧
      IsProperEReal witnessP ∧ LowerSemicontinuous witnessP ∧
      0 < gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsBoundedTrajectory xStat yStat zStat ∧
      IsMetaISADRun witnessH witnessP 0 MBar βUnguarded xStat yStat zStat ∧
      (∀ t : ℕ, (βUnguarded (t + 1), (0 : ℝ), (0 : ℝ)) =
        generalAPOUnguarded witnessH 0 (MBar (t + 1)) (yStat (t + 1)) (zStat t)
          (xStat t) (xStat (t + 1)) (βUnguarded t) 0 0 1) ∧
      ¬ IsAdaptivePenaltySeq witnessH 0 (gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ))
        MBar βUnguarded xStat yStat zStat ∧
      (gramMinEig (MBar 1) ≠ 0 ∧
        (1 / 4 : ℝ) * (-(2 * (xSubproblemObj witnessH 0 (MBar 1) (yStat 1) (zStat 0)
          (xStat 0) (βGuarded 0) (xStat 1) -
            xSubproblemObj witnessH 0 (MBar 1) (yStat 1) (zStat 0)
              (xStat 0) (βGuarded 0) (xStat 0))) / ‖xStat 1 - xStat 0‖ ^ 2) ≤
          (8 * (0 + 0 + 1)) / (βGuarded 0 * gramMinEig (MBar 1)) ∧
        (generalAPO witnessH 0 (MBar 1) (yStat 1) (zStat 0) (xStat 0) (xStat 1)
          (βGuarded 0) 0 0 1).1 = βGuarded 0) ∧
      IsGeneralISADRun witnessH witnessP 0 1 MBar βGuarded (fun _ ↦ 0) (fun _ ↦ 0)
        xStat yStat zStat ∧
      IsAdaptivePenaltySeq witnessH 0 (gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ))
        MBar βGuarded xStat yStat zStat := by
  intro MBar xStat yStat zStat βUnguarded βGuarded
  have hσ1 : gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := gramMinEig_one_fin2
  have hbdd : IsBoundedTrajectory xStat yStat zStat := by
    rw [isBoundedTrajectory_iff_exists_bound]
    exact ⟨1, zero_lt_one, fun t ↦ by simp [xStat, yStat, zStat]⟩
  have hstep_gen : ∀ β : ℕ → ℝ, (∀ t, 0 < β t) →
      IsMetaISADRun witnessH witnessP 0 MBar β xStat yStat zStat := by
    intro β hβ_pos
    rw [isMetaISADRun_def]
    intro t
    rw [isMetaISADStep_def]
    refine ⟨hβ_pos t, by rw [witnessP_apply]; exact EReal.coe_ne_top _, ?_, ?_,
      by simp [MBar, xStat, yStat, zStat]⟩
    · rw [isMinOn_iff]
      intro y _
      simp only [yStat, zStat, xStat, witnessY_apply, witnessZ_apply, inner_zero_left, zero_add,
        map_zero, zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, witnessP_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hβt : 0 < β t := hβ_pos t
      positivity
    · let g := xSubproblemObj witnessH 0 (MBar (t + 1)) (yStat (t + 1)) (zStat t) (xStat t) (β t)
      have hg_eq : g = fun u : EuclideanSpace ℝ (Fin 2) ↦ ((1 + β t) / 2 : ℝ) * ‖u‖ ^ 2 + 0 := by
        ext u
        dsimp only [g, MBar, yStat, zStat, xStat]
        have hbreg0 : ∀ u' v' : EuclideanSpace ℝ (Fin 2),
            bregmanDivergence (0 : EuclideanSpace ℝ (Fin 2) → ℝ) u' v' = 0 := fun u' v' ↦ by
          rw [bregmanDivergence_def]; simp
        rw [xSubproblemObj_def, witnessH_apply, witnessY_apply, witnessZ_apply, inner_zero_left,
          sub_zero, sub_zero, one_toEuclideanLin, hbreg0, add_zero]
        ring
      have hg_cd : ContDiff ℝ 1 g := by
        rw [hg_eq]
        exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const
      rw [mem_criticalSetReal_iff_gradient_eq_zero hg_cd.contDiffAt, hg_eq]
      have hg_grad :=
        (TauCeti.hasGradientAt_mul_norm_sq_add (1 + β t) (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)))
      rw [smul_zero] at hg_grad
      exact hg_grad.gradient
  have hung_rec : ∀ t : ℕ, (βUnguarded (t + 1), (0 : ℝ), (0 : ℝ)) =
      generalAPOUnguarded witnessH 0 (MBar (t + 1)) (yStat (t + 1)) (zStat t)
        (xStat t) (xStat (t + 1)) (βUnguarded t) 0 0 1 := fun t ↦ by
    rw [generalAPOUnguarded_def]
    dsimp only [MBar, xStat, βUnguarded]
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), hσ1,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 one_ne_zero)]
    have hfail : ¬ (1 / 4 : ℝ) * (-(2 * (xSubproblemObj witnessH 0 1 (yStat (t + 1)) (zStat t)
        0 ((2 : ℝ) ^ t) 0 - xSubproblemObj witnessH 0 1 (yStat (t + 1)) (zStat t)
        0 ((2 : ℝ) ^ t) 0)) / ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2) >
        (8 * (0 + 0 + 1)) / ((2 : ℝ) ^ t * 1) := by
      simp only [sub_self, mul_zero, neg_zero, zero_div, mul_one, zero_add]
      have hpos : (0 : ℝ) < 8 / (2 : ℝ) ^ t := by positivity
      linarith
    rw [ite_eq_right_iff.mpr (fun hgt ↦ absurd hgt hfail), pow_succ']
  have hnot_apo : ¬ IsAdaptivePenaltySeq witnessH 0 (gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ))
      MBar βUnguarded xStat yStat zStat := by
    intro hapo
    obtain ⟨K, -, -, -, hstab, -⟩ := isAdaptivePenaltySeq_iff.mp hapo
    have heq := hstab (K + 1) (Nat.lt_succ_self K)
    dsimp only [βUnguarded] at heq
    rw [pow_succ'] at heq
    have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    linarith
  have hrem_fail : gramMinEig (MBar 1) ≠ 0 ∧
      (1 / 4 : ℝ) * (-(2 * (xSubproblemObj witnessH 0 (MBar 1) (yStat 1) (zStat 0)
        (xStat 0) (βGuarded 0) (xStat 1) -
          xSubproblemObj witnessH 0 (MBar 1) (yStat 1) (zStat 0)
            (xStat 0) (βGuarded 0) (xStat 0))) / ‖xStat 1 - xStat 0‖ ^ 2) ≤
        (8 * (0 + 0 + 1)) / (βGuarded 0 * gramMinEig (MBar 1)) ∧
      (generalAPO witnessH 0 (MBar 1) (yStat 1) (zStat 0) (xStat 0) (xStat 1)
        (βGuarded 0) 0 0 1).1 = βGuarded 0 := by
    dsimp only [MBar, xStat, βGuarded]
    rw [hσ1]
    refine ⟨one_ne_zero, ?_, ?_⟩
    · simp only [sub_self, mul_zero, neg_zero, zero_div, mul_one, zero_add]; norm_num
    · rw [generalAPO_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  have hrun_gen : IsGeneralISADRun witnessH witnessP 0 1 MBar βGuarded (fun _ ↦ 0) (fun _ ↦ 0)
      xStat yStat zStat := by
    rw [isGeneralISADRun_def]
    refine ⟨zero_lt_one, rfl, rfl, fun t ↦
      ⟨(isMetaISADRun_def _ _ _ _ _ _ _ _).mp (hstep_gen βGuarded (fun _ ↦ zero_lt_one)) t, ?_⟩⟩
    rw [generalAPO_def]; dsimp only [xStat, βGuarded]
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  have hapo_gen : IsAdaptivePenaltySeq witnessH 0 (gramMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ))
      MBar βGuarded xStat yStat zStat := by
    rw [isAdaptivePenaltySeq_iff]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k _ ↦ rfl, fun k _ ↦ ?_, fun k _ ↦ ?_⟩
    · simp [xStat]
    · have hzero : ∀ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
          empiricalLipschitz F xStat = 0 := fun F ↦
        empiricalLipschitz_eq_zero_of_const_step F fun _ ↦ rfl
      rw [hzero, hzero, hσ1]; dsimp only [βGuarded]; norm_num
  exact ⟨contDiff_witnessH, hasBoundedHessian_witnessH, isProper_and_lsc_witnessP.1,
    isProper_and_lsc_witnessP.2.1, by rw [hσ1]; exact zero_lt_one, hbdd,
    hstep_gen βUnguarded (fun t ↦ by positivity), hung_rec, hnot_apo, hrem_fail,
    hrun_gen, hapo_gen⟩

/-! ### 3. Section 7 `\label{thm:3}` Milestones 3 & 4 Counterexamples -/

/-- Counterexamples for the four Milestone 3 and Milestone 4 proof discrepancies in
`main.tex` (`\label{thm:3}`):
1. Milestone 3 `\eqref{eq:1086}` (`L2968–2976, L3056`): dropping `2` on $\|\mathbb{E}[M]x_t\|$
   and inserting $s_{t+1}$ before $\frac{\bar{\beta}}{2} B^2 \|\delta_{t+1}\|^2$ yields false upper
   bounds `8 < 11` and `10 < 11` on a step satisfying all standing assumptions, whereas the
   repaired bound `11 ≤ 11` holds (`Convergence.lean` L767–769).
2. Milestone 3 `\eqref{eq:49}` (`L3056, L3062`): a one-sided bound
   $e_{t+1} \le t^{-(1+0.25\epsilon)}$ on a signed sequence (`e_t = -1`) fails to imply $\sum e_t$
   converges.
3. Milestone 4 `\eqref{eq:15}` / `\eqref{eq:1030}` (`L3125, L3140`): multiplying $\sum d_{t+1}$ by
   `1 / 2` yields `4 < 7` on a valid bounded `IsMetaISADRun` with strongly convex
   quadratic $h$, proper l.s.c. $P$, $\bar{M}^t \to A$, and `IsAdaptivePenaltySeq`, in both `Ico`
   and `Icc` sum conventions, whereas the repaired bound without `1 / 2` holds (`7 ≤ 8`).
4. Milestone 4 `\eqref{eq:1050}` (`L3176`): comparing $\mathcal{L}_{\bar{\beta}}(x_t, y_{t+1},
   z_t; \bar{M}^{t+1})$ against $(x_{t+1}, \tilde{y}, z_{t+1})$ fails (`0 > -1`) on a valid
   `IsMetaISADStep`. -/
theorem erratum_milestone3_and_4_counterexamples :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    -- (1) Milestone 3 \eqref{eq:1086}
    (let A : Matrix (Fin 2) (Fin 2) ℝ := 1
     let MBar : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then 1 else (2 : ℝ) • 1
     let MHat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (3 : ℝ) • 1
     let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
     let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
     let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
     let s : ℝ := 1 / 2
     let B : ℝ := 1
     let βBar : ℝ := 4
     let eStep := augLagrangianMatrixStep βBar MBar x y z 0
     MBar 1 - MBar 0 = s • ((MHat 0 - A) - (MBar 0 - A)) ∧
       0 < s ∧ s < 1 ∧
       ‖x 0‖ ≤ B ∧ ‖A.toEuclideanLin (x 0)‖ ≤ B ∧ ‖y 0‖ ≤ B ∧ ‖z 0‖ ≤ B ∧
       eStep = 11 ∧
       eStep > ((3 * βBar) / 2 + 1) * B ^ 2 * s * (‖MHat 0 - A‖ + ‖MBar 0 - A‖) +
         (βBar / 2) * B ^ 2 * s * ‖MBar 1 - A‖ ^ 2 ∧
       eStep > (2 * βBar + 1) * B ^ 2 * s * (‖MHat 0 - A‖ + ‖MBar 0 - A‖) +
         (βBar / 2) * B ^ 2 * s * ‖MBar 1 - A‖ ^ 2 ∧
       |eStep| ≤ (2 * βBar + 1) * B ^ 2 * s * (‖MHat 0 - A‖ + ‖MBar 0 - A‖) +
         (βBar / 2) * B ^ 2 * (‖MBar 1 - A‖ ^ 2 + ‖MBar 0 - A‖ ^ 2)) ∧
    -- (2) Milestone 3 \eqref{eq:49}
    (let e : ℕ → ℝ := fun _ ↦ -1
     (∀ ε > (0 : ℝ), ∀ t ≥ (1 : ℕ), e (t + 1) ≤ (1 : ℝ) / (t : ℝ) ^ (1 + 0.25 * ε)) ∧
       ¬ Summable e ∧
       Filter.Tendsto (fun N ↦ ∑ i ∈ Finset.Ico 1 N, e i) Filter.atTop Filter.atBot) ∧
    -- (3) Milestone 4 \eqref{eq:15} / \eqref{eq:1030}
    (let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u - e₀‖ ^ 2
     let P : EuclideanSpace ℝ (Fin 2) → EReal := fun v ↦
       if v = (5 : ℝ) • e₀ then (7 : EReal) else if v = e₀ then (0 : EReal) else ⊤
     let A : Matrix (Fin 2) (Fin 2) ℝ := 1
     let MBar : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
       if k = 2 ∨ k = 3 then (5 : ℝ) • 1 else 1
     let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
     let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 2 ∨ k = 3 then (5 : ℝ) • e₀ else e₀
     let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
     let β : ℕ → ℝ := fun _ ↦ 1
     let σ := gramMinEig A
     let d := augLagrangianErrorSeq σ 1 A MBar x y z
     let μ := empiricalLipschitz (fun u ↦ gradient h u +
       gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) u) x ^ 2
     let ν := empiricalLipschitz (gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) x ^ 2
     let C₁ := -(1 / 2 : ℝ) * (1 - (8 * (μ + ν)) / (σ * 1))
     ContDiff ℝ 2 h ∧ HasBoundedHessian 1 h ∧
       IsProperEReal P ∧ LowerSemicontinuous P ∧ 0 < σ ∧
       Filter.Tendsto MBar Filter.atTop (nhds A) ∧
       IsBoundedTrajectory x y z ∧
       IsMetaISADRun h P 0 MBar β x y z ∧
       IsAdaptivePenaltySeq h 0 σ MBar β x y z ∧
       (augLagrangian h P 1 (MBar 2) (x 2) (y 2) (z 2)).toReal -
           (augLagrangian h P 1 (MBar 1) (x 1) (y 1) (z 1)).toReal = 7 ∧
       (∑ t ∈ Finset.Ico 1 2, d (t + 1)) = 8 ∧
       (∑ t ∈ Finset.Icc 1 2, d (t + 1)) = 8 ∧
       (augLagrangian h P 1 (MBar 2) (x 2) (y 2) (z 2)).toReal -
           (augLagrangian h P 1 (MBar 1) (x 1) (y 1) (z 1)).toReal >
         (∑ t ∈ Finset.Ico 1 2, C₁ * ‖x (t + 1) - x t‖ ^ 2) +
           (4 * ν / (σ * 1)) * ‖x 1 - x 0‖ ^ 2 +
           (1 / 2 : ℝ) * (∑ t ∈ Finset.Ico 1 2, d (t + 1)) ∧
       (augLagrangian h P 1 (MBar 2) (x 2) (y 2) (z 2)).toReal -
           (augLagrangian h P 1 (MBar 1) (x 1) (y 1) (z 1)).toReal >
         (∑ t ∈ Finset.Ico 1 2, C₁ * ‖x (t + 1) - x t‖ ^ 2) +
           (4 * ν / (σ * 1)) * ‖x 1 - x 0‖ ^ 2 +
           (1 / 2 : ℝ) * (∑ t ∈ Finset.Icc 1 2, d (t + 1))) ∧
    -- (4) Milestone 4 \eqref{eq:1050}
    (let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -⟪e₀, u⟫_ℝ
     let P : EuclideanSpace ℝ (Fin 2) → EReal := 0
     let MBarNext : Matrix (Fin 2) (Fin 2) ℝ := 1
     IsMetaISADStep h P 0 MBarNext 1 0 e₀ 0 0 (-e₀) ∧ P e₀ ≠ ⊤ ∧
       (augLagrangian h P 1 MBarNext 0 0 0).toReal >
         (augLagrangian h P 1 MBarNext e₀ e₀ (-e₀)).toReal) := by
  intro e₀
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he0_ne : e₀ ≠ 0 := by intro h0; simp [h0] at he0_norm
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    have hone_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by simp
    refine le_antisymm hone_le ?_
    have hsq := (gramMinEig_mul_norm_sq_le (1 : Matrix (Fin 2) (Fin 2) ℝ) e₀).2.trans_eq
      (by rw [gramMaxEig_eq_norm_sq, ← mul_pow])
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsqrt
    rwa [one_toEuclideanLin, he0_norm, mul_one] at hsqrt
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): Milestone 3 \eqref{eq:1086}
    intro A MBar MHat x y z s B βBar eStep
    have hM0 : MBar 0 = 1 := by simp [MBar]
    have hM1 : MBar 1 = (2 : ℝ) • 1 := by simp [MBar]
    have hstepM : MBar 1 - MBar 0 = s • ((MHat 0 - A) - (MBar 0 - A)) := by
      rw [hM1, hM0]; dsimp only [MHat, A, s]; ext i j; simp; ring
    have hAe0 : A.toEuclideanLin (x 0) = e₀ := one_toEuclideanLin e₀
    have hMHat_norm : ‖MHat 0 - A‖ = 2 := by
      dsimp only [MHat, A]
      rw [show (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = (2 : ℝ) • 1 by
          ext i j; simp; ring,
        norm_smul, Real.norm_eq_abs, hnorm_one]; norm_num
    have hM1_norm : ‖MBar 1 - A‖ = 1 := by
      rw [hM1]; dsimp only [A]
      rw [show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = 1 by
          ext i j; simp; ring,
        hnorm_one]
    have hM0_norm : ‖MBar 0 - A‖ = 0 := by simp [MBar, A]
    have heStep : eStep = 11 := by
      dsimp only [eStep]
      rw [augLagrangianMatrixStep_def]
      dsimp only [x, y, z, βBar]
      rw [hM0, show MBar (0 + 1) = (2 : ℝ) • 1 from hM1,
        show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 : ℝ) • 1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) by
          ext i j; simp; ring,
        map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, one_toEuclideanLin,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, he0_norm,
        show (2 : ℝ) • e₀ - -e₀ = (3 : ℝ) • e₀ by module,
        show e₀ - -e₀ = (2 : ℝ) • e₀ by module,
        norm_smul, norm_smul, Real.norm_eq_abs, he0_norm]
      norm_num
    refine ⟨hstepM, by norm_num [s], by norm_num [s], by simp [x, B, he0_norm],
      by rw [hAe0, he0_norm], by simp [y, B, he0_norm], by simp [z, B, he0_norm], heStep,
      ?_, ?_, ?_⟩
    · rw [heStep, hMHat_norm, hM0_norm, hM1_norm]; dsimp only [B, s, βBar]; norm_num
    · rw [heStep, hMHat_norm, hM0_norm, hM1_norm]; dsimp only [B, s, βBar]; norm_num
    · rw [heStep, hMHat_norm, hM0_norm, hM1_norm, abs_of_nonneg (by norm_num)]
      dsimp only [B, s, βBar]; norm_num
  · -- Part (2): Milestone 3 \eqref{eq:49}
    intro e
    refine ⟨fun ε hε t ht ↦ ?_, fun hsum ↦ ?_, ?_⟩
    · have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrhs : (0 : ℝ) ≤ 1 / (t : ℝ) ^ (1 + 0.25 * ε) := by positivity
      dsimp only [e]; linarith
    · have h0 := tendsto_nhds_unique hsum.tendsto_atTop_zero tendsto_const_nhds
      norm_num [e] at h0
    · have heq : (fun N ↦ ∑ i ∈ Finset.Ico 1 N, e i) =ᶠ[Filter.atTop]
          fun N : ℕ ↦ -((N - 1 : ℕ) : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        simp [e, Finset.sum_const, Nat.card_Ico]
      refine Filter.Tendsto.congr' heq.symm (Filter.tendsto_neg_atTop_atBot.comp ?_)
      exact tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨M + 1, fun _ hn ↦ by omega⟩)
  · -- Part (3): Milestone 4 \eqref{eq:15} / \eqref{eq:1030}
    intro h P A MBar x y z β σ d μ ν C₁
    have h5e0_ne : (5 : ℝ) • e₀ ≠ e₀ := fun heq ↦ by
      have h0 : (4 : ℝ) • e₀ = 0 := by
        calc (4 : ℝ) • e₀ = (5 : ℝ) • e₀ - e₀ := by module
          _ = e₀ - e₀ := by rw [heq]
          _ = 0 := sub_self e₀
      have hn := congr_arg norm h0
      rw [norm_smul, Real.norm_eq_abs, he0_norm, norm_zero] at hn
      norm_num at hn
    have hgrad_h : ∀ u : EuclideanSpace ℝ (Fin 2), gradient h u = u - e₀ := fun u ↦ by
      have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v - e₀‖ ^ 2)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • (u - e₀))) u :=
        hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub e₀ u)
      have hg : HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖v - e₀‖ ^ 2)
          (u - e₀) u := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert h0.const_mul (1 / 2 : ℝ) using 1
        rw [← map_smul, smul_smul]; norm_num
      exact hg.gradient
    have hh_cd : ContDiff ℝ 2 h :=
      contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    have hh_bh : HasBoundedHessian 1 h := by
      have hquad :
          h = quadraticObj ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (-e₀) (1 / 2) := by
        ext u
        dsimp only [h]
        rw [quadraticObj_apply, map_smul, LinearMap.smul_apply, one_toEuclideanLin,
          inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, he0_norm,
          inner_neg_left, real_inner_comm u e₀]
        ring
      rw [hasBoundedHessian_iff]
      intro u
      rw [hquad, hessianMatrix_quadraticObj, Matrix.transpose_smul, Matrix.transpose_one,
        ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul, sub_self]
      have h12 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; simp; ring
      rw [h12]
      exact ⟨(Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).posSemidef.smul
          (by norm_num),
        Matrix.PosSemidef.zero⟩
    have h7_coe : (7 : EReal) = ((7 : ℝ) : EReal) := by norm_cast
    have hP5 : P ((5 : ℝ) • e₀) = ((7 : ℝ) : EReal) := by simp [P, h7_coe]
    have hPe0 : P e₀ = ((0 : ℝ) : EReal) := by simp [P, h5e0_ne.symm]
    have hP_ne : ∀ v, v ≠ (5 : ℝ) • e₀ → v ≠ e₀ → P v = ⊤ := fun v h1 h2 ↦ by
      simp [P, h1, h2]
    have hP_prop : IsProperEReal P := by
      refine isProperEReal_iff.mpr ⟨fun v ↦ ?_, e₀, by rw [hPe0]; exact EReal.coe_ne_top 0⟩
      by_cases h1 : v = (5 : ℝ) • e₀
      · rw [h1, hP5]; exact EReal.coe_ne_bot 7
      · by_cases h2 : v = e₀
        · rw [h2, hPe0]; exact EReal.coe_ne_bot 0
        · rw [hP_ne v h1 h2]; exact top_ne_bot
    have hP_lsc : LowerSemicontinuous P := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro a
      change IsOpen {v : EuclideanSpace ℝ (Fin 2) | a < P v}
      induction a using EReal.rec with
      | bot =>
        have heq : {v : EuclideanSpace ℝ (Fin 2) | ⊥ < P v} = Set.univ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact lt_of_le_of_ne bot_le ((isProperEReal_iff.mp hP_prop).1 v).symm
        rw [heq]; exact isOpen_univ
      | coe r =>
        by_cases hr0 : r < 0
        · have heq : {v : EuclideanSpace ℝ (Fin 2) | (r : EReal) < P v} = Set.univ := by
            ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            by_cases h1 : v = (5 : ℝ) • e₀
            · rw [h1, hP5, EReal.coe_lt_coe_iff]; linarith
            · by_cases h2 : v = e₀
              · rw [h2, hPe0]; exact EReal.coe_lt_coe_iff.mpr hr0
              · rw [hP_ne v h1 h2]; exact EReal.coe_lt_top r
          rw [heq]; exact isOpen_univ
        · by_cases hr7 : r < 7
          · have heq : {v : EuclideanSpace ℝ (Fin 2) | (r : EReal) < P v} =
                ({e₀} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
              ext v; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
              by_cases h1 : v = (5 : ℝ) • e₀
              · rw [h1, hP5, EReal.coe_lt_coe_iff]
                exact ⟨fun _ ↦ h5e0_ne, fun _ ↦ hr7⟩
              · by_cases h2 : v = e₀
                · rw [h2, hPe0, EReal.coe_lt_coe_iff]
                  exact ⟨fun hlt ↦ absurd hlt hr0, fun hne ↦ absurd rfl hne⟩
                · rw [hP_ne v h1 h2]
                  exact ⟨fun _ ↦ h2, fun _ ↦ EReal.coe_lt_top r⟩
            rw [heq]; exact isClosed_singleton.isOpen_compl
          · have heq : {v : EuclideanSpace ℝ (Fin 2) | (r : EReal) < P v} =
                ({(5 : ℝ) • e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
              ext v
              simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              by_cases h1 : v = (5 : ℝ) • e₀
              · rw [h1, hP5, EReal.coe_lt_coe_iff]
                exact ⟨fun hlt ↦ absurd hlt hr7, fun hm ↦ absurd (Or.inl rfl) hm⟩
              · by_cases h2 : v = e₀
                · rw [h2, hPe0, EReal.coe_lt_coe_iff]
                  exact ⟨fun hlt ↦ absurd hlt (by linarith [not_lt.mp hr7]),
                    fun hm ↦ absurd (Or.inr rfl) hm⟩
                · rw [hP_ne v h1 h2]
                  exact ⟨fun _ hm ↦ hm.elim h1 h2, fun _ ↦ EReal.coe_lt_top r⟩
            rw [heq]
            have hfin : ({(5 : ℝ) • e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))).Finite :=
              Set.Finite.insert _ (Set.finite_singleton _)
            exact hfin.isClosed.isOpen_compl
      | top =>
        have heq : {v : EuclideanSpace ℝ (Fin 2) | ⊤ < P v} = ∅ := by
          ext v; simp
        rw [heq]; exact isOpen_empty
    have hσ : σ = 1 := gramMinEig_one_fin2
    have hM_ge4 : ∀ k ≥ (4 : ℕ), MBar k = A := fun k hk ↦ by
      dsimp only [MBar, A]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have htendM : Filter.Tendsto MBar Filter.atTop (nhds A) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨4, fun k hk ↦ (hM_ge4 k hk).symm⟩)
    have hbdd : IsBoundedTrajectory x y z := by
      rw [isBoundedTrajectory_iff_exists_bound]
      refine ⟨5, by norm_num, fun t ↦ ?_⟩
      dsimp only [x, y, z]
      refine ⟨by rw [he0_norm]; norm_num, ?_, by simp⟩
      split_ifs
      · rw [norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
      · rw [he0_norm]; norm_num
    have hM_cases : ∀ t : ℕ,
        (MBar (t + 1) = (5 : ℝ) • 1 ∧ y (t + 1) = (5 : ℝ) • e₀) ∨
        (MBar (t + 1) = 1 ∧ y (t + 1) = e₀) := fun t ↦ by
      by_cases h12 : t + 1 = 2 ∨ t + 1 = 3
      · left; exact ⟨ite_eq_left_iff.mpr fun h ↦ absurd h12 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h12 h⟩
      · right; exact ⟨ite_eq_right_iff.mpr fun h ↦ absurd h h12,
          ite_eq_right_iff.mpr fun h ↦ absurd h h12⟩
    have hrun : IsMetaISADRun h P 0 MBar β x y z := by
      rw [isMetaISADRun_def]
      intro t
      rw [isMetaISADStep_def]
      have hy_top : P (y (t + 1)) ≠ ⊤ := by
        rcases hM_cases t with ⟨_, hy_eq⟩ | ⟨_, hy_eq⟩
        · rw [hy_eq, hP5]; exact EReal.coe_ne_top 7
        · rw [hy_eq, hPe0]; exact EReal.coe_ne_top 0
      have hy_min : IsMinOn (fun v ↦ P v + ((⟪z t, v⟫_ℝ +
          (β t / 2) * ‖(MBar (t + 1)).toEuclideanLin (x t) - v‖ ^ 2 : ℝ) : EReal))
          Set.univ (y (t + 1)) := by
        rw [isMinOn_iff]
        intro v _
        dsimp only [x, z, β]
        rw [inner_zero_left, inner_zero_left, zero_add, zero_add]
        by_cases hv5 : v = (5 : ℝ) • e₀
        · subst hv5
          rw [hP5]
          rcases hM_cases t with ⟨hMt, hyt⟩ | ⟨hMt, hyt⟩
          · rw [hMt, hyt, hP5, map_smul, LinearMap.smul_apply, one_toEuclideanLin, sub_self,
              norm_zero]
          · rw [hMt, hyt, hPe0, one_toEuclideanLin, sub_self, norm_zero,
              show e₀ - (5 : ℝ) • e₀ = (-4 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs,
              he0_norm]
            simp_rw [← EReal.coe_add]
            rw [EReal.coe_le_coe_iff]
            norm_num
        · by_cases hve0 : v = e₀
          · subst hve0
            rw [hPe0]
            rcases hM_cases t with ⟨hMt, hyt⟩ | ⟨hMt, hyt⟩
            · rw [hMt, hyt, hP5, map_smul, LinearMap.smul_apply, one_toEuclideanLin, sub_self,
                norm_zero, show (5 : ℝ) • e₀ - e₀ = (4 : ℝ) • e₀ by module, norm_smul,
                Real.norm_eq_abs, he0_norm]
              simp_rw [← EReal.coe_add]
              rw [EReal.coe_le_coe_iff]
              norm_num
            · rw [hMt, hyt, hPe0, one_toEuclideanLin, sub_self, norm_zero]
          · rw [hP_ne v hv5 hve0, EReal.top_add_coe]
            exact le_top
      have hx_crit : x (t + 1) ∈ criticalSetReal
          (xSubproblemObj h 0 (MBar (t + 1)) (y (t + 1)) (z t) (x t) (β t)) := by
        let g := xSubproblemObj h 0 (MBar (t + 1)) (y (t + 1)) (z t) (x t) (β t)
        have hcd_g : ContDiff ℝ 1 g :=
          contDiff_xSubproblemObj (MBar (t + 1)) (y (t + 1)) (z t) (x t) (β t)
            (hh_cd.of_le (by norm_num)) (contDiff_const (n := 1)) le_rfl
        rw [mem_criticalSetReal_iff_gradient_eq_zero hcd_g.contDiffAt]
        dsimp only [g]
        rw [gradient_xSubproblemObj (h := h) (φ := (0 : EuclideanSpace ℝ (Fin 2) → ℝ))
          (MBar (t + 1)) (y (t + 1)) (z t) (x t) (x (t + 1)) (β t)
          ((hh_cd.differentiable (by norm_num)) _) (differentiableAt_const _)
          (differentiableAt_const _)]
        have hgrad0 : ∀ u : EuclideanSpace ℝ (Fin 2),
            gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) u = 0 := fun u ↦
          (hasGradientAt_const u (0 : ℝ)).gradient
        have hMx_eq : (MBar (t + 1)).toEuclideanLin (x (t + 1)) = y (t + 1) := by
          dsimp only [x]
          rcases hM_cases t with ⟨hMt, hyt⟩ | ⟨hMt, hyt⟩
          · rw [hMt, hyt, map_smul, LinearMap.smul_apply, one_toEuclideanLin]
          · rw [hMt, hyt, one_toEuclideanLin]
        simp only [z, hgrad0, sub_zero, map_zero, hMx_eq, add_zero, hgrad_h (x (t + 1))]
        dsimp only [x]
        simp
      have hz_eq : z (t + 1) =
          z t - β t • ((MBar (t + 1)).toEuclideanLin (x (t + 1)) - y (t + 1)) := by
        dsimp only [z, β, x]
        rcases hM_cases t with ⟨hMt, hyt⟩ | ⟨hMt, hyt⟩
        · rw [hMt, hyt, map_smul, LinearMap.smul_apply, one_toEuclideanLin, sub_self, smul_zero,
            sub_zero]
        · rw [hMt, hyt, one_toEuclideanLin, sub_self, smul_zero, sub_zero]
      exact ⟨by simp [β], hy_top, hy_min, hx_crit, hz_eq⟩
    have hapo : IsAdaptivePenaltySeq h 0 σ MBar β x y z := by
      rw [isAdaptivePenaltySeq_iff]
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k _ ↦ rfl, fun k _ ↦ ?_, fun k _ ↦ ?_⟩
      · simp [x]
      · have hzero : ∀ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
            empiricalLipschitz F x = 0 := fun F ↦
          empiricalLipschitz_eq_zero_of_const_step F fun _ ↦ rfl
        rw [hzero, hzero, hσ]; dsimp only [β]; norm_num
    have hM1 : MBar 1 = 1 := by simp [MBar]
    have hM2 : MBar 2 = (5 : ℝ) • 1 := by simp [MBar]
    have hM3 : MBar 3 = (5 : ℝ) • 1 := by simp [MBar]
    have hy1 : y 1 = e₀ := by simp [y]
    have hy2 : y 2 = (5 : ℝ) • e₀ := by simp [y]
    have hL1 : (augLagrangian h P 1 (MBar 1) (x 1) (y 1) (z 1)).toReal = 0 := by
      have hP1 : P (y 1) = ((0 : ℝ) : EReal) := by rw [hy1, hPe0]
      rw [toReal_augLagrangian h P 1 (MBar 1) (x 1) (y 1) (z 1)
          (by rw [hP1]; exact EReal.coe_ne_bot 0) (by rw [hP1]; exact EReal.coe_ne_top 0),
        hP1, EReal.toReal_coe, zero_add, augLagrangianSmoothPart_def]
      dsimp only [h, x, z]
      rw [hM1, hy1, one_toEuclideanLin, sub_self, norm_zero, inner_zero_left]
      norm_num
    have hL2 : (augLagrangian h P 1 (MBar 2) (x 2) (y 2) (z 2)).toReal = 7 := by
      have hP2 : P (y 2) = ((7 : ℝ) : EReal) := by rw [hy2, hP5]
      rw [toReal_augLagrangian h P 1 (MBar 2) (x 2) (y 2) (z 2)
          (by rw [hP2]; exact EReal.coe_ne_bot 7) (by rw [hP2]; exact EReal.coe_ne_top 7),
        hP2, EReal.toReal_coe, augLagrangianSmoothPart_def]
      dsimp only [h, x, z]
      rw [hM2, hy2, map_smul, LinearMap.smul_apply, one_toEuclideanLin, sub_self, norm_zero,
        inner_zero_left]
      norm_num
    have hd2 : d 2 = 8 := by
      change augLagrangianErrorSeq σ 1 A MBar x y z (1 + 1) = 8
      rw [augLagrangianErrorSeq_succ, augLagrangianMatrixStep_def]
      dsimp only [z, x]
      rw [map_zero, map_zero, norm_zero, zero_add, zero_pow two_ne_zero, mul_zero, zero_add,
        inner_zero_left, zero_add, show MBar (1 + 1) = (5 : ℝ) • 1 from hM2, hM1, hy1,
        map_smul, LinearMap.smul_apply, one_toEuclideanLin, sub_self, norm_zero,
        show (5 : ℝ) • e₀ - e₀ = (4 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs, he0_norm]
      norm_num
    have hd3 : d 3 = 0 := by
      change augLagrangianErrorSeq σ 1 A MBar x y z (2 + 1) = 0
      rw [augLagrangianErrorSeq_succ, augLagrangianMatrixStep_def]
      dsimp only [z, x]
      rw [map_zero, map_zero, norm_zero, zero_add, zero_pow two_ne_zero, mul_zero, zero_add,
        inner_zero_left, zero_add, show MBar (2 + 1) = (5 : ℝ) • 1 from hM3, hM2, sub_self,
        mul_zero]
    have hIco : (∑ t ∈ Finset.Ico 1 2, d (t + 1)) = 8 := by
      rw [show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.sum_singleton, hd2]
    have hIcc : (∑ t ∈ Finset.Icc 1 2, d (t + 1)) = 8 := by
      rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hd2, hd3, add_zero]
    refine ⟨hh_cd, hh_bh, hP_prop, hP_lsc, by rw [hσ]; exact zero_lt_one, htendM, hbdd, hrun, hapo,
      by rw [hL2, hL1, sub_zero], hIco, hIcc, ?_, ?_⟩
    · simp only [x, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Finset.sum_const_zero, zero_add]
      rw [hL2, hL1, hIco]; norm_num
    · simp only [x, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Finset.sum_const_zero, zero_add]
      rw [hL2, hL1, hIcc]; norm_num
  · -- Part (4): Milestone 4 \eqref{eq:1050}
    intro h P MBarNext
    have hf0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 0 = 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).fderiv
    have hy_min : IsMinOn (fun y' : EuclideanSpace ℝ (Fin 2) ↦
        P y' + ((⟪(0 : EuclideanSpace ℝ (Fin 2)), y'⟫_ℝ +
          (1 / 2 : ℝ) * ‖MBarNext.toEuclideanLin 0 - y'‖ ^ 2 : ℝ) : EReal)) Set.univ 0 := by
      rw [isMinOn_iff]
      intro y' _
      simp only [P, Pi.zero_apply, zero_add, inner_zero_left, map_zero, zero_sub, norm_neg,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact EReal.coe_nonneg.mpr (by positivity)
    have hx_crit : e₀ ∈ criticalSetReal (xSubproblemObj h 0 MBarNext 0 0 0 1) := by
      have hg_eq : xSubproblemObj h 0 MBarNext 0 0 0 1 =
          fun u : EuclideanSpace ℝ (Fin 2) ↦ -⟪e₀, u⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        ext u
        rw [xSubproblemObj_def, inner_zero_left, sub_zero, sub_zero, bregmanDivergence_def, hf0]
        dsimp only [MBarNext, h]
        rw [one_toEuclideanLin]
        simp only [Pi.zero_apply, zero_apply, sub_zero]
        ring
      have hg_cd : ContDiff ℝ 1 (xSubproblemObj h 0 MBarNext 0 0 0 1) := by
        rw [hg_eq]
        exact (innerSL ℝ e₀).contDiff.neg.add (contDiff_const.mul (contDiff_norm_sq ℝ))
      rw [mem_criticalSetReal_iff_gradient_eq_zero hg_cd.contDiffAt, hg_eq,
        TauCeti.gradient_eq_zero_iff]
      have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -⟪e₀, u⟫_ℝ)
          (innerSL ℝ (-e₀)) e₀ :=
        ((innerSL ℝ e₀).hasFDerivAt).neg.congr_fderiv (by ext v; simp)
      have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
          (innerSL ℝ e₀) e₀ := by
        have hg2 := TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 e₀
        rw [hasGradientAt_iff_hasFDerivAt, one_smul] at hg2
        have heqf : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) =
            (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖u‖ ^ 2 + 0) := by
          ext u; ring
        have hlin : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ = innerSL ℝ e₀ := by
          ext v; simp [InnerProductSpace.toDual_apply_apply]
        rw [← heqf, hlin] at hg2
        exact hg2
      have hg_fderiv : HasFDerivAt
          (fun u : EuclideanSpace ℝ (Fin 2) ↦ -⟪e₀, u⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2) 0 e₀ :=
        (h1.add h2).congr_fderiv (by ext v; simp)
      exact hg_fderiv.fderiv
    have hstep : IsMetaISADStep h P 0 MBarNext 1 0 e₀ 0 0 (-e₀) := by
      rw [isMetaISADStep_def]
      refine ⟨zero_lt_one, EReal.coe_ne_top 0, hy_min, hx_crit, ?_⟩
      simp [MBarNext]
    have hL0 : (augLagrangian h P 1 MBarNext 0 0 0).toReal = 0 := by
      rw [toReal_augLagrangian h P 1 MBarNext 0 0 0
          (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0),
        augLagrangianSmoothPart_def]
      dsimp only [P, h]
      simp
    have hL1 : (augLagrangian h P 1 MBarNext e₀ e₀ (-e₀)).toReal = -1 := by
      rw [toReal_augLagrangian h P 1 MBarNext e₀ e₀ (-e₀)
          (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0),
        augLagrangianSmoothPart_def]
      dsimp only [P, h, MBarNext]
      rw [one_toEuclideanLin, sub_self, norm_zero, inner_zero_right,
        real_inner_self_eq_norm_sq, he0_norm, Pi.zero_apply, EReal.toReal_zero]
      norm_num
    refine ⟨hstep, EReal.coe_ne_top 0, ?_⟩
    rw [hL0, hL1]
    norm_num

end Papers.arxiv_2305_01055
