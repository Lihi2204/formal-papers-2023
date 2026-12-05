module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, Giovanni Bruccola, Gabriele
   Scrivanti, The Hung Tran, "Forward-Backward algorithms for weakly convex problems",
   arXiv:2303.14021 (v1), https://arxiv.org/abs/2303.14021. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14021.InexactConvergence

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact Forward-Backward Convergence to Global Solutions and Surrogate Proximal Computation

Formalizes Section 7 and Appendix E of
Bednarczuk, Bruccola, Scrivanti, and Tran, *Forward-Backward algorithms for weakly convex problems*
(`arXiv:2303.14021v1`, `13_arxiv.tex`), under standard Lean axioms
inside `namespace Papers.arxiv_2303_14021`.

## Main declarations

* `exactContractionFactor`, `exact_fb_dist_sq_step`, `lem_exact_step_contraction`,
  `lem_exact_step_contraction_div`: Lemma 4.
* `prop_convergence_exact`, `prop_convergence_exact_div`, `rem_exact_convex_telescoping`:
  Proposition 5
  and Remark 7 (`13_arxiv.tex:1418–1433`).
* `sublevelSet`, `epsProxSet_eq_sublevelSet`, `existsUnique_proxMap_and_epsProxSet_eq_sublevelSet`,
  `surrogate_minimizer_mem_sublevelSet`, `separableAbsQuad`, `smoothedAbsQuad`,
  `separableAbsQuad_le_smoothedAbsQuad`, `smoothedAbsQuad_le_separableAbsQuad_add_sum`,
  `differentiable_smoothedAbsQuad`, `isGammaRho_smoothedAbsQuad`, `isGammaRho_separableAbsQuad`,
  `existsUnique_surrogate_prox_and_mem_epsProxSet`: Appendix E, Lemma 7
  (`\label{eq:ineq}`, `13_arxiv.tex:2519`), and Example 5 (`\label{eq:surrogate_smooth_problem}`,
  `13_arxiv.tex:2545`).

## Source correspondence

Anchored to `13_arxiv.tex` (`arXiv:2303.14021v1`):

* `\label{cor:1st result of inexact case}` (`13_arxiv.tex:1288`, Lemma 4), `\label{eq:xi_exact}`
  (`13_arxiv.tex:1301`), `\label{eq:Inequality2murho}` (`13_arxiv.tex:1306`), and
  `\label{eq:the_inequality_above}` (`13_arxiv.tex:1378`):
  `exactContractionFactor`, `exact_fb_dist_sq_step`, `lem_exact_step_contraction`,
  `lem_exact_step_contraction_div`.
* `\label{prop:convergence_convex:new}` (`13_arxiv.tex:1324`, Proposition 5) and Remark 7
  (`13_arxiv.tex:1418–1433`):
  `prop_convergence_exact`, `prop_convergence_exact_div`, `rem_exact_convex_telescoping`.
* `\label{app:inexprox}` (`13_arxiv.tex:2498–2517`), `\label{eq:ineq}` (`13_arxiv.tex:2519`,
  Lemma 7), and Example 5 (`13_arxiv.tex:2545`):
  `sublevelSet`, `epsProxSet_eq_sublevelSet`, `existsUnique_proxMap_and_epsProxSet_eq_sublevelSet`,
  `surrogate_minimizer_mem_sublevelSet`, `separableAbsQuad`, `smoothedAbsQuad`,
  `separableAbsQuad_le_smoothedAbsQuad`, `smoothedAbsQuad_le_separableAbsQuad_add_sum`,
  `differentiable_smoothedAbsQuad`, `isGammaRho_smoothedAbsQuad`, `isGammaRho_separableAbsQuad`,
  `existsUnique_surrogate_prox_and_mem_epsProxSet`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_14021

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 7: Exact Forward-Backward contraction, Proposition 5, and Remark 7 -/

/-- State-dependent exact contraction factor `1 - α * ρ + 2 * α * μ / d` governing squared
distance decay to the solution set. -/
def exactContractionFactor (μ ρ α d : ℝ) : ℝ := 1 - α * ρ + 2 * α * μ / d

/-- Definitional unfolding of `exactContractionFactor`. -/
theorem exactContractionFactor_def (μ ρ α d : ℝ) :
    exactContractionFactor μ ρ α d = 1 - α * ρ + 2 * α * μ / d := rfl

private lemma le_infDist_sq_of_forall_mem_exact {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) {c : ℝ} {z : X} (h : ∀ y ∈ S, c ≤ dist z y ^ 2) :
    c ≤ Metric.infDist z S ^ 2 := by
  rcases le_or_gt c 0 with hc0 | hc_pos
  · exact hc0.trans (sq_nonneg _)
  · exact (Real.sq_sqrt hc_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg c)
      ((Metric.le_infDist hS).2 fun y hy ↦ Real.sqrt_le_iff.2 ⟨dist_nonneg, h y hy⟩) 2)

private lemma exactContractionFactor_mul_sq {μ ρ α d : ℝ} (hd : 0 < d) :
    exactContractionFactor μ ρ α d * d ^ 2 = (1 - α * ρ) * d ^ 2 + 2 * α * μ * d := by
  rw [exactContractionFactor_def]; have := hd.ne'; field_simp

private lemma one_lt_exactContractionFactor {μ ρ α d : ℝ} (hα : 0 < α) (hd : 0 < d)
    (hbasin : ρ * d < 2 * μ) : 1 < exactContractionFactor μ ρ α d := by
  rw [exactContractionFactor_def]
  linarith [(lt_div_iff₀ hd).2 (by nlinarith : α * ρ * d < 2 * α * μ)]

private lemma rho_mul_lt_two_mu_step {μ ρ α Lg d1 dt : ℝ} (hμ : 0 < μ) (hρ : 0 ≤ ρ)
    (hα : 0 < α) (hαρ : α * ρ < 1) (hαLg : α * Lg < 1) (hd1 : 0 ≤ d1) (hdt : 0 ≤ dt)
    (hbasin : ρ * dt < 2 * μ) {stepNormSq : ℝ} (hsn : 0 ≤ stepNormSq)
    (hstep : (1 - α * ρ) * d1 ^ 2 + 2 * α * μ * d1 + (1 - α * Lg) * stepNormSq ≤ dt ^ 2) :
    ρ * d1 < 2 * μ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · linarith
  · set M : ℝ := 2 * μ / ρ
    have hM_pos : 0 < M := by positivity
    have hdt_lt : dt < M := (lt_div_iff₀' hρ_pos).2 hbasin
    have hdt_sq : dt ^ 2 < M ^ 2 := by
      simpa only [sq] using mul_self_lt_mul_self hdt hdt_lt
    have hM_root : (1 - α * ρ) * M ^ 2 + 2 * α * μ * M = M ^ 2 := by
      dsimp only [M]; have := hρ_pos.ne'; field_simp; ring
    have hprod : ((1 - α * ρ) * (d1 + M) + 2 * α * μ) * (d1 - M) < 0 := by nlinarith
    have hfac : 0 < (1 - α * ρ) * (d1 + M) + 2 * α * μ := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - α * ρ) (by linarith : 0 ≤ d1 + M)]
    have hd1_lt : d1 < M := by by_contra hge; nlinarith [show 0 ≤ d1 - M by linarith]
    exact (lt_div_iff₀' hρ_pos).1 hd1_lt

section ExactConvergenceSection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {μ ρ Lg : ℝ} {f : X → EReal} {g : X → ℝ} {gradG : X → X} {x : ℕ → X}

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`,
`IsGloballySharp μ (compositeObjective f g)`, and exact variable-step
`IsInexactFBSeq f gradG α (fun _ ↦ 0) x` with `α t * ρ ≤ 1`, one-step quadratic inequality
relating distances to the solution set and `‖x t - x (t + 1)‖ ^ 2`. -/
theorem exact_fb_dist_sq_step {α : ℕ → ℝ} (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g))
    (hseq : IsInexactFBSeq f gradG α (fun _ ↦ 0) x) {t : ℕ} (hαρ : α t * ρ ≤ 1) :
    (1 - α t * ρ) * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 +
      2 * α t * μ * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) +
      (1 - α t * Lg) * ‖x t - x (t + 1)‖ ^ 2 ≤
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2 := by
  obtain ⟨hf, -, -, -, hS_ne⟩ := isFBProblem_iff.1 hp
  have hα : 0 < α t := (isInexactFBSeq_iff.1 hseq).2.2.1 t
  refine le_infDist_sq_of_forall_mem_exact hS_ne fun xBar hxBar ↦ ?_
  obtain ⟨-, hs_top⟩ := finite_of_mem_solutionSet hp.isGammaRho_compositeObjective.isProper hxBar
  have hxBar_top : f xBar ≠ ⊤ :=
    fun ht ↦ hs_top (by rw [compositeObjective_apply, ht, EReal.top_add_coe])
  have hbase := fb_objective_diff_lower_bound hp hseq t hxBar_top
  simp only [mul_zero, zero_div, Real.sqrt_zero, zero_mul, sub_zero] at hbase
  have hx1_comp_top : compositeObjective f g (x (t + 1)) ≠ ⊤ :=
    compositeObjective_apply f g (x (t + 1)) ▸
      EReal.add_ne_top (hseq.apply_ne_top (t + 1)) (EReal.coe_ne_top _)
  have hsharp := hs.mul_infDist_le_sub_toReal hp.isGammaRho_compositeObjective.isProper hxBar
    hx1_comp_top
  set d1 := Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))
  have hd := Metric.infDist_le_dist_of_mem hxBar (x := x (t + 1))
  rw [dist_comm, dist_eq_norm] at hd
  have hcoef : 0 ≤ 1 / (2 * α t) - ρ / 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hmul_d1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hd 2) hcoef
  rw [dist_eq_norm, show (1 - α t * ρ) * d1 ^ 2 + 2 * α t * μ * d1 +
      (1 - α t * Lg) * ‖x t - x (t + 1)‖ ^ 2 =
      2 * α t * ((1 / (2 * α t) - Lg / 2) * ‖x t - x (t + 1)‖ ^ 2 +
        (1 / (2 * α t) - ρ / 2) * d1 ^ 2 + μ * d1) by field_simp; ring,
    show ‖x t - xBar‖ ^ 2 = 2 * α t * (1 / (2 * α t) * ‖x t - xBar‖ ^ 2) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma exact_basin_invariant {α : ℕ → ℝ} (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g))
    (hseq : IsInexactFBSeq f gradG α (fun _ ↦ 0) x)
    (hαρ : ∀ t, α t * ρ < 1) (hαLg : ∀ t, α t * Lg < 1) {t₀ : ℕ}
    (ht₀ : ρ * Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < 2 * μ)
    {t : ℕ} (ht : t₀ ≤ t) :
    ρ * Metric.infDist (x t) (solutionSet (compositeObjective f g)) < 2 * μ := by
  have hμ := (isGloballySharp_iff.1 hs).1
  have hρ := (isFBProblem_iff.1 hp).1.nonneg
  have hα := (isInexactFBSeq_iff.1 hseq).2.2.1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k with
  | zero => simpa using ht₀
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact rho_mul_lt_two_mu_step hμ hρ (hα (t₀ + k)) (hαρ (t₀ + k)) (hαLg (t₀ + k))
      Metric.infDist_nonneg Metric.infDist_nonneg ih (sq_nonneg _)
      (exact_fb_dist_sq_step hp hs hseq (hαρ (t₀ + k)).le)

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`,
`IsGloballySharp μ (compositeObjective f g)`, `0 < α`, `α * Lg < 1`, `α * ρ < 1`, and exact
constant-step `IsInexactFBSeq`, for `S := solutionSet (compositeObjective f g)` each step satisfies
either `Metric.infDist (x (t + 1)) S = 0` or contraction by `exactContractionFactor`, and the basin
`ρ * Metric.infDist (x t) S < 2 * μ` is forward-invariant with contraction factor `> 1`. -/
theorem lem_exact_step_contraction {α : ℝ} (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g))
    (hα : 0 < α) (hαLg : α * Lg < 1) (hαρ : α * ρ < 1)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ 0) x) :
    (∀ t : ℕ,
      Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) = 0 ∨
        exactContractionFactor μ ρ α
            (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))) *
          Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 ≤
          Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2) ∧
    (∀ t₀ : ℕ, ρ * Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < 2 * μ →
      ∀ t ≥ t₀,
        ρ * Metric.infDist (x t) (solutionSet (compositeObjective f g)) < 2 * μ ∧
        (0 < Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) →
          1 < exactContractionFactor μ ρ α
            (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))))) := by
  refine ⟨fun t ↦ ?_, fun t₀ ht₀ t ht ↦ ?_⟩
  · set d1 := Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))
    have hd1_nn : 0 ≤ d1 := Metric.infDist_nonneg
    rcases hd1_nn.eq_or_lt with hd0 | hd_pos
    · exact Or.inl hd0.symm
    · refine Or.inr ?_
      have hstep := exact_fb_dist_sq_step hp hs hseq (t := t) hαρ.le
      nlinarith [exactContractionFactor_mul_sq (μ := μ) (ρ := ρ) (α := α) hd_pos,
        sq_nonneg ‖x t - x (t + 1)‖]
  · have hbt := exact_basin_invariant hp hs hseq (fun _ ↦ hαρ) (fun _ ↦ hαLg) ht₀ ht
    have hbt1 := exact_basin_invariant hp hs hseq (fun _ ↦ hαρ) (fun _ ↦ hαLg) ht₀
      (t := t + 1) (by omega)
    exact ⟨hbt, fun hd_pos ↦ one_lt_exactContractionFactor hα hd_pos hbt1⟩

/-- Quotient-form specialization of `lem_exact_step_contraction` on a real Hilbert space `X` when
`0 < ρ`, `0 < Lg`, `0 < α < min (1 / Lg) (1 / ρ)`, and
`Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < 2 * μ / ρ`. -/
theorem lem_exact_step_contraction_div {α : ℝ} (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hρ : 0 < ρ) (hLg : 0 < Lg)
    (hα0 : 0 < α) (hα : α < min (1 / Lg) (1 / ρ))
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ 0) x) {t₀ : ℕ}
    (ht₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < 2 * μ / ρ) :
    (∀ t : ℕ,
      Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) = 0 ∨
        exactContractionFactor μ ρ α
            (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))) *
          Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 ≤
          Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2) ∧
    (∀ t ≥ t₀,
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) < 2 * μ / ρ ∧
      (0 < Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) →
        1 < exactContractionFactor μ ρ α
          (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))))) := by
  have hαLg : α * Lg < 1 := (lt_div_iff₀ hLg).1 (lt_of_lt_of_le hα (min_le_left _ _))
  have hαρ : α * ρ < 1 := (lt_div_iff₀ hρ).1 (lt_of_lt_of_le hα (min_le_right _ _))
  have hmain := lem_exact_step_contraction hp hs hα0 hαLg hαρ hseq
  refine ⟨hmain.1, fun t ht ↦ ?_⟩
  obtain ⟨hbt, hζ⟩ := hmain.2 t₀ ((lt_div_iff₀' hρ).1 ht₀) t ht
  exact ⟨(lt_div_iff₀' hρ).2 hbt, hζ⟩

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`,
`IsGloballySharp μ (compositeObjective f g)`, and exact variable-step `IsInexactFBSeq` with
`0 < αMin ≤ α t ≤ αMax`, `αMax * ρ < 1`, `αMax * Lg < 1`, and `ρ * Metric.infDist (x t₀) S < 2 * μ`
for `S := solutionSet (compositeObjective f g)`, squared distance to `S` contracts geometrically
(strictly when `0 < Metric.infDist (x t₀) S`), step norms are summable, and `x` converges strongly
to a global minimizer `xStar ∈ S`. -/
theorem prop_convergence_exact {α : ℕ → ℝ} {αMin αMax : ℝ} (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g))
    (hseq : IsInexactFBSeq f gradG α (fun _ ↦ 0) x)
    (hαMin : 0 < αMin) (hα_mem : ∀ t : ℕ, αMin ≤ α t ∧ α t ≤ αMax)
    (hαMax_ρ : αMax * ρ < 1) (hαMax_Lg : αMax * Lg < 1) {t₀ : ℕ}
    (ht₀ : ρ * Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < 2 * μ) :
    (∃ ξ > 1, ∀ t ≥ t₀,
      Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 ≤
        (1 / ξ) ^ (t + 1 - t₀) *
          Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ^ 2 ∧
      (0 < Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) →
        Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 <
          (1 / ξ) ^ (t + 1 - t₀) *
            Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ^ 2)) ∧
    Tendsto (fun t ↦ Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))) atTop
      (𝓝 0) ∧
    Tendsto (fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))) atTop (𝓝 0) ∧
    Summable (fun t : ℕ ↦ ‖x t - x (t + 1)‖) ∧
    ∃ xStar ∈ solutionSet (compositeObjective f g), Tendsto x atTop (𝓝 xStar) := by
  have hμ := (isGloballySharp_iff.1 hs).1
  have hρ := (isFBProblem_iff.1 hp).1.nonneg
  have hLg := (isFBProblem_iff.1 hp).2.2.2.1.nonneg
  have hα_pos (t : ℕ) : 0 < α t := lt_of_lt_of_le hαMin (hα_mem t).1
  have hαρ (t : ℕ) : α t * ρ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hα_mem t).2 hρ) hαMax_ρ
  have hαLg (t : ℕ) : α t * Lg < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hα_mem t).2 hLg) hαMax_Lg
  set d : ℕ → ℝ := fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))
  have hd_nn (s : ℕ) : 0 ≤ d s := Metric.infDist_nonneg
  have hgeom : ∃ ξ > 1, ∀ t ≥ t₀,
      d (t + 1) ^ 2 ≤ (1 / ξ) ^ (t + 1 - t₀) * d t₀ ^ 2 ∧
      (0 < d t₀ → d (t + 1) ^ 2 < (1 / ξ) ^ (t + 1 - t₀) * d t₀ ^ 2) := by
    rcases (hd_nn t₀).eq_or_lt with hd0_zero | hd0_pos
    · refine ⟨2, by norm_num, fun t ht ↦ ?_⟩
      have hd_zero (s : ℕ) (hs_ge : t₀ ≤ s) : d s = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs_ge; clear hs_ge
        induction k with
        | zero => exact hd0_zero.symm
        | succ k ih =>
          have hstep := exact_fb_dist_sq_step hp hs hseq (t := t₀ + k) (hαρ (t₀ + k)).le
          rw [← Nat.add_assoc]
          change (1 - α (t₀ + k) * ρ) * d (t₀ + k + 1) ^ 2 +
            2 * α (t₀ + k) * μ * d (t₀ + k + 1) +
            (1 - α (t₀ + k) * Lg) * ‖x (t₀ + k) - x (t₀ + k + 1)‖ ^ 2 ≤ d (t₀ + k) ^ 2 at hstep
          rw [ih] at hstep
          nlinarith [hd_nn (t₀ + k + 1), hαρ (t₀ + k), hαLg (t₀ + k),
            mul_pos (hα_pos (t₀ + k)) hμ, sq_nonneg (d (t₀ + k + 1)),
            sq_nonneg ‖x (t₀ + k) - x (t₀ + k + 1)‖]
      rw [hd_zero (t + 1) (by omega), ← hd0_zero]
      exact ⟨by simp, fun hpos ↦ (lt_irrefl (0 : ℝ) hpos).elim⟩
    · set ξ : ℝ := 1 + αMin * (2 * μ / d t₀ - ρ)
      have hgap_pos : 0 < 2 * μ / d t₀ - ρ := sub_pos.2 ((lt_div_iff₀ hd0_pos).2 ht₀)
      have hξ_gt : 1 < ξ := by dsimp only [ξ]; nlinarith
      have hξ_pos : 0 < ξ := by linarith
      have hone_step (s : ℕ) (hs_ge : t₀ ≤ s) {B : ℝ} (hB_pos : 0 < B)
          (hds_B : d s ^ 2 ≤ B) (hB_le : B ≤ d t₀ ^ 2) : d (s + 1) ^ 2 < (1 / ξ) * B := by
        rcases (hd_nn (s + 1)).eq_or_lt with hd1_0 | hd1_pos
        · rw [← hd1_0, zero_pow two_ne_zero]; positivity
        · have hstep := exact_fb_dist_sq_step hp hs hseq (t := s) (hαρ s).le
          change (1 - α s * ρ) * d (s + 1) ^ 2 + 2 * α s * μ * d (s + 1) +
            (1 - α s * Lg) * ‖x s - x (s + 1)‖ ^ 2 ≤ d s ^ 2 at hstep
          have hb1 : ρ * d (s + 1) < 2 * μ :=
            exact_basin_invariant hp hs hseq hαρ hαLg ht₀ (t := s + 1) (by omega)
          have hξ1_gt : 1 < exactContractionFactor μ ρ (α s) (d (s + 1)) :=
            one_lt_exactContractionFactor (hα_pos s) hd1_pos hb1
          have hmul1 : exactContractionFactor μ ρ (α s) (d (s + 1)) * d (s + 1) ^ 2 ≤ B := by
            have heq := exactContractionFactor_mul_sq (μ := μ) (ρ := ρ) (α := α s) hd1_pos
            nlinarith [hαLg s, sq_nonneg ‖x s - x (s + 1)‖]
          have hd1_sq_lt : d (s + 1) ^ 2 < d t₀ ^ 2 := by nlinarith [sq_pos_of_pos hd1_pos]
          have hd1_lt : d (s + 1) < d t₀ := by
            by_contra hge; linarith [pow_le_pow_left₀ hd0_pos.le (not_lt.1 hge) 2]
          have hdiv_lt : 2 * μ / d t₀ < 2 * μ / d (s + 1) :=
            div_lt_div_of_pos_left (by positivity : 0 < 2 * μ) hd1_pos hd1_lt
          have hξ_lt : ξ < exactContractionFactor μ ρ (α s) (d (s + 1)) := by
            have hrew : exactContractionFactor μ ρ (α s) (d (s + 1)) =
                1 + α s * (2 * μ / d (s + 1) - ρ) := by rw [exactContractionFactor_def]; ring
            rw [hrew]; dsimp only [ξ]
            have h1 := mul_le_mul_of_nonneg_right (hα_mem s).1 hgap_pos.le
            have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right hdiv_lt ρ) (hα_pos s)
            linarith
          have hprod_lt : ξ * d (s + 1) ^ 2 < B :=
            (mul_lt_mul_of_pos_right hξ_lt (sq_pos_of_pos hd1_pos)).trans_le hmul1
          exact ((lt_div_iff₀' hξ_pos).2 hprod_lt).trans_eq (one_div_mul_eq_div ξ B).symm
      have hstrict (k : ℕ) : d (t₀ + k + 1) ^ 2 < (1 / ξ) ^ (k + 1) * d t₀ ^ 2 := by
        induction k with
        | zero =>
          simpa only [Nat.add_zero, Nat.zero_add, pow_one] using
            hone_step t₀ le_rfl (sq_pos_of_pos hd0_pos) le_rfl le_rfl
        | succ k ih =>
          have hpow_le : (1 / ξ) ^ (k + 1) ≤ 1 :=
            pow_le_one₀ (by positivity) ((div_le_one hξ_pos).2 hξ_gt.le)
          have hB_le : (1 / ξ) ^ (k + 1) * d t₀ ^ 2 ≤ d t₀ ^ 2 :=
            (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)).trans_eq (one_mul _)
          have hnext := hone_step (t₀ + k + 1) (by omega)
            (mul_pos (pow_pos (by positivity) _) (sq_pos_of_pos hd0_pos)) ih.le hB_le
          rw [show t₀ + (k + 1) + 1 = t₀ + k + 1 + 1 by omega,
            show (1 / ξ) ^ (k + 1 + 1) * d t₀ ^ 2 = (1 / ξ) * ((1 / ξ) ^ (k + 1) * d t₀ ^ 2) by
              rw [pow_succ', mul_assoc]]
          exact hnext
      refine ⟨ξ, hξ_gt, fun t ht ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hk := hstrict k
      rw [show t₀ + k + 1 - t₀ = k + 1 by omega]
      exact ⟨hk.le, fun _ ↦ hk⟩
  obtain ⟨ξ, hξ_gt, hrate⟩ := hgeom
  have hsqrt_ζ_gt := Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one hξ_gt)
  set r : ℝ := 1 / Real.sqrt ξ
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by linarith)).2 hsqrt_ζ_gt
  have hr_sq : r ^ 2 = 1 / ξ := by
    dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have hd_le_rpow (k : ℕ) : d (k + t₀) ≤ r ^ k * d t₀ := by
    rcases k with _ | k
    · simp
    · have hsq : d (t₀ + k + 1) ^ 2 ≤ (r ^ (k + 1) * d t₀) ^ 2 := by
        have hk := (hrate (t₀ + k) (Nat.le_add_right t₀ k)).1
        rw [show t₀ + k + 1 - t₀ = k + 1 by omega] at hk
        exact hk.trans_eq (by rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, hr_sq])
      rw [show k + 1 + t₀ = t₀ + k + 1 by omega]
      exact (Real.sqrt_sq (hd_nn _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (mul_nonneg (pow_nonneg hr_nn _) (hd_nn t₀))))
  have hd_tendsto : Tendsto d atTop (𝓝 0) := by
    suffices Tendsto (fun k : ℕ ↦ d (k + t₀)) atTop (𝓝 0) from
      (tendsto_add_atTop_iff_nat t₀).1 this
    have hupper : Tendsto (fun k : ℕ ↦ r ^ k * d t₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const (d t₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ hd_nn (k + t₀)) hd_le_rpow
  have hd1_tendsto : Tendsto (fun t ↦ d (t + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 hd_tendsto
  have h1Lg : 0 < 1 - αMax * Lg := by linarith
  set C : ℝ := d t₀ / Real.sqrt (1 - αMax * Lg)
  have hC_nn : 0 ≤ C := div_nonneg (hd_nn t₀) (Real.sqrt_nonneg _)
  have htail_le (k : ℕ) : ‖x (k + t₀) - x (k + t₀ + 1)‖ ≤ C * r ^ k := by
    have hstep := exact_fb_dist_sq_step hp hs hseq (t := k + t₀) (hαρ (k + t₀)).le
    change (1 - α (k + t₀) * ρ) * d (k + t₀ + 1) ^ 2 +
      2 * α (k + t₀) * μ * d (k + t₀ + 1) +
      (1 - α (k + t₀) * Lg) * ‖x (k + t₀) - x (k + t₀ + 1)‖ ^ 2 ≤ d (k + t₀) ^ 2 at hstep
    have hpos_d1 : 0 ≤ (1 - α (k + t₀) * ρ) * d (k + t₀ + 1) ^ 2 +
        2 * α (k + t₀) * μ * d (k + t₀ + 1) :=
      add_nonneg (mul_nonneg (by linarith [hαρ (k + t₀)]) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by linarith [hα_pos (k + t₀)]) hμ.le) (hd_nn _))
    have hlg_mono : (1 - αMax * Lg) * ‖x (k + t₀) - x (k + t₀ + 1)‖ ^ 2 ≤
        (1 - α (k + t₀) * Lg) * ‖x (k + t₀) - x (k + t₀ + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [(hα_mem (k + t₀)).2]) (sq_nonneg _)
    have hsq_le : ‖x (k + t₀) - x (k + t₀ + 1)‖ ^ 2 ≤ (C * r ^ k) ^ 2 := by
      have hdk_sq := pow_le_pow_left₀ (hd_nn _) (hd_le_rpow k) 2
      have hdiv : ‖x (k + t₀) - x (k + t₀ + 1)‖ ^ 2 ≤ (r ^ k * d t₀) ^ 2 / (1 - αMax * Lg) :=
        (le_div_iff₀ h1Lg).2 (by linarith)
      have hcr_sq : (C * r ^ k) ^ 2 = (r ^ k * d t₀) ^ 2 / (1 - αMax * Lg) := by
        calc (C * r ^ k) ^ 2
            = (d t₀ ^ 2 / Real.sqrt (1 - αMax * Lg) ^ 2) * (r ^ k) ^ 2 := by
                dsimp only [C]; ring
          _ = (d t₀ ^ 2 / (1 - αMax * Lg)) * (r ^ k) ^ 2 := by rw [Real.sq_sqrt h1Lg.le]
          _ = (r ^ k * d t₀) ^ 2 / (1 - αMax * Lg) := by ring
      exact hdiv.trans_eq hcr_sq.symm
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (mul_nonneg hC_nn (pow_nonneg hr_nn k))))
  have hsum : Summable (fun t : ℕ ↦ ‖x t - x (t + 1)‖) :=
    (summable_nat_add_iff t₀).1 (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left C))
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by simpa [dist_eq_norm] using hsum)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont_dist : Continuous (fun z : X ↦
      Metric.infDist z (solutionSet (compositeObjective f g))) :=
    Metric.continuous_infDist_pt (solutionSet (compositeObjective f g))
  have hd_xStar : Metric.infDist xStar (solutionSet (compositeObjective f g)) = 0 :=
    tendsto_nhds_unique ((hcont_dist.tendsto xStar).comp hxStar) hd_tendsto
  have hxStar_mem : xStar ∈ solutionSet (compositeObjective f g) :=
    (hp.isClosed_solutionSet.mem_iff_infDist_zero (isFBProblem_iff.1 hp).2.2.2.2).2 hd_xStar
  exact ⟨⟨ξ, hξ_gt, hrate⟩, hd1_tendsto, hd_tendsto, hsum, xStar, hxStar_mem, hxStar⟩

/-- Quotient-form specialization of `prop_convergence_exact` on a real Hilbert space `X` when
`0 < ρ`, `0 < Lg`, `0 < αMin ≤ α t ≤ αMax < min (1 / ρ) (1 / Lg)`, and
`Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < 2 * μ / ρ`. -/
theorem prop_convergence_exact_div {α : ℕ → ℝ} {αMin αMax : ℝ}
    (hp : IsFBProblem ρ Lg f g gradG) (hs : IsGloballySharp μ (compositeObjective f g))
    (hρ : 0 < ρ) (hLg : 0 < Lg) (hseq : IsInexactFBSeq f gradG α (fun _ ↦ 0) x)
    (hαMin : 0 < αMin) (hα_mem : ∀ t : ℕ, αMin ≤ α t ∧ α t ≤ αMax)
    (hαMax : αMax < min (1 / ρ) (1 / Lg)) {t₀ : ℕ}
    (ht₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < 2 * μ / ρ) :
    Tendsto (fun t ↦ Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))) atTop
      (𝓝 0) ∧
    ∃ xStar ∈ solutionSet (compositeObjective f g), Tendsto x atTop (𝓝 xStar) := by
  have hαMax_ρ : αMax * ρ < 1 := (lt_div_iff₀ hρ).1 (lt_of_lt_of_le hαMax (min_le_left _ _))
  have hαMax_Lg : αMax * Lg < 1 := (lt_div_iff₀ hLg).1 (lt_of_lt_of_le hαMax (min_le_right _ _))
  obtain ⟨-, hd1, -, -, hex⟩ := prop_convergence_exact hp hs hseq hαMin hα_mem hαMax_ρ hαMax_Lg
    ((lt_div_iff₀' hρ).1 ht₀)
  exact ⟨hd1, hex⟩

/-- On a real Hilbert space `X`, in the exact convex case (`IsFBProblem 0 Lg f g gradG`, `ε = 0`)
under `IsGloballySharp μ (compositeObjective f g)`, `0 < α`, and `α * Lg < 1`, for
`S := solutionSet (compositeObjective f g)` the distances `Metric.infDist (x (t + 1)) S` are
summable with partial and infinite sums at most `Metric.infDist (x 0) S ^ 2 / (2 * α * μ)`,
`Metric.infDist (x t) S → 0`, and `x` converges strongly to a global minimizer `xStar ∈ S`. -/
theorem rem_exact_convex_telescoping {α : ℝ} (hp : IsFBProblem 0 Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hα : 0 < α) (hαLg : α * Lg < 1)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ 0) x) :
    (∀ N : ℕ,
      2 * α * μ *
        ∑ t ∈ Finset.range N,
          Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ≤
        Metric.infDist (x 0) (solutionSet (compositeObjective f g)) ^ 2) ∧
    Summable (fun t : ℕ ↦ Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))) ∧
    2 * α * μ *
      (∑' t : ℕ, Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))) ≤
      Metric.infDist (x 0) (solutionSet (compositeObjective f g)) ^ 2 ∧
    Tendsto (fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))) atTop (𝓝 0) ∧
    ∃ xStar ∈ solutionSet (compositeObjective f g), Tendsto x atTop (𝓝 xStar) := by
  have hμ := (isGloballySharp_iff.1 hs).1
  set d : ℕ → ℝ := fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))
  have htele (N : ℕ) :
      2 * α * μ * ∑ t ∈ Finset.range N, d (t + 1) ≤ d 0 ^ 2 - d N ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := exact_fb_dist_sq_step hp hs hseq (t := N) (by simp)
      change (1 - α * 0) * d (N + 1) ^ 2 + 2 * α * μ * d (N + 1) +
        (1 - α * Lg) * ‖x N - x (N + 1)‖ ^ 2 ≤ d N ^ 2 at hstep
      rw [Finset.sum_range_succ, mul_add]
      nlinarith [sq_nonneg ‖x N - x (N + 1)‖]
  have hpartial (N : ℕ) : 2 * α * μ * ∑ t ∈ Finset.range N, d (t + 1) ≤ d 0 ^ 2 :=
    (htele N).trans (by nlinarith [sq_nonneg (d N)])
  have h2αμ : 0 < 2 * α * μ := by positivity
  have hpartial_div (N : ℕ) : ∑ t ∈ Finset.range N, d (t + 1) ≤ d 0 ^ 2 / (2 * α * μ) :=
    (le_div_iff₀' h2αμ).2 (hpartial N)
  have hsum_d : Summable (fun t : ℕ ↦ d (t + 1)) :=
    summable_of_sum_range_le (fun _ ↦ Metric.infDist_nonneg) hpartial_div
  have htsum_le : 2 * α * μ * ∑' t : ℕ, d (t + 1) ≤ d 0 ^ 2 :=
    (le_div_iff₀' h2αμ).1 (Real.tsum_le_of_sum_range_le (fun _ ↦ Metric.infDist_nonneg)
      hpartial_div)
  obtain ⟨-, -, hd_tendsto, -, hex⟩ := prop_convergence_exact (αMin := α) (αMax := α) hp hs hseq
    hα (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by simp) hαLg (t₀ := 0) (by simp [hμ])
  exact ⟨hpartial, hsum_d, htsum_le, hd_tendsto, hex⟩

end ExactConvergenceSection

/-! ### Appendix E: Sublevel-set characterization, Lemma 7, and Example 5 -/

section AppendixE

/-- Lower sublevel set `{x : X | h x ≤ c}` of an extended-real functional `h : X → EReal` at
threshold `c : EReal`. -/
def sublevelSet {X : Type*} (c : EReal) (h : X → EReal) : Set X := {x : X | h x ≤ c}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {X : Type*} (c : EReal) (h : X → EReal) :
    sublevelSet c h = {x : X | h x ≤ c} := rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {X : Type*} {c : EReal} {h : X → EReal} {x : X} :
    x ∈ sublevelSet c h ↔ h x ≤ c := Iff.rfl

/-- On a seminormed additive commutative group `X`, when `f : X → EReal` is proper and
`xBar ∈ proxMap α f y`, `epsProxSet ε α f y` coincides with `sublevelSet (ε + h xBar) h` for the
regularized objective `h(x) := f(x) + ‖x - y‖ ^ 2 / (2 * α)`. -/
theorem epsProxSet_eq_sublevelSet {X : Type*} [SeminormedAddCommGroup X] {ε α : ℝ} {f : X → EReal}
    (hf : TauCeti.IsProper f) {y xBar : X} (hxBar : xBar ∈ proxMap α f y) :
    epsProxSet ε α f y =
      sublevelSet ((ε : EReal) + (f xBar + ((‖xBar - y‖ ^ 2 / (2 * α) : ℝ) : EReal)))
        (fun x ↦ f x + ((‖x - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) := by
  set h : X → EReal := fun x ↦ f x + ((‖x - y‖ ^ 2 / (2 * α) : ℝ) : EReal)
  have hh_prop : TauCeti.IsProper h := by
    refine TauCeti.isProper_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2
      ⟨hf.ne_bot z, EReal.coe_ne_bot _⟩, ?_⟩
    obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
    exact ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩
  obtain ⟨_, hxBar_top⟩ := finite_of_mem_solutionSet hh_prop
    (mem_solutionSet_iff.2 (isMinOn_univ_iff.1 (mem_proxMap_iff.1 hxBar)))
  have hcap_top : (ε : EReal) + h xBar ≠ ⊤ := EReal.add_ne_top (EReal.coe_ne_top ε) hxBar_top
  ext x
  rw [mem_epsProxSet_iff, isEpsSolution_iff, mem_sublevelSet_iff]
  refine ⟨fun ⟨_, _, hall⟩ ↦ add_comm (h xBar) (ε : EReal) ▸ hall xBar, fun hle ↦ ?_⟩
  refine ⟨hh_prop.ne_bot x, ne_top_of_le_ne_top hcap_top hle, fun z ↦ ?_⟩
  exact (hle.trans_eq (add_comm _ _)).trans
    (add_le_add_left (isMinOn_univ_iff.1 (mem_proxMap_iff.1 hxBar) z) (ε : EReal))

/-- On a real Hilbert space `X`, for `f ∈ Γ_ρ(X)`, `0 < α`, and `α * ρ < 1`, there exists a unique
exact proximal point `xBar ∈ proxMap α f y`, and `epsProxSet ε α f y` equals the `(ε + h xBar)`
sublevel set of `h(x) := f(x) + ‖x - y‖ ^ 2 / (2 * α)`. -/
theorem existsUnique_proxMap_and_epsProxSet_eq_sublevelSet {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {ρ ε α : ℝ} {f : X → EReal}
    (hf : IsGammaRho ρ f) (hα : 0 < α) (hαρ : α * ρ < 1) (y : X) :
    ∃! xBar : X, xBar ∈ proxMap α f y ∧
      epsProxSet ε α f y =
        sublevelSet ((ε : EReal) + (f xBar + ((‖xBar - y‖ ^ 2 / (2 * α) : ℝ) : EReal)))
          (fun x ↦ f x + ((‖x - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) := by
  obtain ⟨xBar, hxBar, huniq⟩ := existsUnique_mem_proxMap_of_lt hf hα hαρ y
  exact ⟨xBar, ⟨hxBar, epsProxSet_eq_sublevelSet hf.isProper hxBar⟩,
    fun z hz ↦ huniq z hz.1⟩

/-- If `xBar` globally minimizes `h : X → EReal`, `xHat` globally minimizes `hHat : X → EReal`, and
`h x ≤ hHat x ≤ h x + ε` for every `x : X`, then `xHat ∈ sublevelSet (ε + h xBar) h`, and
`IsEpsSolution ε h xHat` holds whenever `h` is proper. -/
theorem surrogate_minimizer_mem_sublevelSet {X : Type*} {ε : ℝ} {h hHat : X → EReal}
    {xBar xHat : X} (hxBar : IsMinOn h univ xBar) (hxHat : IsMinOn hHat univ xHat)
    (hineq : ∀ x : X, h x ≤ hHat x ∧ hHat x ≤ h x + (ε : EReal)) :
    xHat ∈ sublevelSet ((ε : EReal) + h xBar) h ∧
      (TauCeti.IsProper h → IsEpsSolution ε h xHat) := by
  have hsub : h xHat ≤ (ε : EReal) + h xBar :=
    (hineq xHat).1.trans ((isMinOn_univ_iff.1 hxHat xBar).trans
      ((hineq xBar).2.trans_eq (add_comm _ _)))
  refine ⟨hsub, fun hh ↦ ?_⟩
  obtain ⟨_, hxBar_top⟩ :=
    finite_of_mem_solutionSet hh (mem_solutionSet_iff.2 (isMinOn_univ_iff.1 hxBar))
  have hcap_top : (ε : EReal) + h xBar ≠ ⊤ := EReal.add_ne_top (EReal.coe_ne_top ε) hxBar_top
  exact isEpsSolution_iff.2 ⟨hh.ne_bot xHat, ne_top_of_le_ne_top hcap_top hsub, fun z ↦
    (hsub.trans_eq (add_comm _ _)).trans (add_le_add_left (isMinOn_univ_iff.1 hxBar z) (ε : EReal))⟩

/-- Separable nonsmooth weakly convex objective `x ↦ ∑ i, |(x i - a i) * (x i - b i)|` on
`EuclideanSpace ℝ (Fin n)`. -/
def separableAbsQuad {n : ℕ} (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |(x i - a i) * (x i - b i)|

/-- Definitional unfolding of `separableAbsQuad`. -/
theorem separableAbsQuad_def {n : ℕ} (a b : Fin n → ℝ) :
    separableAbsQuad a b = fun x ↦ ∑ i : Fin n, |(x i - a i) * (x i - b i)| := rfl

@[simp, grind =]
theorem separableAbsQuad_apply {n : ℕ} (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    separableAbsQuad a b x = ∑ i : Fin n, |(x i - a i) * (x i - b i)| := rfl

/-- Separable hyperbolic smoothing `x ↦ ∑ i, √(((x i - a i) * (x i - b i)) ^ 2 + (ε i) ^ 2)` of
`separableAbsQuad a b` on `EuclideanSpace ℝ (Fin n)`. -/
def smoothedAbsQuad {n : ℕ} (a b ε : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.sqrt (((x i - a i) * (x i - b i)) ^ 2 + (ε i) ^ 2)

/-- Definitional unfolding of `smoothedAbsQuad`. -/
theorem smoothedAbsQuad_def {n : ℕ} (a b ε : Fin n → ℝ) :
    smoothedAbsQuad a b ε =
      fun x ↦ ∑ i : Fin n, Real.sqrt (((x i - a i) * (x i - b i)) ^ 2 + (ε i) ^ 2) := rfl

@[simp, grind =]
theorem smoothedAbsQuad_apply {n : ℕ} (a b ε : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothedAbsQuad a b ε x =
      ∑ i : Fin n, Real.sqrt (((x i - a i) * (x i - b i)) ^ 2 + (ε i) ^ 2) := rfl

/-- Pointwise lower bound `separableAbsQuad a b x ≤ smoothedAbsQuad a b ε x` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem separableAbsQuad_le_smoothedAbsQuad {n : ℕ} (a b ε : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    separableAbsQuad a b x ≤ smoothedAbsQuad a b ε x := by
  rw [separableAbsQuad_apply, smoothedAbsQuad_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Pointwise upper bound `smoothedAbsQuad a b ε x ≤ separableAbsQuad a b x + ∑ i, ε i` on
`EuclideanSpace ℝ (Fin n)` whenever `0 ≤ ε i` for all `i : Fin n`. -/
theorem smoothedAbsQuad_le_separableAbsQuad_add_sum {n : ℕ} (a b : Fin n → ℝ) {ε : Fin n → ℝ}
    (hε : ∀ i : Fin n, 0 ≤ ε i) (x : EuclideanSpace ℝ (Fin n)) :
    smoothedAbsQuad a b ε x ≤ separableAbsQuad a b x + ∑ i : Fin n, ε i := by
  rw [smoothedAbsQuad_apply, separableAbsQuad_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u : ℝ := (x i - a i) * (x i - b i)
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (abs_nonneg u) (hε i),
    by nlinarith [sq_abs u, mul_nonneg (abs_nonneg u) (hε i)]⟩

/-- When `0 < ε i` for all `i : Fin n`, `smoothedAbsQuad a b ε` is Fréchet differentiable on
`EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_smoothedAbsQuad {n : ℕ} (a b : Fin n → ℝ) {ε : Fin n → ℝ}
    (hε : ∀ i : Fin n, 0 < ε i) :
    Differentiable ℝ (smoothedAbsQuad a b ε) := by
  rw [smoothedAbsQuad_def]
  refine Differentiable.fun_sum fun i _ ↦ ?_
  have hεi : 0 < ε i := hε i
  have hcoord : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
  have hpoly : Differentiable ℝ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((x i - a i) * (x i - b i)) ^ 2 + (ε i) ^ 2) :=
    (((hcoord.sub_const (a i)).mul (hcoord.sub_const (b i))).pow 2).add_const ((ε i) ^ 2)
  exact hpoly.sqrt fun x ↦ ne_of_gt (by positivity : 0 < ((x i - a i) * (x i - b i)) ^ 2 +
    (ε i) ^ 2)

private lemma convexOn_sqrt_quad_add_sq (a b e : ℝ) :
    ConvexOn ℝ univ (fun t : ℝ ↦ Real.sqrt (((t - a) * (t - b)) ^ 2 + e ^ 2) + t ^ 2) := by
  let q (s t : ℝ) : ℝ := s * ((t - a) * (t - b)) + Real.sqrt (1 - s ^ 2) * |e| + t ^ 2
  let φ (t : ℝ) : ℝ := Real.sqrt (((t - a) * (t - b)) ^ 2 + e ^ 2) + t ^ 2
  have hq_conv {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (u v w₁ w₂ : ℝ)
      (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
      q s (w₁ * u + w₂ * v) ≤ w₁ * q s u + w₂ * q s v := by
    obtain rfl : w₂ = 1 - w₁ := by linarith
    dsimp only [q]
    nlinarith [hs.1, mul_nonneg (by linarith [hs.1] : 0 ≤ 1 + s)
      (mul_nonneg (mul_nonneg hw₁ hw₂) (sq_nonneg (u - v)))]
  have hq_le {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (t : ℝ) : q s t ≤ φ t := by
    dsimp only [q, φ]
    have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    set v : ℝ := (t - a) * (t - b)
    have hcs : s * v + Real.sqrt (1 - s ^ 2) * |e| ≤ Real.sqrt (v ^ 2 + e ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : 0 ≤ (1 - s ^ 2) * v ^ 2 - 2 * (Real.sqrt (1 - s ^ 2) * v) * (s * |e|) +
          s ^ 2 * e ^ 2 := by
        calc (0 : ℝ) ≤ (Real.sqrt (1 - s ^ 2) * v - s * |e|) ^ 2 := sq_nonneg _
          _ = Real.sqrt (1 - s ^ 2) ^ 2 * v ^ 2 -
                2 * (Real.sqrt (1 - s ^ 2) * v) * (s * |e|) + s ^ 2 * |e| ^ 2 := by ring
          _ = (1 - s ^ 2) * v ^ 2 - 2 * (Real.sqrt (1 - s ^ 2) * v) * (s * |e|) +
                s ^ 2 * e ^ 2 := by rw [Real.sq_sqrt hs2, sq_abs]
      have hlhs : (s * v + Real.sqrt (1 - s ^ 2) * |e|) ^ 2 =
          s ^ 2 * v ^ 2 + 2 * (Real.sqrt (1 - s ^ 2) * v) * (s * |e|) + (1 - s ^ 2) * e ^ 2 := by
        calc (s * v + Real.sqrt (1 - s ^ 2) * |e|) ^ 2
            = s ^ 2 * v ^ 2 + 2 * (Real.sqrt (1 - s ^ 2) * v) * (s * |e|) +
                Real.sqrt (1 - s ^ 2) ^ 2 * |e| ^ 2 := by ring
          _ = s ^ 2 * v ^ 2 + 2 * (Real.sqrt (1 - s ^ 2) * v) * (s * |e|) +
                (1 - s ^ 2) * e ^ 2 := by rw [Real.sq_sqrt hs2, sq_abs]
      linarith
    linarith
  have hatt (t : ℝ) : ∃ s ∈ Icc (-1 : ℝ) 1, φ t = q s t := by
    set v : ℝ := (t - a) * (t - b)
    set R : ℝ := Real.sqrt (v ^ 2 + e ^ 2)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    rcases hR_nn.eq_or_lt with hR0 | hR_pos
    · have hsum0 : v ^ 2 + e ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 hR0.symm
      have hv0 : v = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg v, sq_nonneg e])
      have he0 : e = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg v, sq_nonneg e])
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      change R + t ^ 2 = 0 * v + Real.sqrt (1 - 0 ^ 2) * |e| + t ^ 2
      simp [← hR0, he0]
    · have hR_sq : R ^ 2 = v ^ 2 + e ^ 2 := Real.sq_sqrt (by positivity)
      have hR_ne : R ≠ 0 := hR_pos.ne'
      refine ⟨v / R, ?_, ?_⟩
      · have habs : |v / R| ≤ 1 := by
          rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
          exact (Real.sqrt_sq_eq_abs v).symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e)))
        exact abs_le.1 habs
      · have h1s : 1 - (v / R) ^ 2 = (|e| / R) ^ 2 := by
          field_simp; rw [sq_abs]; linarith
        have hsqrt1s : Real.sqrt (1 - (v / R) ^ 2) = |e| / R := by
          rw [h1s, Real.sqrt_sq (by positivity)]
        change R + t ^ 2 = v / R * v + Real.sqrt (1 - (v / R) ^ 2) * |e| + t ^ 2
        rw [hsqrt1s]
        have : v / R * v + |e| / R * |e| = R := by field_simp; rw [sq_abs]; linarith
        linarith
  refine ⟨convex_univ, fun u _ v _ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨s, hs, hφ_eq⟩ := hatt (w₁ * u + w₂ * v)
  change φ (w₁ * u + w₂ * v) ≤ w₁ * φ u + w₂ * φ v
  calc φ (w₁ * u + w₂ * v)
      = q s (w₁ * u + w₂ * v) := hφ_eq
    _ ≤ w₁ * q s u + w₂ * q s v := hq_conv hs u v w₁ w₂ hw₁ hw₂ hw
    _ ≤ w₁ * φ u + w₂ * φ v :=
        add_le_add (mul_le_mul_of_nonneg_left (hq_le hs u) hw₁)
          (mul_le_mul_of_nonneg_left (hq_le hs v) hw₂)

/-- For all `a, b, ε : Fin n → ℝ`, the extended-real lift of `smoothedAbsQuad a b ε` belongs to
`Γ_2(EuclideanSpace ℝ (Fin n))`. -/
theorem isGammaRho_smoothedAbsQuad {n : ℕ} (a b ε : Fin n → ℝ) :
    IsGammaRho 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ (smoothedAbsQuad a b ε x : EReal)) := by
  have hcont_term (i : Fin n) : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (((x i - a i) * (x i - b i)) ^ 2 + (ε i) ^ 2)) := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact Real.continuous_sqrt.comp
      ((((hc.sub continuous_const).mul (hc.sub continuous_const)).pow 2).add continuous_const)
  have hcont : Continuous (smoothedAbsQuad a b ε) := by
    rw [smoothedAbsQuad_def]
    classical
    refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi hs ↦ ?_
    exact ((hcont_term i).add hs).congr fun x ↦ by simp only [Pi.add_apply, Finset.sum_insert hi]
  have hwc : PaperLib.Optimization.IsWeaklyConvexOn 2 (smoothedAbsQuad a b ε) univ := by
    refine PaperLib.Optimization.isWeaklyConvexOn_iff.2 ⟨by norm_num, convex_univ,
      fun u _ v _ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
    have hrewrite (z : EuclideanSpace ℝ (Fin n)) :
        smoothedAbsQuad a b ε z + (2 : ℝ) / 2 * ‖z‖ ^ 2 =
          ∑ i : Fin n, (Real.sqrt (((z i - a i) * (z i - b i)) ^ 2 + (ε i) ^ 2) + (z i) ^ 2) := by
      rw [smoothedAbsQuad_apply, show (2 : ℝ) / 2 * ‖z‖ ^ 2 = ‖z‖ ^ 2 by ring,
        PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    simp only [smul_eq_mul, hrewrite, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (convexOn_sqrt_quad_add_sq (a i) (b i) (ε i)).2 (mem_univ (u i)) (mem_univ (v i))
      hw₁ hw₂ hw
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hi
  exact ⟨TauCeti.isProper_coe _,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    isWeaklyConvexEReal_of_isWeaklyConvexOn hwc⟩

/-- For all `a, b : Fin n → ℝ`, the extended-real lift of `separableAbsQuad a b` belongs to
`Γ_2(EuclideanSpace ℝ (Fin n))`. -/
theorem isGammaRho_separableAbsQuad {n : ℕ} (a b : Fin n → ℝ) :
    IsGammaRho 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ (separableAbsQuad a b x : EReal)) := by
  convert isGammaRho_smoothedAbsQuad a b (fun _ ↦ 0) using 1
  ext x; congr 1
  rw [separableAbsQuad_apply, smoothedAbsQuad_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- For `a, b : Fin n → ℝ`, `0 < ε i` (`∀ i : Fin n`), `0 < α < 1 / 2`, and
`y : EuclideanSpace ℝ (Fin n)`, the smoothed proximal objective
`x ↦ smoothedAbsQuad a b ε x + ‖x - y‖ ^ 2 / (2 * α)` admits a unique global minimizer `xHat`, and
every global minimizer lies in
`epsProxSet (∑ i, ε i) α (fun x ↦ (separableAbsQuad a b x : EReal)) y`. -/
theorem existsUnique_surrogate_prox_and_mem_epsProxSet {n : ℕ} (a b : Fin n → ℝ) {ε : Fin n → ℝ}
    (hε : ∀ i : Fin n, 0 < ε i) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∃! xHat : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ smoothedAbsQuad a b ε x + ‖x - y‖ ^ 2 / (2 * α)) univ xHat) ∧
    ∀ xHat : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ smoothedAbsQuad a b ε x + ‖x - y‖ ^ 2 / (2 * α)) univ xHat →
      xHat ∈ epsProxSet (∑ i : Fin n, ε i) α
        (fun x ↦ (separableAbsQuad a b x : EReal)) y := by
  have hα2 : α * 2 < 1 := by linarith
  let F : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ (separableAbsQuad a b x : EReal)
  let Fhat : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ (smoothedAbsQuad a b ε x : EReal)
  have hmin_iff (xHat : EuclideanSpace ℝ (Fin n)) :
      IsMinOn (fun x ↦ smoothedAbsQuad a b ε x + ‖x - y‖ ^ 2 / (2 * α)) univ xHat ↔
        xHat ∈ proxMap α Fhat y := by
    rw [mem_proxMap_iff, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    dsimp only [Fhat]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  obtain ⟨xHat₀, hxHat₀, huniq₀⟩ :=
    existsUnique_mem_proxMap_of_lt (isGammaRho_smoothedAbsQuad a b ε) hα0 hα2 y
  refine ⟨⟨xHat₀, (hmin_iff xHat₀).2 hxHat₀, fun z hz ↦ huniq₀ z ((hmin_iff z).1 hz)⟩,
    fun xHat hxHat_min ↦ ?_⟩
  obtain ⟨xBar, hxBar, -⟩ :=
    existsUnique_mem_proxMap_of_lt (isGammaRho_separableAbsQuad a b) hα0 hα2 y
  rw [epsProxSet_eq_sublevelSet (isGammaRho_separableAbsQuad a b).isProper hxBar]
  refine (surrogate_minimizer_mem_sublevelSet (mem_proxMap_iff.1 hxBar)
    (mem_proxMap_iff.1 ((hmin_iff xHat).1 hxHat_min)) fun x ↦ ⟨?_, ?_⟩).1
  · dsimp only [F, Fhat]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [separableAbsQuad_le_smoothedAbsQuad a b ε x]
  · dsimp only [F, Fhat]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [smoothedAbsQuad_le_separableAbsQuad_add_sum a b (fun i ↦ (hε i).le) x]

end AppendixE

end Papers.arxiv_2303_14021

end
