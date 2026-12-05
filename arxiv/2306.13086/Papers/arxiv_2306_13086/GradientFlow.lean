module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, "Convergence results for
   gradient flow and gradient descent systems in the artificial neural network training",
   arXiv:2306.13086, https://arxiv.org/abs/2306.13086v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2306_13086/README.md.
-/

public import PaperLib.Analysis.GradientFlow.SmoothGradientFlow
public import Papers.arxiv_2306_13086.Prelims

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Convergence Results for Gradient Flow Systems

Formalization of Section 1 (`\eqref{eq0}`, monotonicity and constancy along solutions) and Section 2
(, Theorems  and ) of Arzu Ahmadova's *Convergence
results for gradient flow and gradient descent systems in the artificial neural network training*
(`arXiv:2306.13086`), recalling the reusable theory from
`PaperLib.Analysis.GradientFlow.SmoothGradientFlow`.

## Main declarations

- `Papers.arxiv_2306_13086.IsGradientFlowSol`,
  `Papers.arxiv_2306_13086.isGradientFlowSol_def`,
  `Papers.arxiv_2306_13086.isGradientFlowSol_iff`,
  `Papers.arxiv_2306_13086.isGradientFlowSol_iff_isIntegralCurveOn`: definition, unfolding API,
  and integral-curve characterization for `C¹([0, ∞), E)` solutions to `x'(t) = -∇F(x(t))`.
- `Papers.arxiv_2306_13086.hasDerivWithinAt_comp_gradientFlow`: chain rule along a gradient flow
  solution giving `(F ∘ x)'(t) = -‖∇F(x(t))‖²` on `[0, ∞)`.
- `Papers.arxiv_2306_13086.antitoneOn_comp_gradientFlow`: `F ∘ x` is antitone on `[0, ∞)`.
- `Papers.arxiv_2306_13086.eq_const_of_const_comp_gradientFlow`: if `F ∘ x` is constant on
  `[0, ∞)`, then `x` is constant on `[0, ∞)`.
- `Papers.arxiv_2306_13086.integral_norm_gradient_sq_eq_sub`: identity
  `∫ s in 0..t, ‖∇F(x(s))‖² = F(x(0)) - F(x(t))` for `t ∈ [0, ∞)`.
- `Papers.arxiv_2306_13086.gradientFlow_converges_finiteDim`,
  `Papers.arxiv_2306_13086.gradientFlow_converges`: convergence of `F(x(t))` and `L²([0, ∞))`
  integrability of `N(∇F(x(t)))` when `F ∘ x` is bounded below on `[0, ∞)`.
- `Papers.arxiv_2306_13086.gradientFlow_bounded_tendsto_zero_finiteDim`,
  `Papers.arxiv_2306_13086.gradientFlow_bounded_tendsto_zero`: convergence of `F(x(t))` and
  vanishing of `N(∇F(x(t)))` as `t → +∞` for bounded gradient flow trajectories.
- `Papers.arxiv_2306_13086.gradientFlow_bounded_converges_finiteDim`,
  `Papers.arxiv_2306_13086.gradientFlow_bounded_converges`,
  `Papers.arxiv_2306_13086.gradientFlow_bounded_converges_limsup_real`: `EReal` and bounded real
  `limsup` vanishing formulations for bounded gradient flow trajectories.

## Source correspondence

`main.tex` (`arXiv:2306.13086`):

- Section 1 (`\eqref{eq0}` and line 74 remarks): `IsGradientFlowSol`,
  `antitoneOn_comp_gradientFlow`, `eq_const_of_const_comp_gradientFlow`.
- Section 2:
  - , `\eqref{gradient system0}`, `\eqref{eqF}`:
    `gradientFlow_converges`, `gradientFlow_converges_finiteDim`.
  - `\eqref{chain rule}`, `\eqref{integral}`:
    `hasDerivWithinAt_comp_gradientFlow`, `integral_norm_gradient_sq_eq_sub`.
  - , `\eqref{gradient system}`, `\eqref{limsup}`:
    `gradientFlow_bounded_converges`, `gradientFlow_bounded_tendsto_zero`,
    `gradientFlow_bounded_converges_limsup_real`, `gradientFlow_bounded_converges_finiteDim`,
    `gradientFlow_bounded_tendsto_zero_finiteDim`.

## Formalization notes

No statement discrepancies in the formalized theorems.
Proof-step note: `\eqref{chain rule}` and `\eqref{integral}` in the proof of  hold
for the Euclidean norm dual to `∇F` rather than an arbitrary norm `N` on `\mathbb{R}^d`;
 and  follow for every definite seminorm `N` by finite-dimensional
norm equivalence.
-/

public section

namespace Papers.arxiv_2306_13086

open Filter MeasureTheory Set
open scoped Topology

section HilbertGradientFlow

/-- A curve `x : ℝ → E` is a `C¹` solution on `[0, ∞)` to the gradient flow equation
`x'(t) = -∇F(x(t))` if `x` is continuously differentiable on `[0, ∞)` and its derivative within
`[0, ∞)` equals `-gradient F (x t)` at every `t ∈ [0, ∞)`. -/
abbrev IsGradientFlowSol := @Optimization.IsGradientFlowSol

/-- Definitional unfolding of `Papers.arxiv_2306_13086.IsGradientFlowSol`. -/
theorem isGradientFlowSol_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (x : ℝ → E) :
    IsGradientFlowSol F x ↔
      ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2306_13086.IsGradientFlowSol`. -/
theorem isGradientFlowSol_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (x : ℝ → E) :
    IsGradientFlowSol F x ↔
      ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) ∧
        ∀ t, (0 : ℝ) ≤ t → derivWithin x (Set.Ici 0) t = -gradient F (x t) :=
  Iff.rfl

/-- For a `C¹` potential `F : E → ℝ`, `IsGradientFlowSol F x` holds if and only if `x` is an
integral curve of `y ↦ -gradient F y` on `[0, ∞)`. -/
theorem isGradientFlowSol_iff_isIntegralCurveOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {x : ℝ → E}
    (hF : ContDiff ℝ 1 F) :
    IsGradientFlowSol F x ↔
      IsIntegralCurveOn x (fun _ y ↦ -gradient F y) (Set.Ici (0 : ℝ)) :=
  (Optimization.isIntegralCurveOn_neg_gradient_iff_isGradientFlowSol hF).symm

/-- Along a `C¹([0, ∞), E)` gradient flow solution `x` of a `C¹` potential `F : E → ℝ` on a real
Hilbert space `E`, the composition `F ∘ x` has derivative `-‖gradient F (x t)‖ ^ 2` within `[0, ∞)`
at every `t ∈ [0, ∞)`. -/
theorem hasDerivWithinAt_comp_gradientFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {x : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ F (x s)) (-‖gradient F (x t)‖ ^ 2) (Set.Ici (0 : ℝ)) t :=
  Optimization.IsGradientFlowSol.hasDerivWithinAt_comp ⟨hx, hode⟩ ht
    (hF.differentiable one_ne_zero).differentiableAt

/-- Along a `C¹([0, ∞), E)` gradient flow solution `x` of a `C¹` potential `F : E → ℝ` on a real
Hilbert space `E`, the composition `t ↦ F (x t)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_comp_gradientFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {x : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    AntitoneOn (fun t ↦ F (x t)) (Set.Ici (0 : ℝ)) :=
  Optimization.IsGradientFlowSol.antitoneOn_comp ⟨hx, hode⟩
    (fun _ _ ↦ (hF.differentiable one_ne_zero).differentiableAt)

/-- If `x` is a `C¹([0, ∞), E)` gradient flow solution of a `C¹` potential `F : E → ℝ` on a real
Hilbert space `E` and `F ∘ x` is constant on `[0, ∞)`, then `x` is constant on `[0, ∞)`. -/
theorem eq_const_of_const_comp_gradientFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {x : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t))
    (hconst : ∀ t ∈ Set.Ici (0 : ℝ), F (x t) = F (x 0)) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t = x 0 :=
  Optimization.IsGradientFlowSol.eq_const_of_const_comp ⟨hx, hode⟩
    (fun _ _ ↦ (hF.differentiable one_ne_zero).differentiableAt) hconst

/-- Along a `C¹([0, ∞), E)` gradient flow solution `x` of a `C¹` potential `F : E → ℝ` on a real
Hilbert space `E`, integrating `‖gradient F (x s)‖ ^ 2` over `[0, t]` yields `F (x 0) - F (x t)`
for every `t ∈ [0, ∞)`. -/
theorem integral_norm_gradient_sq_eq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {x : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    (∫ s in (0 : ℝ)..t, ‖gradient F (x s)‖ ^ 2) = F (x 0) - F (x t) :=
  Optimization.IsGradientFlowSol.integral_norm_gradient_sq_eq_sub ⟨hx, hode⟩
    (fun _ _ ↦ (hF.differentiable one_ne_zero).differentiableAt) ht

end HilbertGradientFlow

section FiniteDimGradientFlow

/-- If `x` is a `C¹([0, ∞), E)` gradient flow solution of a `C¹` potential `F : E → ℝ` on a
finite-dimensional real inner product space `E`, `N` is a definite seminorm on `E`, and
`t ↦ F (x t)` is bounded below on `[0, ∞)`, then `F (x t)` converges in `ℝ` as `t → +∞` and
`s ↦ N (gradient F (x s)) ^ 2` is integrable on `[0, ∞)`. -/
theorem gradientFlow_converges_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ℝ → E} {F : E → ℝ}
    {N : Seminorm ℝ E}
    (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hinf : BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      MeasureTheory.IntegrableOn (fun s ↦ N (gradient F (x s)) ^ 2)
        (Set.Ici (0 : ℝ)) MeasureTheory.volume :=
  Optimization.IsGradientFlowSol.converges ⟨hx, hode⟩
    (fun _ _ ↦ (hF.differentiable one_ne_zero).differentiableAt) hN hinf

/-- If `x` is a `C¹([0, ∞), EuclideanSpace ℝ (Fin d))` gradient flow solution of a `C¹` potential
`F`, `N` is a definite seminorm on `EuclideanSpace ℝ (Fin d)`, and `t ↦ F (x t)` is bounded below on
`[0, ∞)`, then `F (x t)` converges in `ℝ` as `t → +∞` and `s ↦ N (gradient F (x s)) ^ 2` is
integrable on `[0, ∞)`. -/
theorem gradientFlow_converges {d : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hinf : BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      MeasureTheory.IntegrableOn (fun s ↦ N (gradient F (x s)) ^ 2)
        (Set.Ici (0 : ℝ)) MeasureTheory.volume :=
  gradientFlow_converges_finiteDim hx hF hN hinf hode

/-- If `x` is a bounded `C¹([0, ∞), E)` gradient flow solution of a `C¹` potential `F : E → ℝ`
on a finite-dimensional real inner product space `E` and `N` is a definite seminorm on `E`, then
`F (x t)` converges in `ℝ` as `t → +∞` and `N (gradient F (x t)) → 0` as `t → +∞`. -/
theorem gradientFlow_bounded_tendsto_zero_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {x : ℝ → E}
    {N : Seminorm ℝ E}
    (hF : ContDiff ℝ 1 F)
    (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    (hN : N.IsDefinite)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      Filter.Tendsto (fun t ↦ N (gradient F (x t))) Filter.atTop (𝓝 0) :=
  Optimization.IsGradientFlowSol.bounded_tendsto_zero hF ⟨hx, hode⟩ hx_bdd hN

/-- If `x` is a bounded `C¹([0, ∞), EuclideanSpace ℝ (Fin d))` gradient flow solution of a `C¹`
potential `F` and `N` is a definite seminorm on `EuclideanSpace ℝ (Fin d)`, then `F (x t)` converges
in `ℝ` as `t → +∞` and `N (gradient F (x t)) → 0` as `t → +∞`. -/
theorem gradientFlow_bounded_tendsto_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : ContDiff ℝ 1 F)
    (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    (hN : N.IsDefinite)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      Filter.Tendsto (fun t ↦ N (gradient F (x t))) Filter.atTop (𝓝 0) :=
  gradientFlow_bounded_tendsto_zero_finiteDim hF hx hx_bdd hN hode

/-- If `x` is a bounded `C¹([0, ∞), E)` gradient flow solution of a `C¹` potential `F : E → ℝ`
on a finite-dimensional real inner product space `E` and `N` is a definite seminorm on `E`, then
`F (x t)` converges in `ℝ` as `t → +∞` and the `EReal`-valued `limsup` of `N (gradient F (x t))`
as `t → +∞` equals `0`. -/
theorem gradientFlow_bounded_converges_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {x : ℝ → E}
    {N : Seminorm ℝ E}
    (hF : ContDiff ℝ 1 F)
    (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    (hN : N.IsDefinite)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      Filter.limsup (fun t ↦ (N (gradient F (x t)) : EReal)) Filter.atTop = 0 := by
  obtain ⟨hconv, hlim⟩ := gradientFlow_bounded_tendsto_zero_finiteDim hF hx hx_bdd hN hode
  exact ⟨hconv, by simpa [EReal.coe_zero] using (EReal.tendsto_coe.mpr hlim).limsup_eq⟩

/-- If `x` is a bounded `C¹([0, ∞), EuclideanSpace ℝ (Fin d))` gradient flow solution of a `C¹`
potential `F` and `N` is a definite seminorm on `EuclideanSpace ℝ (Fin d)`, then `F (x t)` converges
in `ℝ` as `t → +∞` and the `EReal`-valued `limsup` of `N (gradient F (x t))` as `t → +∞` equals
`0`. -/
theorem gradientFlow_bounded_converges {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : ContDiff ℝ 1 F)
    (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    (hN : N.IsDefinite)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      Filter.limsup (fun t ↦ (N (gradient F (x t)) : EReal)) Filter.atTop = 0 :=
  gradientFlow_bounded_converges_finiteDim hF hx hx_bdd hN hode

/-- If `x` is a bounded `C¹([0, ∞), EuclideanSpace ℝ (Fin d))` gradient flow solution of a `C¹`
potential `F` and `N` is a definite seminorm on `EuclideanSpace ℝ (Fin d)`, then `F (x t)` converges
in `ℝ` as `t → +∞`, `t ↦ N (gradient F (x t))` is eventually bounded above, and its real `limsup`
as `t → +∞` equals `0`. -/
theorem gradientFlow_bounded_converges_limsup_real {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : ContDiff ℝ 1 F)
    (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    (hN : N.IsDefinite)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ N (gradient F (x t))) ∧
      Filter.limsup (fun t ↦ N (gradient F (x t))) Filter.atTop = 0 :=
  Optimization.IsGradientFlowSol.bounded_converges hF ⟨hx, hode⟩ hx_bdd hN

end FiniteDimGradientFlow

end Papers.arxiv_2306_13086
