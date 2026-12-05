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

public import PaperLib.Optimization.FirstOrder.OneSidedHolder.Descent
public import Papers.arxiv_2306_13086.Prelims

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Convergence of Discrete Gradient Descent Systems

Formalization of the discrete-time gradient descent convergence results in Section 3 of
Arzu Ahmadova, *Convergence results for gradient flow and gradient descent systems in the
artificial neural network training* (`arXiv:2306.13086`), recalling the reusable theory from
`PaperLib.Optimization.FirstOrder.OneSidedHolder`.

## Main declarations

- `Papers.arxiv_2306_13086.HasOneSidedHolderGrad`,
  `Papers.arxiv_2306_13086.hasOneSidedHolderGrad_def`,
  `Papers.arxiv_2306_13086.hasOneSidedHolderGrad_iff`: one-sided `(ν, M)`-Hölder gradient
  smoothness predicate and unfolding API.
- `Papers.arxiv_2306_13086.IsGradientDescentSeq`,
  `Papers.arxiv_2306_13086.isGradientDescentSeq_def`,
  `Papers.arxiv_2306_13086.isGradientDescentSeq_iff`,
  `Papers.arxiv_2306_13086.isGradientDescentSeq_iff_spanFirstOrderIter`,
  `Papers.arxiv_2306_13086.const_step_isGradientDescentSeq_iff_gradDescentIter`: predicate for
  discrete gradient descent trajectories `x (n + 1) = x n - γ n • gradient F (x n)` and
  characterizations via `Optimization.spanFirstOrderIter` and `Optimization.gradDescentIter`.
- `Papers.arxiv_2306_13086.gradientDescent_step_identity`: fundamental-theorem-of-calculus
  one-step increment decomposition along a gradient descent step.
- `Papers.arxiv_2306_13086.gradientDescent_step_le`: one-step descent estimate under the
  one-sided `(1 + α)`-Hölder growth condition for `fderiv ℝ F` on a convex set `C`.
- `Papers.arxiv_2306_13086.gradientDescent_converges_finiteDim`,
  `Papers.arxiv_2306_13086.gradientDescent_converges`,
  `Papers.arxiv_2306_13086.gradientDescent_converges_of_tendsto`,
  `Papers.arxiv_2306_13086.gradientDescent_converges_limsup_real`: convergence of `F (x n)` and
  summability of `γ n * N (gradient F (x n)) ^ 2` for bounded-below gradient descent trajectories.
- `Papers.arxiv_2306_13086.gradientDescent_bounded_tendsto_zero_finiteDim`,
  `Papers.arxiv_2306_13086.gradientDescent_bounded_tendsto_zero`,
  `Papers.arxiv_2306_13086.gradientDescent_bounded_converges_finiteDim`,
  `Papers.arxiv_2306_13086.gradientDescent_bounded_converges`,
  `Papers.arxiv_2306_13086.gradientDescent_bounded_converges_limsup_real`: convergence of
  `F (x n)`, summability of `γ n * N (gradient F (x n)) ^ 2`, and vanishing of `gradient F (x n)`
  when `∑ γ n = ∞` for bounded trajectories.

## Source correspondence

`main.tex`, Section 3:
- `\eqref{FTC}` (line 197) and `\eqref{**}` (line 201): `gradientDescent_step_identity`,
  `gradientDescent_step_le`.
- Theorem 3 (, lines 167--247): `gradientDescent_converges`,
  `gradientDescent_converges_of_tendsto`, `gradientDescent_converges_limsup_real`,
  `gradientDescent_converges_finiteDim`.
- Theorem 4 (, lines 249--302): `gradientDescent_bounded_tendsto_zero`,
  `gradientDescent_bounded_tendsto_zero_finiteDim`, `gradientDescent_bounded_converges`,
  `gradientDescent_bounded_converges_limsup_real`, `gradientDescent_bounded_converges_finiteDim`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13086

open Filter Set PaperLib
open scoped NNReal Topology

section DiscreteDefinition

/-- One-sided `(ν, M)`-Hölder gradient smoothness on `X : Set E` with respect to a seminorm `N`. -/
abbrev HasOneSidedHolderGrad := @Optimization.HasOneSidedHolderGrad

/-- Definitional unfolding of `Papers.arxiv_2306_13086.HasOneSidedHolderGrad`. -/
theorem hasOneSidedHolderGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν M : ℝ) (f : E → ℝ) (g : E → E) (N : Seminorm ℝ E) (X : Set E) :
    HasOneSidedHolderGrad ν M f g N X =
      (0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, (fderiv ℝ f x - fderiv ℝ f y) (x - y) ≤ M * N (x - y) ^ (1 + ν)) :=
  rfl

/-- Characterization of `Papers.arxiv_2306_13086.HasOneSidedHolderGrad`. -/
theorem hasOneSidedHolderGrad_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν M : ℝ} {f : E → ℝ} {g : E → E} {N : Seminorm ℝ E} {X : Set E} :
    HasOneSidedHolderGrad ν M f g N X ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, (fderiv ℝ f x - fderiv ℝ f y) (x - y) ≤ M * N (x - y) ^ (1 + ν) :=
  Iff.rfl

/-- Predicate expressing that `x : ℕ → E` is a discrete gradient descent trajectory for
`F : E → ℝ` with step sizes `γ : ℕ → ℝ`, i.e. `x (n + 1) = x n - γ n • gradient F (x n)` for
all `n : ℕ`. -/
abbrev IsGradientDescentSeq := @Optimization.IsGradientDescentSeq

/-- Definitional unfolding of `Papers.arxiv_2306_13086.IsGradientDescentSeq`. -/
theorem isGradientDescentSeq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (γ : ℕ → ℝ) (x : ℕ → E) :
    IsGradientDescentSeq F γ x ↔ ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2306_13086.IsGradientDescentSeq`. -/
theorem isGradientDescentSeq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (γ : ℕ → ℝ) (x : ℕ → E) :
    IsGradientDescentSeq F γ x ↔ ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n) :=
  Iff.rfl

/-- Characterization of `IsGradientDescentSeq F γ x` as equality with
`Optimization.spanFirstOrderIter (gradient F) (fun i _ ↦ γ i) (x 0)`. -/
theorem isGradientDescentSeq_iff_spanFirstOrderIter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E → ℝ) (γ : ℕ → ℝ) (x : ℕ → E) :
    IsGradientDescentSeq F γ x ↔
      ∀ n : ℕ, x n = Optimization.spanFirstOrderIter (gradient F) (fun i _ ↦ γ i) (x 0) n := by
  refine ⟨fun hx n ↦ (hx.spanFirstOrderIter_eq n).symm, fun h n ↦ ?_⟩
  rw [h (n + 1),
    Optimization.spanFirstOrderIter_succ_of_stepSeq (gradient F) (h := γ) (fun _ _ _ ↦ rfl), h n]

/-- Characterization of `IsGradientDescentSeq F (fun _ ↦ h) x` as equality with
`Optimization.gradDescentIter (gradient F) h (x 0)`. -/
theorem const_step_isGradientDescentSeq_iff_gradDescentIter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E → ℝ) (h : ℝ) (x : ℕ → E) :
    IsGradientDescentSeq F (fun _ ↦ h) x ↔
      ∀ n : ℕ, x n = Optimization.gradDescentIter (gradient F) h (x 0) n := by
  refine ⟨fun hx n ↦ hx.const_step_eq_gradDescentIter (fun _ ↦ rfl) n, fun hx n ↦ ?_⟩
  rw [hx (n + 1), Optimization.gradDescentIter_succ, Optimization.gradDescentStep_apply, hx n]

end DiscreteDefinition

section OneStep

/-- **One-step descent identity**: for a `C¹` function `F` and a gradient descent step
`x (n + 1) = x n - γ n • gradient F (x n)`, the increment `F (x (n + 1)) - F (x n)` equals
`-γ n * ‖gradient F (x n)‖ ^ 2` plus the segment integral of the derivative difference. -/
theorem gradientDescent_step_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E} {n : ℕ}
    (hF : ContDiff ℝ 1 F) (hx_step : x (n + 1) = x n - γ n • gradient F (x n)) :
    F (x (n + 1)) - F (x n) = -γ n * ‖gradient F (x n)‖ ^ 2 +
      ∫ t in (0 : ℝ)..1,
        (fderiv ℝ F (x n + t • (x (n + 1) - x n)) - fderiv ℝ F (x n)) (x (n + 1) - x n) := by
  let γ' : ℕ → ℝ := fun k ↦ if k = n then γ n else 0
  let x' : ℕ → E := fun k ↦ if k ≤ n then x n else x (n + 1)
  have hx' : Optimization.IsGradientDescentSeq F γ' x' := by
    intro k
    by_cases hk : k = n
    · subst hk
      simp [x', γ', hx_step]
    · by_cases hle : k ≤ n
      · have hle1 : k + 1 ≤ n := by omega
        simp [x', γ', hk, hle, hle1]
      · have hgt1 : ¬ (k + 1 ≤ n) := by omega
        simp [x', γ', hk, hle, hgt1]
  have hid := hx'.step_identity hF n
  have hxn : x' n = x n := by simp [x']
  have hxn1 : x' (n + 1) = x (n + 1) := by simp [x']
  have hγn : γ' n = γ n := by simp [γ']
  simpa [hxn, hxn1, hγn] using hid

private lemma hasOneSidedHolderGrad_of_paper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c α : ℝ} {F : E → ℝ} {N : Seminorm ℝ E} {C : Set E}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hF : ContDiff ℝ 1 F)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α)) :
    HasOneSidedHolderGrad α c F (gradient F) N C :=
  ⟨hα.1.le, hα.2, hc.le,
    fun y _ ↦ (hF.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt, hF_holder⟩

/-- **One-step descent inequality**: along a gradient descent step with `0 < γ n` inside a convex
set `C` where `fderiv ℝ F` satisfies
`(fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α)`,
`F (x (n + 1)) - F (x n)` is bounded above by
`-γ n * ‖gradient F (x n)‖ ^ 2 + (c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)`. -/
theorem gradientDescent_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c α : ℝ} {F : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ}
    {x : ℕ → E} {n : ℕ}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hF : ContDiff ℝ 1 F) (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hx_mem : ∀ k, x k ∈ C) (hγ_pos : 0 < γ n)
    (hx_step : x (n + 1) = x n - γ n • gradient F (x n)) :
    F (x (n + 1)) - F (x n) ≤
      -γ n * ‖gradient F (x n)‖ ^ 2 +
        (c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α) :=
  (hasOneSidedHolderGrad_of_paper hc hα hF hF_holder).descent_step_le
    hF hC_conv hγ_pos (hx_mem n) (hx_mem (n + 1)) hx_step

end OneStep

section Theorem3

private lemma tendsto_zero_of_ereal_limsup {γ : ℕ → ℝ}
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0) :
    Filter.Tendsto γ Filter.atTop (𝓝 0) := by
  rw [← EReal.tendsto_coe, EReal.coe_zero]
  refine tendsto_of_le_liminf_of_limsup_le ?_ hγ_limsup.le
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    (Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (hγ_pos n).le)

private lemma summable_of_indicator_Ioo {α : ℝ} {γ : ℕ → ℝ}
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hα_lt : α < 1) (hα0 : 0 < α) :
    Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))) := by
  simpa [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hα0, hα_lt⟩)] using hγ_sum

/-- Finite-dimensional generalization of discrete gradient descent convergence: if `F` is `C¹`
on a finite-dimensional real inner product space `E`, `N` is a definite seminorm, `x` stays in a
convex set `C` where `fderiv ℝ F` satisfies the one-sided `(1 + α)`-Hölder growth condition,
`F ∘ x` is bounded below, `γ n > 0` with `limsup γ_n = 0`, and
`∑ 1_{(0,1)}(α) γ_n^{(1+α)/(1-α)} < ∞`, then `F (x n)` converges and
`∑ γ n * N (gradient F (x n)) ^ 2` is summable. -/
theorem gradientDescent_converges_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c α : ℝ}
    {F : E → ℝ} {N : Seminorm ℝ E} {γ : ℕ → ℝ} {C : Set E} {x : ℕ → E}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))))
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) :=
  (hasOneSidedHolderGrad_of_paper hc hα hF hF_holder).converges hc hα.1 hα.2 hF hN hγ_pos
    (tendsto_zero_of_ereal_limsup hγ_pos hγ_limsup) hC_conv
    (fun hα_lt ↦ summable_of_indicator_Ioo hγ_sum hα_lt hα.1) hx_mem hF_bdd hx_gd

/-- Convergence of discrete gradient descent on `EuclideanSpace ℝ (Fin d)`: if `F` is `C¹`, `N` is
a definite seminorm, `x` lies in a convex set `C` satisfying the one-sided `(1 + α)`-Hölder
derivative bound, `F ∘ x` is bounded below, `γ n > 0` has `EReal`-valued `limsup` equal to `0`,
and `∑ 1_{(0,1)}(α) γ_n^{(1+α)/(1-α)} < ∞`, then `F (x n)` converges and
`∑ γ n * N (gradient F (x n)) ^ 2` is summable. -/
theorem gradientDescent_converges {d : ℕ} {c α : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {γ : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))))
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) :=
  gradientDescent_converges_finiteDim hc hα hF hN hγ_pos hγ_limsup hC_conv hF_holder hγ_sum
    hx_mem hF_bdd hx_gd

/-- Variant of `Papers.arxiv_2306_13086.gradientDescent_converges` assuming directly that
`Filter.Tendsto γ Filter.atTop (𝓝 0)` instead of `EReal`-valued `limsup`. -/
theorem gradientDescent_converges_of_tendsto {d : ℕ} {c α : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {γ : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_tendsto : Filter.Tendsto γ Filter.atTop (𝓝 0))
    (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))))
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) :=
  (hasOneSidedHolderGrad_of_paper hc hα hF hF_holder).converges hc hα.1 hα.2 hF hN hγ_pos
    hγ_tendsto hC_conv (fun hα_lt ↦ summable_of_indicator_Ioo hγ_sum hα_lt hα.1)
    hx_mem hF_bdd hx_gd

/-- Variant of `Papers.arxiv_2306_13086.gradientDescent_converges` taking a boundedness witness
`Filter.IsBoundedUnder (· ≤ ·) Filter.atTop γ` together with real-valued
`Filter.limsup γ Filter.atTop = 0`. -/
theorem gradientDescent_converges_limsup_real {d : ℕ} {c α : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {γ : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop γ)
    (hγ_limsup : Filter.limsup γ Filter.atTop = 0)
    (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))))
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) :=
  (hasOneSidedHolderGrad_of_paper hc hα hF hF_holder).converges_of_limsup_eq_zero hc hα.1 hα.2
    hF hN hγ_pos hγ_bdd hγ_limsup hC_conv
    (fun hα_lt ↦ summable_of_indicator_Ioo hγ_sum hα_lt hα.1) hx_mem hF_bdd hx_gd

end Theorem3

section Theorem4

/-- Finite-dimensional generalization of bounded discrete gradient descent convergence: if `F` is
`C¹` on a finite-dimensional real inner product space `E`, `N` is a definite seminorm, `x` stays
in a bounded convex set `C` where `fderiv ℝ F` satisfies the one-sided `(1 + α)`-Hölder growth
condition, `γ n > 0` with `limsup γ_n = 0`, and `∑ 1_{(0,1)}(α) γ_n^{(1+α)/(1-α)} < ∞`, then
`F (x n)` converges, `∑ γ n * N (gradient F (x n)) ^ 2` is summable, and if `¬ Summable γ` then
`N (gradient F (x n))` converges to `0`. -/
theorem gradientDescent_bounded_tendsto_zero_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c α : ℝ}
    {F : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      (¬ Summable γ → Filter.Tendsto (fun n ↦ N (gradient F (x n))) Filter.atTop (𝓝 0)) :=
  (hasOneSidedHolderGrad_of_paper hc hα hF hF_holder).bounded_tendsto_zero hc hα.1 hα.2 hF hN
    hγ_pos (tendsto_zero_of_ereal_limsup hγ_pos hγ_limsup) hC_conv hC_bdd
    (fun hα_lt ↦ summable_of_indicator_Ioo hγ_sum hα_lt hα.1) hx_mem hx_gd

/-- Stronger convergence theorem for bounded discrete gradient descent trajectories on
`EuclideanSpace ℝ (Fin d)`: `F (x n)` converges, `∑ γ n * N (gradient F (x n)) ^ 2` is
summable, and if `¬ Summable γ`, then `N (gradient F (x n))` converges to `0`. -/
theorem gradientDescent_bounded_tendsto_zero {d : ℕ} {c α : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {C : Set (EuclideanSpace ℝ (Fin d))} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      (¬ Summable γ → Filter.Tendsto (fun n ↦ N (gradient F (x n))) Filter.atTop (𝓝 0)) :=
  gradientDescent_bounded_tendsto_zero_finiteDim hc hα hF hN hC_bdd hC_conv hγ_pos hγ_limsup
    hF_holder hγ_sum hx_mem hx_gd

/-- Finite-dimensional generalization of bounded discrete gradient descent convergence: if `F` is
`C¹` on a finite-dimensional real inner product space `E`, `N` is a definite seminorm, `x` stays
in a bounded convex set `C` where `fderiv ℝ F` satisfies the one-sided `(1 + α)`-Hölder growth
condition, `γ n > 0` with `limsup γ_n = 0`, and `∑ 1_{(0,1)}(α) γ_n^{(1+α)/(1-α)} < ∞`, then
`F (x n)` converges, `∑ γ n * N (gradient F (x n)) ^ 2` is summable, and if `¬ Summable γ` then
`Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop = 0`. -/
theorem gradientDescent_bounded_converges_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c α : ℝ}
    {F : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      (¬ Summable γ →
        Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop = 0) := by
  obtain ⟨htend, hsum, hzero⟩ := gradientDescent_bounded_tendsto_zero_finiteDim hc hα hF hN hC_bdd
    hC_conv hγ_pos hγ_limsup hF_holder hγ_sum hx_mem hx_gd
  refine ⟨htend, hsum, fun hdiv ↦ ?_⟩
  simpa [EReal.coe_zero] using (EReal.tendsto_coe.mpr (hzero hdiv)).limsup_eq

/-- Convergence of bounded discrete gradient descent trajectories on `EuclideanSpace ℝ (Fin d)`:
if `F` is `C¹`, `N` is a definite seminorm, `x` stays in a bounded convex set `C` satisfying the
one-sided `(1 + α)`-Hölder derivative condition, `γ n > 0` with `limsup γ_n = 0`, and
`∑ 1_{(0,1)}(α) γ_n^{(1+α)/(1-α)} < ∞`, then `F (x n)` converges,
`∑ γ n * N (gradient F (x n)) ^ 2` is summable, and `¬ Summable γ` implies
`Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop = 0`. -/
theorem gradientDescent_bounded_converges {d : ℕ} {c α : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {C : Set (EuclideanSpace ℝ (Fin d))} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      (¬ Summable γ →
        Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop = 0) :=
  gradientDescent_bounded_converges_finiteDim hc hα hF hN hC_bdd hC_conv hγ_pos hγ_limsup
    hF_holder hγ_sum hx_mem hx_gd

/-- Variant of `Papers.arxiv_2306_13086.gradientDescent_bounded_converges` using
`Filter.IsBoundedUnder (· ≤ ·)` and real-valued `Filter.limsup` in both the step-size hypothesis
and the gradient vanishing conclusion. -/
theorem gradientDescent_bounded_converges_limsup_real {d : ℕ} {c α : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {C : Set (EuclideanSpace ℝ (Fin d))} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop γ)
    (hγ_limsup : Filter.limsup γ Filter.atTop = 0)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      (¬ Summable γ →
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ N (gradient F (x n))) ∧
          Filter.limsup (fun n ↦ N (gradient F (x n))) Filter.atTop = 0) :=
  (hasOneSidedHolderGrad_of_paper hc hα hF hF_holder).bounded_converges hc hα.1 hα.2 hF hN
    hγ_pos ((Optimization.tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero
      (Eventually.of_forall fun n ↦ (hγ_pos n).le)).mpr ⟨hγ_bdd, hγ_limsup⟩)
    hC_conv hC_bdd (fun hα_lt ↦ summable_of_indicator_Ioo hγ_sum hα_lt hα.1) hx_mem hx_gd

end Theorem4

end Papers.arxiv_2306_13086
