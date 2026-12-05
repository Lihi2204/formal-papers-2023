module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2309_05861.HalfPlaneLBounds
public import Papers.arxiv_2309_05861.ZetaOrthogonality
public import Papers.arxiv_2309_05861.ZetaTwoVar

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Fiber Series Continuation on `U₀` and `U₂`, and Meromorphy Algebra

This module supplies the shared domain `zetaMeroDomain`, meromorphic-function closure and gluing
lemmas on $\mathbb{C} \times \mathbb{C}$, the regularized entire Dirichlet $L$-function `regL` with
uniform compact bounds, and the analyticity on
$U_0 = \{\mathrm{Re}(s_1) > 1, \mathrm{Re}(s_2) > 1\}$
and meromorphic continuation to $U_2 = \{\mathrm{Re}(s_1) > 0, \mathrm{Re}(s_2) > 2\}$ of the
fiber series `fiberSeries` in Eun Hye Lee and Ramin Takloo-Bighash, *A two variable zeta function
associated to the space of binary forms of degree $d$* (`arXiv:2309.05861v1`), in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_05861.zetaMeroDomain`,
  `Papers.arxiv_2309_05861.isOpen_zetaMeroDomain`,
  `Papers.arxiv_2309_05861.subset_zetaMeroDomain_of_one_lt`,
  `Papers.arxiv_2309_05861.exists_meromorphic_zetaMeroDomain_of_gluing`.
* `Papers.arxiv_2309_05861.regL`,
  `Papers.arxiv_2309_05861.differentiable_regL`,
  `Papers.arxiv_2309_05861.exists_bound_regL_on_isCompact`.
* `Papers.arxiv_2309_05861.fiberSeries`,
  `Papers.arxiv_2309_05861.analyticOnNhd_fiberSeries`,
  `Papers.arxiv_2309_05861.fiberQuotU2`,
  `Papers.arxiv_2309_05861.isMeromorphicOn_fiberQuotU2`,
  `Papers.arxiv_2309_05861.fiberQuotU2_eq_fiberSeries`.
-/

public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset Metric Set
open scoped Topology

/-! ### 1. Domain `zetaMeroDomain` and Meromorphy Algebra -/

/-- The open meromorphic-continuation domain in `ℂ × ℂ` combining the absolute-convergence
quadrant `{1 < s₁.re ∧ 1 < s₂.re}`, the character-orthogonality `k`-series domain
`{2 < s₁.re ∧ 0 < s₂.re}`, and the Euler-product `n`-series domain `{0 < s₁.re ∧ 2 < s₂.re}`. -/
def zetaMeroDomain : Set (ℂ × ℂ) :=
  { p : ℂ × ℂ |
    (1 < p.1.re ∧ 1 < p.2.re) ∨ (2 < p.1.re ∧ 0 < p.2.re) ∨ (0 < p.1.re ∧ 2 < p.2.re) }

/-- Definitional unfolding of `zetaMeroDomain`. -/
theorem zetaMeroDomain_def :
    zetaMeroDomain =
      { p : ℂ × ℂ |
        (1 < p.1.re ∧ 1 < p.2.re) ∨ (2 < p.1.re ∧ 0 < p.2.re) ∨ (0 < p.1.re ∧ 2 < p.2.re) } := by
  rfl

/-- Membership characterization for `zetaMeroDomain`. -/
@[simp]
theorem mem_zetaMeroDomain {p : ℂ × ℂ} :
    p ∈ zetaMeroDomain ↔
      (1 < p.1.re ∧ 1 < p.2.re) ∨ (2 < p.1.re ∧ 0 < p.2.re) ∨ (0 < p.1.re ∧ 2 < p.2.re) := by
  rfl

/-- Openness of `{ p : ℂ × ℂ | a < p.1.re ∧ b < p.2.re }`. -/
theorem isOpen_re_gt_quadrant (a b : ℝ) :
    IsOpen { p : ℂ × ℂ | a < p.1.re ∧ b < p.2.re } :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))

/-- Connectedness of `{ p : ℂ × ℂ | a < p.1.re ∧ b < p.2.re }`. -/
theorem isConnected_re_gt_quadrant (a b : ℝ) :
    IsConnected { p : ℂ × ℂ | a < p.1.re ∧ b < p.2.re } := by
  have hne : ({ p : ℂ × ℂ | a < p.1.re ∧ b < p.2.re }).Nonempty :=
    ⟨(((a + 1 : ℝ) : ℂ), ((b + 1 : ℝ) : ℂ)), by simp⟩
  have hconv : Convex ℝ { p : ℂ × ℂ | a < p.1.re ∧ b < p.2.re } := by
    intro x hx y hy u v hu hv huv
    rcases lt_or_eq_of_le hu with hu' | rfl
    · constructor
      · change a < (u • x.1 + v • y.1).re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have h1 : u * a < u * x.1.re := mul_lt_mul_of_pos_left hx.1 hu'
        have h2 : v * a ≤ v * y.1.re := mul_le_mul_of_nonneg_left hy.1.le hv
        linarith [show u * a + v * a = a by linear_combination a * huv]
      · change b < (u • x.2 + v • y.2).re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have h1 : u * b < u * x.2.re := mul_lt_mul_of_pos_left hx.2 hu'
        have h2 : v * b ≤ v * y.2.re := mul_le_mul_of_nonneg_left hy.2.le hv
        linarith [show u * b + v * b = b by linear_combination b * huv]
    · have hv1 : v = 1 := by linarith
      subst hv1
      simpa using hy
  exact hconv.isConnected hne

/-- `zetaMeroDomain` is an open subset of `ℂ × ℂ`. -/
theorem isOpen_zetaMeroDomain : IsOpen zetaMeroDomain := by
  have heq : zetaMeroDomain =
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } ∪
        ({ p : ℂ × ℂ | 2 < p.1.re ∧ 0 < p.2.re } ∪
          { p : ℂ × ℂ | 0 < p.1.re ∧ 2 < p.2.re }) := by
    ext p; simp [mem_zetaMeroDomain]
  rw [heq]
  exact (isOpen_re_gt_quadrant 1 1).union
    ((isOpen_re_gt_quadrant 2 0).union (isOpen_re_gt_quadrant 0 2))

/-- The absolute-convergence quadrant `{1 < s₁.re ∧ 1 < s₂.re}` lies inside `zetaMeroDomain`. -/
theorem subset_zetaMeroDomain_of_one_lt :
    { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } ⊆ zetaMeroDomain := by
  exact fun _ hp ↦ Or.inl hp

private lemma exists_ne_zero_on_open_subset {V W : Set (ℂ × ℂ)} {φ : ℂ × ℂ → ℂ}
    (hV_conn : IsConnected V) (hφ : AnalyticOnNhd ℂ φ V) (hne : ∃ w ∈ V, φ w ≠ 0)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hWV : W ⊆ V) :
    ∃ w ∈ W, φ w ≠ 0 := by
  by_contra! hzero
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hev : φ =ᶠ[𝓝 w₀] 0 := eventually_of_mem (hW_open.mem_nhds hw₀) hzero
  have hvan := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn.isPreconnected
    (hWV hw₀) hev
  obtain ⟨w, hwV, hφw⟩ := hne
  exact hφw (hvan hwV)

private lemma exists_both_ne_zero_on_ball {V₁ V₂ : Set (ℂ × ℂ)} {h₁ h₂ : ℂ × ℂ → ℂ}
    {z : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hV₁_conn : IsConnected V₁) (hV₂_conn : IsConnected V₂)
    (hh₁ : AnalyticOnNhd ℂ h₁ V₁) (hh₂ : AnalyticOnNhd ℂ h₂ V₂)
    (hne₁ : ∃ w ∈ V₁, h₁ w ≠ 0) (hne₂ : ∃ w ∈ V₂, h₂ w ≠ 0)
    (hBV₁ : Metric.ball z r ⊆ V₁) (hBV₂ : Metric.ball z r ⊆ V₂) :
    ∃ w ∈ Metric.ball z r, h₁ w ≠ 0 ∧ h₂ w ≠ 0 := by
  obtain ⟨w₁, hw₁B, hh₁w₁⟩ := exists_ne_zero_on_open_subset hV₁_conn hh₁ hne₁
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr) hBV₁
  have hnhds : { w ∈ Metric.ball z r | h₁ w ≠ 0 } ∈ 𝓝 w₁ :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw₁B)
      ((hh₁ w₁ (hBV₁ hw₁B)).continuousAt.eventually_ne hh₁w₁)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨w, hwB₁, hh₂w⟩ := exists_ne_zero_on_open_subset hV₂_conn hh₂ hne₂
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr₁)
    (hball₁.trans (fun _ hx ↦ hBV₂ hx.1))
  exact ⟨w, (hball₁ hwB₁).1, (hball₁ hwB₁).2, hh₂w⟩

/-- Constant functions are meromorphic on any open set. -/
theorem isMeromorphicOn_const (c : ℂ) {U : Set (ℂ × ℂ)} (hU : IsOpen U) :
    IsMeromorphicOn (fun _ ↦ c) U :=
  isMeromorphicOn_of_analyticOnNhd hU analyticOnNhd_const

/-- Sum of two meromorphic functions on `U` is meromorphic on `U`. -/
theorem isMeromorphicOn_add {f₁ f₂ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf₁ : IsMeromorphicOn f₁ U) (hf₂ : IsMeromorphicOn f₂ U) :
    IsMeromorphicOn (fun w ↦ f₁ w + f₂ w) U := by
  intro z hz
  obtain ⟨V₁, hV₁_o, hV₁_c, hz₁, hV₁U, g₁, h₁, hg₁, hh₁, hne₁, heq₁⟩ := hf₁ z hz
  obtain ⟨V₂, hV₂_o, hV₂_c, hz₂, _, g₂, h₂, hg₂, hh₂, hne₂, heq₂⟩ := hf₂ z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV₁_o.inter hV₂_o) z ⟨hz₁, hz₂⟩
  have hBV₁ : Metric.ball z r ⊆ V₁ := hball.trans inter_subset_left
  have hBV₂ : Metric.ball z r ⊆ V₂ := hball.trans inter_subset_right
  obtain ⟨w₀, hw₀B, hw₀₁, hw₀₂⟩ :=
    exists_both_ne_zero_on_ball hr hV₁_c hV₂_c hh₁ hh₂ hne₁ hne₂ hBV₁ hBV₂
  refine ⟨Metric.ball z r, Metric.isOpen_ball,
    (convex_ball z r).isConnected (Metric.nonempty_ball.mpr hr),
    Metric.mem_ball_self hr, hBV₁.trans hV₁U,
    fun w ↦ g₁ w * h₂ w + g₂ w * h₁ w, fun w ↦ h₁ w * h₂ w,
    ((hg₁.mono hBV₁).mul (hh₂.mono hBV₂)).add ((hg₂.mono hBV₂).mul (hh₁.mono hBV₁)),
    (hh₁.mono hBV₁).mul (hh₂.mono hBV₂),
    ⟨w₀, hw₀B, mul_ne_zero hw₀₁ hw₀₂⟩, fun w hw hmul ↦ ?_⟩
  have hw₁ : h₁ w ≠ 0 := left_ne_zero_of_mul hmul
  have hw₂ : h₂ w ≠ 0 := right_ne_zero_of_mul hmul
  dsimp only
  rw [heq₁ w (hBV₁ hw) hw₁, heq₂ w (hBV₂ hw) hw₂, div_add_div _ _ hw₁ hw₂]
  ring

/-- Product of two meromorphic functions on `U` is meromorphic on `U`. -/
theorem isMeromorphicOn_mul {f₁ f₂ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf₁ : IsMeromorphicOn f₁ U) (hf₂ : IsMeromorphicOn f₂ U) :
    IsMeromorphicOn (fun w ↦ f₁ w * f₂ w) U := by
  intro z hz
  obtain ⟨V₁, hV₁_o, hV₁_c, hz₁, hV₁U, g₁, h₁, hg₁, hh₁, hne₁, heq₁⟩ := hf₁ z hz
  obtain ⟨V₂, hV₂_o, hV₂_c, hz₂, _, g₂, h₂, hg₂, hh₂, hne₂, heq₂⟩ := hf₂ z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV₁_o.inter hV₂_o) z ⟨hz₁, hz₂⟩
  have hBV₁ : Metric.ball z r ⊆ V₁ := hball.trans inter_subset_left
  have hBV₂ : Metric.ball z r ⊆ V₂ := hball.trans inter_subset_right
  obtain ⟨w₀, hw₀B, hw₀₁, hw₀₂⟩ :=
    exists_both_ne_zero_on_ball hr hV₁_c hV₂_c hh₁ hh₂ hne₁ hne₂ hBV₁ hBV₂
  refine ⟨Metric.ball z r, Metric.isOpen_ball,
    (convex_ball z r).isConnected (Metric.nonempty_ball.mpr hr),
    Metric.mem_ball_self hr, hBV₁.trans hV₁U,
    fun w ↦ g₁ w * g₂ w, fun w ↦ h₁ w * h₂ w,
    (hg₁.mono hBV₁).mul (hg₂.mono hBV₂),
    (hh₁.mono hBV₁).mul (hh₂.mono hBV₂),
    ⟨w₀, hw₀B, mul_ne_zero hw₀₁ hw₀₂⟩, fun w hw hmul ↦ ?_⟩
  have hw₁ : h₁ w ≠ 0 := left_ne_zero_of_mul hmul
  have hw₂ : h₂ w ≠ 0 := right_ne_zero_of_mul hmul
  dsimp only
  rw [heq₁ w (hBV₁ hw) hw₁, heq₂ w (hBV₂ hw) hw₂, div_mul_div_comm]

/-- Finite sums of meromorphic functions on an open set `U` are meromorphic on `U`. -/
theorem isMeromorphicOn_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ × ℂ → ℂ}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hf : ∀ i ∈ S, IsMeromorphicOn (f i) U) :
    IsMeromorphicOn (fun w ↦ ∑ i ∈ S, f i w) U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using isMeromorphicOn_const 0 hU
  | insert a s has ih =>
    have hsum := isMeromorphicOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hsum.congr fun w _ ↦ (Finset.sum_insert has (f := fun i ↦ f i w)).symm

/-- Gluing analytic continuation on `U₀ = {1 < s₁.re ∧ 1 < s₂.re}` with meromorphic
continuations on `U₁ = {2 < s₁.re ∧ 0 < s₂.re}` and `U₂ = {0 < s₁.re ∧ 2 < s₂.re}` to obtain a
meromorphic function on `zetaMeroDomain` agreeing with `F₀` on `{1 < s₁.re ∧ 1 < s₂.re}`. -/
theorem exists_meromorphic_zetaMeroDomain_of_gluing
    (F₀ F₁ F₂ : ℂ × ℂ → ℂ)
    (h₀ : AnalyticOnNhd ℂ F₀ { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re })
    (h₁ : IsMeromorphicOn F₁ { p : ℂ × ℂ | 2 < p.1.re ∧ 0 < p.2.re })
    (h₂ : IsMeromorphicOn F₂ { p : ℂ × ℂ | 0 < p.1.re ∧ 2 < p.2.re })
    (heq₁ : ∀ p : ℂ × ℂ, 2 < p.1.re → 1 < p.2.re → F₁ p = F₀ p)
    (heq₂ : ∀ p : ℂ × ℂ, 1 < p.1.re → 2 < p.2.re → F₂ p = F₀ p) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = F₀ (s₁, s₂) := by
  classical
  let F : ℂ × ℂ → ℂ := fun p ↦
    if 1 < p.1.re ∧ 1 < p.2.re then F₀ p
    else if 2 < p.1.re ∧ 0 < p.2.re then F₁ p
    else F₂ p
  have hm₀ : IsMeromorphicOn F { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } :=
    (isMeromorphicOn_of_analyticOnNhd (isOpen_re_gt_quadrant 1 1) h₀).congr
      fun p hp ↦ (ite_eq_left (⟨hp.1, hp.2⟩ : 1 < p.1.re ∧ 1 < p.2.re)).symm
  have hm₁ : IsMeromorphicOn F { p : ℂ × ℂ | 2 < p.1.re ∧ 0 < p.2.re } :=
    h₁.congr fun p hp ↦ by
      dsimp only [F]
      split_ifs with h00 h10
      · exact heq₁ p hp.1 h00.2
      · rfl
      · exact absurd ⟨hp.1, hp.2⟩ h10
  have hm₂ : IsMeromorphicOn F { p : ℂ × ℂ | 0 < p.1.re ∧ 2 < p.2.re } :=
    h₂.congr fun p hp ↦ by
      dsimp only [F]
      split_ifs with h00 h10
      · exact heq₂ p h00.1 hp.2
      · exact absurd ⟨by linarith [h10.1], by linarith [hp.2]⟩ h00
      · rfl
  refine ⟨F, ?_, fun s₁ s₂ hs₁ hs₂ ↦ ite_eq_left ⟨hs₁, hs₂⟩⟩
  intro z hz
  rcases hz with hz₀ | hz₁ | hz₂
  · obtain ⟨V, hVo, hVc, hzV, hVU, g, h, hg, hh, hne, heq⟩ := hm₀ z hz₀
    exact ⟨V, hVo, hVc, hzV, hVU.trans (fun _ hw ↦ Or.inl hw), g, h, hg, hh, hne, heq⟩
  · obtain ⟨V, hVo, hVc, hzV, hVU, g, h, hg, hh, hne, heq⟩ := hm₁ z hz₁
    exact ⟨V, hVo, hVc, hzV, hVU.trans (fun _ hw ↦ Or.inr (Or.inl hw)), g, h, hg, hh, hne, heq⟩
  · obtain ⟨V, hVo, hVc, hzV, hVU, g, h, hg, hh, hne, heq⟩ := hm₂ z hz₂
    exact ⟨V, hVo, hVc, hzV, hVU.trans (fun _ hw ↦ Or.inr (Or.inr hw)), g, h, hg, hh, hne, heq⟩

/-! ### 2. Regularized Entire `L`-Function `regL` and Growth Bounds -/

/-- Entire regularization `(s - 1) * η.LFunction s` (using `LFunctionTrivChar₁ N s` when `η = 1`).
-/
noncomputable def regL {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  by classical exact
    if η = 1 then DirichletCharacter.LFunctionTrivChar₁ N s else (s - 1) * η.LFunction s

/-- Definitional unfolding of `regL`. -/
theorem regL_def {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N) (s : ℂ) :
    regL η s =
      by classical exact
        if η = 1 then DirichletCharacter.LFunctionTrivChar₁ N s else (s - 1) * η.LFunction s := by
  rw [regL]

/-- `regL η` is entire on `ℂ` for every Dirichlet character `η`. -/
theorem differentiable_regL {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N) :
    Differentiable ℂ (regL η) := by
  classical
  have hfun : regL η = fun s ↦
      if η = 1 then DirichletCharacter.LFunctionTrivChar₁ N s else (s - 1) * η.LFunction s := by
    ext s; rw [regL_def]
  rw [hfun]
  split_ifs with h
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  · exact (differentiable_id.sub (differentiable_const 1)).mul
      (DirichletCharacter.differentiable_LFunction h)

/-- Away from `s = 1`, `regL η s = (s - 1) * η.LFunction s`. -/
theorem regL_eq_sub_one_mul_of_ne_one {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ≠ 1) :
    regL η s = (s - 1) * η.LFunction s := by
  classical
  rw [regL_def]
  split_ifs with h
  · subst h
    exact Function.update_of_ne hs _ _
  · rfl

/-- For the modulus-1 character and `s ≠ 1`, `regL 1 s = (s - 1) * riemannZeta s`. -/
theorem regL_modOne_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    regL (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s := by
  rw [regL_eq_sub_one_mul_of_ne_one _ hs, DirichletCharacter.LFunction_modOne_eq]

private lemma ne_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
  intro rfl
  norm_num at hs

/-- Nonvanishing of `regL η s` on `1 < s.re`. -/
theorem regL_ne_zero_of_one_lt_re {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    regL η s ≠ 0 := by
  have hs1 : s ≠ 1 := ne_one_of_one_lt_re hs
  rw [regL_eq_sub_one_mul_of_ne_one η hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1)
    (η.LFunction_ne_zero_of_one_le_re (Or.inr hs1) hs.le)

private lemma finset_prod_norm_le_one {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ S, f i‖ ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, norm_mul]
    simpa only [one_mul] using mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) zero_le_one

private lemma norm_LFunctionTrivChar₁_one_le_one (N : ℕ) [NeZero N] :
    ‖DirichletCharacter.LFunctionTrivChar₁ N 1‖ ≤ 1 := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
  refine finset_prod_norm_le_one _ _ fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hcast : (1 : ℂ) - (p : ℂ)⁻¹ = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- Uniform compact polynomial-in-`N` bound for `regL η s` on any compact `K ⊆ {0 < s.re}`. -/
theorem exists_bound_regL_on_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hK_pos : K ⊆ { s : ℂ | 0 < s.re }) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ s ∈ K, ‖regL η s‖ ≤ C * (N : ℝ) * (1 + Real.log N) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_bound_sub_one_mul_LFunction_on_isCompact hK hK_pos
  refine ⟨max C₀ 1, by positivity, fun N _ η s hs ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hlog1 : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  rcases eq_or_ne s 1 with rfl | hs1
  · classical
    rw [regL_def]
    split_ifs with hη
    · calc ‖DirichletCharacter.LFunctionTrivChar₁ N 1‖ ≤ 1 :=
            norm_LFunctionTrivChar₁_one_le_one N
        _ ≤ 1 * (N : ℝ) * (1 + Real.log N) := by nlinarith
        _ ≤ max C₀ 1 * (N : ℝ) * (1 + Real.log N) := by
            gcongr
            exact le_max_right _ _
    · simp only [sub_self, zero_mul, norm_zero]
      positivity
  · rw [regL_eq_sub_one_mul_of_ne_one η hs1]
    calc ‖(s - 1) * η.LFunction s‖
        ≤ C₀ * (N : ℝ) * (1 + Real.log N) := hbound N η s hs
      _ ≤ max C₀ 1 * (N : ℝ) * (1 + Real.log N) := by
          gcongr
          exact le_max_left _ _

/-- Polynomial-plus-epsilon upper bound `(c m) * (1 + log (c m)) ≤ (1 + ε⁻¹) c^(1+ε) m^(1+ε)`.
-/
theorem nat_mul_one_add_log_le_rpow {c m : ℕ} (hc : 0 < c) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ((c * m : ℕ) : ℝ) * (1 + Real.log (c * m : ℕ)) ≤
      (1 + ε⁻¹) * (c : ℝ) ^ (1 + ε) * (m : ℝ) ^ (1 + ε) := by
  let x : ℝ := ((c * m : ℕ) : ℝ)
  have hx_pos : 0 < x := by
    dsimp [x]
    exact_mod_cast Nat.mul_pos hc hm
  have hx_one : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast Nat.mul_pos hc hm
  have hlog_pow : ε * Real.log x ≤ x ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hlog_le : Real.log x ≤ ε⁻¹ * x ^ ε := by
    rw [inv_mul_eq_div, le_div_iff₀' hε]
    exact hlog_pow
  have hone_le : 1 ≤ x ^ ε := Real.one_le_rpow hx_one hε.le
  calc x * (1 + Real.log x)
      ≤ x * ((1 + ε⁻¹) * x ^ ε) := by
        refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
        linarith
    _ = (1 + ε⁻¹) * (x ^ (1 : ℝ) * x ^ ε) := by rw [Real.rpow_one]; ring
    _ = (1 + ε⁻¹) * x ^ (1 + ε) := by rw [← Real.rpow_add hx_pos]
    _ = (1 + ε⁻¹) * (c : ℝ) ^ (1 + ε) * (m : ℝ) ^ (1 + ε) := by
        have hx_eq : x = (c : ℝ) * (m : ℝ) := by dsimp [x]; push_cast; rfl
        rw [hx_eq, Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg m)]
        ring

/-! ### 3. Fiber Series Continuation on `U₀` and `U₂` -/

/-- Index subtype `{ n' : ℕ // 0 < n' ∧ Squarefree n' ∧ Nat.Coprime n' (2 * A.natAbs * D) }`
for a fiber of `zetaCoprimeFilter A B D`. -/
abbrev FiberIdx (A : ℤ) (D : ℕ) :=
  { n' : ℕ // 0 < n' ∧ Squarefree n' ∧ Nat.Coprime n' (2 * A.natAbs * D) }

/-- Fiber Dirichlet series `∑' n' : FiberIdx A D, Z_{t n', A, B}(s₁) / (t n')^{s₂}`. -/
noncomputable def fiberSeries (A B : ℤ) (D t : ℕ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' n' : FiberIdx A D, dirichletZetaN (t * n'.1) A B s₁ / ((t * n'.1 : ℕ) : ℂ) ^ s₂

/-- Definitional unfolding of `fiberSeries`. -/
theorem fiberSeries_def (A B : ℤ) (D t : ℕ) (s₁ s₂ : ℂ) :
    fiberSeries A B D t s₁ s₂ =
      ∑' n' : FiberIdx A D, dirichletZetaN (t * n'.1) A B s₁ / ((t * n'.1 : ℕ) : ℂ) ^ s₂ := by
  rw [fiberSeries]

private lemma odd_of_coprime_two_mul_local {n k : ℕ} (h : Nat.Coprime n (2 * k)) : Odd n :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.prime_two.coprime_iff_not_dvd.mp
    (h.coprime_dvd_right (dvd_mul_right 2 k)).symm))

private lemma analyticOnNhd_double_dirichlet (Idx : Type) (mval nval c : Idx → ℕ)
    (hm_pos : ∀ q, 0 < mval q) (hn_pos : ∀ q, 0 < nval q)
    (hsum : ∀ {s₁ s₂ : ℂ}, 1 < s₁.re → 1 < s₂.re →
      Summable fun q : Idx ↦ ‖(c q : ℂ) / ((mval q : ℂ) ^ s₁ * (nval q : ℂ) ^ s₂)‖) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      ∑' q : Idx, (c q : ℂ) / ((mval q : ℂ) ^ p.1 * (nval q : ℂ) ^ p.2))
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } := by
  intro p₀ hp₀
  let σ₁ : ℝ := (1 + p₀.1.re) / 2
  let σ₂ : ℝ := (1 + p₀.2.re) / 2
  have hσ₁ : 1 < ((σ₁ : ℂ)).re := by rw [Complex.ofReal_re]; dsimp [σ₁]; linarith [hp₀.1]
  have hσ₂ : 1 < ((σ₂ : ℂ)).re := by rw [Complex.ofReal_re]; dsimp [σ₂]; linarith [hp₀.2]
  let V : Set (ℂ × ℂ) := { p : ℂ × ℂ | σ₁ < p.1.re ∧ σ₂ < p.2.re }
  have hV_open : IsOpen V := isOpen_re_gt_quadrant σ₁ σ₂
  have hp₀V : p₀ ∈ V := ⟨by dsimp [σ₁]; linarith [hp₀.1], by dsimp [σ₂]; linarith [hp₀.2]⟩
  let term : Idx → ℂ × ℂ → ℂ := fun q p ↦
    (c q : ℂ) / ((mval q : ℂ) ^ p.1 * (nval q : ℂ) ^ p.2)
  let u : Idx → ℝ := fun q ↦ ‖term q (σ₁, σ₂)‖
  have hu : Summable u := hsum hσ₁ hσ₂
  have hbound : ∀ (q : Idx) (p : ℂ × ℂ), p ∈ V → ‖term q p‖ ≤ u q := fun q p hp ↦ by
    have hm_p : (0 : ℝ) < (mval q : ℝ) := by exact_mod_cast hm_pos q
    have hn_p : (0 : ℝ) < (nval q : ℝ) := by exact_mod_cast hn_pos q
    have hm1 : (1 : ℝ) ≤ (mval q : ℝ) := by exact_mod_cast hm_pos q
    have hn1 : (1 : ℝ) ≤ (nval q : ℝ) := by exact_mod_cast hn_pos q
    dsimp only [term, u]
    rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (hm_pos q), Complex.norm_natCast_cpow_of_pos (hn_pos q),
      Complex.norm_natCast_cpow_of_pos (hm_pos q), Complex.norm_natCast_cpow_of_pos (hn_pos q),
      Complex.ofReal_re, Complex.ofReal_re,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
      ← Real.rpow_neg hm_p.le, ← Real.rpow_neg hn_p.le,
      ← Real.rpow_neg hm_p.le, ← Real.rpow_neg hn_p.le]
    have hp1 : (mval q : ℝ) ^ (-p.1.re) ≤ (mval q : ℝ) ^ (-σ₁) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hp.1])
    have hp2 : (nval q : ℝ) ^ (-p.2.re) ≤ (nval q : ℝ) ^ (-σ₂) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hp.2])
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hp1 hp2 (Real.rpow_nonneg hn_p.le _) (Real.rpow_nonneg hm_p.le _))
      (Nat.cast_nonneg _)
  have hdiff_term : ∀ q : Idx, Differentiable ℂ (term q) := fun q ↦ by
    have hm_ne : (mval q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos q).ne'
    have hn_ne : (nval q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos q).ne'
    have h1 : Differentiable ℂ (fun p : ℂ × ℂ ↦ (mval q : ℂ) ^ p.1) :=
      differentiable_fst.const_cpow (Or.inl hm_ne)
    have h2 : Differentiable ℂ (fun p : ℂ × ℂ ↦ (nval q : ℂ) ^ p.2) :=
      differentiable_snd.const_cpow (Or.inl hn_ne)
    have hinv : Differentiable ℂ
        (fun p : ℂ × ℂ ↦ ((mval q : ℂ) ^ p.1 * (nval q : ℂ) ^ p.2)⁻¹) :=
      (h1.fun_mul h2).inv fun _ ↦
        mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hm_ne))
          (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
    have hmul : Differentiable ℂ
        (fun p : ℂ × ℂ ↦ (c q : ℂ) * ((mval q : ℂ) ^ p.1 * (nval q : ℂ) ^ p.2)⁻¹) :=
      (differentiable_const (c q : ℂ)).fun_mul hinv
    have hfun : (fun p : ℂ × ℂ ↦ (c q : ℂ) * ((mval q : ℂ) ^ p.1 * (nval q : ℂ) ^ p.2)⁻¹) =
        term q := by
      ext p; exact (div_eq_mul_inv _ _).symm
    rwa [hfun] at hmul
  have hunif : TendstoUniformlyOn (fun (s : Finset Idx) (p : ℂ × ℂ) ↦ ∑ q ∈ s, term q p)
      (fun p : ℂ × ℂ ↦ ∑' q : Idx, term q p) atTop V :=
    tendstoUniformlyOn_tsum hu hbound
  have hdiff_fin : ∀ s : Finset Idx,
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑ q ∈ s, term q p) V := fun s ↦
    (Differentiable.fun_sum fun q _ ↦ hdiff_term q).differentiableOn
  exact ((hunif.differentiableOn (Eventually.of_forall hdiff_fin)
    hV_open).analyticOnNhd_of_finiteDimensional hV_open) p₀ hp₀V

private lemma summable_norm_sub_countQuadCongruence {N : Type} (val : N → ℕ)
    (hinj : Function.Injective val) (hpos : ∀ x, 0 < val x) (hodd : ∀ x, Odd (val x))
    (hsq : ∀ x, Squarefree (val x)) {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hAB : IsCoprime A B)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun q : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N ↦
      ‖(countQuadCongruence A B q.1.1 (val q.2) : ℂ) /
        ((q.1.1 : ℂ) ^ s₁ * (val q.2 : ℂ) ^ s₂)‖ := by
  let G : ℕ → ℕ → ℝ := fun m n ↦
    ‖(countQuadCongruence A B m n : ℂ) / ((m : ℂ) ^ s₁ * (n : ℂ) ^ s₂)‖
  let emb : ({ m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N) →
      { m : ℕ // 0 < m } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } :=
    fun q ↦ (⟨q.1.1, q.1.2.1⟩, ⟨val q.2, hpos q.2, hodd q.2, hsq q.2⟩)
  have hemb_inj : Function.Injective emb := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h ↦
    Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
      (hinj (congrArg (fun z ↦ z.2.1) h))
  have h1 : Summable (fun p : { m : ℕ // 0 < m } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } ↦
      G p.1.1 p.2.1) :=
    summable_norm_countQuadCongruence_div hA hAB hs₁ hs₂
  exact (h1.comp_injective hemb_inj).congr fun q ↦ congrArg₂ G rfl rfl

private lemma analyticOnNhd_double_countQuadCongruence {N : Type} (val : N → ℕ)
    (hinj : Function.Injective val) (hpos : ∀ x, 0 < val x) (hodd : ∀ x, Odd (val x))
    (hsq : ∀ x, Squarefree (val x)) {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      ∑' q : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N,
        (countQuadCongruence A B q.1.1 (val q.2) : ℂ) /
          ((q.1.1 : ℂ) ^ p.1 * (val q.2 : ℂ) ^ p.2))
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } :=
  analyticOnNhd_double_dirichlet ({ m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N)
    (fun q ↦ q.1.1) (fun q ↦ val q.2) (fun q ↦ countQuadCongruence A B q.1.1 (val q.2))
    (fun q ↦ q.1.2.1) (fun q ↦ hpos q.2) fun hs₁ hs₂ ↦
      summable_norm_sub_countQuadCongruence val hinj hpos hodd hsq hA hAB hs₁ hs₂

private lemma fiber_tsum_eq_dirichletZetaN_local (N : Type) {A B : ℤ} (val : N → ℕ)
    (hA : 0 < A) (hAB : IsCoprime A B) (s₁ s₂ : ℂ) (n : N) :
    (∑' p : (Prod.snd : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N → N) ⁻¹' {n},
        (countQuadCongruence A B p.1.1.1 (val p.1.2) : ℂ) /
          ((p.1.1.1 : ℂ) ^ s₁ * (val p.1.2 : ℂ) ^ s₂)) =
      dirichletZetaN (val n) A B s₁ / (val n : ℂ) ^ s₂ := by
  have hAB_nat : Nat.Coprime A.natAbs B.natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd] at hAB
    exact Nat.coprime_iff_gcd_eq_one.mpr hAB
  let e : (Prod.snd : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N → N) ⁻¹' {n} ≃
      { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } :=
    { toFun := fun p ↦ p.1.1, invFun := fun m ↦ ⟨(m, n), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hy⟩ ↦ by cases hy; rfl, right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]
  change (∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
      (countQuadCongruence A B m.1 (val n) : ℂ) / ((m.1 : ℂ) ^ s₁ * (val n : ℂ) ^ s₂)) = _
  rw [tsum_congr (fun _ ↦ show (countQuadCongruence A B _ (val n) : ℂ) /
      ((_ : ℂ) ^ s₁ * (val n : ℂ) ^ s₂) =
      ((countQuadCongruence A B _ (val n) : ℂ) / (_ : ℂ) ^ s₁) / (val n : ℂ) ^ s₂ by ring),
    tsum_div_const, ← dirichletZetaN_eq_tsum_countQuadCongruence hA hAB_nat]

private lemma tsum_prod_eq_tsum_dirichletZetaN_local (N : Type) {A B : ℤ} (val : N → ℕ)
    (hA : 0 < A) (hAB : IsCoprime A B) (s₁ s₂ : ℂ)
    (hsum : Summable fun p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N ↦
      (countQuadCongruence A B p.1.1 (val p.2) : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (val p.2 : ℂ) ^ s₂)) :
    (∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N, (countQuadCongruence A B p.1.1
        (val p.2) : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (val p.2 : ℂ) ^ s₂)) =
      ∑' n : N, dirichletZetaN (val n) A B s₁ / (val n : ℂ) ^ s₂ :=
  (hsum.hasSum.tsum_fiberwise Prod.snd).tsum_eq.symm.trans <|
    tsum_congr fun n ↦ fiber_tsum_eq_dirichletZetaN_local N val hA hAB s₁ s₂ n

/-- Joint complex analyticity of `fiberSeries A B D t` on `{1 < s₁.re ∧ 1 < s₂.re}`. -/
theorem analyticOnNhd_fiberSeries {A B : ℤ} {D t : ℕ} (hA : 0 < A) (hAB : IsCoprime A B)
    (ht : 0 < t) (ht_odd : Odd t) (ht_sq : Squarefree t)
    (ht_cop : ∀ n', Nat.Coprime n' (2 * A.natAbs * D) → Nat.Coprime t n') :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ fiberSeries A B D t p.1 p.2)
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } := by
  have hinj : Function.Injective (fun n' : FiberIdx A D ↦ t * n'.1) := fun x y h ↦
    Subtype.ext (Nat.eq_of_mul_eq_mul_left ht h)
  have hpos : ∀ n' : FiberIdx A D, 0 < t * n'.1 := fun n' ↦ Nat.mul_pos ht n'.2.1
  have hodd : ∀ n' : FiberIdx A D, Odd (t * n'.1) := fun n' ↦ ht_odd.mul <|
    odd_of_coprime_two_mul_local (k := A.natAbs * D) (by rw [← mul_assoc]; exact n'.2.2.2)
  have hsq : ∀ n' : FiberIdx A D, Squarefree (t * n'.1) := fun n' ↦
    Nat.squarefree_mul_iff.mpr ⟨ht_cop n'.1 n'.2.2.2, ht_sq, n'.2.2.1⟩
  have han := analyticOnNhd_double_countQuadCongruence
    (fun n' : FiberIdx A D ↦ t * n'.1) hinj hpos hodd hsq hA hAB
  have heq : ∀ p ∈ ({ p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } : Set (ℂ × ℂ)),
      (∑' q : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × FiberIdx A D,
        (countQuadCongruence A B q.1.1 (t * q.2.1) : ℂ) /
          ((q.1.1 : ℂ) ^ p.1 * ((t * q.2.1 : ℕ) : ℂ) ^ p.2)) =
      fiberSeries A B D t p.1 p.2 := fun p hp ↦ by
    let emb : ({ m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × FiberIdx A D) →
        { m : ℕ // 0 < m } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } :=
      fun q ↦ (⟨q.1.1, q.1.2.1⟩, ⟨t * q.2.1, hpos q.2, hodd q.2, hsq q.2⟩)
    have hemb_inj : Function.Injective emb := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h ↦
      Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
        (hinj (congrArg (fun z ↦ z.2.1) h))
    have hsum : Summable fun q : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × FiberIdx A D ↦
        (countQuadCongruence A B q.1.1 (t * q.2.1) : ℂ) /
          ((q.1.1 : ℂ) ^ p.1 * ((t * q.2.1 : ℕ) : ℂ) ^ p.2) :=
      (((summable_norm_countQuadCongruence_div hA hAB hp.1 hp.2).comp_injective hemb_inj).congr
        fun _ ↦ rfl).of_norm
    rw [tsum_prod_eq_tsum_dirichletZetaN_local (FiberIdx A D) (fun n' ↦ t * n'.1) hA hAB
      p.1 p.2 hsum, fiberSeries_def]
  exact fun p hp ↦ (han p hp).congr
    (eventually_of_mem ((isOpen_re_gt_quadrant 1 1).mem_nhds hp) heq)

private lemma dist_fst_le_of_mem_ball {p p₀ : ℂ × ℂ} {r : ℝ} (hp : p ∈ Metric.ball p₀ r) :
    dist p.1 p₀.1 ≤ r := by
  have hd : dist p p₀ < r := Metric.mem_ball.mp hp
  rw [Prod.dist_eq] at hd
  exact (le_max_left _ _).trans hd.le

private lemma dist_snd_le_of_mem_ball {p p₀ : ℂ × ℂ} {r : ℝ} (hp : p ∈ Metric.ball p₀ r) :
    dist p.2 p₀.2 ≤ r := by
  have hd : dist p p₀ < r := Metric.mem_ball.mp hp
  rw [Prod.dist_eq] at hd
  exact (le_max_right _ _).trans hd.le

private abbrev kronDisc (t n' : ℕ) (B : ℤ) : ℤ :=
  -4 * ((t * n' : ℕ) : ℤ) * B

private lemma kronDisc_ne_zero {t n' : ℕ} {B : ℤ} (ht : 0 < t) (hn' : 0 < n') (hB : B ≠ 0) :
    kronDisc t n' B ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr (Nat.mul_pos ht hn').ne')) hB

private lemma kronDisc_mod (t n' : ℕ) (B : ℤ) :
    kronDisc t n' B ≡ 0 [ZMOD 4] ∨ kronDisc t n' B ≡ 1 [ZMOD 4] :=
  Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨-(((t * n' : ℕ) : ℤ) * B), by dsimp [kronDisc]; ring⟩)

private lemma kronDisc_natAbs_eq (t n' : ℕ) (B : ℤ) :
    (kronDisc t n' B).natAbs = (4 * t * B.natAbs) * n' := by
  dsimp [kronDisc]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, show (4 : ℤ).natAbs = 4 from rfl,
    ← Int.natCast_mul, Int.natAbs_natCast]
  ring

private theorem neZero_kronDisc {t n' : ℕ} {B : ℤ} (ht : 0 < t) (hn' : 0 < n') (hB : B ≠ 0) :
    NeZero (kronDisc t n' B).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr (kronDisc_ne_zero ht hn' hB)⟩

private noncomputable def kronChar (t n' : ℕ) (B : ℤ) (ht : 0 < t) (hn' : 0 < n') (hB : B ≠ 0) :
    DirichletCharacter ℂ (kronDisc t n' B).natAbs :=
  TauCeti.kroneckerChar ℂ (kronDisc t n' B) (kronDisc_mod t n' B) (kronDisc_ne_zero ht hn' hB)

private noncomputable def fiberRegSeriesU2 (A B : ℤ) (D t : ℕ) (ht : 0 < t) (hB : B ≠ 0)
    (s₁ s₂ : ℂ) : ℂ :=
  ∑' n' : FiberIdx A D,
    corrCoeff (t * n'.1) A B s₁ *
      @regL (kronDisc t n'.1 B).natAbs (neZero_kronDisc ht n'.2.1 hB)
        (kronChar t n'.1 B ht n'.2.1 hB) s₁ /
      (n'.1 : ℂ) ^ s₂

private lemma continuousOn_finset_sum_real {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℝ)
    {K : Set ℂ} (hf : ∀ i ∈ S, ContinuousOn (f i) K) :
    ContinuousOn (fun s ↦ ∑ i ∈ S, f i s) K := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s has ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun x _ ↦ Finset.sum_insert has (f := fun i ↦ f i x)

private lemma analyticOnNhd_fiberRegSeriesU2 {A B : ℤ} (D t : ℕ) (hA : 0 < A)
    (ht : 0 < t) (hB : B ≠ 0) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ fiberRegSeriesU2 A B D t ht hB p.1 p.2)
      { p : ℂ × ℂ | 0 < p.1.re ∧ 2 < p.2.re } := by
  intro p₀ hp₀
  let ε : ℝ := (p₀.2.re - 2) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith [hp₀.2]
  let r : ℝ := min (p₀.1.re / 2) ε
  have hr : 0 < r := lt_min (by linarith [hp₀.1]) hε
  let K₁ : Set ℂ := Metric.closedBall p₀.1 r
  have hK₁_pos : K₁ ⊆ { s : ℂ | 0 < s.re } := fun s hs ↦ by
    have hd : ‖s - p₀.1‖ ≤ r := by rwa [← dist_eq_norm]
    have hre := (abs_le.mp (Complex.abs_re_le_norm (s - p₀.1))).1
    have hr1 : r ≤ p₀.1.re / 2 := min_le_left _ _
    simp only [Complex.sub_re] at hre
    change 0 < s.re
    linarith
  have hcont_corr : ContinuousOn
      (fun s : ℂ ↦ ∑ j ∈ Finset.range (8 * A.natAbs), ‖corrCoeff (t * j) A B s‖) K₁ :=
    continuousOn_finset_sum_real _ _ fun j _ ↦
      ((analyticOnNhd_corrCoeff (t * j) A B).continuousOn.mono hK₁_pos).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall p₀.1 r).exists_bound_of_continuousOn hcont_corr
  let M₁ : ℝ := max M₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hcorr_le : ∀ (n' : ℕ) {s : ℂ}, s ∈ K₁ → ‖corrCoeff (t * n') A B s‖ ≤ M₁ :=
    fun n' {s} hs ↦ by
      have h8A : 0 < 8 * A.natAbs := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hA.ne')
      let j₀ : ℕ := n' % (8 * A.natAbs)
      have hj₀ : j₀ ∈ Finset.range (8 * A.natAbs) :=
        Finset.mem_range.mpr (Nat.mod_lt n' h8A)
      have hcong : corrCoeff (t * n') A B s = corrCoeff (t * j₀) A B s :=
        corrCoeff_congr ((Nat.mod_modEq n' (8 * A.natAbs)).symm.mul_left t)
      rw [hcong]
      calc ‖corrCoeff (t * j₀) A B s‖
          ≤ ∑ j ∈ Finset.range (8 * A.natAbs), ‖corrCoeff (t * j) A B s‖ :=
            Finset.single_le_sum (f := fun j ↦ ‖corrCoeff (t * j) A B s‖)
              (fun _ _ ↦ norm_nonneg _) hj₀
        _ ≤ ‖∑ j ∈ Finset.range (8 * A.natAbs), ‖corrCoeff (t * j) A B s‖‖ :=
            Real.le_norm_self _
        _ ≤ M₀ := hM₀ s hs
        _ ≤ M₁ := le_max_left _ _
  obtain ⟨C_L, hC_L, hreg_le⟩ :=
    exists_bound_regL_on_isCompact (isCompact_closedBall p₀.1 r) hK₁_pos
  let c₀ : ℕ := 4 * t * B.natAbs
  have hc₀_pos : 0 < c₀ :=
    Nat.mul_pos (Nat.mul_pos (by decide) ht) (Int.natAbs_pos.mpr hB)
  let K_tot : ℝ := M₁ * C_L * ((1 + ε⁻¹) * (c₀ : ℝ) ^ (1 + ε))
  have hK_tot_nn : 0 ≤ K_tot := by dsimp [K_tot]; positivity
  let term : FiberIdx A D → ℂ × ℂ → ℂ := fun n' p ↦
    corrCoeff (t * n'.1) A B p.1 *
      @regL (kronDisc t n'.1 B).natAbs (neZero_kronDisc ht n'.2.1 hB)
        (kronChar t n'.1 B ht n'.2.1 hB) p.1 /
      (n'.1 : ℂ) ^ p.2
  let u : FiberIdx A D → ℝ := fun n' ↦ K_tot * (n'.1 : ℝ) ^ (-1 - 2 * ε)
  have hu : Summable u :=
    ((Real.summable_nat_rpow.mpr (by linarith : -1 - 2 * ε < -1)).comp_injective
      Subtype.val_injective).mul_left K_tot
  have hbound : ∀ (n' : FiberIdx A D) (p : ℂ × ℂ), p ∈ Metric.ball p₀ r → ‖term n' p‖ ≤ u n' :=
    fun n' p hp ↦ by
      have hp1_K : p.1 ∈ K₁ := Metric.mem_closedBall.mpr (dist_fst_le_of_mem_ball hp)
      have hp2_re : 2 + 3 * ε ≤ p.2.re := by
        have hd2 : ‖p.2 - p₀.2‖ ≤ ε := by
          rw [← dist_eq_norm]
          exact (dist_snd_le_of_mem_ball hp).trans (min_le_right _ _)
        have hre2 := (abs_le.mp (Complex.abs_re_le_norm (p.2 - p₀.2))).1
        simp only [Complex.sub_re] at hre2
        dsimp [ε] at hd2 ⊢
        linarith
      let _ : NeZero (kronDisc t n'.1 B).natAbs := neZero_kronDisc ht n'.2.1 hB
      have hreg1 : ‖regL (kronChar t n'.1 B ht n'.2.1 hB) p.1‖ ≤
          C_L * ((c₀ * n'.1 : ℕ) : ℝ) * (1 + Real.log (c₀ * n'.1 : ℕ)) :=
        (hreg_le (kronDisc t n'.1 B).natAbs (kronChar t n'.1 B ht n'.2.1 hB) p.1 hp1_K).trans_eq
          (by dsimp [c₀]; rw [kronDisc_natAbs_eq])
      have hlog1 := nat_mul_one_add_log_le_rpow hc₀_pos n'.2.1 hε
      have hreg2 : ‖regL (kronChar t n'.1 B ht n'.2.1 hB) p.1‖ ≤
          C_L * ((1 + ε⁻¹) * (c₀ : ℝ) ^ (1 + ε)) * (n'.1 : ℝ) ^ (1 + ε) := by
        calc ‖regL (kronChar t n'.1 B ht n'.2.1 hB) p.1‖
            ≤ C_L * ((c₀ * n'.1 : ℕ) : ℝ) * (1 + Real.log (c₀ * n'.1 : ℕ)) := hreg1
          _ = C_L * (((c₀ * n'.1 : ℕ) : ℝ) * (1 + Real.log (c₀ * n'.1 : ℕ))) := by ring
          _ ≤ C_L * ((1 + ε⁻¹) * (c₀ : ℝ) ^ (1 + ε) * (n'.1 : ℝ) ^ (1 + ε)) :=
              mul_le_mul_of_nonneg_left hlog1 hC_L
          _ = C_L * ((1 + ε⁻¹) * (c₀ : ℝ) ^ (1 + ε)) * (n'.1 : ℝ) ^ (1 + ε) := by ring
      have hn_pos : (0 : ℝ) < (n'.1 : ℝ) := by exact_mod_cast n'.2.1
      have hn_one : (1 : ℝ) ≤ (n'.1 : ℝ) := by exact_mod_cast n'.2.1
      have hpow_le : (n'.1 : ℝ) ^ (-p.2.re) ≤ (n'.1 : ℝ) ^ (-(2 + 3 * ε)) :=
        Real.rpow_le_rpow_of_exponent_le hn_one (by linarith)
      dsimp only [term, u]
      rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos n'.2.1, div_eq_mul_inv,
        ← Real.rpow_neg hn_pos.le]
      calc ‖corrCoeff (t * n'.1) A B p.1‖ *
            ‖regL (kronChar t n'.1 B ht n'.2.1 hB) p.1‖ * (n'.1 : ℝ) ^ (-p.2.re)
          ≤ (M₁ * (C_L * ((1 + ε⁻¹) * (c₀ : ℝ) ^ (1 + ε)) * (n'.1 : ℝ) ^ (1 + ε))) *
              (n'.1 : ℝ) ^ (-(2 + 3 * ε)) :=
            mul_le_mul (mul_le_mul (hcorr_le n'.1 hp1_K) hreg2 (norm_nonneg _) hM₁_nn)
              hpow_le (Real.rpow_nonneg hn_pos.le _) (by positivity)
        _ = K_tot * ((n'.1 : ℝ) ^ (1 + ε) * (n'.1 : ℝ) ^ (-(2 + 3 * ε))) := by
            dsimp [K_tot]; ring
        _ = K_tot * (n'.1 : ℝ) ^ (-1 - 2 * ε) := by
            rw [← Real.rpow_add hn_pos]
            ring_nf
  have hdiff_term : ∀ n' : FiberIdx A D, DifferentiableOn ℂ (term n') (Metric.ball p₀ r) :=
    fun n' ↦ by
      let _ : NeZero (kronDisc t n'.1 B).natAbs := neZero_kronDisc ht n'.2.1 hB
      have hc : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ corrCoeff (t * n'.1) A B p.1)
          (Metric.ball p₀ r) :=
        (analyticOnNhd_corrCoeff (t * n'.1) A B).differentiableOn.comp
          differentiable_fst.differentiableOn fun _ hp ↦
            hK₁_pos (Metric.mem_closedBall.mpr (dist_fst_le_of_mem_ball hp))
      have hrL : DifferentiableOn ℂ
          (fun p : ℂ × ℂ ↦ regL (kronChar t n'.1 B ht n'.2.1 hB) p.1) (Metric.ball p₀ r) :=
        ((differentiable_regL _).comp differentiable_fst).differentiableOn
      have hn_ne : (n'.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n'.2.1.ne'
      have hp2 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ((n'.1 : ℂ) ^ p.2)⁻¹) (Metric.ball p₀ r) :=
        ((differentiable_snd.const_cpow (Or.inl hn_ne)).inv fun _ ↦
          Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)).differentiableOn
      simpa only [term, div_eq_mul_inv] using (hc.fun_mul hrL).fun_mul hp2
  have hunif : TendstoUniformlyOn
      (fun (s : Finset (FiberIdx A D)) (p : ℂ × ℂ) ↦ ∑ n' ∈ s, term n' p)
      (fun p : ℂ × ℂ ↦ ∑' n' : FiberIdx A D, term n' p) atTop (Metric.ball p₀ r) :=
    tendstoUniformlyOn_tsum hu hbound
  have hdiff_fin : ∀ s : Finset (FiberIdx A D),
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑ n' ∈ s, term n' p) (Metric.ball p₀ r) := fun s ↦
    DifferentiableOn.fun_sum fun n' _ ↦ hdiff_term n'
  exact ((hunif.differentiableOn (Eventually.of_forall hdiff_fin)
    Metric.isOpen_ball).analyticOnNhd_of_finiteDimensional Metric.isOpen_ball) p₀
    (Metric.mem_ball_self hr)

/-- Meromorphic continuation of `fiberSeries A B D t` to `U₂ = {0 < s₁.re ∧ 2 < s₂.re}`. -/
noncomputable def fiberQuotU2 (A B : ℤ) (D t : ℕ) (ht : 0 < t) (hB : B ≠ 0)
    (p : ℂ × ℂ) : ℂ :=
  (regL (1 : DirichletCharacter ℂ 1) p.1 * (2 * p.1 - 1) * (t : ℂ) ^ (-p.2) *
    fiberRegSeriesU2 A B D t ht hB p.1 p.2) /
    ((p.1 - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * p.1))

/-- Meromorphy of `fiberQuotU2 A B D t ht hB` on `{0 < s₁.re ∧ 2 < s₂.re}`. -/
theorem isMeromorphicOn_fiberQuotU2 {A B : ℤ} (D t : ℕ) (hA : 0 < A)
    (ht : 0 < t) (hB : B ≠ 0) :
    IsMeromorphicOn (fiberQuotU2 A B D t ht hB) { p : ℂ × ℂ | 0 < p.1.re ∧ 2 < p.2.re } := by
  let U₂ : Set (ℂ × ℂ) := { p : ℂ × ℂ | 0 < p.1.re ∧ 2 < p.2.re }
  have hU₂_open : IsOpen U₂ := isOpen_re_gt_quadrant 0 2
  have hU₂_conn : IsConnected U₂ := isConnected_re_gt_quadrant 0 2
  have ht_ne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hg_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      regL (1 : DirichletCharacter ℂ 1) p.1 * (2 * p.1 - 1) * (t : ℂ) ^ (-p.2)) U₂ :=
    ((((differentiable_regL (1 : DirichletCharacter ℂ 1)).comp differentiable_fst).fun_mul
      (((differentiable_const 2).fun_mul differentiable_fst).sub (differentiable_const 1))).fun_mul
      (differentiable_snd.neg.const_cpow (Or.inl ht_ne))).differentiableOn
  have hg : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      regL (1 : DirichletCharacter ℂ 1) p.1 * (2 * p.1 - 1) * (t : ℂ) ^ (-p.2) *
        fiberRegSeriesU2 A B D t ht hB p.1 p.2) U₂ :=
    (hg_diff.analyticOnNhd_of_finiteDimensional hU₂_open).mul
      (analyticOnNhd_fiberRegSeriesU2 D t hA ht hB)
  have hh_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦
      (p.1 - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * p.1)) :=
    ((differentiable_fst.sub (differentiable_const 1)).pow 2).fun_mul
      ((differentiable_regL (1 : DirichletCharacter ℂ 1)).comp
        ((differentiable_const 2).fun_mul differentiable_fst))
  have hh : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      (p.1 - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * p.1)) U₂ :=
    hh_diff.differentiableOn.analyticOnNhd_of_finiteDimensional hU₂_open
  have hw_mem : ((2 : ℂ), (3 : ℂ)) ∈ U₂ := by simp [U₂]; norm_num
  have hw_ne : ((2 : ℂ) - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * (2 : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num))
      (regL_ne_zero_of_one_lt_re _ (by norm_num))
  exact isMeromorphicOn_of_quotient hU₂_open hU₂_conn hg hh ⟨(2, 3), hw_mem, hw_ne⟩

/-- Agreement of `fiberQuotU2` with `fiberSeries` on `1 < p.1.re`. -/
theorem fiberQuotU2_eq_fiberSeries {A B : ℤ} {D t : ℕ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (ht : 0 < t) (ht_odd : Odd t) (ht_sq : Squarefree t)
    (ht_cop : ∀ n', Nat.Coprime n' (2 * A.natAbs * D) → Nat.Coprime t n')
    (p : ℂ × ℂ) (hs₁ : 1 < p.1.re) :
    fiberQuotU2 A B D t ht hB p = fiberSeries A B D t p.1 p.2 := by
  have hs₁_ne : p.1 ≠ 1 := ne_one_of_one_lt_re hs₁
  have h2s₁_re : 1 < (2 * p.1).re := by simp; linarith
  have h2s₁_ne : 2 * p.1 ≠ 1 := ne_one_of_one_lt_re h2s₁_re
  have hζ₂_ne : riemannZeta (2 * p.1) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s₁_re
  have hsub1_ne : p.1 - 1 ≠ 0 := sub_ne_zero.mpr hs₁_ne
  have hsub2_ne : 2 * p.1 - 1 ≠ 0 := sub_ne_zero.mpr h2s₁_ne
  have hser : fiberSeries A B D t p.1 p.2 =
      (riemannZeta p.1 / riemannZeta (2 * p.1)) * (t : ℂ) ^ (-p.2) *
        ∑' n' : FiberIdx A D,
          corrCoeff (t * n'.1) A B p.1 *
            @DirichletCharacter.LFunction (kronDisc t n'.1 B).natAbs
              (neZero_kronDisc ht n'.2.1 hB) (kronChar t n'.1 B ht n'.2.1 hB) p.1 /
            (n'.1 : ℂ) ^ p.2 := by
    rw [fiberSeries_def]
    have hterm : ∀ n' : FiberIdx A D,
        dirichletZetaN (t * n'.1) A B p.1 / ((t * n'.1 : ℕ) : ℂ) ^ p.2 =
          ((riemannZeta p.1 / riemannZeta (2 * p.1)) * (t : ℂ) ^ (-p.2)) *
            (corrCoeff (t * n'.1) A B p.1 *
              @DirichletCharacter.LFunction (kronDisc t n'.1 B).natAbs
                (neZero_kronDisc ht n'.2.1 hB) (kronChar t n'.1 B ht n'.2.1 hB) p.1 /
              (n'.1 : ℂ) ^ p.2) := fun n' ↦ by
      have hn'_odd : Odd n'.1 := odd_of_coprime_two_mul_local
        (k := A.natAbs * D) (by rw [← mul_assoc]; exact n'.2.2.2)
      have hcpow : ((t * n'.1 : ℕ) : ℂ) ^ p.2 = (t : ℂ) ^ p.2 * (n'.1 : ℂ) ^ p.2 := by
        rw [Nat.cast_mul, ← Complex.ofReal_natCast t, ← Complex.ofReal_natCast n'.1]
        exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg n'.1) p.2
      rw [dirichletZetaN_eq_mul_LFunction hA hB hAB (Nat.mul_pos ht n'.2.1)
        (ht_odd.mul hn'_odd)
        (Nat.squarefree_mul_iff.mpr ⟨ht_cop n'.1 n'.2.2.2, ht_sq, n'.2.2.1⟩) hs₁
        (kronDisc_mod t n'.1 B) (kronDisc_ne_zero ht n'.2.1 hB), hcpow, Complex.cpow_neg]
      dsimp only [kronChar]
      ring
    rw [tsum_congr hterm, tsum_mul_left]
  have hreg_ser : fiberRegSeriesU2 A B D t ht hB p.1 p.2 =
      (p.1 - 1) * ∑' n' : FiberIdx A D,
        corrCoeff (t * n'.1) A B p.1 *
          @DirichletCharacter.LFunction (kronDisc t n'.1 B).natAbs
            (neZero_kronDisc ht n'.2.1 hB) (kronChar t n'.1 B ht n'.2.1 hB) p.1 /
          (n'.1 : ℂ) ^ p.2 := by
    rw [fiberRegSeriesU2, ← tsum_mul_left]
    refine tsum_congr fun n' ↦ ?_
    let _ : NeZero (kronDisc t n'.1 B).natAbs := neZero_kronDisc ht n'.2.1 hB
    rw [regL_eq_sub_one_mul_of_ne_one _ hs₁_ne]
    ring
  rw [fiberQuotU2, hreg_ser, hser, regL_modOne_eq_of_ne_one hs₁_ne,
    regL_modOne_eq_of_ne_one h2s₁_ne]
  have hden_ne : (p.1 - 1) ^ 2 * ((2 * p.1 - 1) * riemannZeta (2 * p.1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hsub1_ne) (mul_ne_zero hsub2_ne hζ₂_ne)
  rw [div_eq_iff hden_ne]
  have hcancel : ∀ S : ℂ,
      (riemannZeta p.1 / riemannZeta (2 * p.1) * (t : ℂ) ^ (-p.2) * S) *
        ((p.1 - 1) ^ 2 * ((2 * p.1 - 1) * riemannZeta (2 * p.1))) =
      (p.1 - 1) * riemannZeta p.1 * (2 * p.1 - 1) * (t : ℂ) ^ (-p.2) * ((p.1 - 1) * S) :=
    fun S ↦ by
      calc (riemannZeta p.1 / riemannZeta (2 * p.1) * (t : ℂ) ^ (-p.2) * S) *
              ((p.1 - 1) ^ 2 * ((2 * p.1 - 1) * riemannZeta (2 * p.1)))
          = (riemannZeta p.1 / riemannZeta (2 * p.1) * riemannZeta (2 * p.1)) *
              ((t : ℂ) ^ (-p.2) * S * (p.1 - 1) ^ 2 * (2 * p.1 - 1)) := by ring
        _ = riemannZeta p.1 * ((t : ℂ) ^ (-p.2) * S * (p.1 - 1) ^ 2 * (2 * p.1 - 1)) := by
              rw [div_mul_cancel₀ _ hζ₂_ne]
        _ = (p.1 - 1) * riemannZeta p.1 * (2 * p.1 - 1) * (t : ℂ) ^ (-p.2) *
              ((p.1 - 1) * S) := by ring
  exact (hcancel _).symm

end Papers.arxiv_2309_05861
