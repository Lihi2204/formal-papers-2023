module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2307_09599.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Analytical Helpers for Polar-to-Cartesian Limit Cycle Lifting

Provides trigonometric inversion on the unit circle, Gronwall uniqueness and two-zone
non-crossing monotonicity for piecewise-smooth scalar ODEs, bi-Lipschitz monotone inverse
construction, interval-integrability of piecewise-continuous periodic functions and the
discontinuous Liénard vector field, and uniform annulus Lipschitz bounds.

## Main declarations

* `Papers.«arxiv-2307.09599».exists_unit_cos_sin`:
  Surjectivity of $(\cos\theta, \sin\theta)$ onto the unit circle $x^2 + y^2 = 1$.
* `Papers.«arxiv-2307.09599».intervalIntegrable_lienardVectorField_snd`:
  Interval-integrability of the discontinuous second component of `lienardVectorField` along any
  continuous trajectory.
* `Papers.«arxiv-2307.09599».noncrossing_two_zone`:
  Uniqueness and strict order preservation for two-zone piecewise-Lipschitz scalar ODEs.
* `Papers.«arxiv-2307.09599».exists_annulus_bounds`:
  Uniform radial Lipschitz and angular monotonicity bounds for `thetaReparamRHS` and
  `polarAngularRHS` on any compact annulus $[r_{\min}, r_{\max}] \subset (0, \infty)$.
* `Papers.«arxiv-2307.09599».exists_biLipschitz_inverse`,
  `Papers.«arxiv-2307.09599».intervalIntegrable_periodic_piecewise_cont`:
  Bi-Lipschitz global inverse for strictly antitone functions and integrability of $2\pi$-periodic
  piecewise-continuous functions.

## Source correspondence

- `main.tex` (`arXiv:2307.09599`), Section 3 (`main.tex:188-302`):
  Regularity, angular monotonicity, and orbit correspondence estimates on compact annuli.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2307_09599

/-- Surjectivity of $(\cos\theta, \sin\theta)$ onto the unit circle $x^2 + y^2 = 1$ for
$\theta \in [0, 2\pi]$. -/
lemma exists_unit_cos_sin {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos θ = x ∧ Real.sin θ = y := by
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx_abs : |x| ≤ 1 := by
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  have hx_lo : -1 ≤ x := (abs_le.mp hx_abs).1
  have hx_hi : x ≤ 1 := (abs_le.mp hx_abs).2
  have hsqrt : Real.sqrt (1 - x ^ 2) = |y| := by
    have h1 : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨Real.arccos x, ?_, Real.cos_arccos hx_lo hx_hi, ?_⟩
    · exact ⟨Real.arccos_nonneg x, (Real.arccos_le_pi x).trans (by linarith [Real.pi_pos])⟩
    · rw [Real.sin_arccos, hsqrt, abs_of_nonneg hy]
  · refine ⟨2 * Real.pi - Real.arccos x, ?_, ?_, ?_⟩
    · exact ⟨by linarith [Real.arccos_le_pi x, Real.pi_pos], by linarith [Real.arccos_nonneg x]⟩
    · rw [Real.cos_two_pi_sub, Real.cos_arccos hx_lo hx_hi]
    · rw [Real.sin_two_pi_sub, Real.sin_arccos, hsqrt, abs_of_neg hy, neg_neg]

/-- Measurability of `Real.sign`. -/
lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun x : ℝ ↦ if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 := by
    funext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h]
    · simp
    · simp [Real.sign_of_pos h, h, not_lt.mpr h.le]
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Pointwise bound $|\mathrm{sgn}(x)| \le 1$. -/
lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Real.sign_of_neg h]
  · simp
  · simp [Real.sign_of_pos h]

/-- Interval integrability of the discontinuous second component of `lienardVectorField` along
any continuous planar curve $\gamma$. -/
lemma intervalIntegrable_lienardVectorField_snd {f g : ℝ[X]} {ε : ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ (lienardVectorField f g ε (γ s)).2) volume a b := by
  have hmeas : Measurable (fun s ↦ (lienardVectorField f g ε (γ s)).2) := by
    dsimp [lienardVectorField_apply]
    exact (continuous_fst.comp hγ).measurable.neg.sub (measurable_const.mul
      (((f.continuous.comp (continuous_fst.comp hγ)).measurable.mul
        (continuous_snd.comp hγ).measurable).add
        ((measurable_real_sign.comp (continuous_snd.comp hγ).measurable).mul
          (g.continuous.comp (continuous_fst.comp hγ)).measurable)))
  let hcont_dom : ℝ → ℝ := fun s ↦
    |(γ s).1| + |ε| * (|f.eval (γ s).1| * |(γ s).2| + |g.eval (γ s).1|)
  have hdom_cont : Continuous hcont_dom :=
    (continuous_fst.comp hγ).norm.add (continuous_const.mul
      (((f.continuous.comp (continuous_fst.comp hγ)).norm.mul (continuous_snd.comp hγ).norm).add
        (g.continuous.comp (continuous_fst.comp hγ)).norm))
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hdom_cont.continuousOn
  have hbd : ∀ s ∈ Set.uIcc a b, ‖(lienardVectorField f g ε (γ s)).2‖ ≤ M := by
    intro s hs
    rw [Real.norm_eq_abs, lienardVectorField_apply]
    have hsgn := abs_real_sign_le_one (γ s).2
    have h1 :
        |-(γ s).1 - ε * (f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1)| ≤
          hcont_dom s := by
      dsimp [hcont_dom]
      have hsub :
          |-(γ s).1 - ε * (f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1)| ≤
            |(γ s).1| + |ε| * |f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1| := by
        calc
          |-(γ s).1 - ε * (f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1)|
              = |-(γ s).1 + -(ε * (f.eval (γ s).1 * (γ s).2 +
                  Real.sign (γ s).2 * g.eval (γ s).1))| := by
                rw [sub_eq_add_neg]
            _ ≤ |-(γ s).1| + |-(ε * (f.eval (γ s).1 * (γ s).2 +
                  Real.sign (γ s).2 * g.eval (γ s).1))| :=
                abs_add_le _ _
            _ = |(γ s).1| + |ε| *
                  |f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1| := by
                rw [abs_neg, abs_neg, abs_mul]
      have hsum : |f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1| ≤
          |f.eval (γ s).1| * |(γ s).2| + |g.eval (γ s).1| := by
        calc |f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1|
            ≤ |f.eval (γ s).1 * (γ s).2| + |Real.sign (γ s).2 * g.eval (γ s).1| :=
              abs_add_le _ _
          _ = |f.eval (γ s).1| * |(γ s).2| + |Real.sign (γ s).2| * |g.eval (γ s).1| := by
              rw [abs_mul, abs_mul]
          _ ≤ |f.eval (γ s).1| * |(γ s).2| + 1 * |g.eval (γ s).1| := by gcongr
          _ = |f.eval (γ s).1| * |(γ s).2| + |g.eval (γ s).1| := by ring
      have hmul : |ε| * |f.eval (γ s).1 * (γ s).2 + Real.sign (γ s).2 * g.eval (γ s).1| ≤
          |ε| * (|f.eval (γ s).1| * |(γ s).2| + |g.eval (γ s).1|) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      linarith
    have h2 : ‖hcont_dom s‖ ≤ M := hM s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [hcont_dom]; positivity)] at h2
    exact h1.trans h2
  have h_le : ∀ x y : ℝ, x ≤ y → Set.Ioc x y ⊆ Set.uIcc a b →
      IntervalIntegrable (fun s ↦ (lienardVectorField f g ε (γ s)).2) volume x y := by
    intro x y hxy hsub
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hbd s (hsub hs))⟩
  rcases le_total a b with hab | hba
  · exact h_le a b hab (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self)
  · exact (h_le b a hba
      (by rw [Set.uIcc_comm, Set.uIcc_of_le hba]; exact Set.Ioc_subset_Icc_self)).symm

/-- Gronwall uniqueness on $[a, b]$ for two solutions satisfying a Lipschitz condition along
their trajectories. -/
lemma gronwall_unique_of_lip {a b K : ℝ} (hab : a ≤ b)
    {v : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁_c : ContinuousOn y₁ (Set.Icc a b)) (hy₂_c : ContinuousOn y₂ (Set.Icc a b))
    (hy_eq : y₁ a = y₂ a)
    (hy₁_d : ∀ x ∈ Set.Ioo a b, HasDerivAt y₁ (v x (y₁ x)) x)
    (hy₂_d : ∀ x ∈ Set.Ioo a b, HasDerivAt y₂ (v x (y₂ x)) x)
    (hlip : ∀ x ∈ Set.Ioo a b, |v x (y₁ x) - v x (y₂ x)| ≤ K * |y₁ x - y₂ x|) :
    ∀ x ∈ Set.Icc a b, y₁ x = y₂ x := by
  let w : ℝ → ℝ := fun x ↦ Real.exp (-2 * K * (x - a)) * (y₁ x - y₂ x) ^ 2
  have hw_c : ContinuousOn w (Set.Icc a b) :=
    ((Continuous.comp Real.continuous_exp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
      ((hy₁_c.sub hy₂_c).pow 2)
  have hw_d : ∀ x ∈ Set.Ioo a b, HasDerivAt w
      (Real.exp (-2 * K * (x - a)) * (-2 * K * (y₁ x - y₂ x) ^ 2 +
        2 * (y₁ x - y₂ x) * (v x (y₁ x) - v x (y₂ x)))) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * K * (t - a)) (-2 * K) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (-2 * K)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * K * (t - a)))
        (Real.exp (-2 * K * (x - a)) * (-2 * K)) x :=
      (Real.hasDerivAt_exp _).comp x hlin
    have hsq : HasDerivAt (fun t : ℝ ↦ (y₁ t - y₂ t) ^ 2)
        (2 * (y₁ x - y₂ x) * (v x (y₁ x) - v x (y₂ x))) x := by
      have hd := (hy₁_d x hx).sub (hy₂_d x hx)
      convert hd.pow 2 using 1
      simp only [Pi.sub_apply]
      ring
    convert hexp.mul hsq using 1
    ring
  have hw_nonpos : ∀ x ∈ Set.Ioo a b,
      Real.exp (-2 * K * (x - a)) * (-2 * K * (y₁ x - y₂ x) ^ 2 +
        2 * (y₁ x - y₂ x) * (v x (y₁ x) - v x (y₂ x))) ≤ 0 := by
    intro x hx
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
    have hb1 : (y₁ x - y₂ x) * (v x (y₁ x) - v x (y₂ x)) ≤
        |y₁ x - y₂ x| * |v x (y₁ x) - v x (y₂ x)| := by
      rw [← abs_mul]; exact le_abs_self _
    have hb2 : |y₁ x - y₂ x| * |v x (y₁ x) - v x (y₂ x)| ≤ K * (y₁ x - y₂ x) ^ 2 := by
      calc |y₁ x - y₂ x| * |v x (y₁ x) - v x (y₂ x)|
          ≤ |y₁ x - y₂ x| * (K * |y₁ x - y₂ x|) :=
            mul_le_mul_of_nonneg_left (hlip x hx) (abs_nonneg _)
        _ = K * |y₁ x - y₂ x| ^ 2 := by ring
        _ = K * (y₁ x - y₂ x) ^ 2 := by rw [sq_abs]
    linarith
  have hw_anti : AntitoneOn w (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hw_c
      (fun x hx ↦
        (hw_d x (interior_Icc (a := a) (b := b) ▸ hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc (a := a) (b := b)] at hx
        rw [(hw_d x hx).deriv]
        exact hw_nonpos x hx)
  intro x hx
  have hle0 : w x ≤ 0 := by
    have hwa : w a = 0 := by simp [w, hy_eq]
    exact (hw_anti ⟨le_rfl, hab⟩ hx hx.1).trans_eq hwa
  have hge0 : 0 ≤ w x := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hzero : w x = 0 := le_antisymm hle0 hge0
  rcases mul_eq_zero.mp hzero with hexp0 | hsq0
  · exact absurd hexp0 (Real.exp_ne_zero _)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Uniqueness and strict non-crossing monotonicity for continuous solutions of a two-zone
piecewise-Lipschitz scalar ODE on $[0, \tau] \cup [\tau, T]$. -/
lemma noncrossing_two_zone {τ T L : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {v₁ v₂ : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁_c : ContinuousOn y₁ (Set.Icc 0 T)) (hy₂_c : ContinuousOn y₂ (Set.Icc 0 T))
    (hy₁_d1 : ∀ θ ∈ Set.Ioo 0 τ, HasDerivAt y₁ (v₁ θ (y₁ θ)) θ)
    (hy₂_d1 : ∀ θ ∈ Set.Ioo 0 τ, HasDerivAt y₂ (v₁ θ (y₂ θ)) θ)
    (hy₁_d2 : ∀ θ ∈ Set.Ioo τ T, HasDerivAt y₁ (v₂ θ (y₁ θ)) θ)
    (hy₂_d2 : ∀ θ ∈ Set.Ioo τ T, HasDerivAt y₂ (v₂ θ (y₂ θ)) θ)
    (hlip1 : ∀ θ ∈ Set.Ioo 0 τ, ∀ r₁ r₂, |v₁ θ r₁ - v₁ θ r₂| ≤ L * |r₁ - r₂|)
    (hlip2 : ∀ θ ∈ Set.Ioo τ T, ∀ r₁ r₂, |v₂ θ r₁ - v₂ θ r₂| ≤ L * |r₁ - r₂|) :
    (y₁ 0 = y₂ 0 → ∀ θ ∈ Set.Icc 0 T, y₁ θ = y₂ θ) ∧
    (y₁ 0 < y₂ 0 → ∀ θ ∈ Set.Icc 0 T, y₁ θ < y₂ θ) := by
  have hunique : y₁ 0 = y₂ 0 → ∀ θ ∈ Set.Icc 0 T, y₁ θ = y₂ θ := by
    intro h0
    have h1 : ∀ θ ∈ Set.Icc 0 τ, y₁ θ = y₂ θ :=
      gronwall_unique_of_lip hτ.le (hy₁_c.mono (Set.Icc_subset_Icc_right hτT.le))
        (hy₂_c.mono (Set.Icc_subset_Icc_right hτT.le)) h0 hy₁_d1 hy₂_d1
        (fun θ hθ ↦ hlip1 θ hθ _ _)
    have hτ_eq : y₁ τ = y₂ τ := h1 τ ⟨hτ.le, le_rfl⟩
    have h2 : ∀ θ ∈ Set.Icc τ T, y₁ θ = y₂ θ :=
      gronwall_unique_of_lip hτT.le (hy₁_c.mono (Set.Icc_subset_Icc_left hτ.le))
        (hy₂_c.mono (Set.Icc_subset_Icc_left hτ.le)) hτ_eq hy₁_d2 hy₂_d2
        (fun θ hθ ↦ hlip2 θ hθ _ _)
    intro θ hθ
    rcases le_or_gt θ τ with hle | hgt
    · exact h1 θ ⟨hθ.1, hle⟩
    · exact h2 θ ⟨hgt.le, hθ.2⟩
  refine ⟨hunique, fun hlt θ hθ ↦ ?_⟩
  by_contra hle
  push Not at hle
  let S := {s ∈ Set.Icc (0 : ℝ) T | y₂ s ≤ y₁ s}
  have hS_ne : S.Nonempty := ⟨θ, hθ, hle⟩
  have hS_eq : S = Set.Icc (0 : ℝ) T ∩ (fun s ↦ y₁ s - y₂ s) ⁻¹' Set.Ici 0 := by
    ext s; simp [S, sub_nonneg]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (hy₁_c.sub hy₂_c).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  let θstar := sInf S
  have hθstar_mem : θstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hθstar_pos : 0 < θstar := by
    rcases eq_or_lt_of_le hθstar_mem.1.1 with h0 | hpos
    · have := hθstar_mem.2; rw [← h0] at this; linarith
    · exact hpos
  have h_lt_before : ∀ s ∈ Set.Ico 0 θstar, y₁ s < y₂ s := by
    intro s hs; by_contra hnot; push Not at hnot
    exact notMem_of_lt_csInf hs.2 hS_bdd ⟨⟨hs.1, hs.2.le.trans hθstar_mem.1.2⟩, hnot⟩
  have h_le_star : y₁ θstar ≤ y₂ θstar := by
    have hne : (nhdsWithin θstar (Set.Ico 0 θstar)).NeBot :=
      (right_nhdsWithin_Ioo_neBot hθstar_pos).mono (nhdsWithin_mono _ Set.Ioo_subset_Ico_self)
    have hsub : Set.Ico 0 θstar ⊆ Set.Icc 0 T :=
      (Set.Ico_subset_Ico_right hθstar_mem.1.2).trans Set.Ico_subset_Icc_self
    have ht1 : Tendsto y₁ (nhdsWithin θstar (Set.Ico 0 θstar)) (nhds (y₁ θstar)) :=
      (hy₁_c.continuousWithinAt hθstar_mem.1).mono hsub
    have ht2 : Tendsto y₂ (nhdsWithin θstar (Set.Ico 0 θstar)) (nhds (y₂ θstar)) :=
      (hy₂_c.continuousWithinAt hθstar_mem.1).mono hsub
    refine le_of_tendsto_of_tendsto ht1 ht2 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h_lt_before s hs).le
  have h_eq_star : y₁ θstar = y₂ θstar := le_antisymm h_le_star hθstar_mem.2
  let z₁ : ℝ → ℝ := fun u ↦ y₁ (θstar - u)
  let z₂ : ℝ → ℝ := fun u ↦ y₂ (θstar - u)
  have hz₁_c : ContinuousOn z₁ (Set.Icc 0 θstar) :=
    hy₁_c.comp (continuous_const.sub continuous_id).continuousOn
      (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1, hθstar_mem.1.2]⟩)
  have hz₂_c : ContinuousOn z₂ (Set.Icc 0 θstar) :=
    hy₂_c.comp (continuous_const.sub continuous_id).continuousOn
      (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1, hθstar_mem.1.2]⟩)
  have hz_0 : z₁ 0 = z₂ 0 := by simp [z₁, z₂, h_eq_star]
  have hz₁_d1 : ∀ u : ℝ, θstar - u ∈ Set.Ioo (0 : ℝ) τ →
      HasDerivAt z₁ (-v₁ (θstar - u) (z₁ u)) u := by
    intro u huτ
    have hd := (hy₁_d1 (θstar - u) huτ).comp u ((hasDerivAt_const u θstar).sub (hasDerivAt_id u))
    have hfn : (y₁ ∘ fun t : ℝ ↦ θstar - t) = z₁ := rfl
    rw [hfn, zero_sub, mul_neg_one] at hd
    exact hd
  have hz₂_d1 : ∀ u : ℝ, θstar - u ∈ Set.Ioo (0 : ℝ) τ →
      HasDerivAt z₂ (-v₁ (θstar - u) (z₂ u)) u := by
    intro u huτ
    have hd := (hy₂_d1 (θstar - u) huτ).comp u ((hasDerivAt_const u θstar).sub (hasDerivAt_id u))
    have hfn : (y₂ ∘ fun t : ℝ ↦ θstar - t) = z₂ := rfl
    rw [hfn, zero_sub, mul_neg_one] at hd
    exact hd
  have hz₁_d2 : ∀ u : ℝ, θstar - u ∈ Set.Ioo τ T →
      HasDerivAt z₁ (-v₂ (θstar - u) (z₁ u)) u := by
    intro u huτ
    have hd := (hy₁_d2 (θstar - u) huτ).comp u ((hasDerivAt_const u θstar).sub (hasDerivAt_id u))
    have hfn : (y₁ ∘ fun t : ℝ ↦ θstar - t) = z₁ := rfl
    rw [hfn, zero_sub, mul_neg_one] at hd
    exact hd
  have hz₂_d2 : ∀ u : ℝ, θstar - u ∈ Set.Ioo τ T →
      HasDerivAt z₂ (-v₂ (θstar - u) (z₂ u)) u := by
    intro u huτ
    have hd := (hy₂_d2 (θstar - u) huτ).comp u ((hasDerivAt_const u θstar).sub (hasDerivAt_id u))
    have hfn : (y₂ ∘ fun t : ℝ ↦ θstar - t) = z₂ := rfl
    rw [hfn, zero_sub, mul_neg_one] at hd
    exact hd
  have hz_end : z₁ θstar = z₂ θstar := by
    rcases le_or_gt θstar τ with hleτ | hgtτ
    · refine gronwall_unique_of_lip hθstar_pos.le hz₁_c hz₂_c hz_0
        (v := fun u r ↦ -v₁ (θstar - u) r)
        (fun u hu ↦ hz₁_d1 u ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        (fun u hu ↦ hz₂_d1 u ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        (fun u hu ↦ by
          rw [neg_sub_neg, abs_sub_comm]
          exact hlip1 (θstar - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ _)
        θstar ⟨hθstar_pos.le, le_rfl⟩
    · obtain ⟨u₀, hu₀_def⟩ : ∃ u₀ : ℝ, u₀ = θstar - τ := ⟨θstar - τ, rfl⟩
      have hu₀_pos : 0 < u₀ := by linarith
      have hu₀_lt : u₀ < θstar := by linarith
      have hz_u₀ : z₁ u₀ = z₂ u₀ :=
        gronwall_unique_of_lip hu₀_pos.le
          (hz₁_c.mono (Set.Icc_subset_Icc_right hu₀_lt.le))
          (hz₂_c.mono (Set.Icc_subset_Icc_right hu₀_lt.le)) hz_0
          (v := fun u r ↦ -v₂ (θstar - u) r)
          (fun u hu ↦ hz₁_d2 u ⟨by linarith [hu.2], by linarith [hu.1, hθstar_mem.1.2]⟩)
          (fun u hu ↦ hz₂_d2 u ⟨by linarith [hu.2], by linarith [hu.1, hθstar_mem.1.2]⟩)
          (fun u hu ↦ by
            rw [neg_sub_neg, abs_sub_comm]
            exact hlip2 (θstar - u) ⟨by linarith [hu.2], by linarith [hu.1, hθstar_mem.1.2]⟩ _ _)
          u₀ ⟨hu₀_pos.le, le_rfl⟩
      exact gronwall_unique_of_lip hu₀_lt.le
        (hz₁_c.mono (Set.Icc_subset_Icc_left hu₀_pos.le))
        (hz₂_c.mono (Set.Icc_subset_Icc_left hu₀_pos.le)) hz_u₀
        (v := fun u r ↦ -v₁ (θstar - u) r)
        (fun u hu ↦ hz₁_d1 u ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        (fun u hu ↦ hz₂_d1 u ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        (fun u hu ↦ by
          rw [neg_sub_neg, abs_sub_comm]
          exact hlip1 (θstar - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ _)
        θstar ⟨hu₀_lt.le, le_rfl⟩
  simp only [z₁, z₂, sub_self] at hz_end
  linarith

private lemma exists_poly_bound_abs (p : ℝ[X]) (R : ℝ) :
    ∃ M ≥ 0, ∀ x : ℝ, |x| ≤ R → |p.eval x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have h := hM₀ x (abs_le.mp hx)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

private lemma annulus_perturb_and_cart_bound {f g : ℝ[X]} {rmin rmax Mf Mg : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax) (hMf : 0 ≤ Mf)
    (hf_bd : ∀ x : ℝ, |x| ≤ rmax → |f.eval x| ≤ Mf)
    (hg_bd : ∀ x : ℝ, |x| ≤ rmax → |g.eval x| ≤ Mg) :
    (∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |polarPerturbation f g r θ| ≤ Mf * rmax + Mg) ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ rmax ^ 2 →
      |x * f.eval x * y + Real.sign y * x * g.eval x| ≤
        Real.sqrt (x ^ 2 + y ^ 2) * (Mf * rmax + Mg)) := by
  have hrmax_nn : 0 ≤ rmax := (hrmin.trans hrmax).le
  refine ⟨fun r θ hr ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hr_pos : 0 < r := hrmin.trans_le hr.1
    have hrc : |r * Real.cos θ| ≤ rmax := by
      rw [abs_mul, abs_of_pos hr_pos]
      calc r * |Real.cos θ| ≤ rmax * 1 :=
            mul_le_mul hr.2 (Real.abs_cos_le_one θ) (abs_nonneg _) hrmax_nn
        _ = rmax := mul_one rmax
    have hrs : |r * Real.sin θ| ≤ rmax := by
      rw [abs_mul, abs_of_pos hr_pos]
      calc r * |Real.sin θ| ≤ rmax * 1 :=
            mul_le_mul hr.2 (Real.abs_sin_le_one θ) (abs_nonneg _) hrmax_nn
        _ = rmax := mul_one rmax
    rw [polarPerturbation_apply]
    calc
      |f.eval (r * Real.cos θ) * (r * Real.sin θ) +
          Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)|
        ≤ |f.eval (r * Real.cos θ)| * |r * Real.sin θ| +
            |Real.sign (r * Real.sin θ)| * |g.eval (r * Real.cos θ)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ Mf * rmax + 1 * Mg := by
            gcongr
            · exact hf_bd _ hrc
            · exact abs_real_sign_le_one _
            · exact hg_bd _ hrc
      _ = Mf * rmax + Mg := by ring
  · let r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_le : r ≤ rmax := by
      have h1 : r ≤ Real.sqrt (rmax ^ 2) := Real.sqrt_le_sqrt hxy
      rwa [Real.sqrt_sq hrmax_nn] at h1
    have hx_le : |x| ≤ r := by
      have : |x| ≤ Real.sqrt (x ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      exact this.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg y]))
    have hy_le : |y| ≤ r := by
      have : |y| ≤ Real.sqrt (y ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      exact this.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))
    have hinner_nn : 0 ≤ |f.eval x| * |y| + |Real.sign y| * |g.eval x| :=
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    calc |x * f.eval x * y + Real.sign y * x * g.eval x|
        ≤ |x * f.eval x * y| + |Real.sign y * x * g.eval x| := abs_add_le _ _
      _ = |x| * (|f.eval x| * |y| + |Real.sign y| * |g.eval x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
      _ ≤ r * (Mf * rmax + 1 * Mg) :=
          mul_le_mul hx_le (add_le_add
            (mul_le_mul (hf_bd x (hx_le.trans hr_le)) (hy_le.trans hr_le) (abs_nonneg _) hMf)
            (mul_le_mul (abs_real_sign_le_one y) (hg_bd x (hx_le.trans hr_le))
              (abs_nonneg _) zero_le_one))
            hinner_nn hr_nn
      _ = r * (Mf * rmax + Mg) := by ring

private lemma annulus_angular_bounds {f g : ℝ[X]} {rmin rmax MA : ℝ}
    (hrmin : 0 < rmin) (hMA_nn : 0 ≤ MA)
    (hMA_bd : ∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |polarPerturbation f g r θ| ≤ MA) :
    ∀ ε r θ : ℝ, |ε| < rmin / (2 * (MA + 1)) → r ∈ Set.Icc rmin rmax →
      polarAngularRHS f g ε r θ ≤ -1 / 2 ∧
        1 / 2 ≤ -polarAngularRHS f g ε r θ ∧
        -polarAngularRHS f g ε r θ ≤ 1 + ((rmin / (2 * (MA + 1))) / rmin) * MA ∧
        r + ε * Real.cos θ * polarPerturbation f g r θ ≠ 0 := by
  intro ε r θ hε hr
  let ε₁ := rmin / (2 * (MA + 1))
  have hε₁ : 0 < ε₁ := div_pos hrmin (by linarith)
  have hr_pos : 0 < r := hrmin.trans_le hr.1
  have hA := hMA_bd r θ hr
  have hε_lt := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (MA + 1))).mp hε
  have hprod : |ε * Real.cos θ * polarPerturbation f g r θ| ≤ r / 2 := by
    rw [abs_mul, abs_mul]
    have h1 : |ε| * |Real.cos θ| * |polarPerturbation f g r θ| ≤ |ε| * 1 * MA :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
        hA (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    have h2 : |ε| * 1 * MA ≤ |ε| * (MA + 1) := by nlinarith [abs_nonneg ε]
    linarith [hr.1]
  have hdiv_abs : |(ε / r) * Real.cos θ * polarPerturbation f g r θ| ≤ (ε₁ / rmin) * MA := by
    have hrew : (ε / r) * Real.cos θ * polarPerturbation f g r θ =
        (ε * Real.cos θ * polarPerturbation f g r θ) / r := by ring
    rw [hrew, abs_div, abs_of_pos hr_pos, abs_mul, abs_mul]
    have hnum : |ε| * |Real.cos θ| * |polarPerturbation f g r θ| ≤ ε₁ * MA := by
      calc |ε| * |Real.cos θ| * |polarPerturbation f g r θ|
          ≤ ε₁ * 1 * MA := mul_le_mul (mul_le_mul hε.le (Real.abs_cos_le_one θ)
            (abs_nonneg _) hε₁.le) hA (abs_nonneg _) (mul_nonneg hε₁.le zero_le_one)
        _ = ε₁ * MA := by ring
    calc (|ε| * |Real.cos θ| * |polarPerturbation f g r θ|) / r
        ≤ (ε₁ * MA) / rmin := div_le_div₀ (mul_nonneg hε₁.le hMA_nn) hnum hrmin hr.1
      _ = (ε₁ / rmin) * MA := by ring
  have hdiv_half : |(ε / r) * Real.cos θ * polarPerturbation f g r θ| ≤ 1 / 2 := by
    have hrew : (ε / r) * Real.cos θ * polarPerturbation f g r θ =
        (ε * Real.cos θ * polarPerturbation f g r θ) / r := by ring
    rw [hrew, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    linarith
  have h1 := (abs_le.mp hdiv_half).1
  have h2 := (abs_le.mp hdiv_abs).2
  have hp1 := (abs_le.mp hprod).1
  rw [polarAngularRHS_apply]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma annulus_perturb_lip_in_r {f g : ℝ[X]} {rmin rmax Mf Mdf Mdg : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax)
    (hMf : 0 ≤ Mf) (hMdf : 0 ≤ Mdf) (hMdg : 0 ≤ Mdg)
    (hf_bd : ∀ x : ℝ, |x| ≤ rmax → |f.eval x| ≤ Mf)
    (hdf_bd : ∀ x : ℝ, |x| ≤ rmax → |f.derivative.eval x| ≤ Mdf)
    (hdg_bd : ∀ x : ℝ, |x| ≤ rmax → |g.derivative.eval x| ≤ Mdg)
    {θ r₁ r₂ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hr₁ : r₁ ∈ Set.Icc rmin rmax) (hr₂ : r₂ ∈ Set.Icc rmin rmax) :
    |polarPerturbation f g r₁ θ - polarPerturbation f g r₂ θ| ≤
      (Mdf * rmax + Mf + Mdg) * |r₁ - r₂| := by
  have hrmax_nn : 0 ≤ rmax := (hrmin.trans hrmax).le
  have hr₁_pos : 0 < r₁ := hrmin.trans_le hr₁.1
  have hr₂_pos : 0 < r₂ := hrmin.trans_le hr₂.1
  have hsgn_eq : Real.sign (r₁ * Real.sin θ) = Real.sign (r₂ * Real.sin θ) := by
    rcases lt_or_gt_of_ne hsin with hs | hs
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hr₁_pos hs),
        Real.sign_of_neg (mul_neg_of_pos_of_neg hr₂_pos hs)]
    · rw [Real.sign_of_pos (mul_pos hr₁_pos hs), Real.sign_of_pos (mul_pos hr₂_pos hs)]
  let sgn := Real.sign (r₁ * Real.sin θ)
  have hsgn_abs : |sgn| ≤ 1 := abs_real_sign_le_one _
  let A : ℝ → ℝ := fun r ↦
    f.eval (r * Real.cos θ) * (r * Real.sin θ) + sgn * g.eval (r * Real.cos θ)
  let dA : ℝ → ℝ := fun r ↦
    (f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ) +
      f.eval (r * Real.cos θ) * Real.sin θ + sgn * (g.derivative.eval (r * Real.cos θ) * Real.cos θ)
  have hle_bd : ∀ {x y : ℝ}, x ∈ Set.Icc rmin rmax → y ∈ Set.Icc rmin rmax →
      x ≤ y → |A y - A x| ≤ (Mdf * rmax + Mf + Mdg) * |y - x| := by
    intro x y hx hy hxy
    have hdA_cont : Continuous dA :=
      (((Continuous.comp f.derivative.continuous (continuous_id.mul continuous_const)).mul
          continuous_const).mul (continuous_id.mul continuous_const)).add
        ((Continuous.comp f.continuous (continuous_id.mul continuous_const)).mul continuous_const)
        |>.add (continuous_const.mul ((Continuous.comp g.derivative.continuous
          (continuous_id.mul continuous_const)).mul continuous_const))
    have hftc : A y - A x = ∫ r in x..y, dA r := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        ((((Continuous.comp f.continuous (continuous_id.mul continuous_const)).mul
          (continuous_id.mul continuous_const)).add
          (continuous_const.mul (Continuous.comp g.continuous
            (continuous_id.mul continuous_const)))).continuousOn)
        (fun r _ ↦ ?_) (hdA_cont.intervalIntegrable x y)).symm
      have hc : HasDerivAt (fun t : ℝ ↦ t * Real.cos θ) (1 * Real.cos θ) r :=
        (hasDerivAt_id r).mul_const _
      have hs : HasDerivAt (fun t : ℝ ↦ t * Real.sin θ) (1 * Real.sin θ) r :=
        (hasDerivAt_id r).mul_const _
      have hf1 := (f.hasDerivAt (r * Real.cos θ)).comp r hc
      have hg1 := (g.hasDerivAt (r * Real.cos θ)).comp r hc
      convert (hf1.mul hs).add (hg1.const_mul sgn) using 1
      · funext t; rfl
      · dsimp [dA]; ring
    rw [hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Mdf * rmax + Mf + Mdg) fun r hr ↦ ?_).trans_eq rfl
    rw [Real.norm_eq_abs]
    have hrmem : r ∈ Set.Icc rmin rmax :=
      Set.Icc_subset_Icc hx.1 hy.2 (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hxy ▸ hr))
    have hrp : 0 < r := hrmin.trans_le hrmem.1
    have hrc : |r * Real.cos θ| ≤ rmax := by
      rw [abs_mul, abs_of_pos hrp]
      calc r * |Real.cos θ| ≤ rmax * 1 :=
            mul_le_mul hrmem.2 (Real.abs_cos_le_one θ) (abs_nonneg _) hrmax_nn
        _ = rmax := mul_one rmax
    have hrs : |r * Real.sin θ| ≤ rmax := by
      rw [abs_mul, abs_of_pos hrp]
      calc r * |Real.sin θ| ≤ rmax * 1 :=
            mul_le_mul hrmem.2 (Real.abs_sin_le_one θ) (abs_nonneg _) hrmax_nn
        _ = rmax := mul_one rmax
    dsimp [dA]
    calc
      |(f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ) +
          f.eval (r * Real.cos θ) * Real.sin θ +
          sgn * (g.derivative.eval (r * Real.cos θ) * Real.cos θ)|
        ≤ |(f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ) +
            f.eval (r * Real.cos θ) * Real.sin θ| +
            |sgn * (g.derivative.eval (r * Real.cos θ) * Real.cos θ)| := abs_add_le _ _
      _ ≤ |f.derivative.eval (r * Real.cos θ)| * |Real.cos θ| * |r * Real.sin θ| +
            |f.eval (r * Real.cos θ)| * |Real.sin θ| +
            |sgn| * (|g.derivative.eval (r * Real.cos θ)| * |Real.cos θ|) := by
            have ha := abs_add_le
              ((f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ))
              (f.eval (r * Real.cos θ) * Real.sin θ)
            have ha1 : |(f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ)| =
                |f.derivative.eval (r * Real.cos θ)| * |Real.cos θ| * |r * Real.sin θ| := by
              rw [abs_mul, abs_mul]
            have ha2 : |f.eval (r * Real.cos θ) * Real.sin θ| =
                |f.eval (r * Real.cos θ)| * |Real.sin θ| := abs_mul _ _
            have ha3 : |sgn * (g.derivative.eval (r * Real.cos θ) * Real.cos θ)| =
                |sgn| * (|g.derivative.eval (r * Real.cos θ)| * |Real.cos θ|) := by
              rw [abs_mul, abs_mul]
            linarith
      _ ≤ Mdf * 1 * rmax + Mf * 1 + 1 * (Mdg * 1) := by
            gcongr
            · exact hdf_bd _ hrc
            · exact Real.abs_cos_le_one θ
            · exact hf_bd _ hrc
            · exact Real.abs_sin_le_one θ
            · exact hdg_bd _ hrc
            · exact Real.abs_cos_le_one θ
      _ = Mdf * rmax + Mf + Mdg := by ring
  have hA₁_eq : polarPerturbation f g r₁ θ = A r₁ := rfl
  have hA₂_eq : polarPerturbation f g r₂ θ = A r₂ := by
    simp [polarPerturbation_apply, A, sgn, hsgn_eq]
  rw [hA₁_eq, hA₂_eq]
  rcases le_total r₂ r₁ with hle | hle
  · exact hle_bd hr₂ hr₁ hle
  · rw [abs_sub_comm, abs_sub_comm r₁ r₂]
    exact hle_bd hr₁ hr₂ hle

private lemma annulus_thetaReparam_lip_in_r {f g : ℝ[X]} {rmin rmax MA MdA ε₁ ε θ r₁ r₂ : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax)
    (hMA_nn : 0 ≤ MA) (hMdA_nn : 0 ≤ MdA)
    (hε₁_def : ε₁ = rmin / (2 * (MA + 1))) (hε₁ : 0 < ε₁) (hε : |ε| < ε₁)
    (hr₁ : r₁ ∈ Set.Icc rmin rmax) (hr₂ : r₂ ∈ Set.Icc rmin rmax)
    (hA₁_bd : |polarPerturbation f g r₁ θ| ≤ MA)
    (hA₂_bd : |polarPerturbation f g r₂ θ| ≤ MA)
    (hA_lip : |polarPerturbation f g r₁ θ - polarPerturbation f g r₂ θ| ≤ MdA * |r₁ - r₂|) :
    |thetaReparamRHS f g ε r₁ θ - thetaReparamRHS f g ε r₂ θ| ≤
      ((ε₁ * rmax * MA * (1 + ε₁ * MdA) + ε₁ * (MA + rmax * MdA) * (rmax + ε₁ * MA)) /
        (rmin / 2) ^ 2) * |r₁ - r₂| := by
  have hrmax_nn : 0 ≤ rmax := (hrmin.trans hrmax).le
  have hr₁_pos : 0 < r₁ := hrmin.trans_le hr₁.1
  have hr₂_pos : 0 < r₂ := hrmin.trans_le hr₂.1
  obtain ⟨A₁, hA₁_def⟩ : ∃ A₁ : ℝ, A₁ = polarPerturbation f g r₁ θ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂_def⟩ : ∃ A₂ : ℝ, A₂ = polarPerturbation f g r₂ θ := ⟨_, rfl⟩
  rw [← hA₁_def] at hA₁_bd hA_lip
  rw [← hA₂_def] at hA₂_bd hA_lip
  obtain ⟨D₁, hD₁_def⟩ : ∃ D₁ : ℝ, D₁ = r₁ + ε * Real.cos θ * A₁ := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂_def⟩ : ∃ D₂ : ℝ, D₂ = r₂ + ε * Real.cos θ * A₂ := ⟨_, rfl⟩
  have hε_lt : |ε| * (2 * (MA + 1)) < rmin := by
    rw [hε₁_def] at hε
    exact (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (MA + 1))).mp hε
  have hD₁_ge : rmin / 2 ≤ D₁ := by
    have hp : |ε * Real.cos θ * A₁| ≤ rmin / 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |ε| * |Real.cos θ| * |A₁| ≤ |ε| * 1 * MA :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
          hA₁_bd (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      have h2 : |ε| * 1 * MA ≤ |ε| * (MA + 1) := by nlinarith [abs_nonneg ε]
      linarith
    linarith [hr₁.1, (abs_le.mp hp).1]
  have hD₂_ge : rmin / 2 ≤ D₂ := by
    have hp : |ε * Real.cos θ * A₂| ≤ rmin / 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |ε| * |Real.cos θ| * |A₂| ≤ |ε| * 1 * MA :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
          hA₂_bd (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      have h2 : |ε| * 1 * MA ≤ |ε| * (MA + 1) := by nlinarith [abs_nonneg ε]
      linarith
    linarith [hr₂.1, (abs_le.mp hp).1]
  have hD₁_ne : D₁ ≠ 0 := by linarith
  have hD₂_ne : D₂ ≠ 0 := by linarith
  have hang₁ : -1 - ε / r₁ * Real.cos θ * A₁ ≠ 0 := by
    intro h0; apply hD₁_ne
    have hm := congrArg (fun x : ℝ ↦ -r₁ * x) h0
    have hid : -r₁ * (-1 - ε / r₁ * Real.cos θ * A₁) = D₁ := by
      rw [hD₁_def]; field_simp [hr₁_pos.ne']; ring
    linarith
  have hang₂ : -1 - ε / r₂ * Real.cos θ * A₂ ≠ 0 := by
    intro h0; apply hD₂_ne
    have hm := congrArg (fun x : ℝ ↦ -r₂ * x) h0
    have hid : -r₂ * (-1 - ε / r₂ * Real.cos θ * A₂) = D₂ := by
      rw [hD₂_def]; field_simp [hr₂_pos.ne']; ring
    linarith
  have hrhs₁ : thetaReparamRHS f g ε r₁ θ = (ε * r₁ * Real.sin θ * A₁) / D₁ := by
    simp only [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply, ← hA₁_def]
    rw [div_eq_div_iff hang₁ hD₁_ne, hD₁_def]
    field_simp [hr₁_pos.ne']; ring
  have hrhs₂ : thetaReparamRHS f g ε r₂ θ = (ε * r₂ * Real.sin θ * A₂) / D₂ := by
    simp only [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply, ← hA₂_def]
    rw [div_eq_div_iff hang₂ hD₂_ne, hD₂_def]
    field_simp [hr₂_pos.ne']; ring
  have hdiff : (ε * r₁ * Real.sin θ * A₁) / D₁ - (ε * r₂ * Real.sin θ * A₂) / D₂ =
      (ε * r₁ * Real.sin θ * A₁ * (D₂ - D₁) +
        ε * Real.sin θ * ((r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)) * D₁) / (D₁ * D₂) := by
    rw [eq_div_iff (mul_ne_zero hD₁_ne hD₂_ne)]
    calc ((ε * r₁ * Real.sin θ * A₁) / D₁ - (ε * r₂ * Real.sin θ * A₂) / D₂) * (D₁ * D₂)
        = (ε * r₁ * Real.sin θ * A₁) * D₂ - (ε * r₂ * Real.sin θ * A₂) * D₁ := by
            rw [sub_mul]
            congr 1
            · field_simp [hD₁_ne]
            · field_simp [hD₂_ne]
      _ = ε * r₁ * Real.sin θ * A₁ * (D₂ - D₁) +
            ε * Real.sin θ * ((r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)) * D₁ := by ring
  rw [hrhs₁, hrhs₂, hdiff, abs_div]
  have hD₁_ub : |D₁| ≤ rmax + ε₁ * MA := by
    have h1 : |r₁| ≤ rmax := abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2⟩
    have h2 : |ε * Real.cos θ * A₁| ≤ ε₁ * MA := by
      rw [abs_mul, abs_mul]
      calc |ε| * |Real.cos θ| * |A₁| ≤ ε₁ * 1 * MA :=
            mul_le_mul (mul_le_mul hε.le (Real.abs_cos_le_one θ) (abs_nonneg _) hε₁.le)
              hA₁_bd (abs_nonneg _) (mul_nonneg hε₁.le zero_le_one)
        _ = ε₁ * MA := by ring
    calc |D₁| ≤ |r₁| + |ε * Real.cos θ * A₁| := by rw [hD₁_def]; exact abs_add_le _ _
      _ ≤ rmax + ε₁ * MA := add_le_add h1 h2
  have hD_diff : |D₂ - D₁| ≤ (1 + ε₁ * MdA) * |r₁ - r₂| := by
    have hrew : D₂ - D₁ = (r₂ - r₁) + ε * Real.cos θ * (A₂ - A₁) := by
      rw [hD₁_def, hD₂_def]; ring
    rw [hrew]
    have h1 : |ε * Real.cos θ * (A₂ - A₁)| ≤ ε₁ * (MdA * |r₁ - r₂|) := by
      rw [abs_mul, abs_mul, abs_sub_comm A₂]
      calc |ε| * |Real.cos θ| * |A₁ - A₂| ≤ ε₁ * 1 * (MdA * |r₁ - r₂|) :=
            mul_le_mul (mul_le_mul hε.le (Real.abs_cos_le_one θ) (abs_nonneg _) hε₁.le)
              hA_lip (abs_nonneg _) (mul_nonneg hε₁.le zero_le_one)
        _ = ε₁ * (MdA * |r₁ - r₂|) := by ring
    calc |(r₂ - r₁) + ε * Real.cos θ * (A₂ - A₁)|
        ≤ |r₂ - r₁| + |ε * Real.cos θ * (A₂ - A₁)| := abs_add_le _ _
      _ ≤ |r₁ - r₂| + ε₁ * (MdA * |r₁ - r₂|) := by rw [abs_sub_comm]; linarith
      _ = (1 + ε₁ * MdA) * |r₁ - r₂| := by ring
  have hnum : |ε * r₁ * Real.sin θ * A₁ * (D₂ - D₁) +
      ε * Real.sin θ * ((r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)) * D₁| ≤
      (ε₁ * rmax * MA * (1 + ε₁ * MdA) + ε₁ * (MA + rmax * MdA) * (rmax + ε₁ * MA)) *
        |r₁ - r₂| := by
    have ht1 : |ε * r₁ * Real.sin θ * A₁ * (D₂ - D₁)| ≤
        ε₁ * rmax * MA * ((1 + ε₁ * MdA) * |r₁ - r₂|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have hsc : |ε| * |r₁| * |Real.sin θ| * |A₁| ≤ ε₁ * rmax * MA := by
        calc |ε| * |r₁| * |Real.sin θ| * |A₁| ≤ ε₁ * rmax * 1 * MA :=
              mul_le_mul (mul_le_mul (mul_le_mul hε.le
                (abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2⟩) (abs_nonneg _) hε₁.le)
                (Real.abs_sin_le_one θ) (abs_nonneg _) (mul_nonneg hε₁.le hrmax_nn))
                hA₁_bd (abs_nonneg _) (mul_nonneg (mul_nonneg hε₁.le hrmax_nn) zero_le_one)
          _ = ε₁ * rmax * MA := by ring
      exact mul_le_mul hsc hD_diff (abs_nonneg _)
        (mul_nonneg (mul_nonneg hε₁.le hrmax_nn) hMA_nn)
    have ht2 : |ε * Real.sin θ * ((r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)) * D₁| ≤
        ε₁ * ((MA + rmax * MdA) * |r₁ - r₂|) * (rmax + ε₁ * MA) := by
      rw [abs_mul, abs_mul, abs_mul]
      have hs1 : |ε| * |Real.sin θ| ≤ ε₁ := by
        calc |ε| * |Real.sin θ| ≤ ε₁ * 1 :=
              mul_le_mul hε.le (Real.abs_sin_le_one θ) (abs_nonneg _) hε₁.le
          _ = ε₁ := mul_one ε₁
      have hs2 : |(r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)| ≤ (MA + rmax * MdA) * |r₁ - r₂| := by
        calc |(r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)|
            ≤ |r₁ - r₂| * |A₁| + |r₂| * |A₁ - A₂| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |r₁ - r₂| * MA + rmax * (MdA * |r₁ - r₂|) :=
              add_le_add (mul_le_mul_of_nonneg_left hA₁_bd (abs_nonneg _))
                (mul_le_mul (abs_le.mpr ⟨by linarith [hr₂.1], hr₂.2⟩) hA_lip (abs_nonneg _)
                  hrmax_nn)
          _ = (MA + rmax * MdA) * |r₁ - r₂| := by ring
      have hmid_nn : 0 ≤ ε₁ * ((MA + rmax * MdA) * |r₁ - r₂|) :=
        mul_nonneg hε₁.le (mul_nonneg (by nlinarith) (abs_nonneg _))
      exact mul_le_mul (mul_le_mul hs1 hs2 (abs_nonneg _) hε₁.le) hD₁_ub (abs_nonneg _) hmid_nn
    calc |ε * r₁ * Real.sin θ * A₁ * (D₂ - D₁) +
          ε * Real.sin θ * ((r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)) * D₁|
        ≤ |ε * r₁ * Real.sin θ * A₁ * (D₂ - D₁)| +
          |ε * Real.sin θ * ((r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)) * D₁| := abs_add_le _ _
      _ ≤ (ε₁ * rmax * MA * (1 + ε₁ * MdA) + ε₁ * (MA + rmax * MdA) * (rmax + ε₁ * MA)) *
            |r₁ - r₂| := by linarith
  have hden : (rmin / 2) ^ 2 ≤ |D₁ * D₂| := by
    rw [abs_mul, sq]
    exact mul_le_mul (hD₁_ge.trans (le_abs_self _)) (hD₂_ge.trans (le_abs_self _))
      (half_pos hrmin).le (abs_nonneg _)
  have hnum_nn : 0 ≤ (ε₁ * rmax * MA * (1 + ε₁ * MdA) +
      ε₁ * (MA + rmax * MdA) * (rmax + ε₁ * MA)) * |r₁ - r₂| :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε₁.le hrmax_nn) hMA_nn)
      (by nlinarith)) (mul_nonneg (mul_nonneg hε₁.le (by nlinarith)) (by nlinarith)))
      (abs_nonneg _)
  exact (div_le_div₀ hnum_nn hnum (sq_pos_of_pos (half_pos hrmin)) hden).trans_eq
    (div_mul_eq_mul_div _ _ _).symm

/-- Uniform radial perturbation, angular velocity, and radial Lipschitz bounds for the
discontinuous Liénard vector field on a compact annulus
$[r_{\min}, r_{\max}] \subset (0, \infty)$. -/
lemma exists_annulus_bounds (f g : ℝ[X]) {rmin rmax : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax) :
    ∃ ε₁ > 0, ∃ MA ≥ 0, ∃ L ≥ 0,
      (∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |polarPerturbation f g r θ| ≤ MA) ∧
      (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ rmax ^ 2 →
        |x * f.eval x * y + Real.sign y * x * g.eval x| ≤ Real.sqrt (x ^ 2 + y ^ 2) * MA) ∧
      (∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
        polarAngularRHS f g ε r θ ≤ -1 / 2 ∧
          1 / 2 ≤ -polarAngularRHS f g ε r θ ∧
          -polarAngularRHS f g ε r θ ≤ 1 + (ε₁ / rmin) * MA ∧
          r + ε * Real.cos θ * polarPerturbation f g r θ ≠ 0) ∧
      (∀ ε θ r₁ r₂ : ℝ, |ε| < ε₁ → Real.sin θ ≠ 0 →
        r₁ ∈ Set.Icc rmin rmax → r₂ ∈ Set.Icc rmin rmax →
        |thetaReparamRHS f g ε r₁ θ - thetaReparamRHS f g ε r₂ θ| ≤ L * |r₁ - r₂|) := by
  obtain ⟨Mf, hMf, hf_bd⟩ := exists_poly_bound_abs f rmax
  obtain ⟨Mg, hMg, hg_bd⟩ := exists_poly_bound_abs g rmax
  obtain ⟨Mdf, hMdf, hdf_bd⟩ := exists_poly_bound_abs f.derivative rmax
  obtain ⟨Mdg, hMdg, hdg_bd⟩ := exists_poly_bound_abs g.derivative rmax
  let MA := Mf * rmax + Mg
  let MdA := Mdf * rmax + Mf + Mdg
  let ε₁ := rmin / (2 * (MA + 1))
  have hrmax_nn : 0 ≤ rmax := (hrmin.trans hrmax).le
  have hMA_nn : 0 ≤ MA := by dsimp [MA]; exact add_nonneg (mul_nonneg hMf hrmax_nn) hMg
  have hMdA_nn : 0 ≤ MdA := by
    dsimp [MdA]; exact add_nonneg (add_nonneg (mul_nonneg hMdf hrmax_nn) hMf) hMdg
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; exact div_pos hrmin (by linarith)
  obtain ⟨hMA_bd, hcart_bd⟩ :=
    annulus_perturb_and_cart_bound hrmin hrmax hMf hf_bd hg_bd
  have hang_bd := annulus_angular_bounds hrmin hMA_nn hMA_bd
  let L := (ε₁ * rmax * MA * (1 + ε₁ * MdA) + ε₁ * (MA + rmax * MdA) * (rmax + ε₁ * MA)) /
    (rmin / 2) ^ 2
  have hL_nn : 0 ≤ L := by
    dsimp [L]
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε₁.le hrmax_nn) hMA_nn)
      (by nlinarith)) (mul_nonneg (mul_nonneg hε₁.le (by nlinarith)) (by nlinarith))) (sq_nonneg _)
  refine ⟨ε₁, hε₁, MA, hMA_nn, L, hL_nn, hMA_bd, hcart_bd, hang_bd, ?_⟩
  intro ε θ r₁ r₂ hε hsin hr₁ hr₂
  exact annulus_thetaReparam_lip_in_r hrmin hrmax hMA_nn hMdA_nn rfl hε₁ hε hr₁ hr₂
    (hMA_bd r₁ θ hr₁) (hMA_bd r₂ θ hr₂)
    (annulus_perturb_lip_in_r hrmin hrmax hMf hMdf hMdg hf_bd hdf_bd hdg_bd hsin hr₁ hr₂)

/-- Global bi-Lipschitz strictly antitone inverse of a continuous strictly decreasing bi-Lipschitz
map $\tau : \mathbb{R} \to \mathbb{R}$. -/
lemma exists_biLipschitz_inverse {τ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hcont : Continuous τ)
    (hlip : ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ →
      -c₂ * (θ₂ - θ₁) ≤ τ θ₂ - τ θ₁ ∧ τ θ₂ - τ θ₁ ≤ -c₁ * (θ₂ - θ₁)) :
    ∃ Θ : ℝ → ℝ, Continuous Θ ∧ StrictAnti Θ ∧ (∀ t : ℝ, τ (Θ t) = t) ∧ (∀ θ : ℝ, Θ (τ θ) = θ) ∧
      (∀ t₁ t₂ : ℝ, |Θ t₁ - Θ t₂| ≤ (1 / c₁) * |t₁ - t₂|) ∧
      (∀ t d : ℝ, d ≠ 0 → HasDerivAt τ d (Θ t) → HasDerivAt Θ d⁻¹ t) := by
  have hanti : StrictAnti τ := by
    intro θ₁ θ₂ hlt
    have h := (hlip θ₁ θ₂ hlt.le).2
    have hneg : -c₁ * (θ₂ - θ₁) < 0 := by nlinarith [sub_pos.mpr hlt]
    linarith
  have hsurj : Function.Surjective τ := by
    intro t
    let R := (|t - τ 0| + 1) / c₁
    have hR_pos : 0 < R := by positivity
    have hlo : τ R ≤ t := by
      have h := (hlip 0 R hR_pos.le).2
      have hcalc : -c₁ * (R - 0) = -(|t - τ 0| + 1) := by
        dsimp [R]; field_simp [hc₁.ne']; ring
      linarith [(abs_le.mp (le_rfl : |t - τ 0| ≤ |t - τ 0|)).1]
    have hhi : t ≤ τ (-R) := by
      have h := (hlip (-R) 0 (by linarith)).2
      have hcalc : -c₁ * (0 - -R) = -(|t - τ 0| + 1) := by
        dsimp [R]; field_simp [hc₁.ne']; ring
      linarith [(abs_le.mp (le_rfl : |t - τ 0| ≤ |t - τ 0|)).2]
    obtain ⟨θ, _, hθ⟩ :=
      intermediate_value_Icc' (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨θ, hθ⟩
  let e := Equiv.ofBijective τ ⟨hanti.injective, hsurj⟩
  let Θ : ℝ → ℝ := e.symm
  have hτΘ : ∀ t : ℝ, τ (Θ t) = t := e.apply_symm_apply
  have hΘτ : ∀ θ : ℝ, Θ (τ θ) = θ := e.symm_apply_apply
  have hΘ_anti : StrictAnti Θ := by
    intro t₁ t₂ hlt; by_contra hle; push Not at hle
    have h := hanti.antitone hle; rw [hτΘ, hτΘ] at h; linarith
  have hΘ_lip : ∀ t₁ t₂ : ℝ, |Θ t₁ - Θ t₂| ≤ (1 / c₁) * |t₁ - t₂| := by
    intro t₁ t₂
    rcases le_total (Θ t₁) (Θ t₂) with hle | hle
    · have h := (hlip (Θ t₁) (Θ t₂) hle).2
      rw [hτΘ, hτΘ] at h
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg (by nlinarith)]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₁]
      nlinarith
    · have h := (hlip (Θ t₂) (Θ t₁) hle).2
      rw [hτΘ, hτΘ] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (by nlinarith)]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₁]
      nlinarith
  have hΘ_cont : Continuous Θ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 / c₁)) fun t₁ t₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact hΘ_lip t₁ t₂).continuous
  refine ⟨Θ, hΘ_cont, hΘ_anti, hτΘ, hΘτ, hΘ_lip, fun t d hd hτd ↦ ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hτ_tend : Tendsto (slope τ (Θ t)) (𝓝[≠] (Θ t)) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hτd
  have hΘ_map : Tendsto Θ (𝓝[≠] t) (𝓝[≠] (Θ t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hΘ_cont.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t' ht' hEq
    exact ht' (e.symm.injective hEq)
  have hinv := (hτ_tend.comp hΘ_map).inv₀ hd
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t' ht'
  have hne : Θ t' - Θ t ≠ 0 := sub_ne_zero.mpr fun hEq ↦ ht' (e.symm.injective hEq)
  simp only [Function.comp_apply, slope_def_field, hτΘ]
  field_simp [hne, sub_ne_zero.mpr ht']

/-- Interval integrability of any bounded $2\pi$-periodic function continuous on $(0, \pi)$ and
$(\pi, 2\pi)$. -/
lemma intervalIntegrable_periodic_piecewise_cont {ψ : ℝ → ℝ}
    (hper : ∀ s : ℝ, ψ (s + 2 * Real.pi) = ψ s)
    (hcont1 : ContinuousOn ψ (Set.Ioo 0 Real.pi))
    (hcont2 : ContinuousOn ψ (Set.Ioo Real.pi (2 * Real.pi)))
    {M : ℝ} (hbd : ∀ s : ℝ, |ψ s| ≤ M) (a b : ℝ) :
    IntervalIntegrable ψ volume a b := by
  have hper_int : ∀ (k : ℤ) (s : ℝ), ψ (s + (k : ℝ) * (2 * Real.pi)) = ψ s := by
    intro k s
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
        push_cast at ih ⊢
        have hrew : s + ((i : ℝ) + 1) * (2 * Real.pi) =
            (s + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
        rw [hrew, hper, ih]
    | pred i ih =>
        push_cast at ih ⊢
        have hrew : s + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            s + (-(i : ℝ)) * (2 * Real.pi) := by ring
        rw [← hper, hrew, ih]
  have h_half : ∀ k : ℤ, IntervalIntegrable ψ volume
      ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) := by
    intro k
    have hle : (k : ℝ) * Real.pi ≤ ((k : ℝ) + 1) * Real.pi := by linarith [Real.pi_pos]
    let m : ℤ := k / 2
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · have hk_eq : k = 2 * m := by omega
      have hsub : ∀ s ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi),
          ψ s = ψ (s - (m : ℝ) * (2 * Real.pi)) := by
        intro s _
        have hrew : s = (s - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) := by ring
        nth_rw 1 [hrew]; exact hper_int m _
      have hcon : ContinuousOn ψ (Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
        have hcomp : ContinuousOn (fun s : ℝ ↦ ψ (s - (m : ℝ) * (2 * Real.pi)))
            (Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) :=
          hcont1.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by
            have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hk_eq
            exact ⟨by rw [hk_cast] at hs; linarith [hs.1], by rw [hk_cast] at hs; linarith [hs.2]⟩
        exact hcomp.congr fun s hs ↦ hsub s hs
      have hmeas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioc ((k : ℝ) * Real.pi)
          (((k : ℝ) + 1) * Real.pi))) := by
        have hioo : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo ((k : ℝ) * Real.pi)
            (((k : ℝ) + 1) * Real.pi))) := hcon.aestronglyMeasurable measurableSet_Ioo
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hioo
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact ⟨hmeas, HasFiniteIntegral.of_bounded (C := M)
        (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hbd s)⟩
    · have hk_eq : k = 2 * m + 1 := by omega
      have hsub : ∀ s ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi),
          ψ s = ψ (s - (m : ℝ) * (2 * Real.pi)) := by
        intro s _
        have hrew : s = (s - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) := by ring
        nth_rw 1 [hrew]; exact hper_int m _
      have hcon : ContinuousOn ψ (Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
        have hcomp : ContinuousOn (fun s : ℝ ↦ ψ (s - (m : ℝ) * (2 * Real.pi)))
            (Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) :=
          hcont2.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by
            have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hk_eq
            exact ⟨by rw [hk_cast] at hs; linarith [hs.1], by rw [hk_cast] at hs; linarith [hs.2]⟩
        exact hcomp.congr fun s hs ↦ hsub s hs
      have hmeas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioc ((k : ℝ) * Real.pi)
          (((k : ℝ) + 1) * Real.pi))) := by
        have hioo : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo ((k : ℝ) * Real.pi)
            (((k : ℝ) + 1) * Real.pi))) := hcon.aestronglyMeasurable measurableSet_Ioo
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hioo
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact ⟨hmeas, HasFiniteIntegral.of_bounded (C := M)
        (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hbd s)⟩
  have h_chain : ∀ (k : ℤ) (n : ℕ), IntervalIntegrable ψ volume
      ((k : ℝ) * Real.pi) (((k + (n : ℤ) : ℤ) : ℝ) * Real.pi) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep := h_half (k + (n : ℤ))
        have hrew : ((k + (n : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi =
            ((k + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [add_mul, one_mul, hrew] at hstep
        exact ih.trans hstep
  have h_all : ∀ x y : ℝ, x ≤ y → IntervalIntegrable ψ volume x y := by
    intro x y hxy
    let k : ℤ := ⌊x / Real.pi⌋
    let m : ℤ := ⌈y / Real.pi⌉
    have hkx : (k : ℝ) * Real.pi ≤ x := by
      have := Int.floor_le (x / Real.pi); rwa [le_div_iff₀ Real.pi_pos] at this
    have hym : y ≤ (m : ℝ) * Real.pi := by
      have := Int.le_ceil (y / Real.pi); rwa [div_le_iff₀ Real.pi_pos] at this
    have hkm : k ≤ m := by
      have : (k : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi := hkx.trans (hxy.trans hym)
      exact_mod_cast le_of_mul_le_mul_right this Real.pi_pos
    let n : ℕ := Int.toNat (m - k)
    have hmn_cast : ((k + (n : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
      have hmn : (k + (n : ℤ) : ℤ) = m := by dsimp [n]; omega
      exact_mod_cast hmn
    have hkm_le : (k : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi := hkx.trans (hxy.trans hym)
    have hint_km := h_chain k n
    rw [hmn_cast] at hint_km
    refine hint_km.mono_set ?_
    rw [Set.uIcc_of_le hxy, Set.uIcc_of_le hkm_le]
    exact Set.Icc_subset_Icc hkx hym
  rcases le_total a b with hab | hba
  · exact h_all a b hab
  · exact (h_all b a hba).symm

end Papers.arxiv_2307_09599
