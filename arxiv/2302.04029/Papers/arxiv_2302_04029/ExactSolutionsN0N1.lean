module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Geometrical optics of
   first-passage functionals of random acceleration", arXiv:2302.04029 (v1),
   https://arxiv.org/abs/2302.04029v1, DOI: https://doi.org/10.1103/PhysRevE.107.064122. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04029.ActionAndScaling
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Optimal Paths for $n = 0$, $n = 1$, and Nonzero Initial Velocity

This module formalizes the exact analytical solutions of the optimal-fluctuation problem for
first-passage functionals of the random acceleration process in the cases $n = 0$ (first-passage
time) and $n = 1$ (first-passage area), including uniqueness, global optimality, exact
large-deviation prefactors $\alpha_0 = 3/4$ and $\alpha_1 = 108/625$, dimensional rescalings,
the one-parameter family comparing the $\dddot{x}(T) = 0$ minimum against the $\dot{x}(T) = 0$
local maximum, and the nonzero initial velocity extensions.

## Main declarations

- `Papers.arxiv_2302_04029.propagator`, `Papers.arxiv_2302_04029.propagatorAction`,
  `Papers.arxiv_2302_04029.integral_propagator`: exact random-acceleration propagator, action
  minimization over final velocity, and marginal Gaussian integral.
- `Papers.arxiv_2302_04029.x0`, `Papers.arxiv_2302_04029.x0_unique`,
  `Papers.arxiv_2302_04029.x0_global_minimizer`, `Papers.arxiv_2302_04029.alphaFactor_x0`:
  dimensionless $n = 0$ optimal path, uniqueness, global optimality, and $\alpha_0 = 3/4$.
- `Papers.arxiv_2302_04029.T1`, `Papers.arxiv_2302_04029.x1`,
  `Papers.arxiv_2302_04029.x1_unique`, `Papers.arxiv_2302_04029.alphaFactor_x1`,
  `Papers.arxiv_2302_04029.x1Dim`: dimensionless and dimensional $n = 1$ optimal paths,
  uniqueness, and $\alpha_1 = 108/625$.
- `Papers.arxiv_2302_04029.x1Family`, `Papers.arxiv_2302_04029.T1Alt`,
  `Papers.arxiv_2302_04029.alphaFactor_x1Family`: one-parameter $n = 1$ family establishing
  that $T_* = 2^{3/4}$ ($\dddot{x}(T_*) = 0$) minimizes $\alpha_1(T)$ whereas
  $T_{\mathrm{alt}} = 72^{1/4}$ ($\dot{x}(T_{\mathrm{alt}}) = 0$) is a local maximum with
  $\alpha_1(T_{\mathrm{alt}}) = 192/625$.
- `Papers.arxiv_2302_04029.ballisticPath`, `Papers.arxiv_2302_04029.x0Vel`,
  `Papers.arxiv_2302_04029.x0Vel_global_minimizer`, `Papers.arxiv_2302_04029.action_x0Vel`:
  deterministic ballistic trajectory and nonzero initial velocity optimal path for $n = 0$.

## Source correspondence

Formalizes Section III.B (, Eqs. --),
Section III.C (, Eqs. --),
Footnote `\bibitem{minmax}` for $n = 1$, and Section IV (,
Eqs. --) of Baruch Meerson, *Geometrical optics of first-passage
functionals of random acceleration*, `arXiv:2302.04029v1`
(`M6.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2302_04029

open MeasureTheory Set

/-! ### Private Polynomial and Calculus Helpers -/

private lemma hasDerivAt_poly5 (a0 a1 a2 a3 a4 a5 t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5)
      (a1 + 2 * a2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3 + 5 * a5 * t ^ 4) t := by
  have h0 := hasDerivAt_const t a0
  have h1 : HasDerivAt (fun s : ℝ ↦ a1 * s) a1 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a1
  have h2 : HasDerivAt (fun s : ℝ ↦ a2 * s ^ 2) (2 * a2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul a2 using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ a3 * s ^ 3) (3 * a3 * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul a3 using 1
    ring
  have h4 : HasDerivAt (fun s : ℝ ↦ a4 * s ^ 4) (4 * a4 * t ^ 3) t := by
    convert (hasDerivAt_pow 4 t).const_mul a4 using 1
    ring
  have h5 : HasDerivAt (fun s : ℝ ↦ a5 * s ^ 5) (5 * a5 * t ^ 4) t := by
    convert (hasDerivAt_pow 5 t).const_mul a5 using 1
    ring
  convert ((((h0.add h1).add h2).add h3).add h4).add h5 using 1
  ring

private lemma deriv_poly4 (a0 a1 a2 a3 a4 t : ℝ) :
    deriv (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) t =
      a1 + 2 * a2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3 := by
  have h := hasDerivAt_poly5 a0 a1 a2 a3 a4 0 t
  simp only [zero_mul, mul_zero, add_zero] at h
  exact h.deriv

private lemma iteratedDeriv_two_poly4 (a0 a1 a2 a3 a4 t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) t =
      2 * a2 + 6 * a3 * t + 12 * a4 * t ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) =
      fun s ↦ a1 + (2 * a2) * s + (3 * a3) * s ^ 2 + (4 * a4) * s ^ 3 + 0 * s ^ 4 := by
    ext s; rw [deriv_poly4]; ring
  rw [h1, deriv_poly4]
  ring

private lemma iteratedDeriv_three_poly4 (a0 a1 a2 a3 a4 t : ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) t =
      6 * a3 + 24 * a4 * t := by
  rw [iteratedDeriv_succ]
  have h2 : iteratedDeriv 2 (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) =
      fun s ↦ (2 * a2) + (6 * a3) * s + (12 * a4) * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
    ext s; rw [iteratedDeriv_two_poly4]; ring
  rw [h2, deriv_poly4]
  ring

private lemma iteratedDeriv_four_poly4 (a0 a1 a2 a3 a4 t : ℝ) :
    iteratedDeriv 4 (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) t =
      24 * a4 := by
  rw [iteratedDeriv_succ]
  have h3 : iteratedDeriv 3 (fun s : ℝ ↦ a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) =
      fun s ↦ (6 * a3) + (24 * a4) * s + 0 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
    ext s; rw [iteratedDeriv_three_poly4]; ring
  rw [h3, deriv_poly4]
  ring

private lemma integral_poly4 (a0 a1 a2 a3 a4 T : ℝ) :
    ∫ t in (0 : ℝ)..T, (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) =
      a0 * T + a1 / 2 * T ^ 2 + a2 / 3 * T ^ 3 + a3 / 4 * T ^ 4 + a4 / 5 * T ^ 5 := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt
        (fun s : ℝ ↦ 0 + a0 * s + (a1 / 2) * s ^ 2 + (a2 / 3) * s ^ 3 +
          (a3 / 4) * s ^ 4 + (a4 / 5) * s ^ 5)
        (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) t := by
    intro t _
    convert hasDerivAt_poly5 0 a0 (a1 / 2) (a2 / 3) (a3 / 4) (a4 / 5) t using 1
    ring
  have hcont : Continuous
      (fun t : ℝ ↦ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 T)]
  ring

private lemma is_const_on_Icc_of_hasDerivAt_zero {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t = f 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht0
      (hf.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hsub : f t - f 0 = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
    linarith

private lemma hasDerivAt_iteratedDeriv_of_contDiff {n : WithTop ℕ∞} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hk : (k : WithTop ℕ∞) < n) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k hk t).hasDerivAt

private lemma cubic_of_iteratedDeriv_four_eq_zero {T : ℝ} {d : ℝ → ℝ}
    (hd : ContDiff ℝ 4 d) (h4 : ∀ t ∈ Ioo 0 T, iteratedDeriv 4 d t = 0) :
    ∀ t ∈ Icc 0 T,
      iteratedDeriv 3 d t = iteratedDeriv 3 d 0 ∧
      iteratedDeriv 2 d t = iteratedDeriv 2 d 0 + iteratedDeriv 3 d 0 * t ∧
      deriv d t = deriv d 0 + iteratedDeriv 2 d 0 * t + (iteratedDeriv 3 d 0 / 2) * t ^ 2 ∧
      d t = d 0 + deriv d 0 * t + (iteratedDeriv 2 d 0 / 2) * t ^ 2 +
        (iteratedDeriv 3 d 0 / 6) * t ^ 3 := by
  set c0 := d 0
  set c1 := deriv d 0
  set c2 := iteratedDeriv 2 d 0
  set c3 := iteratedDeriv 3 d 0
  have hcont3 : Continuous (iteratedDeriv 3 d) := hd.continuous_iteratedDeriv 3 (by norm_num)
  have hcont2 : Continuous (iteratedDeriv 2 d) := hd.continuous_iteratedDeriv 2 (by norm_num)
  have hcont1 : Continuous (deriv d) := by
    simpa only [iteratedDeriv_one] using hd.continuous_iteratedDeriv 1 (by norm_num)
  have h3eq : ∀ t ∈ Icc 0 T, iteratedDeriv 3 d t = c3 := by
    intro t ht
    refine is_const_on_Icc_of_hasDerivAt_zero hcont3.continuousOn (fun s hs ↦ ?_) ht
    have h := hasDerivAt_iteratedDeriv_of_contDiff hd (k := 3) (by norm_num) s
    rwa [h4 s hs] at h
  have h2eq : ∀ t ∈ Icc 0 T, iteratedDeriv 2 d t = c2 + c3 * t := by
    intro t ht
    have hconst := is_const_on_Icc_of_hasDerivAt_zero
      (f := fun s ↦ iteratedDeriv 2 d s - (0 + c3 * s + 0 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 +
        0 * s ^ 5))
      (hcont2.sub (by fun_prop)).continuousOn
      (fun s hs ↦ by
        have h1 := hasDerivAt_iteratedDeriv_of_contDiff hd (k := 2) (by norm_num) s
        have hsub := h1.sub (hasDerivAt_poly5 0 c3 0 0 0 0 s)
        convert hsub using 1
        rw [h3eq s (Ioo_subset_Icc_self hs)]
        ring) ht
    simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hconst
    linarith
  have h1eq : ∀ t ∈ Icc 0 T, deriv d t = c1 + c2 * t + (c3 / 2) * t ^ 2 := by
    intro t ht
    have hconst := is_const_on_Icc_of_hasDerivAt_zero
      (f := fun s ↦ deriv d s - (0 + c2 * s + (c3 / 2) * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 +
        0 * s ^ 5))
      (hcont1.sub (by fun_prop)).continuousOn
      (fun s hs ↦ by
        have h1 : HasDerivAt (deriv d) (iteratedDeriv 2 d s) s := by
          simpa only [iteratedDeriv_one] using
            hasDerivAt_iteratedDeriv_of_contDiff hd (k := 1) (by norm_num) s
        have hsub := h1.sub (hasDerivAt_poly5 0 c2 (c3 / 2) 0 0 0 s)
        convert hsub using 1
        rw [h2eq s (Ioo_subset_Icc_self hs)]
        ring) ht
    simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hconst
    linarith
  have h0eq : ∀ t ∈ Icc 0 T,
      d t = c0 + c1 * t + (c2 / 2) * t ^ 2 + (c3 / 6) * t ^ 3 := by
    intro t ht
    have hconst := is_const_on_Icc_of_hasDerivAt_zero
      (f := fun s ↦ d s - (0 + c1 * s + (c2 / 2) * s ^ 2 + (c3 / 6) * s ^ 3 + 0 * s ^ 4 +
        0 * s ^ 5))
      (hd.continuous.sub (by fun_prop)).continuousOn
      (fun s hs ↦ by
        have h1 : HasDerivAt d (deriv d s) s :=
          (hd.differentiable (by norm_num) s).hasDerivAt
        have hsub := h1.sub (hasDerivAt_poly5 0 c1 (c2 / 2) (c3 / 6) 0 0 s)
        convert hsub using 1
        rw [h1eq s (Ioo_subset_Icc_self hs)]
        ring) ht
    simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hconst
    linarith
  intro t ht
  exact ⟨h3eq t ht, h2eq t ht, h1eq t ht, h0eq t ht⟩

private lemma zero_on_Icc_of_iteratedDeriv_two_eq_zero {T : ℝ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (h0 : h 0 = 0) (h0' : deriv h 0 = 0)
    (h2 : ∀ t ∈ Icc 0 T, iteratedDeriv 2 h t = 0) :
    ∀ t ∈ Icc 0 T, h t = 0 := by
  have hcont1 : Continuous (deriv h) := by
    simpa only [iteratedDeriv_one] using hh.continuous_iteratedDeriv 1 (by norm_num)
  have h1eq : ∀ t ∈ Icc 0 T, deriv h t = 0 := by
    intro t ht
    have hconst := is_const_on_Icc_of_hasDerivAt_zero hcont1.continuousOn (fun s hs ↦ by
      have hd : HasDerivAt (deriv h) (iteratedDeriv 2 h s) s := by
        simpa only [iteratedDeriv_one] using
          hasDerivAt_iteratedDeriv_of_contDiff hh (k := 1) (by norm_num) s
      rwa [h2 s (Ioo_subset_Icc_self hs)] at hd) ht
    rw [hconst, h0']
  intro t ht
  have hconst := is_const_on_Icc_of_hasDerivAt_zero hh.continuous.continuousOn (fun s hs ↦ by
    have hd : HasDerivAt h (deriv h s) s :=
      (hh.differentiable (by norm_num) s).hasDerivAt
    rwa [h1eq s (Ioo_subset_Icc_self hs)] at hd) ht
  rw [hconst, h0]

private lemma integral_accel_sq_minimizer_of_cubic {T : ℝ} (hT : 0 < T) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 4 x) (hy : ContDiff ℝ 2 y)
    (hx4 : ∀ t ∈ Icc 0 T, iteratedDeriv 4 x t = 0)
    (hx2T : iteratedDeriv 2 x T = 0)
    (hy0 : y 0 = x 0) (hy0' : deriv y 0 = deriv x 0) (hyT : y T = x T) :
    (∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 y t) ^ 2) ∧
    (∫ t in (0 : ℝ)..T, (iteratedDeriv 2 y t) ^ 2 =
      ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 ↔ ∀ t ∈ Icc 0 T, y t = x t) := by
  set h : ℝ → ℝ := fun t ↦ y t - x t
  have hh : ContDiff ℝ 2 h := hy.sub (hx.of_le (by norm_num))
  have hh0 : h 0 = 0 := sub_eq_zero.mpr hy0
  have hhT : h T = 0 := sub_eq_zero.mpr hyT
  have hh0' : deriv h 0 = 0 := by
    have hsub : deriv h 0 = deriv y 0 - deriv x 0 :=
      deriv_sub ((hy.differentiable (by norm_num)) 0) ((hx.differentiable (by norm_num)) 0)
    rw [hsub, hy0', sub_self]
  have hcont_x2 : Continuous (iteratedDeriv 2 x) := hx.continuous_iteratedDeriv 2 (by norm_num)
  have hcont_h2 : Continuous (iteratedDeriv 2 h) := hh.continuous_iteratedDeriv 2 (by norm_num)
  have hcross : ∫ t in (0 : ℝ)..T, iteratedDeriv 2 x t * iteratedDeriv 2 h t = 0 := by
    set F : ℝ → ℝ := fun t ↦ iteratedDeriv 2 x t * deriv h t - iteratedDeriv 3 x t * h t
    have hF : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt F (iteratedDeriv 2 x t * iteratedDeriv 2 h t) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hT)] at ht
      have hx2d := hasDerivAt_iteratedDeriv_of_contDiff hx (k := 2) (by norm_num) t
      have hx3d := hasDerivAt_iteratedDeriv_of_contDiff hx (k := 3) (by norm_num) t
      have hh0d : HasDerivAt h (deriv h t) t :=
        (hh.differentiable (by norm_num) t).hasDerivAt
      have hh1d : HasDerivAt (deriv h) (iteratedDeriv 2 h t) t := by
        simpa only [iteratedDeriv_one] using
          hasDerivAt_iteratedDeriv_of_contDiff hh (k := 1) (by norm_num) t
      convert (hx2d.mul hh1d).sub (hx3d.mul hh0d) using 1
      rw [hx4 t ht]
      ring
    have hint : IntervalIntegrable
        (fun t ↦ iteratedDeriv 2 x t * iteratedDeriv 2 h t) volume 0 T :=
      (hcont_x2.mul hcont_h2).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, hx2T, hhT, hh0', hh0, mul_zero, zero_mul, sub_self]
  have hy2 : ∀ t, iteratedDeriv 2 y t = iteratedDeriv 2 x t + iteratedDeriv 2 h t := by
    intro t
    have hsub : iteratedDeriv 2 (y - x) t = iteratedDeriv 2 y t - iteratedDeriv 2 x t :=
      iteratedDeriv_sub hy.contDiffAt (hx.of_le (by norm_num)).contDiffAt
    change iteratedDeriv 2 h t = iteratedDeriv 2 y t - iteratedDeriv 2 x t at hsub
    linarith
  have hdecomp : ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 y t) ^ 2 =
      (∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2) +
        ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 h t) ^ 2 := by
    have hsq : ∀ t, (iteratedDeriv 2 y t) ^ 2 =
        (iteratedDeriv 2 x t) ^ 2 + 2 * (iteratedDeriv 2 x t * iteratedDeriv 2 h t) +
          (iteratedDeriv 2 h t) ^ 2 := fun t ↦ by rw [hy2 t]; ring
    simp_rw [hsq]
    have hint1 : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 x t) ^ 2) volume 0 T :=
      (hcont_x2.pow 2).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable
        (fun t ↦ 2 * (iteratedDeriv 2 x t * iteratedDeriv 2 h t)) volume 0 T :=
      (continuous_const.mul (hcont_x2.mul hcont_h2)).intervalIntegrable 0 T
    have hint3 : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 h t) ^ 2) volume 0 T :=
      (hcont_h2.pow 2).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, hcross, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 h t) ^ 2 :=
    intervalIntegral.integral_nonneg (le_of_lt hT) (fun t _ ↦ sq_nonneg _)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hzero : ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 h t) ^ 2 = 0 := by linarith
    have h2zero : ∀ t ∈ Icc 0 T, iteratedDeriv 2 h t = 0 := by
      intro t ht
      by_contra hne
      have hpos : 0 < (iteratedDeriv 2 h t) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (by
        exact pow_ne_zero 2 hne))
      have hlt : 0 < ∫ s in (0 : ℝ)..T, (iteratedDeriv 2 h s) ^ 2 :=
        intervalIntegral.integral_pos hT (hcont_h2.pow 2).continuousOn
          (fun s _ ↦ sq_nonneg _) ⟨t, ht, hpos⟩
      linarith
    intro t ht
    exact sub_eq_zero.mp (zero_on_Icc_of_iteratedDeriv_two_eq_zero hh hh0 hh0' h2zero t ht)
  · have h2eq : Set.EqOn (iteratedDeriv 2 h) (fun _ ↦ (0 : ℝ)) (Ioo 0 T) := by
      intro t ht
      have hloc : h =ᶠ[nhds t] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact sub_eq_zero.mpr (heq s (Ioo_subset_Icc_self hs))
      rw [hloc.iteratedDeriv_eq 2, iteratedDeriv_const]
      simp
    have h2cl : Set.EqOn (iteratedDeriv 2 h) (fun _ ↦ (0 : ℝ)) (Icc 0 T) := by
      rw [← closure_Ioo (ne_of_lt hT)]
      exact h2eq.closure hcont_h2 continuous_const
    have hzero : ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 h t) ^ 2 = 0 := by
      calc ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 h t) ^ 2
          = ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
            refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
            rw [Set.uIcc_of_le (le_of_lt hT)] at ht
            rw [h2cl ht, zero_pow (by norm_num)]
        _ = 0 := intervalIntegral.integral_zero
    linarith

/-! ### Part 1: Section III.B (`n = 0`: First-Passage Time) -/

/-- The exact random-acceleration propagator for zero initial velocity,
$\rho(T, v) = \frac{\sqrt{3}}{2\pi D T^2}
\exp\!\left(-\frac{3 L^2 + 3 L T v + T^2 v^2}{D T^3}\right)$. -/
noncomputable def propagator (D L T v : ℝ) : ℝ :=
  (Real.sqrt 3 / (2 * Real.pi * D * T ^ 2)) *
    Real.exp (-(3 * L ^ 2 + 3 * L * T * v + T ^ 2 * v ^ 2) / (D * T ^ 3))

/-- The action exponent appearing in the random-acceleration propagator,
$S_\rho(T, v) = \frac{3 L^2 + 3 L T v + T^2 v^2}{D T^3}$. -/
noncomputable def propagatorAction (D L T v : ℝ) : ℝ :=
  (3 * L ^ 2 + 3 * L * T * v + T ^ 2 * v ^ 2) / (D * T ^ 3)

lemma propagator_def (D L T v : ℝ) :
    propagator D L T v = (Real.sqrt 3 / (2 * Real.pi * D * T ^ 2)) *
      Real.exp (-(3 * L ^ 2 + 3 * L * T * v + T ^ 2 * v ^ 2) / (D * T ^ 3)) := rfl

lemma propagatorAction_def (D L T v : ℝ) :
    propagatorAction D L T v = (3 * L ^ 2 + 3 * L * T * v + T ^ 2 * v ^ 2) / (D * T ^ 3) := rfl

/-- Completing the square in the propagator action:
$S_\rho(T, v) = \frac{3 L^2}{4 D T^3} + \frac{1}{D T}\left(v + \frac{3 L}{2 T}\right)^2$. -/
theorem propagatorAction_eq_sq_add {D L T v : ℝ} (hD : D ≠ 0) (hT : T ≠ 0) :
    propagatorAction D L T v =
      3 * L ^ 2 / (4 * D * T ^ 3) + (v + 3 * L / (2 * T)) ^ 2 / (D * T) := by
  rw [propagatorAction_def]
  field_simp [hD, hT]
  ring

/-- Lower bound on the propagator action over all final velocities $v \in \mathbb{R}$. -/
theorem propagatorAction_ge_min {D L T : ℝ} (hD : 0 < D) (hT : 0 < T) (v : ℝ) :
    3 * L ^ 2 / (4 * D * T ^ 3) ≤ propagatorAction D L T v := by
  rw [propagatorAction_eq_sq_add (ne_of_gt hD) (ne_of_gt hT)]
  have hsq : 0 ≤ (v + 3 * L / (2 * T)) ^ 2 / (D * T) := by positivity
  linarith

/-- Evaluation of the propagator action at the optimal final velocity $v_* = -3 L / (2 T)$. -/
theorem propagatorAction_at_optVel {D L T : ℝ} (hD : D ≠ 0) (hT : T ≠ 0) :
    propagatorAction D L T (-(3 * L / (2 * T))) = 3 * L ^ 2 / (4 * D * T ^ 3) := by
  rw [propagatorAction_eq_sq_add hD hT]
  ring

/-- The propagator action attains its global minimum $3 L^2 / (4 D T^3)$ if and only if
$v = -3 L / (2 T)$. -/
theorem propagatorAction_eq_min_iff {D L T : ℝ} (hD : 0 < D) (hT : 0 < T) (v : ℝ) :
    propagatorAction D L T v = 3 * L ^ 2 / (4 * D * T ^ 3) ↔ v = -(3 * L / (2 * T)) := by
  rw [propagatorAction_eq_sq_add (ne_of_gt hD) (ne_of_gt hT)]
  have hDT : 0 < D * T := mul_pos hD hT
  constructor
  · intro h
    have hsq : (v + 3 * L / (2 * T)) ^ 2 / (D * T) = 0 := by linarith
    have hnum : (v + 3 * L / (2 * T)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hsq).resolve_right (ne_of_gt hDT)
    linarith [sq_eq_zero_iff.mp hnum]
  · intro hv
    rw [hv]
    ring

/-- Exact marginal Gaussian integral of the random-acceleration propagator over all final
velocities $v \in \mathbb{R}$. -/
theorem integral_propagator {D L T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    ∫ v : ℝ, propagator D L T v =
      (1 / Real.sqrt (4 * Real.pi * D * T ^ 3 / 3)) *
        Real.exp (-(3 * L ^ 2) / (4 * D * T ^ 3)) := by
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hrew : (fun v : ℝ ↦ propagator D L T v) =
      fun v ↦ ((Real.sqrt 3 / (2 * Real.pi * D * T ^ 2)) *
        Real.exp (-(3 * L ^ 2) / (4 * D * T ^ 3))) *
        Real.exp (-(1 / (D * T)) * (v + 3 * L / (2 * T)) ^ 2) := by
    ext v
    rw [propagator_def, mul_assoc (Real.sqrt 3 / _), ← Real.exp_add]
    congr 2
    have hact := propagatorAction_eq_sq_add (L := L) (v := v) hD_ne hT_ne
    rw [propagatorAction_def] at hact
    have hneg : -(3 * L ^ 2 + 3 * L * T * v + T ^ 2 * v ^ 2) / (D * T ^ 3) =
        -((3 * L ^ 2 + 3 * L * T * v + T ^ 2 * v ^ 2) / (D * T ^ 3)) := neg_div _ _
    rw [hneg, hact]
    ring
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / (D * T)) * u ^ 2))
      (3 * L / (2 * T)),
    integral_gaussian (1 / (D * T))]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoeff : Real.sqrt 3 / (2 * Real.pi * D * T ^ 2) * Real.sqrt (Real.pi / (1 / (D * T))) =
      1 / Real.sqrt (4 * Real.pi * D * T ^ 3 / 3) := by
    have h1 : Real.pi / (1 / (D * T)) = Real.pi * D * T := by field_simp [hD_ne, hT_ne]
    rw [h1]
    have hpos_lhs :
        0 ≤ Real.sqrt 3 / (2 * Real.pi * D * T ^ 2) * Real.sqrt (Real.pi * D * T) := by
      positivity
    have hpos_rhs : 0 ≤ 1 / Real.sqrt (4 * Real.pi * D * T ^ 3 / 3) := by positivity
    rw [← Real.sqrt_sq hpos_lhs, ← Real.sqrt_sq hpos_rhs]
    congr 1
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi * D * T),
      div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.pi * D * T ^ 3 / 3)]
    field_simp [ne_of_gt hpi, hD_ne, hT_ne]
    ring
  calc (Real.sqrt 3 / (2 * Real.pi * D * T ^ 2) * Real.exp (-(3 * L ^ 2) / (4 * D * T ^ 3))) *
        Real.sqrt (Real.pi / (1 / (D * T)))
      = (Real.sqrt 3 / (2 * Real.pi * D * T ^ 2) * Real.sqrt (Real.pi / (1 / (D * T)))) *
          Real.exp (-(3 * L ^ 2) / (4 * D * T ^ 3)) := by ring
    _ = 1 / Real.sqrt (4 * Real.pi * D * T ^ 3 / 3) *
          Real.exp (-(3 * L ^ 2) / (4 * D * T ^ 3)) := by rw [hcoeff]

/-- The dimensionless optimal path for $n = 0$ (first-passage time),
$x_0(t) = 1 - \frac{3 t^2}{2 T^2} + \frac{t^3}{2 T^3}$. -/
noncomputable def x0 (T t : ℝ) : ℝ :=
  1 - 3 * t ^ 2 / (2 * T ^ 2) + t ^ 3 / (2 * T ^ 3)

lemma x0_def (T t : ℝ) :
    x0 T t = 1 - 3 * t ^ 2 / (2 * T ^ 2) + t ^ 3 / (2 * T ^ 3) := rfl

private lemma x0_eq_poly4 (T : ℝ) :
    x0 T = fun s ↦ 1 + 0 * s + (-(3 / (2 * T ^ 2))) * s ^ 2 +
      (1 / (2 * T ^ 3)) * s ^ 3 + 0 * s ^ 4 := by
  ext s; rw [x0_def]; ring

/-- Smoothness of the $n = 0$ optimal path `x0 T`. -/
theorem x0_contDiff (T : ℝ) : ContDiff ℝ ⊤ (x0 T) := by
  unfold x0; fun_prop

/-- First derivative of `x0 T`. -/
theorem deriv_x0 (T t : ℝ) :
    deriv (x0 T) t = -(3 * t / T ^ 2) + 3 * t ^ 2 / (2 * T ^ 3) := by
  rw [x0_eq_poly4, deriv_poly4]; ring

/-- Second derivative of `x0 T`. -/
theorem iteratedDeriv_two_x0 (T t : ℝ) :
    iteratedDeriv 2 (x0 T) t = -(3 / T ^ 2) + 3 * t / T ^ 3 := by
  rw [x0_eq_poly4, iteratedDeriv_two_poly4]; ring

/-- Third derivative of `x0 T`. -/
theorem iteratedDeriv_three_x0 (T t : ℝ) :
    iteratedDeriv 3 (x0 T) t = 3 / T ^ 3 := by
  rw [x0_eq_poly4, iteratedDeriv_three_poly4]; ring

/-- Fourth derivative of `x0 T` vanishes identically. -/
theorem iteratedDeriv_four_x0 (T t : ℝ) :
    iteratedDeriv 4 (x0 T) t = 0 := by
  rw [x0_eq_poly4, iteratedDeriv_four_poly4]; ring

/-- `x0 T` solves the $n = 0$ Euler-Lagrange equation $x^{(4)} = 0$. -/
theorem x0_satisfiesEL (T : ℝ) : SatisfiesEL 0 T (x0 T) := by
  intro t _
  simp only [iteratedDeriv_four_x0, zero_mul, add_zero]

/-- `x0 T` satisfies the fixed boundary conditions $x(0) = 1$, $\dot{x}(0) = 0$, $x(T) = 0$. -/
theorem x0_satisfiesFixedBC {T : ℝ} (hT : T ≠ 0) : SatisfiesFixedBC T (x0 T) := by
  refine ⟨by simp [x0_def], by simp [deriv_x0], ?_⟩
  rw [x0_def]; field_simp [hT]; ring

/-- `x0 T` satisfies the natural boundary condition $\ddot{x}(T) = 0$. -/
theorem x0_satisfiesNaturalBC {T : ℝ} (hT : T ≠ 0) : SatisfiesNaturalBC T (x0 T) := by
  rw [satisfiesNaturalBC_iff, iteratedDeriv_two_x0]; field_simp [hT]; ring

/-- `x0 T` stays strictly positive on the open interval $(0, T)$. -/
theorem x0_positiveOnOpen {T : ℝ} (hT : 0 < T) : PositiveOnOpen T (x0 T) := by
  intro t ht
  set u := t / T
  have hu0 : 0 < u := div_pos ht.1 hT
  have hu1 : u < 1 := (div_lt_one hT).mpr ht.2
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hfac : x0 T t = (1 - u) * (2 + 2 * u - u ^ 2) / 2 := by
    rw [x0_def]; simp only [u]; field_simp [hT_ne]; ring
  rw [hfac]
  have h1 : 0 < 1 - u := sub_pos.mpr hu1
  have h2 : 0 < 2 + 2 * u - u ^ 2 := by nlinarith
  positivity

/-- Uniqueness of the $n = 0$ optimal path: any $C^4$ solution of $x^{(4)} = 0$ on $(0, T)$
satisfying the fixed and natural boundary conditions coincides with `x0 T` on $[0, T]$. -/
theorem x0_unique {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx : ContDiff ℝ 4 x)
    (hEL : SatisfiesEL 0 T x) (hBC : SatisfiesFixedBC T x) (hNat : SatisfiesNaturalBC T x) :
    ∀ t ∈ Icc 0 T, x t = x0 T t := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hx4 : ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t = 0 := fun t ht ↦ by
    have h := hEL t ht; simpa only [zero_mul, add_zero] using h
  have hcub := cubic_of_iteratedDeriv_four_eq_zero hx hx4
  obtain ⟨_, h2T, _, h0T⟩ := hcub T ⟨le_of_lt hT, le_rfl⟩
  rw [hBC.1, hBC.2.1, hBC.2.2] at h0T
  rw [hNat] at h2T
  have hc3 : iteratedDeriv 3 x 0 = 3 / T ^ 3 := by
    have h2 : iteratedDeriv 2 x 0 = -(iteratedDeriv 3 x 0 * T) := by linarith
    rw [h2] at h0T
    have hpoly : iteratedDeriv 3 x 0 * T ^ 3 = 3 := by linarith
    field_simp [hT_ne]; linarith
  have hc2 : iteratedDeriv 2 x 0 = -(3 / T ^ 2) := by
    rw [hc3] at h2T; field_simp [hT_ne] at h2T ⊢; linarith
  intro t ht
  rw [(hcub t ht).2.2.2, hBC.1, hBC.2.1, hc2, hc3, x0_def]
  field_simp [hT_ne]; ring

/-- Global optimality of `x0 T`: among all $C^2$ trajectories satisfying the fixed boundary
conditions $y(0) = 1$, $\dot{y}(0) = 0$, $y(T) = 0$, `x0 T` globally minimizes the rescaled
action $s_0[y]$, with equality if and only if $y = x_0$ on $[0, T]$. -/
theorem x0_global_minimizer {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hy0 : y 0 = 1) (hy0' : deriv y 0 = 0) (hyT : y T = 0) :
    rescaledAction T (x0 T) ≤ rescaledAction T y ∧
      (rescaledAction T y = rescaledAction T (x0 T) ↔ ∀ t ∈ Icc 0 T, y t = x0 T t) := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hBC := x0_satisfiesFixedBC hT_ne
  have hmin := integral_accel_sq_minimizer_of_cubic hT
    ((x0_contDiff T).of_le (by norm_num)) hy
    (fun t _ ↦ iteratedDeriv_four_x0 T t) (x0_satisfiesNaturalBC hT_ne)
    (by rw [hy0, hBC.1]) (by rw [hy0', hBC.2.1]) (by rw [hyT, hBC.2.2])
  rw [rescaledAction_def, rescaledAction_def]
  exact ⟨by linarith [hmin.1], ⟨fun h ↦ hmin.2.mp (by linarith), fun h ↦ by rw [hmin.2.mpr h]⟩⟩

/-- For $n = 0$, the first-passage functional of `x0 T` equals $T$. -/
theorem firstPassageFunctional_x0 (T : ℝ) :
    firstPassageFunctional 0 T (x0 T) = T := by
  simp [firstPassageFunctional_def]

/-- Exact squared-acceleration integral of `x0 T`: $\int_0^T \ddot{x}_0(t)^2\,dt = 3 / T^3$. -/
theorem integral_accel_sq_x0 {T : ℝ} (hT : T ≠ 0) :
    ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 (x0 T) t) ^ 2 = 3 / T ^ 3 := by
  have hfun : (fun t ↦ (iteratedDeriv 2 (x0 T) t) ^ 2) =
      fun t ↦ 9 / T ^ 4 + (-(18 / T ^ 5)) * t + (9 / T ^ 6) * t ^ 2 +
        0 * t ^ 3 + 0 * t ^ 4 := by
    ext t; rw [iteratedDeriv_two_x0]; field_simp [hT]; ring
  rw [hfun, integral_poly4]
  field_simp [hT]; ring

/-- The $n = 0$ dimensionless large-deviation coefficient is $\alpha_0 = 3/4$. -/
theorem alphaFactor_x0 {T : ℝ} (hT : T ≠ 0) :
    alphaFactor 0 T (x0 T) = 3 / 4 := by
  rw [alphaFactor_def, firstPassageFunctional_x0, integral_accel_sq_x0 hT]
  field_simp [hT]

/-- For $n = 0$ with $A = T$, the rescaling parameter is $\Lambda = 1$. -/
theorem lambdaParam_x0 {L T : ℝ} (hT : T ≠ 0) :
    lambdaParam 0 L T T (x0 T) = 1 := by
  rw [lambdaParam_def, firstPassageFunctional_x0, Real.rpow_zero]
  field_simp [hT]

/-- Dimensional action of the $n = 0$ optimal path:
$S[L x_0] = \frac{3 L^2}{4 D T^3}$. -/
theorem action_x0_dim {D L T : ℝ} (hD : 0 < D) (hT : T ≠ 0) :
    action D T (fun t ↦ L * x0 T t) = 3 * L ^ 2 / (4 * D * T ^ 3) := by
  rw [action_rescaled_coord hD, rescaledAction_def, integral_accel_sq_x0 hT]
  ring

/-! ### Part 2: Section III.C (`n = 1`: First-Passage Area) -/

/-- The optimal dimensionless first-passage time $T_* = 2^{3/4}$ for $n = 1$. -/
noncomputable def T1 : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 4)

lemma T1_def : T1 = (2 : ℝ) ^ ((3 : ℝ) / 4) := rfl

lemma T1_pos : 0 < T1 := Real.rpow_pos_of_pos (by norm_num) _

lemma T1_pow_four : T1 ^ 4 = 8 := by
  rw [T1_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma rpow_quarter_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 4) :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma rpow_quarter_pow_two : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma rpow_quarter_pow_three : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = T1 := by
  rw [T1_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma rpow_quarter_pow_four : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma two_div_rpow_quarter : (2 : ℝ) / (2 : ℝ) ^ ((1 : ℝ) / 4) = T1 := by
  set r := (2 : ℝ) ^ ((1 : ℝ) / 4)
  have hr : r ≠ 0 := ne_of_gt rpow_quarter_pos
  calc (2 : ℝ) / r = r ^ 4 / r := by rw [rpow_quarter_pow_four]
    _ = r ^ 3 := by field_simp [hr]
    _ = T1 := rpow_quarter_pow_three

/-- The dimensionless optimal path for $n = 1$ (first-passage area),
$x_1(t) = 1 - \frac{t^2}{\sqrt{2}} + \frac{t^3}{3 \cdot 2^{1/4}} - \frac{t^4}{24}$. -/
noncomputable def x1 (t : ℝ) : ℝ :=
  1 - t ^ 2 / Real.sqrt 2 + t ^ 3 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4)) - t ^ 4 / 24

lemma x1_def (t : ℝ) :
    x1 t = 1 - t ^ 2 / Real.sqrt 2 + t ^ 3 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4)) - t ^ 4 / 24 := rfl

private lemma x1_eq_poly4 :
    x1 = fun s ↦ 1 + 0 * s + (-(1 / Real.sqrt 2)) * s ^ 2 +
      (1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4))) * s ^ 3 + (-(1 / 24)) * s ^ 4 := by
  ext s; rw [x1_def]; ring

/-- Smoothness of the $n = 1$ optimal path `x1`. -/
theorem x1_contDiff : ContDiff ℝ ⊤ x1 := by
  unfold x1; fun_prop

/-- First derivative of `x1`. -/
theorem deriv_x1 (t : ℝ) :
    deriv x1 t = -(Real.sqrt 2 * t) + t ^ 2 / (2 : ℝ) ^ ((1 : ℝ) / 4) - t ^ 3 / 6 := by
  rw [x1_eq_poly4, deriv_poly4]
  have hsqrt : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; norm_num
  have h1 : 2 * -(1 / Real.sqrt 2) * t = -(Real.sqrt 2 * t) := by
    calc 2 * -(1 / Real.sqrt 2) * t = -((2 / Real.sqrt 2) * t) := by ring
      _ = -(Real.sqrt 2 * t) := by rw [hsqrt]
  rw [h1]; ring

/-- Second derivative of `x1`. -/
theorem iteratedDeriv_two_x1 (t : ℝ) :
    iteratedDeriv 2 x1 t = -Real.sqrt 2 + T1 * t - t ^ 2 / 2 := by
  rw [x1_eq_poly4, iteratedDeriv_two_poly4]
  have hsqrt : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; norm_num
  have h1 : 2 * -(1 / Real.sqrt 2) = -Real.sqrt 2 := by
    calc 2 * -(1 / Real.sqrt 2) = -(2 / Real.sqrt 2) := by ring
      _ = -Real.sqrt 2 := by rw [hsqrt]
  have h2 : 6 * (1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4))) * t = T1 * t := by
    calc 6 * (1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4))) * t
        = (2 / (2 : ℝ) ^ ((1 : ℝ) / 4)) * t := by ring
      _ = T1 * t := by rw [two_div_rpow_quarter]
  rw [h1, h2]; ring

/-- Factored form of the optimal acceleration for $n = 1$:
$\ddot{x}_1(t) = -\frac{1}{2}(T_1 - t)^2$. -/
theorem iteratedDeriv_two_x1_eq_sq (t : ℝ) :
    iteratedDeriv 2 x1 t = -((T1 - t) ^ 2 / 2) := by
  rw [iteratedDeriv_two_x1]
  have hT1sq : T1 ^ 2 / 2 = Real.sqrt 2 := by
    rw [← rpow_quarter_pow_three, ← rpow_quarter_pow_two]
    have h4 := rpow_quarter_pow_four
    linear_combination ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / 2 * h4
  linarith

/-- Third derivative of `x1`: $\dddot{x}_1(t) = T_1 - t$. -/
theorem iteratedDeriv_three_x1 (t : ℝ) :
    iteratedDeriv 3 x1 t = T1 - t := by
  rw [x1_eq_poly4, iteratedDeriv_three_poly4]
  have h1 : 6 * (1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4))) = T1 := by
    calc 6 * (1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4))) = 2 / (2 : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ = T1 := two_div_rpow_quarter
  rw [h1]; ring

/-- Fourth derivative of `x1`: $x_1^{(4)}(t) = -1$. -/
theorem iteratedDeriv_four_x1 (t : ℝ) :
    iteratedDeriv 4 x1 t = -1 := by
  rw [x1_eq_poly4, iteratedDeriv_four_poly4]; ring

/-- `x1` satisfies the universal initial acceleration condition $\ddot{x}_1(0) = -\sqrt{2}$. -/
theorem x1_initial_accel : iteratedDeriv 2 x1 0 = -Real.sqrt 2 := by
  simp [iteratedDeriv_two_x1]

/-- Expressing `x1` in normalized time $u = t / T_1$:
$x_1(T_1 u) = 1 - 2 u^2 + \frac{4}{3} u^3 - \frac{1}{3} u^4$. -/
theorem x1_at_scaled (u : ℝ) :
    x1 (T1 * u) = 1 - 2 * u ^ 2 + 4 * u ^ 3 / 3 - u ^ 4 / 3 := by
  rw [x1_def]
  set r := (2 : ℝ) ^ ((1 : ℝ) / 4)
  have hr : r ≠ 0 := ne_of_gt rpow_quarter_pos
  have hr2 : r ^ 2 = Real.sqrt 2 := rpow_quarter_pow_two
  have hr3 : r ^ 3 = T1 := rpow_quarter_pow_three
  have hr4 : r ^ 4 = 2 := rpow_quarter_pow_four
  have hterm2 : (T1 * u) ^ 2 / Real.sqrt 2 = 2 * u ^ 2 := by
    rw [← hr3, ← hr2]
    calc (r ^ 3 * u) ^ 2 / r ^ 2 = r ^ 4 * u ^ 2 := by field_simp [hr]
      _ = 2 * u ^ 2 := by rw [hr4]
  have hterm3 : (T1 * u) ^ 3 / (3 * r) = 4 * u ^ 3 / 3 := by
    rw [← hr3]
    calc (r ^ 3 * u) ^ 3 / (3 * r) = (r ^ 4) ^ 2 * u ^ 3 / 3 := by field_simp [hr]
      _ = 4 * u ^ 3 / 3 := by rw [hr4]; norm_num
  have hterm4 : (T1 * u) ^ 4 / 24 = u ^ 4 / 3 := by
    calc (T1 * u) ^ 4 / 24 = T1 ^ 4 * u ^ 4 / 24 := by ring
      _ = u ^ 4 / 3 := by rw [T1_pow_four]; ring
  rw [hterm2, hterm3, hterm4]

/-- `x1` solves the $n = 1$ Euler-Lagrange equation $x^{(4)} + 1 = 0$. -/
theorem x1_satisfiesEL : SatisfiesEL 1 T1 x1 := by
  intro t _; simp [iteratedDeriv_four_x1]

/-- `x1` satisfies the fixed boundary conditions $x(0) = 1$, $\dot{x}(0) = 0$, $x(T_1) = 0$. -/
theorem x1_satisfiesFixedBC : SatisfiesFixedBC T1 x1 := by
  refine ⟨by simp [x1_def], by simp [deriv_x1], ?_⟩
  have h := x1_at_scaled 1
  rw [mul_one] at h; rw [h]; norm_num

/-- `x1` satisfies the natural boundary condition $\ddot{x}(T_1) = 0$. -/
theorem x1_satisfiesNaturalBC : SatisfiesNaturalBC T1 x1 := by
  simp [iteratedDeriv_two_x1_eq_sq]

/-- `x1` satisfies the free-time boundary condition $\dddot{x}(T_1) = 0$. -/
theorem x1_satisfiesFreeTimeBC : SatisfiesFreeTimeBC T1 x1 := by
  simp [iteratedDeriv_three_x1]

/-- `x1` stays strictly positive on the open interval $(0, T_1)$. -/
theorem x1_positiveOnOpen : PositiveOnOpen T1 x1 := by
  intro t ht
  set u := t / T1
  have hu0 : 0 < u := div_pos ht.1 T1_pos
  have hu1 : u < 1 := (div_lt_one T1_pos).mpr ht.2
  have htu : t = T1 * u := (mul_div_cancel₀ t (ne_of_gt T1_pos)).symm
  rw [htu, x1_at_scaled]
  have hfac : 1 - 2 * u ^ 2 + 4 * u ^ 3 / 3 - u ^ 4 / 3 =
      (1 - u) * (3 + 3 * u * (1 - u) + u ^ 3) / 3 := by ring
  rw [hfac]
  have h1 : 0 < 1 - u := sub_pos.mpr hu1
  have h2 : 0 < 3 + 3 * u * (1 - u) + u ^ 3 := by positivity
  positivity

/-- Uniqueness of the $n = 1$ optimal path and optimal first-passage time:
any $C^4$ solution on $(0, T)$ ($T > 0$) satisfying the $n = 1$ Euler-Lagrange equation together
with all five boundary conditions must have $T = T_1 = 2^{3/4}$ and $x = x_1$ on $[0, T_1]$. -/
theorem x1_unique {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx : ContDiff ℝ 4 x)
    (hEL : SatisfiesEL 1 T x) (hBC : SatisfiesFixedBC T x)
    (hNat : SatisfiesNaturalBC T x) (hFree : SatisfiesFreeTimeBC T x) :
    T = T1 ∧ ∀ t ∈ Icc 0 T1, x t = x1 t := by
  set q : ℝ → ℝ := fun s ↦ 0 + 0 * s + 0 * s ^ 2 + 0 * s ^ 3 + (1 / 24) * s ^ 4
  have hq_val : ∀ s, q s = s ^ 4 / 24 := fun s ↦ by simp only [q]; ring
  set d : ℝ → ℝ := fun t ↦ x t + q t
  have hq : ContDiff ℝ 4 q := by unfold q; fun_prop
  have hd : ContDiff ℝ 4 d := hx.add hq
  have hd4 : ∀ t ∈ Ioo 0 T, iteratedDeriv 4 d t = 0 := by
    intro t ht
    have hadd : iteratedDeriv 4 d t = iteratedDeriv 4 x t + iteratedDeriv 4 q t :=
      iteratedDeriv_add hx.contDiffAt hq.contDiffAt
    have hq4 : iteratedDeriv 4 q t = 1 := by rw [iteratedDeriv_four_poly4]; ring
    have hel := hEL t ht
    simp only [sub_self, Real.rpow_zero, mul_one] at hel
    rw [hadd, hq4]; exact hel
  have hcub := cubic_of_iteratedDeriv_four_eq_zero hd hd4
  obtain ⟨h3T, h2T, _, h0T⟩ := hcub T ⟨le_of_lt hT, le_rfl⟩
  have hd0 : d 0 = 1 := by simp [d, hq_val, hBC.1]
  have hd0' : deriv d 0 = 0 := by
    have h : deriv d 0 = deriv x 0 + deriv q 0 :=
      deriv_add ((hx.differentiable (by norm_num)) 0) ((hq.differentiable (by norm_num)) 0)
    rw [h, hBC.2.1, deriv_poly4]; ring
  have hd3T : iteratedDeriv 3 d T = T := by
    have h : iteratedDeriv 3 d T = iteratedDeriv 3 x T + iteratedDeriv 3 q T :=
      iteratedDeriv_add (n := 3) (hx.of_le (by norm_num)).contDiffAt
        (hq.of_le (by norm_num)).contDiffAt
    rw [h, hFree, iteratedDeriv_three_poly4]; ring
  have hd2T : iteratedDeriv 2 d T = T ^ 2 / 2 := by
    have h : iteratedDeriv 2 d T = iteratedDeriv 2 x T + iteratedDeriv 2 q T :=
      iteratedDeriv_add (n := 2) (hx.of_le (by norm_num)).contDiffAt
        (hq.of_le (by norm_num)).contDiffAt
    rw [h, hNat, iteratedDeriv_two_poly4]; ring
  have hdT : d T = T ^ 4 / 24 := by simp [d, hq_val, hBC.2.2]
  have hc3 : iteratedDeriv 3 d 0 = T := by linarith
  have hc2 : iteratedDeriv 2 d 0 = -(T ^ 2 / 2) := by rw [hd2T, hc3] at h2T; linarith
  have hT4 : T ^ 4 = 8 := by rw [hdT, hd0, hd0', hc2, hc3] at h0T; linarith
  have hTeq : T = T1 := by
    have hpow : T ^ 4 = T1 ^ 4 := by rw [hT4, T1_pow_four]
    exact (pow_left_inj₀ (le_of_lt hT) (le_of_lt T1_pos) (by norm_num : 4 ≠ 0)).mp hpow
  refine ⟨hTeq, fun t ht ↦ ?_⟩
  subst hTeq
  have h0t := (hcub t ht).2.2.2
  have hx_eq : x t = 1 - T1 ^ 2 / 4 * t ^ 2 + T1 / 6 * t ^ 3 - t ^ 4 / 24 := by
    rw [hd0, hd0', hc2, hc3] at h0t
    simp only [d, hq_val] at h0t
    linarith
  rw [hx_eq, x1_def]
  have hT2 : T1 ^ 2 / 4 = 1 / Real.sqrt 2 := by
    set r := (2 : ℝ) ^ ((1 : ℝ) / 4)
    have hr : r ≠ 0 := ne_of_gt rpow_quarter_pos
    rw [← rpow_quarter_pow_three, ← rpow_quarter_pow_two]
    calc (r ^ 3) ^ 2 / 4 = (r ^ 4) ^ 2 / (4 * r ^ 2) := by field_simp [hr]
      _ = 1 / r ^ 2 := by rw [rpow_quarter_pow_four]; ring
  have hT3 : T1 / 6 = 1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [← two_div_rpow_quarter]; ring
  rw [hT2, hT3]; ring

/-- Exact first-passage area of `x1`: $\int_0^{T_1} x_1(t)\,dt = \frac{3}{5} T_1$. -/
theorem firstPassageFunctional_x1 :
    firstPassageFunctional 1 T1 x1 = (3 / 5) * T1 := by
  rw [firstPassageFunctional_def]
  simp_rw [Real.rpow_one]
  have hT1_ne : T1 ≠ 0 := ne_of_gt T1_pos
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (f := x1) hT1_ne
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have h1 : ∫ t in (0 : ℝ)..T1, x1 t = T1 * ∫ u in (0 : ℝ)..1, x1 (T1 * u) := by
    rw [hsub, mul_inv_cancel_left₀ hT1_ne]
  rw [h1]
  have hfun : (fun u ↦ x1 (T1 * u)) =
      fun u ↦ 1 + 0 * u + (-2) * u ^ 2 + (4 / 3) * u ^ 3 + (-(1 / 3)) * u ^ 4 := by
    ext u; rw [x1_at_scaled]; ring
  rw [hfun, integral_poly4]
  ring

/-- Exact squared-acceleration integral of `x1`:
$\int_0^{T_1} \ddot{x}_1(t)^2\,dt = \frac{2}{5} T_1$. -/
theorem integral_accel_sq_x1 :
    ∫ t in (0 : ℝ)..T1, (iteratedDeriv 2 x1 t) ^ 2 = (2 / 5) * T1 := by
  have hfun : (fun t ↦ (iteratedDeriv 2 x1 t) ^ 2) =
      fun t ↦ T1 ^ 4 / 4 + (-T1 ^ 3) * t + (3 * T1 ^ 2 / 2) * t ^ 2 +
        (-T1) * t ^ 3 + (1 / 4) * t ^ 4 := by
    ext t; rw [iteratedDeriv_two_x1_eq_sq]; ring
  rw [hfun, integral_poly4]
  have h5 : T1 ^ 5 = 8 * T1 := by calc T1 ^ 5 = T1 ^ 4 * T1 := by ring
    _ = 8 * T1 := by rw [T1_pow_four]
  linear_combination (1 / 20 : ℝ) * h5

/-- The $n = 1$ dimensionless large-deviation coefficient is $\alpha_1 = 108/625$. -/
theorem alphaFactor_x1 : alphaFactor 1 T1 x1 = 108 / 625 := by
  rw [alphaFactor_def, firstPassageFunctional_x1, integral_accel_sq_x1]
  have h4 := T1_pow_four
  calc 1 / 4 * (3 / 5 * T1) ^ 3 * (2 / 5 * T1)
      = 27 / 1250 * T1 ^ 4 := by ring
    _ = 108 / 625 := by rw [h4]; norm_num

/-! #### Dimensional Variables for $n = 1$ (Eq. ) -/

/-- Dimensional time-rescaling parameter $\Lambda = \frac{3 \cdot 2^{3/4} L}{5 A}$ for $n = 1$. -/
noncomputable def lambda1 (L A : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ ((3 : ℝ) / 4) * L / (5 * A)

/-- Dimensional optimal first-passage time $T_* = \frac{5 A}{3 L}$ for $n = 1$. -/
noncomputable def T1Dim (L A : ℝ) : ℝ :=
  5 * A / (3 * L)

/-- Dimensional optimal path for $n = 1$,
$x(t) = L (1 - 2\tau^2 + \frac{4}{3}\tau^3 - \frac{1}{3}\tau^4)$ with $\tau = t / T_*$. -/
noncomputable def x1Dim (L A t : ℝ) : ℝ :=
  L * (1 - 2 * (t / T1Dim L A) ^ 2 + 4 * (t / T1Dim L A) ^ 3 / 3 - (t / T1Dim L A) ^ 4 / 3)

lemma lambda1_def (L A : ℝ) : lambda1 L A = 3 * (2 : ℝ) ^ ((3 : ℝ) / 4) * L / (5 * A) := rfl

lemma T1Dim_def (L A : ℝ) : T1Dim L A = 5 * A / (3 * L) := rfl

lemma x1Dim_def (L A t : ℝ) :
    x1Dim L A t =
      L * (1 - 2 * (t / T1Dim L A) ^ 2 + 4 * (t / T1Dim L A) ^ 3 / 3 -
        (t / T1Dim L A) ^ 4 / 3) := rfl

/-- `lambdaParam` evaluated on `x1` equals `lambda1 L A`. -/
theorem lambdaParam_x1 (L A : ℝ) :
    lambdaParam 1 L A T1 x1 = lambda1 L A := by
  rw [lambdaParam_def, firstPassageFunctional_x1, Real.rpow_one, lambda1_def, T1_def]; ring

/-- The rescaled optimal first-passage time $T_1 / \Lambda$ equals $T_* = 5 A / (3 L)$. -/
theorem T1_div_lambda1 {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0) :
    T1 / lambda1 L A = T1Dim L A := by
  rw [lambda1_def, T1Dim_def, ← T1_def]
  have hT1 : T1 ≠ 0 := ne_of_gt T1_pos
  field_simp [hT1, hL, hA]

/-- The dimensional optimal path `x1Dim` is the coordinate-time rescaling of `x1`. -/
theorem x1Dim_eq_rescaled {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0) (t : ℝ) :
    x1Dim L A t = L * x1 (lambda1 L A * t) := by
  have harg : lambda1 L A * t = T1 * (t / T1Dim L A) := by
    rw [lambda1_def, T1Dim_def, ← T1_def]; field_simp [hL, hA]
  rw [harg, x1_at_scaled, x1Dim_def]

/-- The dimensional optimal path `x1Dim` satisfies the first-passage area constraint
$\int_0^{T_*} x(t)\,dt = A$. -/
theorem firstPassageFunctional_x1Dim {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    firstPassageFunctional 1 (T1Dim L A) (x1Dim L A) = A := by
  have hLam_pos : 0 < lambda1 L A := by
    rw [lambda1_def, ← T1_def]; have hT1 := T1_pos; positivity
  have hT := T1_div_lambda1 (ne_of_gt hL) (ne_of_gt hA)
  have hfun : x1Dim L A = fun t ↦ L * x1 (lambda1 L A * t) :=
    funext (x1Dim_eq_rescaled (ne_of_gt hL) (ne_of_gt hA))
  rw [← hT, hfun]
  refine (firstPassageFunctional_dim_eq hL hA hLam_pos (le_of_lt T1_pos) ?_).mpr
    (lambdaParam_x1 L A).symm
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [x1_satisfiesFixedBC.1]; norm_num
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · rw [x1_satisfiesFixedBC.2.2]
    · exact le_of_lt (x1_positiveOnOpen u ⟨hu0, hu1⟩)

/-- Exact action of the dimensional $n = 1$ optimal path:
$S[x] = \frac{108 L^5}{625 D A^3}$. -/
theorem action_x1Dim {D L A : ℝ} (hD : 0 < D) (hL : 0 < L) (hA : 0 < A) :
    action D (T1Dim L A) (x1Dim L A) = 108 * L ^ 5 / (625 * D * A ^ 3) := by
  have hLam_eq : lambdaParam 1 L A T1 x1 = lambda1 L A := lambdaParam_x1 L A
  have hLam_pos : 0 < lambdaParam 1 L A T1 x1 := by
    rw [hLam_eq, lambda1_def, ← T1_def]; have hT1 := T1_pos; positivity
  have hT := T1_div_lambda1 (ne_of_gt hL) (ne_of_gt hA)
  have hfun : x1Dim L A = fun t ↦ L * x1 (lambdaParam 1 L A T1 x1 * t) := by
    ext t; rw [hLam_eq]; exact x1Dim_eq_rescaled (ne_of_gt hL) (ne_of_gt hA) t
  rw [← hT, ← hLam_eq, hfun, action_eq_alpha_scaling hD hL hA hLam_pos, alphaFactor_x1]
  have hL5 : L ^ ((3 : ℝ) * 1 + 2) = L ^ (5 : ℕ) := by norm_num
  rw [hL5]; ring

/-! #### Footnote `\bibitem{minmax}`: One-Parameter Family for $n = 1$ -/

/-- The unique one-parameter family of solutions to $x^{(4)} = -1$ obeying the fixed boundary
conditions $x(0) = 1$, $\dot{x}(0) = 0$, $x(T) = 0$ and the natural boundary condition
$\ddot{x}(T) = 0$, parameterized by the first-passage time $T > 0$. -/
noncomputable def x1Family (T t : ℝ) : ℝ :=
  1 + (-(3 / T ^ 2) - T ^ 2 / 8) / 2 * t ^ 2 +
    (3 / T ^ 3 + 5 * T / 8) / 6 * t ^ 3 - t ^ 4 / 24

lemma x1Family_def (T t : ℝ) :
    x1Family T t =
      1 + (-(3 / T ^ 2) - T ^ 2 / 8) / 2 * t ^ 2 +
        (3 / T ^ 3 + 5 * T / 8) / 6 * t ^ 3 - t ^ 4 / 24 := rfl

private lemma x1Family_eq_poly4 (T : ℝ) :
    x1Family T = fun s ↦ 1 + 0 * s + ((-(3 / T ^ 2) - T ^ 2 / 8) / 2) * s ^ 2 +
      ((3 / T ^ 3 + 5 * T / 8) / 6) * s ^ 3 + (-(1 / 24)) * s ^ 4 := by
  ext s; rw [x1Family_def]; ring

/-- First derivative of `x1Family T`. -/
theorem deriv_x1Family (T t : ℝ) :
    deriv (x1Family T) t =
      (-(3 / T ^ 2) - T ^ 2 / 8) * t + (3 / T ^ 3 + 5 * T / 8) / 2 * t ^ 2 - t ^ 3 / 6 := by
  rw [x1Family_eq_poly4, deriv_poly4]; ring

/-- Second derivative of `x1Family T`. -/
theorem iteratedDeriv_two_x1Family (T t : ℝ) :
    iteratedDeriv 2 (x1Family T) t =
      (-(3 / T ^ 2) - T ^ 2 / 8) + (3 / T ^ 3 + 5 * T / 8) * t - t ^ 2 / 2 := by
  rw [x1Family_eq_poly4, iteratedDeriv_two_poly4]; ring

/-- Third derivative of `x1Family T`. -/
theorem iteratedDeriv_three_x1Family (T t : ℝ) :
    iteratedDeriv 3 (x1Family T) t = 3 / T ^ 3 + 5 * T / 8 - t := by
  rw [x1Family_eq_poly4, iteratedDeriv_three_poly4]; ring

/-- Fourth derivative of `x1Family T`: $x^{(4)} = -1$. -/
theorem iteratedDeriv_four_x1Family (T t : ℝ) :
    iteratedDeriv 4 (x1Family T) t = -1 := by
  rw [x1Family_eq_poly4, iteratedDeriv_four_poly4]; ring

/-- Every member of `x1Family T` solves the $n = 1$ Euler-Lagrange equation. -/
theorem x1Family_satisfiesEL (T : ℝ) : SatisfiesEL 1 T (x1Family T) := by
  intro t _; simp [iteratedDeriv_four_x1Family]

/-- Every member of `x1Family T` ($T \neq 0$) satisfies the fixed boundary conditions. -/
theorem x1Family_satisfiesFixedBC {T : ℝ} (hT : T ≠ 0) : SatisfiesFixedBC T (x1Family T) := by
  refine ⟨by simp [x1Family_def], by simp [deriv_x1Family], ?_⟩
  rw [x1Family_def]; field_simp [hT]; ring

/-- Every member of `x1Family T` ($T \neq 0$) satisfies the natural boundary condition. -/
theorem x1Family_satisfiesNaturalBC {T : ℝ} (hT : T ≠ 0) : SatisfiesNaturalBC T (x1Family T) := by
  rw [satisfiesNaturalBC_iff, iteratedDeriv_two_x1Family]; field_simp [hT]; ring

/-- At $T = T_1 = 2^{3/4}$, `x1Family` reduces to `x1`. -/
theorem x1Family_at_T1 (t : ℝ) : x1Family T1 t = x1 t := by
  rw [x1Family_def, x1_def]
  have hT1 : T1 ≠ 0 := ne_of_gt T1_pos
  have hc2 : (-(3 / T1 ^ 2) - T1 ^ 2 / 8) / 2 = -(1 / Real.sqrt 2) := by
    have h1 : -(3 / T1 ^ 2) - T1 ^ 2 / 8 = -(T1 ^ 2 / 2) := by
      field_simp [hT1]
      linarith [T1_pow_four]
    rw [h1]
    set r := (2 : ℝ) ^ ((1 : ℝ) / 4)
    have hr : r ≠ 0 := ne_of_gt rpow_quarter_pos
    rw [← rpow_quarter_pow_three, ← rpow_quarter_pow_two]
    calc -((r ^ 3) ^ 2 / 2) / 2 = -((r ^ 4) ^ 2 / (4 * r ^ 2)) := by field_simp [hr]; ring
      _ = -(1 / r ^ 2) := by rw [rpow_quarter_pow_four]; ring
  have hc3 : (3 / T1 ^ 3 + 5 * T1 / 8) / 6 = 1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4)) := by
    have h3 : 3 / T1 ^ 3 + 5 * T1 / 8 = T1 := by
      field_simp [hT1]
      linarith [T1_pow_four]
    rw [h3, ← two_div_rpow_quarter]; ring
  rw [hc2, hc3]; ring

/-- Final velocity of `x1Family T` at $t = T$: $\dot{x}(T) = (T^4 - 72) / (48 T)$. -/
theorem deriv_x1Family_at_T {T : ℝ} (hT : T ≠ 0) :
    deriv (x1Family T) T = (T ^ 4 - 72) / (48 * T) := by
  rw [deriv_x1Family]; field_simp [hT]; ring

/-- Final third derivative of `x1Family T` at $t = T$:
$\dddot{x}(T) = (24 - 3 T^4) / (8 T^3)$. -/
theorem iteratedDeriv_three_x1Family_at_T {T : ℝ} (hT : T ≠ 0) :
    iteratedDeriv 3 (x1Family T) T = (24 - 3 * T ^ 4) / (8 * T ^ 3) := by
  rw [iteratedDeriv_three_x1Family]; field_simp [hT]; ring

/-- Closed-form first-passage area of `x1Family T`:
$\int_0^T x(t)\,dt = T (200 - T^4) / 320$. -/
theorem firstPassageFunctional_x1Family {T : ℝ} (hT : T ≠ 0) :
    firstPassageFunctional 1 T (x1Family T) = T * (200 - T ^ 4) / 320 := by
  rw [firstPassageFunctional_def]
  simp_rw [Real.rpow_one]
  rw [x1Family_eq_poly4, integral_poly4]
  field_simp [hT]; ring

/-- Closed-form squared-acceleration integral of `x1Family T`:
$\int_0^T \ddot{x}(t)^2\,dt = (960 + T^8) / (320 T^3)$. -/
theorem integral_accel_sq_x1Family {T : ℝ} (hT : T ≠ 0) :
    ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 (x1Family T) t) ^ 2 = (960 + T ^ 8) / (320 * T ^ 3) := by
  set c2 := -(3 / T ^ 2) - T ^ 2 / 8
  set c3 := 3 / T ^ 3 + 5 * T / 8
  have hfun : (fun t ↦ (iteratedDeriv 2 (x1Family T) t) ^ 2) =
      fun t ↦ c2 ^ 2 + (2 * c2 * c3) * t + (c3 ^ 2 - c2) * t ^ 2 +
        (-c3) * t ^ 3 + (1 / 4) * t ^ 4 := by
    ext t; rw [iteratedDeriv_two_x1Family]; simp only [c2, c3]; ring
  rw [hfun, integral_poly4]
  simp only [c2, c3]; field_simp [hT]; ring

/-- Closed-form expression for $\alpha_1(T)$ along the one-parameter family `x1Family T`:
$\alpha_1(T) = \frac{(200 - T^4)^3 (960 + T^8)}{4 \cdot 320^4}$. -/
theorem alphaFactor_x1Family {T : ℝ} (hT : T ≠ 0) :
    alphaFactor 1 T (x1Family T) = (200 - T ^ 4) ^ 3 * (960 + T ^ 8) / (4 * 320 ^ 4) := by
  rw [alphaFactor_def, firstPassageFunctional_x1Family hT, integral_accel_sq_x1Family hT]
  field_simp [hT]

/-- The alternative critical first-passage time $T_{\mathrm{alt}} = 72^{1/4}$ where
$\dot{x}(T_{\mathrm{alt}}) = 0$. -/
noncomputable def T1Alt : ℝ := (72 : ℝ) ^ ((1 : ℝ) / 4)

lemma T1Alt_def : T1Alt = (72 : ℝ) ^ ((1 : ℝ) / 4) := rfl

lemma T1Alt_pos : 0 < T1Alt := Real.rpow_pos_of_pos (by norm_num) _

lemma T1Alt_pow_four : T1Alt ^ 4 = 72 := by
  rw [T1Alt_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 72)]
  norm_num

/-- At $T = T_{\mathrm{alt}} = 72^{1/4}$, the alternative free-endpoint condition
$\dot{x}(T_{\mathrm{alt}}) = 0$ holds. -/
theorem deriv_x1Family_at_T1Alt : deriv (x1Family T1Alt) T1Alt = 0 := by
  rw [deriv_x1Family_at_T (ne_of_gt T1Alt_pos), T1Alt_pow_four]; norm_num

/-- The alternative trajectory `x1Family T1Alt` stays strictly positive on
$(0, T_{\mathrm{alt}})$. -/
theorem x1Family_T1Alt_positiveOnOpen : PositiveOnOpen T1Alt (x1Family T1Alt) := by
  intro t ht
  set u := t / T1Alt
  have hu0 : 0 < u := div_pos ht.1 T1Alt_pos
  have hu1 : u < 1 := (div_lt_one T1Alt_pos).mpr ht.2
  have hT_ne : T1Alt ≠ 0 := ne_of_gt T1Alt_pos
  have htu : t = T1Alt * u := (mul_div_cancel₀ t hT_ne).symm
  rw [htu, x1Family_def]
  have hfac :
      1 + (-(3 / T1Alt ^ 2) - T1Alt ^ 2 / 8) / 2 * (T1Alt * u) ^ 2 +
        (3 / T1Alt ^ 3 + 5 * T1Alt / 8) / 6 * (T1Alt * u) ^ 3 - (T1Alt * u) ^ 4 / 24 =
      (1 - u) ^ 3 * (1 + 3 * u) := by
    have h2 : (-(3 / T1Alt ^ 2) - T1Alt ^ 2 / 8) / 2 * (T1Alt * u) ^ 2 =
        (-3 / 2 - T1Alt ^ 4 / 16) * u ^ 2 := by field_simp [hT_ne]; ring
    have h3 : (3 / T1Alt ^ 3 + 5 * T1Alt / 8) / 6 * (T1Alt * u) ^ 3 =
        (1 / 2 + 5 * T1Alt ^ 4 / 48) * u ^ 3 := by field_simp [hT_ne]; ring
    have h4 : (T1Alt * u) ^ 4 / 24 = T1Alt ^ 4 / 24 * u ^ 4 := by ring
    rw [h2, h3, h4, T1Alt_pow_four]
    ring
  rw [hfac]
  have h1 : 0 < 1 - u := sub_pos.mpr hu1
  positivity

/-- The dimensionless action prefactor at the $\dot{x}(T) = 0$ critical point is
$\alpha_1(T_{\mathrm{alt}}) = 192 / 625$. -/
theorem alphaFactor_x1Family_T1Alt :
    alphaFactor 1 T1Alt (x1Family T1Alt) = 192 / 625 := by
  rw [alphaFactor_x1Family (ne_of_gt T1Alt_pos)]
  have h8 : T1Alt ^ 8 = 72 ^ 2 := by
    calc T1Alt ^ 8 = (T1Alt ^ 4) ^ 2 := by ring
      _ = 72 ^ 2 := by rw [T1Alt_pow_four]
  rw [T1Alt_pow_four, h8]; norm_num

/-- Strict comparison between the $\dddot{x}(T) = 0$ solution ($\alpha_1 = 108/625$) and the
$\dot{x}(T) = 0$ solution ($\alpha_1 = 192/625$). -/
theorem alphaFactor_x1_lt_T1Alt :
    alphaFactor 1 T1 (x1Family T1) < alphaFactor 1 T1Alt (x1Family T1Alt) := by
  have heq : alphaFactor 1 T1 (x1Family T1) = 108 / 625 := by
    rw [show x1Family T1 = x1 from funext x1Family_at_T1, alphaFactor_x1]
  rw [heq, alphaFactor_x1Family_T1Alt]; norm_num

private lemma alphaPoly_hasDerivAt (q : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (200 - s) ^ 3 * (960 + s ^ 2))
      (-5 * (200 - q) ^ 2 * (q - 8) * (q - 72)) q := by
  have hpoly : (fun s : ℝ ↦ (200 - s) ^ 3 * (960 + s ^ 2)) =
      fun s ↦ 7680000000 + (-115200000) * s + 8576000 * s ^ 2 + (-120960) * s ^ 3 +
        600 * s ^ 4 + (-1) * s ^ 5 := by
    ext s; ring
  rw [hpoly]
  convert hasDerivAt_poly5 7680000000 (-115200000) 8576000 (-120960) 600 (-1) q using 1
  ring

private lemma alphaPoly_strictAntiOn_Icc_0_8 :
    StrictAntiOn (fun q : ℝ ↦ (200 - q) ^ 3 * (960 + q ^ 2)) (Icc 0 8) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 8) (by fun_prop) (fun q hq ↦ ?_)
  rw [interior_Icc] at hq
  rw [(alphaPoly_hasDerivAt q).deriv]
  have h1 : 0 < (200 - q) ^ 2 := by nlinarith [hq.1, hq.2]
  have h23 : 0 < (q - 8) * (q - 72) := mul_pos_of_neg_of_neg (by linarith [hq.2])
    (by linarith [hq.2])
  have hfac : -5 * (200 - q) ^ 2 * (q - 8) * (q - 72) =
      -5 * ((200 - q) ^ 2 * ((q - 8) * (q - 72))) := by ring
  rw [hfac]; nlinarith [mul_pos h1 h23]

private lemma alphaPoly_strictMonoOn_Icc_8_72 :
    StrictMonoOn (fun q : ℝ ↦ (200 - q) ^ 3 * (960 + q ^ 2)) (Icc 8 72) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 8 72) (by fun_prop) (fun q hq ↦ ?_)
  rw [interior_Icc] at hq
  rw [(alphaPoly_hasDerivAt q).deriv]
  have h1 : 0 < (200 - q) ^ 2 := by nlinarith [hq.1, hq.2]
  have h23 : (q - 8) * (q - 72) < 0 := mul_neg_of_pos_of_neg (by linarith [hq.1])
    (by linarith [hq.2])
  have hfac : -5 * (200 - q) ^ 2 * (q - 8) * (q - 72) =
      5 * ((200 - q) ^ 2 * -((q - 8) * (q - 72))) := by ring
  rw [hfac]; nlinarith [mul_pos h1 (neg_pos.mpr h23)]

private lemma alphaPoly_strictAntiOn_Icc_72_200 :
    StrictAntiOn (fun q : ℝ ↦ (200 - q) ^ 3 * (960 + q ^ 2)) (Icc 72 200) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 72 200) (by fun_prop) (fun q hq ↦ ?_)
  rw [interior_Icc] at hq
  rw [(alphaPoly_hasDerivAt q).deriv]
  have h1 : 0 < (200 - q) ^ 2 := by nlinarith [hq.1, hq.2]
  have h23 : 0 < (q - 8) * (q - 72) := mul_pos (by linarith [hq.1]) (by linarith [hq.1])
  have hfac : -5 * (200 - q) ^ 2 * (q - 8) * (q - 72) =
      -5 * ((200 - q) ^ 2 * ((q - 8) * (q - 72))) := by ring
  rw [hfac]; nlinarith [mul_pos h1 h23]

/-- On $(0, T_{\mathrm{alt}}]$, $T = T_1 = 2^{3/4}$ is the unique strict minimum of
$T \mapsto \alpha_1(T)$ along `x1Family T`. -/
theorem alphaFactor_x1Family_min_at_T1 {T : ℝ} (hT0 : 0 < T) (hTle : T ≤ T1Alt) (hne : T ≠ T1) :
    alphaFactor 1 T1 (x1Family T1) < alphaFactor 1 T (x1Family T) := by
  rw [alphaFactor_x1Family (ne_of_gt T1_pos), alphaFactor_x1Family (ne_of_gt hT0)]
  have hT1_8 : T1 ^ 8 = (T1 ^ 4) ^ 2 := by ring
  have hT_8 : T ^ 8 = (T ^ 4) ^ 2 := by ring
  rw [hT1_8, hT_8, T1_pow_four]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have hq0 : 0 ≤ T ^ 4 := by positivity
  have hqle : T ^ 4 ≤ 72 := by
    calc T ^ 4 ≤ T1Alt ^ 4 := pow_le_pow_left₀ (le_of_lt hT0) hTle 4
      _ = 72 := T1Alt_pow_four
  have hqne : T ^ 4 ≠ 8 := fun h ↦ hne <|
    (pow_left_inj₀ (le_of_lt hT0) (le_of_lt T1_pos) (by norm_num : 4 ≠ 0)).mp
      (h.trans T1_pow_four.symm)
  rcases lt_or_gt_of_ne hqne with hlt | hgt
  · exact alphaPoly_strictAntiOn_Icc_0_8 ⟨hq0, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact alphaPoly_strictMonoOn_Icc_8_72 ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hgt, hqle⟩ hgt

/-- On $[T_1, 200^{1/4}]$, $T = T_{\mathrm{alt}} = 72^{1/4}$ is the unique strict local maximum of
$T \mapsto \alpha_1(T)$ along `x1Family T`. -/
theorem alphaFactor_x1Family_local_max_at_T1Alt {T : ℝ} (hT1 : T1 ≤ T) (hT4 : T ^ 4 ≤ 200)
    (hne : T ≠ T1Alt) :
    alphaFactor 1 T (x1Family T) < alphaFactor 1 T1Alt (x1Family T1Alt) := by
  have hT0 : 0 < T := lt_of_lt_of_le T1_pos hT1
  rw [alphaFactor_x1Family (ne_of_gt hT0), alphaFactor_x1Family (ne_of_gt T1Alt_pos)]
  have hTa_8 : T1Alt ^ 8 = (T1Alt ^ 4) ^ 2 := by ring
  have hT_8 : T ^ 8 = (T ^ 4) ^ 2 := by ring
  rw [hTa_8, hT_8, T1Alt_pow_four]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have hq8 : 8 ≤ T ^ 4 := by
    calc (8 : ℝ) = T1 ^ 4 := T1_pow_four.symm
      _ ≤ T ^ 4 := pow_le_pow_left₀ (le_of_lt T1_pos) hT1 4
  have hqne : T ^ 4 ≠ 72 := fun h ↦ hne <|
    (pow_left_inj₀ (le_of_lt hT0) (le_of_lt T1Alt_pos) (by norm_num : 4 ≠ 0)).mp
      (h.trans T1Alt_pow_four.symm)
  rcases lt_or_gt_of_ne hqne with hlt | hgt
  · exact alphaPoly_strictMonoOn_Icc_8_72 ⟨hq8, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact alphaPoly_strictAntiOn_Icc_72_200 ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hgt, hT4⟩ hgt

/-! ### Part 3: Section IV (Nonzero Initial Velocity) -/

/-- The deterministic ballistic trajectory $x(t) = L - |v_0| t$ reaching the origin with zero
acceleration for $v_0 < 0$. -/
def ballisticPath (L v₀ t : ℝ) : ℝ :=
  L - |v₀| * t

/-- The deterministic ballistic first-passage time $\bar{T} = L / |v_0|$. -/
noncomputable def ballisticTime (L v₀ : ℝ) : ℝ :=
  L / |v₀|

lemma ballisticPath_def (L v₀ t : ℝ) : ballisticPath L v₀ t = L - |v₀| * t := rfl

lemma ballisticTime_def (L v₀ : ℝ) : ballisticTime L v₀ = L / |v₀| := rfl

/-- The deterministic ballistic trajectory has zero action. -/
theorem action_ballisticPath (D L v₀ : ℝ) :
    action D (ballisticTime L v₀) (ballisticPath L v₀) = 0 := by
  rw [action_def]
  have hpoly : ballisticPath L v₀ =
      fun s ↦ L + (-|v₀|) * s + 0 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
    ext s; rw [ballisticPath_def]; ring
  have hd2 : ∀ t, iteratedDeriv 2 (ballisticPath L v₀) t = 0 := fun t ↦ by
    rw [hpoly, iteratedDeriv_two_poly4]; ring
  simp [hd2]

/-- Exact first-passage functional on the deterministic ballistic trajectory:
$\bar{A} = \int_0^{\bar{T}} (L - |v_0| t)^n\,dt = \frac{L^{n+1}}{(n+1)|v_0|}$. -/
theorem firstPassageFunctional_ballisticPath {n L v₀ : ℝ}
    (hn : 0 ≤ n) (hL : 0 < L) (hv₀ : v₀ ≠ 0) :
    firstPassageFunctional n (ballisticTime L v₀) (ballisticPath L v₀) =
      L ^ (n + 1) / ((n + 1) * |v₀|) := by
  rw [firstPassageFunctional_def, ballisticTime_def]
  have ha_ne : |v₀| ≠ 0 := abs_ne_zero.mpr hv₀
  have hsub1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := L / |v₀|)
    (f := fun u : ℝ ↦ (L - u) ^ n) ha_ne
  simp only [mul_zero, mul_div_cancel₀ L ha_ne, smul_eq_mul] at hsub1
  have h1 : ∫ t in (0 : ℝ)..(L / |v₀|), (ballisticPath L v₀ t) ^ n =
      |v₀|⁻¹ * ∫ u in (0 : ℝ)..L, (L - u) ^ n := by
    simpa only [ballisticPath_def] using hsub1
  rw [h1]
  have hsub2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := L)
    (f := fun w : ℝ ↦ w ^ n) L
  simp only [sub_self, sub_zero] at hsub2
  rw [hsub2, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < n)),
    Real.zero_rpow (by linarith : n + 1 ≠ 0), sub_zero]
  field_simp [ha_ne, (by linarith : n + 1 ≠ 0)]

/-- The $n = 0$ optimal path for arbitrary initial velocity $v_0$,
$x(t) = L + v_0 t - \frac{3(L + v_0 T) t^2}{2 T^2} + \frac{(L + v_0 T) t^3}{2 T^3}$. -/
noncomputable def x0Vel (L v₀ T t : ℝ) : ℝ :=
  L + v₀ * t - 3 * (L + v₀ * T) * t ^ 2 / (2 * T ^ 2) + (L + v₀ * T) * t ^ 3 / (2 * T ^ 3)

lemma x0Vel_def (L v₀ T t : ℝ) :
    x0Vel L v₀ T t =
      L + v₀ * t - 3 * (L + v₀ * T) * t ^ 2 / (2 * T ^ 2) +
        (L + v₀ * T) * t ^ 3 / (2 * T ^ 3) := rfl

private lemma x0Vel_eq_poly4 (L v₀ T : ℝ) :
    x0Vel L v₀ T = fun s ↦ L + v₀ * s + (-(3 * (L + v₀ * T) / (2 * T ^ 2))) * s ^ 2 +
      ((L + v₀ * T) / (2 * T ^ 3)) * s ^ 3 + 0 * s ^ 4 := by
  ext s; rw [x0Vel_def]; ring

/-- Smoothness of `x0Vel L v₀ T`. -/
theorem x0Vel_contDiff (L v₀ T : ℝ) : ContDiff ℝ ⊤ (x0Vel L v₀ T) := by
  unfold x0Vel; fun_prop

/-- First derivative of `x0Vel L v₀ T`. -/
theorem deriv_x0Vel (L v₀ T t : ℝ) :
    deriv (x0Vel L v₀ T) t =
      v₀ - 3 * (L + v₀ * T) * t / T ^ 2 + 3 * (L + v₀ * T) * t ^ 2 / (2 * T ^ 3) := by
  rw [x0Vel_eq_poly4, deriv_poly4]; ring

/-- Second derivative of `x0Vel L v₀ T`. -/
theorem iteratedDeriv_two_x0Vel (L v₀ T t : ℝ) :
    iteratedDeriv 2 (x0Vel L v₀ T) t =
      -(3 * (L + v₀ * T) / T ^ 2) + 3 * (L + v₀ * T) * t / T ^ 3 := by
  rw [x0Vel_eq_poly4, iteratedDeriv_two_poly4]; ring

/-- Third derivative of `x0Vel L v₀ T`. -/
theorem iteratedDeriv_three_x0Vel (L v₀ T t : ℝ) :
    iteratedDeriv 3 (x0Vel L v₀ T) t = 3 * (L + v₀ * T) / T ^ 3 := by
  rw [x0Vel_eq_poly4, iteratedDeriv_three_poly4]; ring

/-- Fourth derivative of `x0Vel L v₀ T` vanishes identically. -/
theorem iteratedDeriv_four_x0Vel (L v₀ T t : ℝ) :
    iteratedDeriv 4 (x0Vel L v₀ T) t = 0 := by
  rw [x0Vel_eq_poly4, iteratedDeriv_four_poly4]; ring

/-- Initial position of `x0Vel L v₀ T`: $x(0) = L$. -/
theorem x0Vel_zero (L v₀ T : ℝ) : x0Vel L v₀ T 0 = L := by
  simp [x0Vel_def]

/-- Initial velocity of `x0Vel L v₀ T`: $\dot{x}(0) = v_0$. -/
theorem deriv_x0Vel_zero (L v₀ T : ℝ) : deriv (x0Vel L v₀ T) 0 = v₀ := by
  simp [deriv_x0Vel]

/-- Final position of `x0Vel L v₀ T`: $x(T) = 0$. -/
theorem x0Vel_at_T {L v₀ T : ℝ} (hT : T ≠ 0) : x0Vel L v₀ T T = 0 := by
  rw [x0Vel_def]; field_simp [hT]; ring

/-- Natural boundary condition for `x0Vel L v₀ T`: $\ddot{x}(T) = 0$. -/
theorem iteratedDeriv_two_x0Vel_at_T {L v₀ T : ℝ} (hT : T ≠ 0) :
    iteratedDeriv 2 (x0Vel L v₀ T) T = 0 := by
  rw [iteratedDeriv_two_x0Vel]; field_simp [hT]; ring

/-- Global optimality of `x0Vel L v₀ T`: for $D > 0$ and $T > 0$, among all $C^2$ trajectories
with $y(0) = L$, $\dot{y}(0) = v_0$, and $y(T) = 0$, `x0Vel L v₀ T` globally minimizes the action
$S[y]$, with equality if and only if $y = x$ on $[0, T]$. -/
theorem x0Vel_global_minimizer {D L v₀ T : ℝ} (hD : 0 < D) (hT : 0 < T) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hy0 : y 0 = L) (hy0' : deriv y 0 = v₀) (hyT : y T = 0) :
    action D T (x0Vel L v₀ T) ≤ action D T y ∧
      (action D T y = action D T (x0Vel L v₀ T) ↔ ∀ t ∈ Icc 0 T, y t = x0Vel L v₀ T t) := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hmin := integral_accel_sq_minimizer_of_cubic hT
    ((x0Vel_contDiff L v₀ T).of_le (by norm_num)) hy
    (fun t _ ↦ iteratedDeriv_four_x0Vel L v₀ T t)
    (iteratedDeriv_two_x0Vel_at_T hT_ne)
    (by rw [hy0, x0Vel_zero]) (by rw [hy0', deriv_x0Vel_zero]) (by rw [hyT, x0Vel_at_T hT_ne])
  rw [action_def, action_def]
  have hc : 0 < 1 / (4 * D) := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hmin.1 (le_of_lt hc),
    ⟨fun h ↦ hmin.2.mp (mul_left_cancel₀ (ne_of_gt hc) h), fun h ↦ by rw [hmin.2.mpr h]⟩⟩

/-- Exact positivity criterion for `x0Vel L v₀ T` on $(0, T)$: for $L > 0$ and $T > 0$,
$x(t) > 0$ on $(0, T)$ if and only if $3 L + v_0 T \ge 0$. -/
theorem x0Vel_positiveOnOpen_iff {L v₀ T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    PositiveOnOpen T (x0Vel L v₀ T) ↔ 0 ≤ 3 * L + v₀ * T := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hfac : ∀ u : ℝ, x0Vel L v₀ T (T * u) =
      (1 - u) * ((3 * L + v₀ * T) / 2 - (L + v₀ * T) * (1 - u) ^ 2 / 2) := by
    intro u; rw [x0Vel_def]; field_simp [hT_ne]; ring
  constructor
  · intro hpos
    by_contra hneg
    push Not at hneg
    set a := -(3 * L + v₀ * T)
    have ha : 0 < a := by linarith
    have hden : 0 < 2 * L + a := by linarith
    set s := a / (2 * (2 * L + a))
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by rw [div_lt_one (by linarith)]; linarith
    have ht : T * (1 - s) ∈ Ioo 0 T := ⟨mul_pos hT (sub_pos.mpr hs1), by nlinarith⟩
    have hval := hpos (T * (1 - s)) ht
    rw [hfac (1 - s)] at hval
    have h1 : 1 - (1 - s) = s := by ring
    rw [h1] at hval
    have hlin : (3 * L + v₀ * T) / 2 - (L + v₀ * T) * s ^ 2 / 2 =
        (-a + (2 * L + a) * s ^ 2) / 2 := by simp only [a]; ring
    rw [hlin] at hval
    have hsq : (2 * L + a) * s ^ 2 < a := by
      have hs2 : s ^ 2 < s := by nlinarith
      have hmul : (2 * L + a) * s = a / 2 := by
        simp only [s]; field_simp [ne_of_gt hden]
      nlinarith
    nlinarith
  · intro hcond t ht
    set u := t / T
    have hu0 : 0 < u := div_pos ht.1 hT
    have hu1 : u < 1 := (div_lt_one hT).mpr ht.2
    have htu : t = T * u := (mul_div_cancel₀ t hT_ne).symm
    rw [htu, hfac u]
    have h1 : 0 < 1 - u := sub_pos.mpr hu1
    have hinner : 0 < (3 * L + v₀ * T) / 2 - (L + v₀ * T) * (1 - u) ^ 2 / 2 := by
      have hrew : (3 * L + v₀ * T) / 2 - (L + v₀ * T) * (1 - u) ^ 2 / 2 =
          (3 * L + v₀ * T) * (1 - (1 - u) ^ 2) / 2 + L * (1 - u) ^ 2 := by ring
      rw [hrew]
      have h1u : 0 < 1 - (1 - u) ^ 2 := by nlinarith
      have hterm1 : 0 ≤ (3 * L + v₀ * T) * (1 - (1 - u) ^ 2) / 2 := by positivity
      have hterm2 : 0 < L * (1 - u) ^ 2 := by positivity
      linarith
    exact mul_pos h1 hinner

/-- Exact action of the nonzero-velocity $n = 0$ optimal path:
$S[x] = \frac{3 (L + v_0 T)^2}{4 D T^3}$. -/
theorem action_x0Vel {D L v₀ T : ℝ} (hD : 0 < D) (hT : T ≠ 0) :
    action D T (x0Vel L v₀ T) = 3 * (L + v₀ * T) ^ 2 / (4 * D * T ^ 3) := by
  have hD_ne : D ≠ 0 := ne_of_gt hD
  rw [action_def]
  set c := L + v₀ * T
  have hfun : (fun t ↦ (iteratedDeriv 2 (x0Vel L v₀ T) t) ^ 2) =
      fun t ↦ 9 * c ^ 2 / T ^ 4 + (-(18 * c ^ 2 / T ^ 5)) * t + (9 * c ^ 2 / T ^ 6) * t ^ 2 +
        0 * t ^ 3 + 0 * t ^ 4 := by
    ext t; rw [iteratedDeriv_two_x0Vel]; simp only [c]; field_simp [hT]; ring
  rw [hfun, integral_poly4]
  simp only [c]; field_simp [hD_ne, hT]; ring

/-- For nonpositive initial velocity $v_0 \le 0$, the action takes the form
$S = \frac{3 (L - |v_0| T)^2}{4 D T^3}$. -/
theorem action_x0Vel_of_nonpos {D L v₀ T : ℝ} (hD : 0 < D) (hv₀ : v₀ ≤ 0) (hT : T ≠ 0) :
    action D T (x0Vel L v₀ T) = 3 * (L - |v₀| * T) ^ 2 / (4 * D * T ^ 3) := by
  rw [action_x0Vel hD hT, abs_of_nonpos hv₀]; ring

/-- For $v_0 < 0$ and $L \neq 0$, the action vanishes at the deterministic ballistic
first-passage time $\bar{T} = L / |v_0|$. -/
theorem action_x0Vel_ballisticTime {D L v₀ : ℝ} (hD : 0 < D) (hL : L ≠ 0) (hv₀ : v₀ < 0) :
    action D (ballisticTime L v₀) (x0Vel L v₀ (ballisticTime L v₀)) = 0 := by
  have ha_ne : |v₀| ≠ 0 := abs_ne_zero.mpr (ne_of_lt hv₀)
  have hT_ne : ballisticTime L v₀ ≠ 0 := div_ne_zero hL ha_ne
  rw [action_x0Vel_of_nonpos hD (le_of_lt hv₀) hT_ne, ballisticTime_def, mul_div_cancel₀ L ha_ne]
  simp

/-- At $v_0 = 0$, the nonzero-velocity action reduces to $3 L^2 / (4 D T^3)$. -/
theorem action_x0Vel_zero {D L T : ℝ} (hD : 0 < D) (hT : T ≠ 0) :
    action D T (x0Vel L 0 T) = 3 * L ^ 2 / (4 * D * T ^ 3) := by
  rw [action_x0Vel hD hT]; ring

end Papers.arxiv_2302_04029
