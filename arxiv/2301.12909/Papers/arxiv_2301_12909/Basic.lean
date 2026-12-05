module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Substantial
public import PaperLib.Analysis.LaplaceTransform.StretchedExpLaplace
public import PaperLib.Analysis.PDE.TorusHeatMonotonicity
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MainardiWright
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Model Problem, DNWR Formulation, Laplace Estimates, and 1D Dirichlet Sine Heat Kernel

Formalizes the foundational PDE models, Laplace transform tools, $L^\infty$ strip norms,
auxiliary kernel estimates, and 1D Dirichlet sine heat kernel bounds from
Sana--Mandal (`arXiv:2301.12909v1`):

1. **Model problem and DNWR formulation** (`Model_Problem_and_Algorithms.tex`,
   `\eqref{model_problem}`, `\eqref{DNWRe1}`--`\eqref{DNWRe2}`): `caputoTimeDeriv`,
   `IsCaputoDiffusionSolution1D`, `IsCaputoDiffusionSolution2D`, `IsDNWRIterate1D`, unilateral
   Laplace transforms `realLaplace` / `complexLaplace`, and the Caputo--Laplace bridge
   `realLaplace_caputoDerivOrder` and `realLaplace_caputoTimeDeriv`.
2. **$L^\infty(0, T)$ and strip $L^\infty((0, T) \times (0, \pi))$ norms**: `linftyNorm`,
   `linftyStripNorm`, and their boundedness, slice, monotonicity, and triangle-inequality APIs.
3. **`SimpleLaplaceLemma` (i)--(iii)** (`Lemmas.tex:4-15`) on `TauCeti.causalConv` and
   `MeasureTheory.CausalKernelMeasure`.
4. **`invL_expLemma` (i)--(ii)** (`Lemmas.tex:18-33`) via `verticalLineIntegral` and
   `Real.mWright`.
5. **1D Dirichlet sine heat kernel on `(0, π)` and `estimate_2`** (`Proof_DNWR2D.tex:8-13`):
   `dirichletSineHeatKernel`, cosine-to-sine series `dirichletSineHeatKernel_eq_tsum_sin`,
   nonnegativity on `[0, π]^2`, $L^1$ contraction `integral_abs_dirichletSineHeatKernel_Ioc_le_one`,
   and both `estimate_2_fixed_time` and `estimate_2_literal`.
6. **Non-vacuity witnesses** for `linftyNorm`, `dirichletSineHeatKernel`, `caputoTimeDeriv`, and
   `IsCaputoDiffusionSolution1D`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2301_12909

/-! ### 1. Model Problem, DNWR Algorithm, and Caputo--Laplace Bridge -/

/-- Fractional/integer time derivative $\partial_t^{2\nu} f(t)$ for $0 < \nu \le 1$: uses
`MeasureTheory.caputoDerivOrder 1 (2 * ν)` on $(0, 1)$, `iteratedDeriv 1` at $\nu = 1/2$,
`MeasureTheory.caputoDerivOrder 2 (2 * ν)` on $(1, 2)$, and `iteratedDeriv 2` at $\nu = 1$. -/
@[expose] def caputoTimeDeriv (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 2 * ν < 1 then MeasureTheory.caputoDerivOrder 1 (2 * ν) 0 f t
  else if 2 * ν = 1 then iteratedDeriv 1 f t
  else if 2 * ν < 2 then MeasureTheory.caputoDerivOrder 2 (2 * ν) 0 f t
  else iteratedDeriv 2 f t

/-- Definitional unfolding of `caputoTimeDeriv`. -/
lemma caputoTimeDeriv_def (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv ν f t =
      if 2 * ν < 1 then MeasureTheory.caputoDerivOrder 1 (2 * ν) 0 f t
      else if 2 * ν = 1 then iteratedDeriv 1 f t
      else if 2 * ν < 2 then MeasureTheory.caputoDerivOrder 2 (2 * ν) 0 f t
      else iteratedDeriv 2 f t := rfl

/-- In the sub-diffusion regime `ν < 1 / 2`, `caputoTimeDeriv` uses `caputoDerivOrder 1`. -/
lemma caputoTimeDeriv_of_lt_half {ν : ℝ} (hν : ν < 1 / 2) (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv ν f t = MeasureTheory.caputoDerivOrder 1 (2 * ν) 0 f t := by
  rw [caputoTimeDeriv_def, ite_eq_left (by linarith)]

/-- At `ν = 1 / 2`, `caputoTimeDeriv` reduces to the first classical derivative `deriv f t`. -/
lemma caputoTimeDeriv_half (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv (1 / 2) f t = deriv f t := by
  rw [caputoTimeDeriv_def, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    iteratedDeriv_one]

/-- In the diffusion-wave regime `1 / 2 < ν < 1`, `caputoTimeDeriv` uses
`caputoDerivOrder 2`. -/
lemma caputoTimeDeriv_of_half_lt_lt_one {ν : ℝ} (h1 : 1 / 2 < ν) (h2 : ν < 1)
    (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv ν f t = MeasureTheory.caputoDerivOrder 2 (2 * ν) 0 f t := by
  rw [caputoTimeDeriv_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_left (by linarith)]

/-- At `ν = 1`, `caputoTimeDeriv` reduces to `iteratedDeriv 2 f t`. -/
@[simp]
lemma caputoTimeDeriv_one (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv 1 f t = iteratedDeriv 2 f t := by
  rw [caputoTimeDeriv_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]

/-- 1D version of the Caputo fractional diffusion equation `\eqref{model_problem}` on
$(a, b) \times (0, T)$ with diffusion coefficient $\kappa$, forcing $f$, Dirichlet boundary data
$g_0, g_1$, and initial value $u_0$. -/
@[expose] def IsCaputoDiffusionSolution1D (ν T a b : ℝ) (κ f : ℝ → ℝ → ℝ)
    (g₀ g₁ u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
    caputoTimeDeriv ν (fun τ ↦ u x τ) t =
      deriv (fun ξ ↦ κ ξ t * deriv (fun z ↦ u z t) ξ) x + f x t) ∧
  (∀ t ∈ Ioo 0 T, u a t = g₀ t ∧ u b t = g₁ t) ∧
  (∀ x ∈ Ioo a b, u x 0 = u₀ x)

/-- 2D version of `\eqref{model_problem}` on the rectangle $(a, b) \times (c, d) \times (0, T)$
with diffusion coefficient $\kappa$, forcing $f$, Dirichlet boundary data $g$, and initial
value $u_0$. -/
@[expose] def IsCaputoDiffusionSolution2D (ν T a b c d : ℝ) (κ f g : ℝ → ℝ → ℝ → ℝ)
    (u₀ : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, ∀ t ∈ Ioo 0 T,
    caputoTimeDeriv ν (fun τ ↦ u x y τ) t =
      deriv (fun ξ ↦ κ ξ y t * deriv (fun z ↦ u z y t) ξ) x +
      deriv (fun η ↦ κ x η t * deriv (fun w ↦ u x w t) η) y + f x y t) ∧
  (∀ y ∈ Icc c d, ∀ t ∈ Ioo 0 T, u a y t = g a y t ∧ u b y t = g b y t) ∧
  (∀ x ∈ Icc a b, ∀ t ∈ Ioo 0 T, u x c t = g x c t ∧ u x d t = g x d t) ∧
  (∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, u x y 0 = u₀ x y)

/-- One step of the 1D DNWR algorithm `\eqref{DNWRe1}`--`\eqref{DNWRe2}` and
`\eqref{DNWR3}`--`\eqref{DNWR4}` on $N \ge 1$ subdomains with partition $x_0 < \dots < x_N$,
middle index `mid = (N - 1) / 2` (`⌈N / 2⌉` in 1-based indexing), and per-interface relaxation
parameters `θ : Fin (N - 1) → ℝ` (uniform `fun _ ↦ θ₀` in `\eqref{DNWRe2}`). Uses one-sided
subdomain-within derivatives `derivWithin _ (Icc (x r.castSucc) (x r.succ))` for interface
conormal flux matching `κ_i ∂_x u_i = κ_{i±1} ∂_x u_{i±1}`, aligning the left Dirichlet index
with `u_i^{(k)}` as in `Proof_DNWR.tex` and `Appendix.tex` (`Model_Problem_and_Algorithms.tex`
prints `u_{i-1}^{(k)}`). -/
@[expose] def IsDNWRIterate1D {N : ℕ} (hN : 0 < N) (ν T : ℝ) (θ : Fin (N - 1) → ℝ)
    (x : Fin (N + 1) → ℝ) (κ : Fin N → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (g₀ g₁ u₀ : ℝ → ℝ)
    (ψ ψ_next : Fin (N - 1) → ℝ → ℝ) (u : Fin N → ℝ → ℝ → ℝ) : Prop :=
  let mid : ℕ := (N - 1) / 2
  (∀ (i : Fin N) (ξ : ℝ) (_ : ξ ∈ Ioo (x i.castSucc) (x i.succ)) (t : ℝ) (_ : t ∈ Ioo 0 T),
    caputoTimeDeriv ν (fun τ ↦ u i ξ τ) t =
      deriv (fun z ↦ κ i z t * deriv (fun w ↦ u i w t) z) ξ + f ξ t) ∧
  (∀ (i : Fin N) (ξ : ℝ) (_ : ξ ∈ Ioo (x i.castSucc) (x i.succ)),
    u i ξ 0 = u₀ ξ) ∧
  (∀ t ∈ Ioo 0 T,
    u ⟨0, hN⟩ (x 0) t = g₀ t ∧
    u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (x ⟨N, Nat.lt_succ_self N⟩) t = g₁ t) ∧
  (∀ (i : Fin N) (t : ℝ) (_ : t ∈ Ioo 0 T),
    (i.val < mid →
      (∀ (hi0 : 0 < i.val),
        u i (x i.castSucc) t =
          ψ ⟨i.val - 1, Nat.sub_lt_left_of_lt_add hi0 (by omega)⟩ t) ∧
      (∀ (hi1 : i.val + 1 < N),
        κ i (x i.succ) t *
          derivWithin (fun z ↦ u i z t) (Icc (x i.castSucc) (x i.succ)) (x i.succ) =
          κ ⟨i.val + 1, hi1⟩ (x i.succ) t *
            derivWithin (fun z ↦ u ⟨i.val + 1, hi1⟩ z t)
              (Icc (x (⟨i.val + 1, hi1⟩ : Fin N).castSucc)
                (x (⟨i.val + 1, hi1⟩ : Fin N).succ)) (x i.succ))) ∧
    (i.val = mid →
      (∀ (hi0 : 0 < i.val),
        u i (x i.castSucc) t =
          ψ ⟨i.val - 1, Nat.sub_lt_left_of_lt_add hi0 (by omega)⟩ t) ∧
      (∀ (hi1 : i.val + 1 < N),
        u i (x i.succ) t = ψ ⟨i.val, Nat.lt_sub_of_add_lt hi1⟩ t)) ∧
    (mid < i.val →
      (∀ (hi0 : 0 < i.val),
        κ i (x i.castSucc) t *
          derivWithin (fun z ↦ u i z t) (Icc (x i.castSucc) (x i.succ)) (x i.castSucc) =
          κ ⟨i.val - 1, lt_trans (Nat.pred_lt hi0.ne') i.isLt⟩ (x i.castSucc) t *
            derivWithin
              (fun z ↦ u ⟨i.val - 1, lt_trans (Nat.pred_lt hi0.ne') i.isLt⟩ z t)
              (Icc (x (⟨i.val - 1, lt_trans (Nat.pred_lt hi0.ne') i.isLt⟩ : Fin N).castSucc)
                (x (⟨i.val - 1, lt_trans (Nat.pred_lt hi0.ne') i.isLt⟩ : Fin N).succ))
              (x i.castSucc)) ∧
      (∀ (hi1 : i.val + 1 < N),
        u i (x i.succ) t = ψ ⟨i.val, Nat.lt_sub_of_add_lt hi1⟩ t))) ∧
  (∀ (j : Fin (N - 1)) (t : ℝ) (_ : t ∈ Ioo 0 T),
    have hj1 : j.val + 1 < N := by omega
    if j.val < mid then
      ψ_next j t = θ j * u ⟨j.val, lt_trans j.isLt (Nat.sub_lt hN zero_lt_one)⟩
        (x ⟨j.val + 1, Nat.lt_succ_of_lt hj1⟩) t + (1 - θ j) * ψ j t
    else
      ψ_next j t = θ j * u ⟨j.val + 1, hj1⟩
        (x ⟨j.val + 1, Nat.lt_succ_of_lt hj1⟩) t + (1 - θ j) * ψ j t)

/-- Real unilateral Laplace transform $\mathcal{L}\{f\}(s) = \int_0^\infty e^{-s t} f(t)\,dt$. -/
@[expose] def realLaplace (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t

/-- Definitional unfolding of `realLaplace`. -/
lemma realLaplace_def (f : ℝ → ℝ) (s : ℝ) :
    realLaplace f s = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t := rfl

/-- Complex unilateral Laplace transform `PaleyWiener.oneSidedLaplace`. -/
abbrev complexLaplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  PaleyWiener.oneSidedLaplace f z

/-- Lifting compatibility between `realLaplace` and `complexLaplace`. -/
lemma complexLaplace_ofReal (f : ℝ → ℝ) (s : ℝ) :
    complexLaplace (fun t ↦ (f t : ℂ)) (s : ℂ) = (realLaplace f s : ℂ) := by
  rw [complexLaplace, PaleyWiener.oneSidedLaplace_def, realLaplace_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma integrableOn_deriv_Ioc_of_laplace {h : ℝ → ℝ} {s t : ℝ} (hs : 0 < s)
    (hh' : IntegrableOn (fun u ↦ Real.exp (-s * u) * deriv h u) (Ioi 0) volume) :
    IntegrableOn (deriv h) (Ioc 0 t) volume := by
  have hsub : IntegrableOn (fun u ↦ Real.exp (-s * u) * deriv h u) (Ioc 0 t) volume :=
    hh'.mono_set Ioc_subset_Ioi_self
  have hmeas : AEStronglyMeasurable (deriv h) (volume.restrict (Ioc 0 t)) := by
    have hexp_meas : AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (s * u))
        (volume.restrict (Ioc 0 t)) :=
      Continuous.aestronglyMeasurable (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (s * u))
    refine (hexp_meas.mul hsub.aestronglyMeasurable).congr ?_
    filter_upwards with u
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  refine (hsub.norm.const_mul (Real.exp (s * t))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hexp_le : Real.exp (s * u) ≤ Real.exp (s * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hs.le)
  have heq : deriv h u = Real.exp (s * u) * (Real.exp (-s * u) * deriv h u) := by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  conv_lhs => rw [heq]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)

private lemma eq_integral_deriv_Ioc_of_tendsto {h : ℝ → ℝ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hdiff : ∀ u > 0, DifferentiableAt ℝ h u) (h0 : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hh' : IntegrableOn (fun u ↦ Real.exp (-s * u) * deriv h u) (Ioi 0) volume) :
    h t = ∫ u in Ioc 0 t, deriv h u := by
  have hint_Ioc : IntegrableOn (deriv h) (Ioc 0 t) volume :=
    integrableOn_deriv_Ioc_of_laplace hs hh'
  let seq : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ div_pos ht (by positivity)
  have hseq_lt : ∀ n : ℕ, seq n < t := fun n ↦ by
    dsimp [seq]
    exact div_lt_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq_tend : Tendsto seq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hseq_pos⟩
    have h0' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div, Nat.cast_add, add_assoc,
        show (1 : ℝ) + 1 = 2 by norm_num] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [seq, div_eq_mul_inv, mul_comm] using h0'.const_mul t
  have h_ftc : ∀ n : ℕ, h t - h (seq n) =
      ∫ u in Ioc 0 t, (Ioc (seq n) t).indicator (deriv h) u := fun n ↦ by
    have hIoc_sub : Ioc (seq n) t ⊆ Ioc 0 t := Ioc_subset_Ioc_left (hseq_pos n).le
    have hint_n : IntervalIntegrable (deriv h) volume (seq n) t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hseq_lt n).le).mpr
        (hint_Ioc.mono_set hIoc_sub)
    have hderiv_n : ∀ u ∈ uIcc (seq n) t, HasDerivAt h (deriv h u) u := fun u hu ↦ by
      rw [uIcc_of_le (hseq_lt n).le] at hu
      exact (hdiff u ((hseq_pos n).trans_le hu.1)).hasDerivAt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_n hint_n,
      intervalIntegral.integral_of_le (hseq_lt n).le]
    conv_lhs => rw [← inter_eq_right.mpr hIoc_sub, ← setIntegral_indicator measurableSet_Ioc]
  have h_lim_rhs : Tendsto (fun n : ℕ ↦ ∫ u in Ioc 0 t, (Ioc (seq n) t).indicator (deriv h) u)
      atTop (𝓝 (∫ u in Ioc 0 t, deriv h u)) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖deriv h u‖)
      (fun n ↦ hint_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc)
      hint_Ioc.norm (fun n ↦ ?_) ?_
    · filter_upwards with u
      by_cases hu : u ∈ Ioc (seq n) t <;> simp [hu]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hev : ∀ᶠ n in atTop, seq n < u :=
        (tendsto_nhdsWithin_iff.mp hseq_tend).1 (Iio_mem_nhds hu.1)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      have hmem : u ∈ Ioc (seq n) t := ⟨hn, hu.2⟩
      exact (indicator_of_mem hmem (deriv h)).symm
  have h_lim_lhs : Tendsto (fun n : ℕ ↦ h t - h (seq n)) atTop (𝓝 (h t)) := by
    simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub (h0.comp hseq_tend)
  exact tendsto_nhds_unique (h_lim_lhs.congr fun n ↦ h_ftc n) h_lim_rhs

private lemma integrableOn_exp_neg_mul_of_deriv {h : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ h t) (h0 : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hh' : IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv h t) (Ioi 0) volume) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * h t) (Ioi 0) volume := by
  have hcont : ContinuousOn h (Ioi 0) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-s * t) * h t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop :
      Continuous fun t : ℝ ↦ Real.exp (-s * t))).mul hcont).aestronglyMeasurable
      measurableSet_Ioi
  have h_abs_meas : AEStronglyMeasurable (fun u ↦ |deriv h u|) (volume.restrict (Ioi 0)) := by
    have hmul : AEStronglyMeasurable (fun u ↦ Real.exp (s * u) * (Real.exp (-s * u) * deriv h u))
        (volume.restrict (Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop :
        Continuous fun u : ℝ ↦ Real.exp (s * u))).mul hh'.aestronglyMeasurable
    exact (hmul.congr (ae_of_all _ fun u ↦ by
      dsimp only
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul])).norm
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 ≤ p.1 then ENNReal.ofReal (Real.exp (-s * p.1) * |deriv h p.2|) else 0
  have hG_meas : AEMeasurable G
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hexp_m : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t))
        (volume.restrict (Ioi 0)) :=
      Continuous.aestronglyMeasurable (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t))
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-s * p.1) * |deriv h p.2|))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      AEMeasurable.ennreal_ofReal (hexp_m.comp_fst.mul h_abs_meas.comp_snd).aemeasurable
    have hm : Measurable fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then h1.mk _ p else 0 :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        h1.measurable_mk measurable_const
    refine hm.aemeasurable.congr ?_
    filter_upwards [h1.ae_eq_mk] with p hp
    by_cases hle : p.2 ≤ p.1
    · simp only [G, hle, ↓reduceIte]; exact hp.symm
    · simp only [G, hle, ↓reduceIte]
  have h_pt_bound : ∀ t ∈ Ioi (0 : ℝ), ‖Real.exp (-s * t) * h t‖ₑ ≤
      ∫⁻ u in Ioi (0 : ℝ), G (t, u) := fun t ht ↦ by
    have hft := eq_integral_deriv_Ioc_of_tendsto hs ht hdiff h0 hh'
    have h_abs_int : IntegrableOn (fun u ↦ |deriv h u|) (Ioc 0 t) volume :=
      (integrableOn_deriv_Ioc_of_laplace hs hh').norm
    have hle_real : |Real.exp (-s * t) * h t| ≤
        Real.exp (-s * t) * ∫ u in Ioc 0 t, |deriv h u| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [hft]
      have hle_int := norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 t)) (deriv h)
      simpa only [Real.norm_eq_abs] using hle_int
    have hle_enn : ‖Real.exp (-s * t) * h t‖ₑ ≤
        ENNReal.ofReal (Real.exp (-s * t) * ∫ u in Ioc 0 t, |deriv h u|) := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hle_real
    refine hle_enn.trans_eq ?_
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h_abs_int.const_mul _)
      (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu0 : 0 < u
    · by_cases hut : u ≤ t <;> simp [G, hu0, hut]
    · have hnot : u ∉ Ioc 0 t := fun h ↦ hu0 h.1
      simp [hu0, hnot]
  have h_inner : ∀ u ∈ Ioi (0 : ℝ), (∫⁻ t in Ioi (0 : ℝ), G (t, u)) =
      ENNReal.ofReal s⁻¹ * ‖Real.exp (-s * u) * deriv h u‖ₑ := fun u (hu : 0 < u) ↦ by
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi u) volume :=
      integrableOn_exp_mul_Ioi (a := -s) (neg_neg_iff_pos.mpr hs) u
    have hval : ∫ t in Ioi u, Real.exp (-s * t) = Real.exp (-s * u) / s := by
      simpa [neg_mul, div_neg, neg_div] using
        integral_exp_mul_Ioi (a := -s) (neg_neg_iff_pos.mpr hs) u
    have h_eq_ind : (fun t : ℝ ↦ G (t, u)) =
        (Ici u).indicator
          (fun t ↦ ENNReal.ofReal (Real.exp (-s * t)) * ENNReal.ofReal |deriv h u|) := by
      ext t
      by_cases hut : u ≤ t
      · simp [G, hut, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · simp [G, hut]
    rw [h_eq_ind, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have h_inter : Ici u ∩ Ioi (0 : ℝ) = Ici u := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu.trans_le h⟩⟩
    have hexp_m : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)) :=
      (Continuous.measurable
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t))).ennreal_ofReal
    rw [h_inter, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, lintegral_mul_const _ hexp_m,
      ← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hval, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hs.le),
      show Real.exp (-s * u) / s * |deriv h u| = s⁻¹ * |Real.exp (-s * u) * deriv h u| by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring,
      ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ← Real.eNorm_eq_ofReal_abs]
  have hfin : HasFiniteIntegral (fun t ↦ Real.exp (-s * t) * h t) (volume.restrict (Ioi 0)) := by
    rw [HasFiniteIntegral]
    calc (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-s * t) * h t‖ₑ)
        ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), G (t, u) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ h_pt_bound)
      _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G (t, u) :=
          lintegral_lintegral_swap (f := fun t u ↦ G (t, u)) hG_meas
      _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal s⁻¹ * ‖Real.exp (-s * u) * deriv h u‖ₑ :=
          setLIntegral_congr_fun measurableSet_Ioi h_inner
      _ = ENNReal.ofReal s⁻¹ * ∫⁻ u in Ioi (0 : ℝ), ‖Real.exp (-s * u) * deriv h u‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh'.hasFiniteIntegral
  exact ⟨hmeas, hfin⟩

private lemma integrableOn_exp_neg_mul_iteratedDeriv {f : ℝ → ℝ} {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ k < m, ∀ t > (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k f) t)
    (h0 : ∀ k < m, Tendsto (iteratedDeriv k f) (𝓝[>] 0) (𝓝 0))
    (hfm : IntegrableOn (fun t ↦ Real.exp (-s * t) * iteratedDeriv m f t) (Ioi 0) volume) :
    ∀ k ≤ m, IntegrableOn (fun t ↦ Real.exp (-s * t) * iteratedDeriv k f t) (Ioi 0) volume := by
  have key : ∀ d ≤ m,
      IntegrableOn (fun t ↦ Real.exp (-s * t) * iteratedDeriv (m - d) f t) (Ioi 0) volume := by
    intro d hd
    induction d with
    | zero => simpa using hfm
    | succ d ih =>
      have hk_lt : m - (d + 1) < m := by omega
      have ih' := ih (Nat.le_of_succ_le hd)
      have hsucc : iteratedDeriv (m - (d + 1) + 1) f = iteratedDeriv (m - d) f := by
        rw [show m - (d + 1) + 1 = m - d by omega]
      refine integrableOn_exp_neg_mul_of_deriv hs (hdiff _ hk_lt) (h0 _ hk_lt) ?_
      simpa only [← iteratedDeriv_succ, hsucc] using ih'
  intro k hk
  simpa only [Nat.sub_sub_self hk] using key (m - k) (Nat.sub_le m k)

/-- Laplace transform of `iteratedDeriv k f` for `k ≤ m` under vanishing initial limits up to
order `m - 1`. -/
theorem realLaplace_iteratedDeriv {f : ℝ → ℝ} {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ k < m, ∀ t > (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k f) t)
    (h0 : ∀ k < m, Tendsto (iteratedDeriv k f) (𝓝[>] 0) (𝓝 0))
    (hfm : IntegrableOn (fun t ↦ Real.exp (-s * t) * iteratedDeriv m f t) (Ioi 0) volume) :
    ∀ k ≤ m, realLaplace (iteratedDeriv k f) s = s ^ k * realLaplace f s := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := hk
    let hℂ : ℝ → ℂ := fun t ↦ ((iteratedDeriv k f t : ℝ) : ℂ)
    have hh_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * hℂ t)
        (Ioi 0) volume := by
      have hr := integrableOn_exp_neg_mul_iteratedDeriv hs hdiff h0 hfm k hk_lt.le
      refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hr)
        (fun t _ ↦ ?_) measurableSet_Ioi
      simp [hℂ, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg]
    have hh'_real := integrableOn_exp_neg_mul_iteratedDeriv hs hdiff h0 hfm (k + 1) hk
    have hh'_deriv : ∀ t > (0 : ℝ), deriv hℂ t = ((iteratedDeriv (k + 1) f t : ℝ) : ℂ) :=
      fun t ht ↦ by
        rw [iteratedDeriv_succ]
        exact (hdiff k hk_lt t ht).hasDerivAt.ofReal_comp.deriv
    have hh'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * deriv hℂ t)
        (Ioi 0) volume := by
      refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hh'_real)
        (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      simp only [Complex.ofRealCLM_apply, hh'_deriv t ht, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg]
    have h_lap := MeasureTheory.oneSidedLaplace_deriv_of_tendsto (h := hℂ) (z := (s : ℂ)) (h₀ := 0)
      (fun t ht ↦ ((hdiff k hk_lt t ht).hasDerivAt.ofReal_comp).differentiableAt)
      ((Complex.continuous_ofReal.tendsto 0).comp (h0 k hk_lt)) hh_int hh'_int
    have h_eq_lhs : PaleyWiener.oneSidedLaplace (deriv hℂ) (s : ℂ) =
        complexLaplace (fun t : ℝ ↦ ((iteratedDeriv (k + 1) f t : ℝ) : ℂ)) (s : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by rw [hh'_deriv t ht]
    have h_eq_rhs : PaleyWiener.oneSidedLaplace hℂ (s : ℂ) =
        complexLaplace (fun t : ℝ ↦ ((iteratedDeriv k f t : ℝ) : ℂ)) (s : ℂ) := rfl
    rw [h_eq_lhs, h_eq_rhs, sub_zero, complexLaplace_ofReal, complexLaplace_ofReal] at h_lap
    have h_real : realLaplace (iteratedDeriv (k + 1) f) s = s * realLaplace (iteratedDeriv k f) s :=
      Complex.ofReal_injective (by simpa using h_lap)
    rw [h_real, ih hk_lt.le, pow_succ']
    ring

/-- **Caputo--Laplace bridge** for higher-order Caputo derivatives: if `γ < m`, `s > 0`,
`f` and its derivatives up to order `m - 1` vanish as `t → 0⁺`, and `e^{-s t} f^{(m)}(t)` is
integrable on `(0, ∞)`, then
`realLaplace (caputoDerivOrder m γ 0 f) s = s ^ γ * realLaplace f s`. -/
theorem realLaplace_caputoDerivOrder {f : ℝ → ℝ} {m : ℕ} {γ s : ℝ}
    (hγ : γ < (m : ℝ)) (hs : 0 < s)
    (hdiff : ∀ k < m, ∀ t > (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k f) t)
    (h0 : ∀ k < m, Tendsto (iteratedDeriv k f) (𝓝[>] 0) (𝓝 0))
    (hfm : IntegrableOn (fun t ↦ Real.exp (-s * t) * iteratedDeriv m f t) (Ioi 0) volume) :
    realLaplace (MeasureTheory.caputoDerivOrder m γ 0 f) s = s ^ γ * realLaplace f s := by
  let gℂ : ℝ → ℂ := fun t ↦ ((iteratedDeriv m f t : ℝ) : ℂ)
  have hg_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * gℂ t)
      (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hfm)
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp [gℂ, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg]
  have hsub := MeasureTheory.oneSidedLaplace_riemannLiouvilleSubstantialIntegral
    (α := (m : ℝ) - γ) (lam := 0) (z := (s : ℂ)) (g := gℂ) (sub_pos.mpr hγ)
    (by simpa using hs) hg_int
  rw [add_zero] at hsub
  have hcap_lift :
      complexLaplace (fun t ↦ ((MeasureTheory.caputoDerivOrder m γ 0 f t : ℝ) : ℂ)) (s : ℂ) =
      PaleyWiener.oneSidedLaplace
        (MeasureTheory.riemannLiouvilleSubstantialIntegral ((m : ℝ) - γ) 0 gℂ) (s : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 1
    dsimp only
    rw [MeasureTheory.riemannLiouvilleSubstantialIntegral_lam_zero,
      MeasureTheory.caputoDerivOrder_def, MeasureTheory.riemannLiouvilleIntegral_def,
      MeasureTheory.riemannLiouvilleIntegral_def, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp [gℂ, Complex.real_smul, smul_eq_mul]
  rw [← hcap_lift, complexLaplace_ofReal] at hsub
  have hm_lap : PaleyWiener.oneSidedLaplace gℂ (s : ℂ) =
      ((s ^ m * realLaplace f s : ℝ) : ℂ) := by
    rw [show PaleyWiener.oneSidedLaplace gℂ (s : ℂ) = complexLaplace gℂ (s : ℂ) from rfl,
      complexLaplace_ofReal, realLaplace_iteratedDeriv hs hdiff h0 hfm m le_rfl]
  rw [hm_lap, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hs.le] at hsub
  have hrpow : s ^ (-((m : ℝ) - γ)) * s ^ m = s ^ γ := by
    rw [← Real.rpow_natCast s m, ← Real.rpow_add hs]
    congr 1
    ring
  have heq : (realLaplace (MeasureTheory.caputoDerivOrder m γ 0 f) s : ℂ) =
      ((s ^ γ * realLaplace f s : ℝ) : ℂ) := by
    rw [hsub, ← Complex.ofReal_mul, ← mul_assoc, hrpow]
  exact Complex.ofReal_injective heq

/-- Exponential-growth integrability helper: if `g` is strongly measurable on `(0, ∞)` with
`|g t| ≤ C * exp (a * t)` and `a < s`, then `t ↦ exp (-s * t) * g t` is integrable on `(0, ∞)`. -/
lemma integrableOn_exp_neg_mul_of_exp_bound {g : ℝ → ℝ} {C a s : ℝ} (has : a < s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bd : ∀ t ∈ Ioi (0 : ℝ), |g t| ≤ C * Real.exp (a * t)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) volume := by
  refine ((integrableOn_exp_mul_Ioi (a := a - s) (sub_neg.mpr has) 0).const_mul C).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop :
      Continuous fun t : ℝ ↦ Real.exp (-s * t))).mul hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t) * |g t|
      ≤ Real.exp (-s * t) * (C * Real.exp (a * t)) :=
        mul_le_mul_of_nonneg_left (hg_bd t ht) (Real.exp_pos _).le
    _ = C * Real.exp ((a - s) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Exponential-growth specialization of `realLaplace_caputoDerivOrder`. -/
theorem realLaplace_caputoDerivOrder_of_exp_growth {f : ℝ → ℝ} {m : ℕ} {γ C a s : ℝ}
    (hγ : γ < (m : ℝ)) (hs : 0 < s) (has : a < s)
    (hdiff : ∀ k < m, ∀ t > (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k f) t)
    (h0 : ∀ k < m, Tendsto (iteratedDeriv k f) (𝓝[>] 0) (𝓝 0))
    (hfm_meas : AEStronglyMeasurable (iteratedDeriv m f) (volume.restrict (Ioi 0)))
    (hfm_bd : ∀ t ∈ Ioi (0 : ℝ), |iteratedDeriv m f t| ≤ C * Real.exp (a * t)) :
    realLaplace (MeasureTheory.caputoDerivOrder m γ 0 f) s = s ^ γ * realLaplace f s :=
  realLaplace_caputoDerivOrder hγ hs hdiff h0
    (integrableOn_exp_neg_mul_of_exp_bound has hfm_meas hfm_bd)

/-- **Caputo--Laplace bridge for `caputoTimeDeriv`** across orders $\nu < 1$:
under vanishing initial conditions (`f(0⁺) = 0`, and `f'(0⁺) = 0` when $\nu > 1/2$) and
integrability of $e^{-s t} f^{(m)}(t)$,
`realLaplace (caputoTimeDeriv ν f) s = s ^ (2 * ν) * realLaplace f s`. -/
theorem realLaplace_caputoTimeDeriv {f : ℝ → ℝ} {ν s : ℝ} (hν₁ : ν < 1)
    (hs : 0 < s)
    (hdiff : ∀ k < (if 2 * ν ≤ 1 then 1 else 2),
      ∀ t > (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k f) t)
    (h0 : ∀ k < (if 2 * ν ≤ 1 then 1 else 2),
      Tendsto (iteratedDeriv k f) (𝓝[>] 0) (𝓝 0))
    (hfm : IntegrableOn
      (fun t ↦ Real.exp (-s * t) * iteratedDeriv (if 2 * ν ≤ 1 then 1 else 2) f t)
      (Ioi 0) volume) :
    realLaplace (caputoTimeDeriv ν f) s = s ^ (2 * ν) * realLaplace f s := by
  by_cases h1 : 2 * ν < 1
  · have hm_eq : (if 2 * ν ≤ 1 then 1 else 2) = 1 := ite_eq_left h1.le
    rw [hm_eq] at hdiff h0 hfm
    have hfun : realLaplace (caputoTimeDeriv ν f) s =
        realLaplace (MeasureTheory.caputoDerivOrder 1 (2 * ν) 0 f) s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [caputoTimeDeriv_of_lt_half (by linarith)]
    rw [hfun]
    exact realLaplace_caputoDerivOrder (by norm_num; linarith) hs hdiff h0 hfm
  · have hge : 1 ≤ 2 * ν := not_lt.mp h1
    rcases hge.eq_or_lt with heq | hgt
    · have hν_half : ν = 1 / 2 := by linarith
      have hm_eq : (if 2 * ν ≤ 1 then 1 else 2) = 1 := ite_eq_left heq.symm.le
      rw [hm_eq] at hdiff h0 hfm
      have hfun : realLaplace (caputoTimeDeriv ν f) s =
          realLaplace (iteratedDeriv 1 f) s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hν_half, caputoTimeDeriv_half, iteratedDeriv_one]
      rw [hfun, realLaplace_iteratedDeriv hs hdiff h0 hfm 1 le_rfl, ← heq, Real.rpow_one, pow_one]
    · have hm_eq : (if 2 * ν ≤ 1 then 1 else 2) = 2 := ite_eq_right (not_le.mpr hgt)
      rw [hm_eq] at hdiff h0 hfm
      have hfun : realLaplace (caputoTimeDeriv ν f) s =
          realLaplace (MeasureTheory.caputoDerivOrder 2 (2 * ν) 0 f) s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [caputoTimeDeriv_of_half_lt_lt_one (by linarith) hν₁]
      rw [hfun]
      exact realLaplace_caputoDerivOrder (by norm_num; linarith) hs hdiff h0 hfm

/-! ### 2. $L^\infty(0, T)$ and Strip $L^\infty((0, T) \times (0, \pi))$ Norms -/

/-- Essential supremum norm `‖f‖_{L^∞(0, T)}` on `Ioc 0 T`. -/
@[expose] def linftyNorm (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f ⊤ (volume.restrict (Ioc 0 T))).toReal

/-- Definitional unfolding of `linftyNorm`. -/
lemma linftyNorm_def (T : ℝ) (f : ℝ → ℝ) :
    linftyNorm T f = (eLpNorm f ⊤ (volume.restrict (Ioc 0 T))).toReal := rfl

/-- Nonnegativity of `linftyNorm`. -/
lemma linftyNorm_nonneg (T : ℝ) (f : ℝ → ℝ) : 0 ≤ linftyNorm T f :=
  ENNReal.toReal_nonneg

/-- Pointwise a.e. bound by `linftyNorm` when `f ∈ L^∞(0, T)`. -/
lemma ae_abs_le_linftyNorm {T : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioc 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), |f t| ≤ linftyNorm T f := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ioc 0 T))] with t ht
  have h1 : ‖f t‖ₑ ≤ eLpNorm f ⊤ (volume.restrict (Ioc 0 T)) :=
    ht.trans eLpNormEssSup_le_eLpNorm_top
  rw [Real.eNorm_eq_ofReal_abs] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top).mp h1

/-- Upper bound for `linftyNorm` from an a.e. bound `|f t| ≤ M` with `0 ≤ M`. -/
lemma linftyNorm_le_of_ae_le {T M : ℝ} {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ t ∂volume.restrict (Ioc 0 T), |f t| ≤ M) :
    linftyNorm T f ≤ M := by
  by_cases hmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 T))
  · have htop : eLpNorm f ⊤ (volume.restrict (Ioc 0 T)) ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top hmeas]
      exact eLpNormEssSup_le_of_ae_bound (hf.mono fun _ ht ↦ by simpa [Real.norm_eq_abs] using ht)
    exact ENNReal.toReal_le_of_le_ofReal hM htop
  · rw [linftyNorm_def, eLpNorm_of_not_aestronglyMeasurable hmeas, ENNReal.toReal_top]
    exact hM

/-- Monotonicity of `linftyNorm` with respect to the time horizon `T₁ ≤ T₂`. -/
lemma linftyNorm_mono_horizon {T₁ T₂ : ℝ} {f : ℝ → ℝ} (hT : T₁ ≤ T₂)
    (hf : MemLp f ⊤ (volume.restrict (Ioc 0 T₂))) :
    linftyNorm T₁ f ≤ linftyNorm T₂ f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono (Ioc_subset_Ioc_right hT) le_rfl))

/-- Triangle inequality for `linftyNorm`. -/
lemma linftyNorm_add_le {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioc 0 T)))
    (hg : MemLp g ⊤ (volume.restrict (Ioc 0 T))) :
    linftyNorm T (f + g) ≤ linftyNorm T f + linftyNorm T g := by
  rw [linftyNorm_def, linftyNorm_def, linftyNorm_def,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by simp))

/-- Scalar homogeneity of `linftyNorm`. -/
lemma linftyNorm_const_mul (c T : ℝ) (f : ℝ → ℝ) :
    linftyNorm T (fun t ↦ c * f t) = |c| * linftyNorm T f := by
  change (eLpNorm (c • f) ⊤ (volume.restrict (Ioc 0 T))).toReal = _
  rw [linftyNorm_def, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Essential supremum strip norm `‖f‖_{L^∞(0, T; L^∞(0, π))}` on `(0, T] × (0, π]`. -/
@[expose] def linftyStripNorm (T : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (eLpNorm (Function.uncurry f) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))).toReal

/-- Definitional unfolding of `linftyStripNorm`. -/
lemma linftyStripNorm_def (T : ℝ) (f : ℝ → ℝ → ℝ) :
    linftyStripNorm T f =
      (eLpNorm (Function.uncurry f) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))).toReal := rfl

/-- Nonnegativity of `linftyStripNorm`. -/
lemma linftyStripNorm_nonneg (T : ℝ) (f : ℝ → ℝ → ℝ) : 0 ≤ linftyStripNorm T f :=
  ENNReal.toReal_nonneg

/-- Joint a.e. bound by `linftyStripNorm` on `(0, T] × (0, π]`. -/
lemma ae_abs_le_linftyStripNorm {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : MemLp (Function.uncurry f) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) :
    ∀ᵐ p ∂volume.restrict (Ioc 0 T ×ˢ Ioc 0 π), |f p.1 p.2| ≤ linftyStripNorm T f := by
  filter_upwards [ae_le_eLpNormEssSup
    (f := Function.uncurry f) (μ := volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))] with p hp
  have h1 : ‖Function.uncurry f p‖ₑ ≤ eLpNorm (Function.uncurry f) ⊤
      (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) :=
    hp.trans eLpNormEssSup_le_eLpNorm_top
  rw [Function.uncurry_apply_pair, Real.eNorm_eq_ofReal_abs] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top).mp h1

/-- Sliced Fubini a.e. bound: for a.e. `t ∈ (0, T]`, `|f t η| ≤ linftyStripNorm T f` for a.e.
`η ∈ (0, π]`. -/
lemma ae_slice_abs_le_linftyStripNorm {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : MemLp (Function.uncurry f) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ∀ᵐ η ∂volume.restrict (Ioc 0 π), |f t η| ≤ linftyStripNorm T f := by
  have hprod := ae_abs_le_linftyStripNorm hf
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
  exact Measure.ae_ae_of_ae_prod hprod

/-- Upper bound for `linftyStripNorm` from a joint a.e. bound `|f p.1 p.2| ≤ M` with `0 ≤ M`. -/
lemma linftyStripNorm_le_of_ae_le {T M : ℝ} {f : ℝ → ℝ → ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ p ∂volume.restrict (Ioc 0 T ×ˢ Ioc 0 π), |f p.1 p.2| ≤ M) :
    linftyStripNorm T f ≤ M := by
  by_cases hmeas : AEStronglyMeasurable (Function.uncurry f)
      (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))
  · have htop : eLpNorm (Function.uncurry f) ⊤
        (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top hmeas]
      exact eLpNormEssSup_le_of_ae_bound
        (hf.mono fun p hp ↦ by rw [Real.norm_eq_abs, Function.uncurry_def]; exact hp)
    exact ENNReal.toReal_le_of_le_ofReal hM htop
  · rw [linftyStripNorm_def, eLpNorm_of_not_aestronglyMeasurable hmeas, ENNReal.toReal_top]
    exact hM

/-- Monotonicity of `linftyStripNorm` with respect to the time horizon `T₁ ≤ T₂`. -/
lemma linftyStripNorm_mono_horizon {T₁ T₂ : ℝ} {f : ℝ → ℝ → ℝ} (hT : T₁ ≤ T₂)
    (hf : MemLp (Function.uncurry f) ⊤ (volume.restrict (Ioc 0 T₂ ×ˢ Ioc 0 π))) :
    linftyStripNorm T₁ f ≤ linftyStripNorm T₂ f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure _
      (Measure.restrict_mono (Set.prod_mono (Ioc_subset_Ioc_right hT) Subset.rfl) le_rfl))

/-- Triangle inequality for `linftyStripNorm`. -/
lemma linftyStripNorm_add_le {T : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : MemLp (Function.uncurry f) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (hg : MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) :
    linftyStripNorm T (fun t y ↦ f t y + g t y) ≤ linftyStripNorm T f + linftyStripNorm T g := by
  have heq : Function.uncurry (fun t y ↦ f t y + g t y) =
      Function.uncurry f + Function.uncurry g := rfl
  rw [linftyStripNorm_def, linftyStripNorm_def, linftyStripNorm_def, heq,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by simp))

/-- Scalar homogeneity of `linftyStripNorm`. -/
lemma linftyStripNorm_const_mul (c T : ℝ) (f : ℝ → ℝ → ℝ) :
    linftyStripNorm T (fun t y ↦ c * f t y) = |c| * linftyStripNorm T f := by
  have heq : Function.uncurry (fun t y ↦ c * f t y) = c • Function.uncurry f := rfl
  rw [linftyStripNorm_def, linftyStripNorm_def, heq, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

/-! ### 3. `SimpleLaplaceLemma` (i)--(iii) (`Lemmas.tex:4-15`) -/

/-- **Lemma `SimpleLaplaceLemma` (i)** (`Lemmas.tex:9`):
`‖g * w‖_{L^1(0, t)} ≤ ‖g‖_{L^1(0, t)} * ‖w‖_{L^1(0, t)}`. -/
theorem simpleLaplaceLemma_i {g w : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn g (Ioc 0 t) volume) (hw : IntegrableOn w (Ioc 0 t) volume) :
    ∫ τ in Ioc 0 t, |TauCeti.causalConv g w τ| ≤
      (∫ τ in Ioc 0 t, |g τ|) * ∫ τ in Ioc 0 t, |w τ| := by
  have h1 := TauCeti.integral_norm_causalConv_le (E := ℝ) ht
    (hg.congr_set_ae Ioc_ae_eq_Icc.symm) (hw.congr_set_ae Ioc_ae_eq_Icc.symm)
  simpa only [intervalIntegral.integral_of_le ht, Real.norm_eq_abs] using h1

/-- **Lemma `SimpleLaplaceLemma` (ii)** (`Lemmas.tex:11`):
`‖g * w‖_{L^∞(0, t)} ≤ ‖g‖_{L^∞(0, t)} * ‖w‖_{L^1(0, t)}`. -/
theorem simpleLaplaceLemma_ii {g w : ℝ → ℝ} {t : ℝ}
    (hg : MemLp g ⊤ (volume.restrict (Ioc 0 t))) (hw : IntegrableOn w (Ioc 0 t) volume) :
    linftyNorm t (TauCeti.causalConv g w) ≤ linftyNorm t g * ∫ τ in Ioc 0 t, |w τ| := by
  have hM : 0 ≤ linftyNorm t g := linftyNorm_nonneg t g
  have hw_nn : 0 ≤ ∫ τ in Ioc 0 t, |w τ| :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  refine linftyNorm_le_of_ae_le (mul_nonneg hM hw_nn) ?_
  have hg_ae := ae_abs_le_linftyNorm hg
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [TauCeti.causalConv_comm_real]
  have hτ_nn : 0 ≤ τ := hτ.1.le
  have hsub : Ioc 0 τ ⊆ Ioc 0 t := Ioc_subset_Ioc_right hτ.2
  have hw_sub : IntegrableOn w (Icc 0 τ) volume :=
    (hw.mono_set hsub).congr_set_ae Ioc_ae_eq_Icc.symm
  have hg_meas_sub : AEStronglyMeasurable g (volume.restrict (Icc 0 τ)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg_bd_sub : ∀ᵐ s ∂volume.restrict (Icc 0 τ), ‖g s‖ ≤ linftyNorm t g := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hg_ae] with s hs
    simpa [Real.norm_eq_abs] using hs
  have h_conv := TauCeti.norm_causalConv_le_integral_abs_mul (E := ℝ) hτ_nn hw_sub hg_meas_sub
    hg_bd_sub
  rw [Real.norm_eq_abs, intervalIntegral.integral_of_le hτ_nn] at h_conv
  have h_int_mono : (∫ s in Ioc 0 τ, |w s|) ≤ ∫ s in Ioc 0 t, |w s| :=
    setIntegral_mono_set hw.abs (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset
  exact h_conv.trans ((mul_le_mul_of_nonneg_right h_int_mono hM).trans_eq (mul_comm _ _))

/-- **Lemma `SimpleLaplaceLemma` (iii)** (`Lemmas.tex:13`):
if `w ≥ 0` on `(0, ∞)` is integrable on `(0, t]` and `e^{-s τ} w(τ)` is integrable on `(0, ∞)`
for `s > 0`, then `‖w‖_{L^1(0, t)} ≤ lim_{s → 0⁺} realLaplace w s`. -/
theorem simpleLaplaceLemma_iii {w : ℝ → ℝ} {t L : ℝ} (ht : 0 ≤ t)
    (hw₀ : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ w τ) (hw_loc : IntegrableOn w (Ioc 0 t) volume)
    (hw_lap : ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-s * τ) * w τ) (Ioi 0) volume)
    (htend : Tendsto (realLaplace w) (𝓝[>] 0) (𝓝 L)) :
    ∫ τ in Ioc 0 t, |w τ| ≤ L := by
  have h := MeasureTheory.integral_abs_le_lim_laplace_of_nonneg ht hw₀
    (hw_loc.congr_set_ae Ioc_ae_eq_Icc.symm) hw_lap htend
  rwa [intervalIntegral.integral_of_le ht] at h

/-! ### 4. `invL_expLemma` (i)--(ii) (`Lemmas.tex:18-33`) -/

/-- **Lemma `invL_expLemma` (i)** (`Lemmas.tex:21-26`): Bromwich inverse Laplace transform of
$s \mapsto e^{-l s^\alpha}$ for $\alpha \in (0, 1)$ and $l, t, a > 0$ equals
$l \alpha t^{-(\alpha + 1)} M_\alpha(l t^{-\alpha})$. -/
theorem invL_expLemma_i {α l t a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hl : 0 < l)
    (ht : 0 < t) (ha : 0 < a) :
    verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ) - (l : ℂ) * s ^ (α : ℂ))) =
      ((l * α * t ^ (-(α + 1)) * Real.mWright α (l * t ^ (-α)) : ℝ) : ℂ) := by
  rw [ProbabilityTheory.verticalLineIntegral_exp_sub_mul_cpow hα₀ hα₁ hl ha,
    Real.rpow_mul_mWright_eq_stableSubDensity hα₀ hα₁ hl ht]

/-- **Lemma `invL_expLemma` (ii)** (`Lemmas.tex:28-31`): Chernoff $L^1(0, t)$ tail bound for the
Mainardi M-Wright inverse Laplace kernel $t^{-(\alpha + 1)} l \alpha M_\alpha(l t^{-\alpha})$. -/
theorem invL_expLemma_ii {α l t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (ht : 0 < t) :
    ∫ τ in Ioc (0 : ℝ) t, |τ ^ (-(α + 1)) * (l * α) * Real.mWright α (l * τ ^ (-α))| ≤
      Real.exp (-(1 - α) * (α / t) ^ (α / (1 - α)) * l ^ (1 / (1 - α))) := by
  have hcongr : (∫ τ in Ioc (0 : ℝ) t,
        |τ ^ (-(α + 1)) * (l * α) * Real.mWright α (l * τ ^ (-α))|) =
      ∫ τ in Ioc (0 : ℝ) t, ProbabilityTheory.stableSubDensity (2 * α) l τ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have heq : τ ^ (-(α + 1)) * (l * α) * Real.mWright α (l * τ ^ (-α)) =
        ProbabilityTheory.stableSubDensity (2 * α) l τ := by
      rw [← Real.rpow_mul_mWright_eq_stableSubDensity hα₀ hα₁ hl hτ.1]
      ring
    rw [heq, abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg (2 * α) l τ)]
  rw [hcongr]
  exact ProbabilityTheory.integral_stableSubDensity_Ioc_le_exp hα₀ hα₁ hl ht

/-! ### 5. 1D Dirichlet Sine Heat Kernel on $(0, \pi)$ and `estimate_2` -/

/-- 1D Dirichlet heat kernel on `(0, π)` constructed by odd reflection from the `2π`-periodic
heat kernel `UnitAddTorus.periodicHeatKernel2Pi`. -/
@[expose] def dirichletSineHeatKernel (τ y η : ℝ) : ℝ :=
  UnitAddTorus.periodicHeatKernel2Pi τ (y - η) -
    UnitAddTorus.periodicHeatKernel2Pi τ (y + η)

/-- Definitional unfolding of `dirichletSineHeatKernel`. -/
lemma dirichletSineHeatKernel_def (τ y η : ℝ) :
    dirichletSineHeatKernel τ y η =
      UnitAddTorus.periodicHeatKernel2Pi τ (y - η) -
        UnitAddTorus.periodicHeatKernel2Pi τ (y + η) := rfl

private lemma summable_exp_neg_mul_sq_nat {τ : ℝ} (hτ : 0 < τ) :
    Summable fun n : ℕ ↦ Real.exp (-τ * (n : ℝ) ^ 2) := by
  have hr : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  nlinarith

private lemma summable_exp_neg_mul_sq_mul_cos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-τ * (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * z) := by
  have h_nat : Summable fun n : ℕ ↦ Real.exp (-τ * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * z) := by
    refine ((summable_exp_neg_mul_sq_nat hτ).norm).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨h_nat, h_nat.congr fun n ↦ ?_⟩
  simp [Real.cos_neg]

/-- Fourier cosine series of `UnitAddTorus.periodicHeatKernel2Pi τ z` for `τ > 0`. -/
lemma periodicHeatKernel2Pi_eq_tsum_cos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    UnitAddTorus.periodicHeatKernel2Pi τ z =
      (2 * π)⁻¹ * (1 + 2 * ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (((n + 1 : ℕ) : ℝ) * z)) := by
  have ht : 0 < τ / (4 * π ^ 2) := by positivity
  rw [UnitAddTorus.periodicHeatKernel2Pi_eq_torusHeatKernel hτ z,
    UnitAddTorus.torusHeatKernel_one_eq_tsum_cos ht (z / (2 * π))]
  congr 1
  let f : ℤ → ℝ := fun k ↦ Real.exp (-τ * (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * z)
  have hf_sum : Summable f := summable_exp_neg_mul_sq_mul_cos hτ z
  have hcongr : (∑' k : ℤ, Real.exp (-4 * π ^ 2 * (τ / (4 * π ^ 2)) * (k : ℝ) ^ 2) *
      Real.cos (2 * π * (k : ℝ) * (z / (2 * π)))) = ∑' k : ℤ, f k := by
    refine tsum_congr fun k ↦ ?_
    have h1 : -4 * π ^ 2 * (τ / (4 * π ^ 2)) * (k : ℝ) ^ 2 = -τ * (k : ℝ) ^ 2 := by
      field_simp [Real.pi_ne_zero]
    have h2 : 2 * π * (k : ℝ) * (z / (2 * π)) = (k : ℝ) * z := by
      field_simp [Real.pi_ne_zero]
    rw [h1, h2]
  have hfeven : f.Even := fun k ↦ by simp [f, Real.cos_neg]
  rw [hcongr, tsum_int_eq_zero_add_two_mul_tsum_pnat hfeven hf_sum]
  have hf0 : f 0 = 1 := by simp [f]
  have hpnat : (∑' n : ℕ+, f n) = ∑' n : ℕ,
      Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * z) := by
    have hlift : (∑' n : ℕ+, f n) = ∑' n : ℕ+, f ((n : ℕ) : ℤ) := rfl
    rw [hlift, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))]
    refine tsum_congr fun n ↦ ?_
    simp [f]
  rw [hf0, hpnat, nsmul_eq_mul, Nat.cast_ofNat]

/-- Fourier sine series expansion of `dirichletSineHeatKernel`:
`dirichletSineHeatKernel τ y η` equals
`(2 / π) * ∑' n, exp (-τ (n + 1)^2) * sin ((n + 1) y) * sin ((n + 1) η)`. -/
theorem dirichletSineHeatKernel_eq_tsum_sin {τ : ℝ} (hτ : 0 < τ) (y η : ℝ) :
    dirichletSineHeatKernel τ y η =
      (2 / π) * ∑' n : ℕ,
        Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.sin (((n + 1 : ℕ) : ℝ) * y) * Real.sin (((n + 1 : ℕ) : ℝ) * η) := by
  rw [dirichletSineHeatKernel_def, periodicHeatKernel2Pi_eq_tsum_cos hτ (y - η),
    periodicHeatKernel2Pi_eq_tsum_cos hτ (y + η), ← mul_sub]
  have hsum_sub : Summable fun n : ℕ ↦
      Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * (y - η)) := by
    have hs := (summable_int_iff_summable_nat_and_neg.mp
      (summable_exp_neg_mul_sq_mul_cos hτ (y - η))).1
    exact ((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by simp
  have hsum_add : Summable fun n : ℕ ↦
      Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * (y + η)) := by
    have hs := (summable_int_iff_summable_nat_and_neg.mp
      (summable_exp_neg_mul_sq_mul_cos hτ (y + η))).1
    exact ((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by simp
  have hdiff : (1 + 2 * ∑' n : ℕ,
        Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * (y - η))) -
      (1 + 2 * ∑' n : ℕ,
        Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * (y + η))) =
      4 * ∑' n : ℕ,
        Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.sin (((n + 1 : ℕ) : ℝ) * y) * Real.sin (((n + 1 : ℕ) : ℝ) * η) := by
    rw [show ∀ a b : ℝ, (1 + 2 * a) - (1 + 2 * b) = 2 * (a - b) by intros; ring,
      ← hsum_sub.tsum_sub hsum_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
    ring
  rw [hdiff]
  ring

/-- Nonnegativity of `dirichletSineHeatKernel τ y η` for `τ > 0` and `y, η ∈ [0, π]`. -/
theorem dirichletSineHeatKernel_nonneg {τ y η : ℝ} (hτ : 0 < τ)
    (hy : y ∈ Icc 0 π) (hη : η ∈ Icc 0 π) :
    0 ≤ dirichletSineHeatKernel τ y η := by
  rw [dirichletSineHeatKernel_def, sub_nonneg]
  have habs_mem : |y - η| ∈ Icc 0 π := ⟨abs_nonneg _, abs_sub_le_iff.mpr
    ⟨by linarith [hy.2, hη.1], by linarith [hy.1, hη.2]⟩⟩
  have hanti := (UnitAddTorus.strictAntiOn_periodicHeatKernel2Pi hτ).antitoneOn
  have heq_abs : UnitAddTorus.periodicHeatKernel2Pi τ (y - η) =
      UnitAddTorus.periodicHeatKernel2Pi τ |y - η| := by
    rcases le_total 0 (y - η) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, UnitAddTorus.periodicHeatKernel2Pi_neg]
  rw [heq_abs]
  rcases le_or_gt (y + η) π with hle | hgt
  · have h_le_sum : |y - η| ≤ y + η := abs_le.mpr ⟨by linarith [hy.1], by linarith [hη.1]⟩
    exact hanti habs_mem ⟨by linarith [hy.1, hη.1], hle⟩ h_le_sum
  · let z' : ℝ := 2 * π - (y + η)
    have hz'_mem : z' ∈ Icc 0 π := ⟨by linarith [hy.2, hη.2], by linarith⟩
    have hz'_eq : UnitAddTorus.periodicHeatKernel2Pi τ (y + η) =
        UnitAddTorus.periodicHeatKernel2Pi τ z' := by
      have h1 := UnitAddTorus.periodicHeatKernel2Pi_periodic τ (-z')
      rw [show -z' + 2 * π = y + η by dsimp [z']; ring,
        UnitAddTorus.periodicHeatKernel2Pi_neg] at h1
      exact h1
    have h_le_z' : |y - η| ≤ z' := by
      dsimp [z']
      exact abs_le.mpr ⟨by linarith [hη.2], by linarith [hy.2]⟩
    rw [hz'_eq]
    exact hanti habs_mem hz'_mem h_le_z'

private lemma continuous_periodicHeatKernel2Pi {τ : ℝ} (hτ : 0 < τ) :
    Continuous (UnitAddTorus.periodicHeatKernel2Pi τ) := by
  have h_eq : UnitAddTorus.periodicHeatKernel2Pi τ = fun z ↦
      (2 * π)⁻¹ * UnitAddTorus.torusHeatKernel 1 (τ / (4 * π ^ 2))
        (fun _ ↦ ((z / (2 * π) : ℝ) : UnitAddCircle)) :=
    funext (UnitAddTorus.periodicHeatKernel2Pi_eq_torusHeatKernel hτ)
  rw [h_eq]
  have h_lift : Continuous fun z : ℝ ↦
      UnitAddTorus.torusHeatKernel 1 (τ / (4 * π ^ 2))
        (fun _ ↦ ((z / (2 * π) : ℝ) : UnitAddCircle)) :=
    (UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
      (continuous_pi fun _ ↦ continuous_quotient_mk'.comp (continuous_id.div_const (2 * π)))
  exact continuous_const.mul h_lift

/-- Total mass `1` of `UnitAddTorus.periodicHeatKernel2Pi τ` over a full period `[0, 2π]`. -/
lemma integral_periodicHeatKernel2Pi_two_pi {τ : ℝ} (hτ : 0 < τ) :
    ∫ z in (0 : ℝ)..(2 * π), UnitAddTorus.periodicHeatKernel2Pi τ z = 1 := by
  let s : ℝ := τ / (4 * π ^ 2)
  have hs : 0 < s := by positivity
  have hcongr : (∫ z in (0 : ℝ)..(2 * π), UnitAddTorus.periodicHeatKernel2Pi τ z) =
      (2 * π)⁻¹ * ∫ z in (0 : ℝ)..(2 * π),
        UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ ((z / (2 * π) : ℝ) : UnitAddCircle)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦
      UnitAddTorus.periodicHeatKernel2Pi_eq_torusHeatKernel hτ z
  have hscale := intervalIntegral.integral_comp_mul_left
    (f := fun z : ℝ ↦
      UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ ((z / (2 * π) : ℝ) : UnitAddCircle)))
    (a := 0) (b := 1) (c := 2 * π) (by positivity)
  rw [mul_zero, mul_one, smul_eq_mul] at hscale
  have hsimp : (∫ u in (0 : ℝ)..1,
      UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ (((2 * π * u) / (2 * π) : ℝ) : UnitAddCircle))) =
      ∫ u in (0 : ℝ)..1, UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ (u : UnitAddCircle)) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_div_cancel_left₀ u (by positivity)]
  rw [hcongr, ← hscale, hsimp]
  have h_circle : ∫ u in (0 : ℝ)..1,
      UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ (u : UnitAddCircle)) =
      ∫ b : UnitAddCircle, UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ b) := by
    simpa only [zero_add] using UnitAddCircle.intervalIntegral_preimage 0
      (fun b : UnitAddCircle ↦ UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ b))
  have h_torus : (∫ b : UnitAddCircle, UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ b)) =
      ∫ z : UnitAddTorus (Fin 1), UnitAddTorus.torusHeatKernel 1 s z := by
    have hmp := (volume_preserving_funUnique (Fin 1) UnitAddCircle).integral_comp'
      (g := fun b : UnitAddCircle ↦ UnitAddTorus.torusHeatKernel 1 s (fun _ ↦ b))
    refine hmp.symm.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    exact congr_arg (UnitAddTorus.torusHeatKernel 1 s)
      (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
  rw [h_circle, h_torus, UnitAddTorus.integral_torusHeatKernel hs]

/-- $L^1(0, \pi)$ contraction of `dirichletSineHeatKernel τ y` for all `τ > 0` and `y ∈ ℝ`. -/
theorem integral_abs_dirichletSineHeatKernel_Ioc_le_one {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ∫ η in Ioc 0 π, |dirichletSineHeatKernel τ y η| ≤ 1 := by
  have hcont_p : Continuous (UnitAddTorus.periodicHeatKernel2Pi τ) :=
    continuous_periodicHeatKernel2Pi hτ
  have hcont_K : Continuous fun η ↦ |dirichletSineHeatKernel τ y η| :=
    ((hcont_p.comp (continuous_const.sub continuous_id)).sub
      (hcont_p.comp (continuous_const.add continuous_id))).abs
  have hint_K : IntegrableOn (fun η ↦ |dirichletSineHeatKernel τ y η|) (Ioc 0 π) volume :=
    hcont_K.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_1 : IntegrableOn (fun η ↦ UnitAddTorus.periodicHeatKernel2Pi τ (y - η))
      (Ioc 0 π) volume :=
    (hcont_p.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_2 : IntegrableOn (fun η ↦ UnitAddTorus.periodicHeatKernel2Pi τ (y + η))
      (Ioc 0 π) volume :=
    (hcont_p.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hmono : (∫ η in Ioc 0 π, |dirichletSineHeatKernel τ y η|) ≤
      (∫ η in Ioc 0 π, UnitAddTorus.periodicHeatKernel2Pi τ (y - η)) +
      ∫ η in Ioc 0 π, UnitAddTorus.periodicHeatKernel2Pi τ (y + η) := by
    rw [← integral_add hint_1 hint_2]
    refine setIntegral_mono_on hint_K (hint_1.add hint_2) measurableSet_Ioc fun η _ ↦ ?_
    have h1 := (UnitAddTorus.periodicHeatKernel2Pi_pos hτ (y - η)).le
    have h2 := (UnitAddTorus.periodicHeatKernel2Pi_pos hτ (y + η)).le
    rw [dirichletSineHeatKernel_def]
    calc |UnitAddTorus.periodicHeatKernel2Pi τ (y - η) -
            UnitAddTorus.periodicHeatKernel2Pi τ (y + η)|
        ≤ |UnitAddTorus.periodicHeatKernel2Pi τ (y - η)| +
            |UnitAddTorus.periodicHeatKernel2Pi τ (y + η)| := abs_sub _ _
      _ = UnitAddTorus.periodicHeatKernel2Pi τ (y - η) +
            UnitAddTorus.periodicHeatKernel2Pi τ (y + η) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
  have hcov1 : (∫ η in Ioc 0 π, UnitAddTorus.periodicHeatKernel2Pi τ (y - η)) =
      ∫ z in (y - π)..y, UnitAddTorus.periodicHeatKernel2Pi τ z := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_sub_left (UnitAddTorus.periodicHeatKernel2Pi τ) y,
      sub_zero]
  have hcov2 : (∫ η in Ioc 0 π, UnitAddTorus.periodicHeatKernel2Pi τ (y + η)) =
      ∫ z in y..(y + π), UnitAddTorus.periodicHeatKernel2Pi τ z := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_add_left (UnitAddTorus.periodicHeatKernel2Pi τ) y,
      add_zero]
  have h_adj : (∫ z in (y - π)..y, UnitAddTorus.periodicHeatKernel2Pi τ z) +
      ∫ z in y..(y + π), UnitAddTorus.periodicHeatKernel2Pi τ z =
      ∫ z in (y - π)..((y - π) + 2 * π), UnitAddTorus.periodicHeatKernel2Pi τ z := by
    rw [show (y - π) + 2 * π = y + π by ring]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont_p.intervalIntegrable _ _) (hcont_p.intervalIntegrable _ _)
  have h_per := (UnitAddTorus.periodicHeatKernel2Pi_periodic τ).intervalIntegral_add_eq (y - π) 0
  rw [zero_add] at h_per
  calc (∫ η in Ioc 0 π, |dirichletSineHeatKernel τ y η|)
      ≤ (∫ η in Ioc 0 π, UnitAddTorus.periodicHeatKernel2Pi τ (y - η)) +
          ∫ η in Ioc 0 π, UnitAddTorus.periodicHeatKernel2Pi τ (y + η) := hmono
    _ = ∫ z in (y - π)..((y - π) + 2 * π), UnitAddTorus.periodicHeatKernel2Pi τ z := by
        rw [hcov1, hcov2, h_adj]
    _ = ∫ z in (0 : ℝ)..(2 * π), UnitAddTorus.periodicHeatKernel2Pi τ z := h_per
    _ = 1 := integral_periodicHeatKernel2Pi_two_pi hτ

private lemma nonneg_of_ae_abs_le_Ioc_pi {g : ℝ → ℝ} {M : ℝ}
    (hg_bd : ∀ᵐ η ∂volume.restrict (Ioc 0 π), |g η| ≤ M) : 0 ≤ M := by
  by_contra hlt
  push Not at hlt
  have hzero : (volume.restrict (Ioc (0 : ℝ) π)) univ = 0 := by
    refine measure_mono_null (s := univ) (fun η _ ↦ ?_) hg_bd
    intro hle
    exact absurd (hlt.trans_le (abs_nonneg (g η))) (not_lt_of_ge hle)
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at hzero
  exact Real.pi_pos.not_ge hzero

/-- **Fixed-time `estimate_2`** (`Proof_DNWR2D.tex:8-13` with fixed `τ > 0` in the exponent):
for strongly measurable `g` bounded a.e. by `M` on `(0, π]`, `τ > 0`, and `y ∈ ℝ`,
`(2 / π) * |∫ η in Ioc 0 π, g η * ∑' n, exp (-(n+1)^2 τ) sin((n+1)η) sin((n+1)y)| ≤ M`. -/
theorem estimate_2_fixed_time {g : ℝ → ℝ} {M τ : ℝ} (hτ : 0 < τ) (y : ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 π)))
    (hg_bd : ∀ᵐ η ∂volume.restrict (Ioc 0 π), |g η| ≤ M) :
    (2 / π) * |∫ η in Ioc 0 π, g η * ∑' n : ℕ,
        Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * τ) *
          Real.sin (((n + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * y)| ≤ M := by
  have hM : 0 ≤ M := nonneg_of_ae_abs_le_Ioc_pi hg_bd
  have h_eq : (2 / π) * |∫ η in Ioc 0 π, g η * ∑' n : ℕ,
        Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * τ) *
          Real.sin (((n + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * y)| =
      |∫ η in Ioc 0 π, g η * dirichletSineHeatKernel τ y η| := by
    have h_abs_pos : 0 < 2 / π := by positivity
    rw [← abs_of_pos h_abs_pos, ← abs_mul, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun η _ ↦ ?_
    rw [dirichletSineHeatKernel_eq_tsum_sin hτ y η]
    have hterm : (fun n : ℕ ↦
        Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * τ) *
          Real.sin (((n + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
      fun n : ℕ ↦
        Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.sin (((n + 1 : ℕ) : ℝ) * y) * Real.sin (((n + 1 : ℕ) : ℝ) * η) := by
      ext n
      rw [show -((n + 1 : ℕ) : ℝ) ^ 2 * τ = -τ * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
      ring
    rw [hterm]
    ring
  have hcont_p := continuous_periodicHeatKernel2Pi hτ
  have hcont_K : Continuous fun η ↦ dirichletSineHeatKernel τ y η :=
    (hcont_p.comp (continuous_const.sub continuous_id)).sub
      (hcont_p.comp (continuous_const.add continuous_id))
  have hint_K : IntegrableOn (fun η ↦ dirichletSineHeatKernel τ y η) (Ioc 0 π) volume :=
    hcont_K.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_gK : IntegrableOn (fun η ↦ g η * dirichletSineHeatKernel τ y η) (Ioc 0 π) volume := by
    refine (hint_K.norm.const_mul M).mono'
      (hg_meas.mul hcont_K.aestronglyMeasurable) ?_
    filter_upwards [hg_bd] with η hη
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hη (abs_nonneg _)
  rw [h_eq]
  calc |∫ η in Ioc 0 π, g η * dirichletSineHeatKernel τ y η|
      ≤ ∫ η in Ioc 0 π, |g η * dirichletSineHeatKernel τ y η| := by
        have hle_int := norm_integral_le_integral_norm
          (μ := volume.restrict (Ioc 0 π)) (fun η ↦ g η * dirichletSineHeatKernel τ y η)
        simpa only [Real.norm_eq_abs] using hle_int
    _ ≤ ∫ η in Ioc 0 π, M * |dirichletSineHeatKernel τ y η| := by
        refine setIntegral_mono_ae_restrict hint_gK.norm (hint_K.norm.const_mul M) ?_
        filter_upwards [hg_bd] with η hη
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hη (abs_nonneg _)
    _ = M * ∫ η in Ioc 0 π, |dirichletSineHeatKernel τ y η| :=
        integral_const_mul M (fun η ↦ |dirichletSineHeatKernel τ y η|)
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left
        (integral_abs_dirichletSineHeatKernel_Ioc_le_one hτ y) hM
    _ = M := mul_one M

private lemma integrableOn_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun η : ℝ ↦ η * Real.exp (-a * η)) (Ioi 0) volume := by
  have hhalf : -(a / 2) < 0 := by linarith
  refine ((integrableOn_exp_mul_Ioi (a := -(a / 2)) hhalf 0).const_mul (2 / a)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop :
      Continuous fun η : ℝ ↦ η * Real.exp (-a * η))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη : 0 < η)
  have hexp_bound : (a / 2) * η + 1 ≤ Real.exp ((a / 2) * η) := Real.add_one_le_exp _
  have h_mul : η ≤ (2 / a) * Real.exp ((a / 2) * η) := by
    have h1 : (a / 2) * η ≤ Real.exp ((a / 2) * η) := by linarith
    calc η = (2 / a) * ((a / 2) * η) := by field_simp [ha.ne']
      _ ≤ (2 / a) * Real.exp ((a / 2) * η) := mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη, abs_of_pos (Real.exp_pos _)]
  calc η * Real.exp (-a * η)
      ≤ ((2 / a) * Real.exp ((a / 2) * η)) * Real.exp (-a * η) :=
        mul_le_mul_of_nonneg_right h_mul (Real.exp_pos _).le
    _ = (2 / a) * Real.exp (-(a / 2) * η) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ η in Ioi (0 : ℝ), η * Real.exp (-a * η) = 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun η ↦ -(a * η + 1) / a ^ 2 * Real.exp (-a * η)
  have hderiv : ∀ η ∈ Ici (0 : ℝ), HasDerivAt F (η * Real.exp (-a * η)) η := fun η _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(a * x + 1) / a ^ 2) (-a / a ^ 2) η := by
      have hlin := (((hasDerivAt_id η).const_mul a).add_const 1).neg.div_const (a ^ 2)
      exact hlin.congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * η)) η :=
      ((hasDerivAt_id η).const_mul (-a)).exp.congr_deriv (by simp only [id_eq]; ring)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [ha.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ -(1 / a) * (η * Real.exp (-a * η))) atTop (𝓝 0) := by
      have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop ha tendsto_id)
      have hp' : Tendsto (fun η : ℝ ↦ η * Real.exp (-a * η)) atTop (𝓝 0) := by
        simpa only [zero_div] using (hp.div_const a).congr fun η ↦ by
          simp only [Function.comp_def, id_eq, pow_one, mul_comm a η]
          field_simp [ha.ne']
      simpa using (tendsto_const_nhds (x := -(1 / a))).mul hp'
    have h2 : Tendsto (fun η : ℝ ↦ -(1 / a ^ 2) * Real.exp (-a * η)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def, id_eq] using
        (tendsto_const_nhds (x := -(1 / a ^ 2))).mul
          (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
            tendsto_id))
    simpa only [add_zero] using (h1.add h2).congr' (Eventually.of_forall fun η ↦ by
      dsimp only [F]
      field_simp [ha.ne']
      ring)
  have hint := integrableOn_mul_exp_neg_mul_Ioi ha
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = -(1 / a ^ 2) := by dsimp [F]; simp; ring
  rw [hval, hF0, zero_sub, neg_neg]

private lemma tsum_one_div_succ_cube_le :
    (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) ≤ 5 / 4 := by
  have hs : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
    have h := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at h
    exact h.congr fun n ↦ by simp [one_div]
  rw [hs.tsum_eq_zero_add]
  have h0 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 3 = 1 := by norm_num
  have htail : (∑' n : ℕ, (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ^ 3) ≤ 1 / 4 := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
    have h_tele : ∀ m : ℕ, (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ^ 3 ≤
        (1 / 2 : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) -
          1 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) := fun m ↦ by
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hm3 : (0 : ℝ) < (m + 3 : ℕ) := by positivity
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, div_sub_div _ _ (mul_ne_zero hm1.ne' hm2.ne') (mul_ne_zero hm2.ne' hm3.ne')]
      have hnum : 1 * (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) -
          ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * 1 = 2 * ((m + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hnum]
      have hfrac : (1 / 2 : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) /
          (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)))) =
          1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
        field_simp [hm1.ne', hm2.ne', hm3.ne']
      rw [hfrac]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hcube : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) ≤
          ((m + 2 : ℕ) : ℝ) ^ 3 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact hcube
    calc ∑ m ∈ Finset.range N, (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ^ 3
        ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) *
            (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) -
              1 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun m _ ↦ h_tele m
      _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.range N,
            (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) -
              1 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) := (Finset.mul_sum ..).symm
      _ = (1 / 2 : ℝ) * (1 / ((1 : ℝ) * 2) - 1 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ))) := by
          congr 1
          simpa [Nat.cast_add, add_assoc] using Finset.sum_range_sub'
            (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) N
      _ ≤ (1 / 2 : ℝ) * (1 / 2) := by
          have hpos : 0 ≤ (1 : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) := by positivity
          linarith
      _ = 1 / 4 := by norm_num
  linarith [h0, htail]

/-- **Literal `estimate_2`** (`Proof_DNWR2D.tex:8-13`):
`(2 / π) * |∫ η in Ioc 0 π, g η * ∑' n, exp (-(n+1)^2 η) sin((n+1)η) sin((n+1)y)| ≤ M`
for strongly measurable `g` bounded a.e. by `M` on `(0, π]`. -/
theorem estimate_2_literal {g : ℝ → ℝ} {M : ℝ} (y : ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 π)))
    (hg_bd : ∀ᵐ η ∂volume.restrict (Ioc 0 π), |g η| ≤ M) :
    (2 / π) * |∫ η in Ioc 0 π, g η * ∑' n : ℕ,
        Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) *
          Real.sin (((n + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * y)| ≤ M := by
  have hM : 0 ≤ M := nonneg_of_ae_abs_le_Ioc_pi hg_bd
  let f : ℕ → ℝ → ℝ := fun n η ↦
    Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) *
      Real.sin (((n + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * y)
  let S : ℝ → ℝ := fun η ↦ ∑' n : ℕ, f n η
  let maj : ℕ → ℝ → ℝ := fun n η ↦
    ((n + 1 : ℕ) : ℝ) * η * Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η)
  have hS_summable : ∀ η ∈ Ioi (0 : ℝ), Summable (fun n : ℕ ↦ f n η) := fun η (hη : 0 < η) ↦ by
    refine ((summable_exp_neg_mul_sq_nat hη).norm).of_norm_bounded fun n ↦ ?_
    have hk_eq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hexp_le : Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) ≤ Real.exp (-η * (n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) *
          |Real.sin (((n + 1 : ℕ) : ℝ) * η)| * |Real.sin (((n + 1 : ℕ) : ℝ) * y)|
        ≤ Real.exp (-η * (n : ℝ) ^ 2) * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ = Real.exp (-η * (n : ℝ) ^ 2) := by ring
  have hS_meas : AEStronglyMeasurable S (volume.restrict (Ioc 0 π)) := by
    have h_cont_sum : ∀ N : ℕ, Continuous (fun η ↦ ∑ n ∈ Finset.range N, f n η) := by
      intro N
      induction N with
      | zero => simpa using continuous_const
      | succ N ih =>
        have hterm : Continuous (f N) := by dsimp [f]; fun_prop
        have hsum_add : Continuous fun η ↦ (∑ n ∈ Finset.range N, f n η) + f N η :=
          ih.add hterm
        simpa only [Finset.sum_range_succ] using hsum_add
    have h_lim : ∀ᵐ η ∂volume.restrict (Ioc 0 π),
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n η) atTop (𝓝 (S η)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact (hS_summable η hη.1).hasSum.tendsto_sum_nat
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (h_cont_sum N).aestronglyMeasurable) h_lim
  have h_pt_maj : ∀ η ∈ Ioi (0 : ℝ), ‖S η‖ₑ ≤ ∑' n : ℕ, ENNReal.ofReal (maj n η) :=
    fun η (hη : 0 < η) ↦ by
      have h_norm_le : ∀ n : ℕ, |f n η| ≤ maj n η := fun n ↦ by
        dsimp only [f, maj]
        have hk : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hsin1 : |Real.sin (((n + 1 : ℕ) : ℝ) * η)| ≤ ((n + 1 : ℕ) : ℝ) * η :=
          (Real.abs_sin_le_abs).trans_eq (abs_of_pos (mul_pos hk hη))
        have hsin2 : |Real.sin (((n + 1 : ℕ) : ℝ) * y)| ≤ 1 := Real.abs_sin_le_one _
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) *
              |Real.sin (((n + 1 : ℕ) : ℝ) * η)| * |Real.sin (((n + 1 : ℕ) : ℝ) * y)|
            ≤ Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) * (((n + 1 : ℕ) : ℝ) * η) * 1 := by
              gcongr
          _ = ((n + 1 : ℕ) : ℝ) * η * Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) := by ring
      have hs_maj : Summable fun n : ℕ ↦ maj n η := by
        have h_term : ∀ n : ℕ, maj n η =
            (Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) * ((n + 1 : ℕ) : ℝ)) * η := fun n ↦ by
          dsimp [maj]; ring
        have h_sum_exp : Summable fun n : ℕ ↦
            Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) * ((n + 1 : ℕ) : ℝ) := by
          have h_bd : ∀ n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) * ((n + 1 : ℕ) : ℝ) ≤
              Real.exp (-((n + 1 : ℕ) : ℝ) * η) * ((n + 1 : ℕ) : ℝ) := fun n ↦ by
            have hk : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith [hη]
          have h_rpow : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (Real.exp (-η)) ^ n := by
            have h1 := summable_geometric_of_lt_one (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
            have h2 : Summable fun n : ℕ ↦ (n : ℝ) * (Real.exp (-η)) ^ n := by
              have hnorm := summable_norm_pow_mul_geometric_of_norm_lt_one 1 (r := Real.exp (-η))
                (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using
                  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
              exact hnorm.congr fun n ↦ by rw [Real.norm_of_nonneg (by positivity), pow_one]
            exact (h2.add h1).congr fun n ↦ by push_cast; ring
          refine (h_rpow.mul_left (Real.exp (-η))).of_nonneg_of_le (fun _ ↦ by positivity)
            fun n ↦ (h_bd n).trans_eq ?_
          rw [← Real.exp_nat_mul]
          rw [show Real.exp (-((n + 1 : ℕ) : ℝ) * η) = Real.exp (-η) * Real.exp (-(n : ℝ) * η) by
            rw [← Real.exp_add]; push_cast; congr 1; ring]
          rw [show -((n : ℝ)) * η = (n : ℝ) * (-η) by ring]; ring
        exact (h_sum_exp.mul_right η).congr fun n ↦ (h_term n).symm
      have h_abs_sum : |S η| ≤ ∑' n : ℕ, maj n η := by
        have h_norm_le' : ∀ n : ℕ, ‖f n η‖ ≤ maj n η := fun n ↦ by
          rw [Real.norm_eq_abs]; exact h_norm_le n
        simpa only [Real.norm_eq_abs] using
          (norm_tsum_le_tsum_norm ((hS_summable η hη).norm)).trans
            (((hS_summable η hη).norm).tsum_le_tsum h_norm_le' hs_maj)
      rw [Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp [maj]; positivity) hs_maj]
      exact ENNReal.ofReal_le_ofReal h_abs_sum
  have h_maj_int : ∀ n : ℕ, (∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (maj n η)) =
      ENNReal.ofReal ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) := fun n ↦ by
    have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h_int : IntegrableOn (maj n) (Ioi 0) volume := by
      have h1 := integrableOn_mul_exp_neg_mul_Ioi ha
      exact IntegrableOn.congr_fun (h1.const_mul ((n + 1 : ℕ) : ℝ))
        (fun η _ ↦ by dsimp [maj]; ring) measurableSet_Ioi
    have h_val : ∫ η in Ioi (0 : ℝ), maj n η = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
      have hpull : (∫ η in Ioi (0 : ℝ), maj n η) =
          ((n + 1 : ℕ) : ℝ) *
            ∫ η in Ioi (0 : ℝ), η * Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * η) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by dsimp [maj]; ring
      rw [hpull, integral_mul_exp_neg_mul_Ioi ha]
      field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    rw [← h_val, ofReal_integral_eq_lintegral_ofReal h_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη : 0 < η)
    dsimp [maj]
    positivity
  have hS_lint : (∫⁻ η in Ioc 0 π, ‖S η‖ₑ) ≤ ENNReal.ofReal (5 / 4) := by
    have hmaj_meas : ∀ n : ℕ, Measurable fun η : ℝ ↦ ENNReal.ofReal (maj n η) := fun n ↦
      (Continuous.measurable (by dsimp [maj]; fun_prop :
        Continuous fun η : ℝ ↦ maj n η)).ennreal_ofReal
    calc ∫⁻ η in Ioc 0 π, ‖S η‖ₑ
        ≤ ∫⁻ η in Ioc 0 π, ∑' n : ℕ, ENNReal.ofReal (maj n η) :=
          setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun η hη ↦ h_pt_maj η hη.1)
      _ ≤ ∫⁻ η in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (maj n η) :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∑' n : ℕ, ∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (maj n η) :=
          lintegral_tsum fun n ↦ (hmaj_meas n).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) := by
          congr 1; ext n; exact h_maj_int n
      _ = ENNReal.ofReal (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) := by
          have hs : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
            have h := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
            rw [← summable_nat_add_iff 1] at h
            exact h.congr fun n ↦ by simp [one_div]
          exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs).symm
      _ ≤ ENNReal.ofReal (5 / 4) := ENNReal.ofReal_le_ofReal tsum_one_div_succ_cube_le
  have hS_int : IntegrableOn S (Ioc 0 π) volume :=
    ⟨hS_meas, hS_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hgS_int : IntegrableOn (fun η ↦ g η * S η) (Ioc 0 π) volume := by
    refine (hS_int.norm.const_mul M).mono' (hg_meas.mul hS_meas) ?_
    filter_upwards [hg_bd] with η hη
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hη (abs_nonneg _)
  have h_abs_S : ∫ η in Ioc 0 π, |S η| ≤ 5 / 4 := by
    have h_nn : 0 ≤ ∫ η in Ioc 0 π, |S η| :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
    have h_ofReal : ENNReal.ofReal (∫ η in Ioc 0 π, |S η|) ≤ ENNReal.ofReal (5 / 4) := by
      simp_rw [← Real.norm_eq_abs]
      rw [ofReal_integral_eq_lintegral_ofReal hS_int.norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
      simp_rw [Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs]
      exact hS_lint
    simpa only [ENNReal.toReal_ofReal h_nn,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 4)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ofReal
  have h_int_bound : |∫ η in Ioc 0 π, g η * S η| ≤ M * (5 / 4) := by
    calc |∫ η in Ioc 0 π, g η * S η|
        ≤ ∫ η in Ioc 0 π, |g η * S η| := by
          have hle_int := norm_integral_le_integral_norm
            (μ := volume.restrict (Ioc 0 π)) (fun η ↦ g η * S η)
          simpa only [Real.norm_eq_abs] using hle_int
      _ ≤ ∫ η in Ioc 0 π, M * |S η| := by
          refine setIntegral_mono_ae_restrict hgS_int.norm (hS_int.norm.const_mul M) ?_
          filter_upwards [hg_bd] with η hη
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hη (abs_nonneg _)
      _ = M * ∫ η in Ioc 0 π, |S η| := integral_const_mul M (fun η ↦ |S η|)
      _ ≤ M * (5 / 4) := mul_le_mul_of_nonneg_left h_abs_S hM
  have h_pi_bound : (2 / π) * (5 / 4) ≤ 1 := by
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    rw [div_mul_div_comm, div_le_one (by positivity)]
    linarith
  calc (2 / π) * |∫ η in Ioc 0 π, g η * S η|
      ≤ (2 / π) * (M * (5 / 4)) := mul_le_mul_of_nonneg_left h_int_bound (by positivity)
    _ = M * ((2 / π) * (5 / 4)) := by ring
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left h_pi_bound hM
    _ = M := mul_one M

/-! ### 6. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `linftyNorm`: `linftyNorm 1 id = 1`. -/
theorem linftyNorm_id_one : linftyNorm 1 (fun t : ℝ ↦ t) = 1 := by
  have hf_mem : MemLp (fun t : ℝ ↦ t) ⊤ (volume.restrict (Ioc 0 1)) := by
    refine memLp_top_of_bound (continuous_id.aestronglyMeasurable) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  have hle : linftyNorm 1 (fun t : ℝ ↦ t) ≤ 1 := by
    refine linftyNorm_le_of_ae_le zero_le_one ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [abs_of_pos ht.1]
    exact ht.2
  have hge : 1 ≤ linftyNorm 1 (fun t : ℝ ↦ t) := by
    by_contra hlt
    push Not at hlt
    let L := linftyNorm 1 (fun t : ℝ ↦ t)
    have hL_nn : 0 ≤ L := linftyNorm_nonneg 1 _
    let s := Ioo L 1
    have hs_sub : s ⊆ Ioc 0 1 := fun t ht ↦ ⟨hL_nn.trans_lt ht.1, ht.2.le⟩
    have hs_pos : 0 < volume s := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr hlt
    have hae := ae_abs_le_linftyNorm hf_mem
    have h_empty : volume.restrict (Ioc 0 1) s = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) hae
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, s, mem_Ioo] at ht ⊢
      exact lt_of_lt_of_le ht.1 (le_abs_self t)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs_sub] at h_empty
    exact hs_pos.ne' h_empty
  exact le_antisymm hle hge

/-- Non-vacuity witness for `dirichletSineHeatKernel`: strictly positive at `(1, π/2, π/2)`. -/
theorem dirichletSineHeatKernel_pos_witness :
    0 < dirichletSineHeatKernel 1 (π / 2) (π / 2) :=
  (dirichletSineHeatKernel_nonneg one_pos
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩).lt_of_ne' (by
      rw [dirichletSineHeatKernel_def, sub_self, show π / 2 + π / 2 = π by ring, sub_ne_zero]
      exact (UnitAddTorus.strictAntiOn_periodicHeatKernel2Pi one_pos
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos).ne')

/-- Non-vacuity witness for `caputoTimeDeriv` and `IsCaputoDiffusionSolution1D`:
$u(x, t) = t x$ solves the 1D fractional sub-diffusion equation of order $2\nu = 1/2$ ($\nu = 1/4$)
with unit diffusion $\kappa = 1$ and forcing $f(x, t) = x \, t^{1/2} / \Gamma(3/2)$. -/
theorem caputoTimeDeriv_and_solution_witness :
    caputoTimeDeriv (1 / 4) (fun t ↦ t) 1 = 1 / Real.Gamma (3 / 2) ∧
    IsCaputoDiffusionSolution1D (1 / 4) 1 0 1
      (fun _ _ ↦ 1) (fun x t ↦ x * (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)))
      (fun _ ↦ 0) (fun t ↦ t) (fun _ ↦ 0) (fun x t ↦ x * t) := by
  have h1 : caputoTimeDeriv (1 / 4) (fun t ↦ t) 1 = 1 / Real.Gamma (3 / 2) := by
    rw [caputoTimeDeriv_of_lt_half (by norm_num)]
    have h24 : (2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
    have hid : (fun t : ℝ ↦ t) = id := rfl
    rw [h24, hid, MeasureTheory.caputoDerivOrder_one_id (γ := 1 / 2) (x := 1)
      (by norm_num) zero_le_one]
    norm_num
  refine ⟨h1, ⟨fun x _ t ht ↦ ?_, fun t _ ↦ by simp, fun x _ ↦ by simp⟩⟩
  have h_cap : caputoTimeDeriv (1 / 4) (fun τ ↦ x * τ) t =
      x * (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)) := by
    rw [caputoTimeDeriv_of_lt_half (by norm_num)]
    have hsmul : (fun τ : ℝ ↦ x * τ) = x • (id : ℝ → ℝ) := rfl
    rw [hsmul, MeasureTheory.caputoDerivOrder_const_smul, smul_eq_mul,
      MeasureTheory.caputoDerivOrder_one_id (by norm_num) ht.1.le]
    ring_nf
  have h_space : deriv (fun ξ ↦ (1 : ℝ) * deriv (fun z ↦ z * t) ξ) x = 0 := by
    have hd : (fun ξ : ℝ ↦ (1 : ℝ) * deriv (fun z ↦ z * t) ξ) = fun _ ↦ t := by
      ext ξ
      have hderiv_id : HasDerivAt (fun z : ℝ ↦ z * t) (1 * t) ξ :=
        (hasDerivAt_id ξ).mul_const t
      rw [one_mul, hderiv_id.deriv, one_mul]
    rw [hd, deriv_const]
  rw [h_cap, h_space, zero_add]

end Papers.arxiv_2301_12909

end
