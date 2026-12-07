module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Geometrical optics of
   first-passage functionals of random acceleration", arXiv:2302.04029 (v3),
   https://arxiv.org/abs/2302.04029v3, DOI: https://doi.org/10.1103/PhysRevE.107.064122. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2302_04029.ActionAndScaling

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Variational Derivation and Necessary Conditions

This module formalizes the moving-endpoint first variation of the constrained action
functional, two-step integration by parts, the fundamental lemma of the calculus of variations
using an explicit $C^2$ compactly supported polynomial bump function, and the resulting
fourth-order Euler-Lagrange equation and natural/free-endpoint boundary conditions.

## Main declarations

- `Papers.arxiv_2302_04029.firstVariation`: the first variation functional (Eq. ).
- `Papers.arxiv_2302_04029.hasDerivAt_constrainedAction`,
  `Papers.arxiv_2302_04029.hasDerivAt_constrainedAction_nat`,
  `Papers.arxiv_2302_04029.hasDerivAt_constrainedAction_interior`: rigorous differentiation
  of $s_\lambda[x + \varepsilon\eta, T + \varepsilon\tau]$ at $\varepsilon = 0$.
- `Papers.arxiv_2302_04029.moving_endpoint_compatibility`: linearization
  $\eta(T) = -\dot{x}(T)\tau$ of the moving-endpoint condition $(x + \varepsilon\eta)(T +
  \varepsilon\tau) = 0$.
- `Papers.arxiv_2302_04029.firstVariation_eq_ibp`: repaired Eq.  after two
  integrations by parts.
- `Papers.arxiv_2302_04029.fundamental_lemma_calc_var`,
  `Papers.arxiv_2302_04029.eulerLagrange_of_firstVariation_eq_zero`,
  `Papers.arxiv_2302_04029.satisfiesEL_of_rescaled_lam`,
  `Papers.arxiv_2302_04029.naturalBC_of_firstVariation_eq_zero`,
  `Papers.arxiv_2302_04029.freeTimeBC_or_deriv_zero_of_firstVariation_eq_zero`:
  derivation of the Euler-Lagrange equation (Eq. ), natural boundary condition
  (Eq. ), and free-time condition $\dddot{x}(T)\dot{x}(T) = 0$ (Eq. ).

## Source correspondence

Formalizes Appendix A (, Eqs. --) of
Baruch Meerson, *Geometrical optics of first-passage functionals of random acceleration*,
`arXiv:2302.04029v3` (`M6.tex`).

## Formalization Notes

In Eq.  of `arXiv:2302.04029v3`, the final term inside the bracket multiplying
$\delta T$ is printed as $-\dddot{x}(T)\dot{x}(T)$. Carrying out two integrations by parts on
$\int_0^T \ddot{x}\delta\ddot{x}\,dt$ yields the boundary term $-\dddot{x}(T)\delta x(T)$, and
substituting the moving-endpoint linearization $\delta x(T) = -\dot{x}(T)\delta T$ produces
$+\dddot{x}(T)\dot{x}(T)\delta T$ (`firstVariation_eq_ibp`). Because the resulting stationarity
condition is $\dddot{x}(T)\dot{x}(T) = 0$, this sign discrepancy does not affect Eq. .
-/

@[expose] public section

namespace Papers.arxiv_2302_04029

open MeasureTheory Set Filter
open scoped Topology

/-! ### Definitions -/

/-- The first-variation functional (Eq.  linearized in $\tau$):
$\delta s_\lambda[x; \eta, \tau] = \int_0^T (\ddot{x}\ddot{\eta} - \lambda n x^{n-1}\eta)\,dt
+ \left(\frac{1}{2}\ddot{x}(T)^2 - \lambda x(T)^n\right)\tau$. -/
noncomputable def firstVariation (lam n T : ℝ) (x eta : ℝ → ℝ) (tau : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    (iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * n * (x t) ^ (n - 1) * eta t)) +
    ((iteratedDeriv 2 x T) ^ 2 / 2 - lam * (x T) ^ n) * tau

lemma firstVariation_def (lam n T : ℝ) (x eta : ℝ → ℝ) (tau : ℝ) :
    firstVariation lam n T x eta tau =
      (∫ t in (0 : ℝ)..T,
        (iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * n * (x t) ^ (n - 1) * eta t)) +
        ((iteratedDeriv 2 x T) ^ 2 / 2 - lam * (x T) ^ n) * tau := rfl

/-! ### Smoothness Helpers -/

private lemma contDiffAt_iteratedDeriv_add {f : ℝ → ℝ} {t : ℝ} :
    ∀ (k m : ℕ), ContDiffAt ℝ ((k + m : ℕ) : WithTop ℕ∞) f t →
      ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t
  | 0, m, h => by simpa only [zero_add, iteratedDeriv_zero] using h
  | k + 1, m, h => by
      have h' : ContDiffAt ℝ (((k + m : ℕ) + 1 : ℕ) : WithTop ℕ∞) f t := by
        have heq : ((k + 1 + m : ℕ) : WithTop ℕ∞) = (((k + m : ℕ) + 1 : ℕ) : WithTop ℕ∞) := by
          norm_cast
          omega
        rwa [heq] at h
      obtain ⟨f', ⟨u, hu, hf'eq⟩, hf'cd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp h'
      have hd_eq : deriv f =ᶠ[𝓝 t] fun y ↦ f' y 1 :=
        Filter.eventually_of_mem hu fun y hy ↦ (hf'eq y hy).hasDerivAt.deriv
      have hd : ContDiffAt ℝ ((k + m : ℕ) : WithTop ℕ∞) (deriv f) t :=
        (hf'cd.clm_apply contDiffAt_const).congr_of_eventuallyEq hd_eq
      rw [iteratedDeriv_succ']
      exact contDiffAt_iteratedDeriv_add k m hd

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {N k : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f t) (hk : k < N) :
    DifferentiableAt ℝ (iteratedDeriv k f) t := by
  have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by norm_cast
  exact (contDiffAt_iteratedDeriv_add k 1 (hf.of_le hle)).differentiableAt (by simp)

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {N : ℕ} {T : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (N : WithTop ℕ∞) f (Ioo 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (k : ℕ) (hk : k < N) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have hAt : ContDiffAt ℝ (N : WithTop ℕ∞) f t := hf.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) t :=
    differentiableAt_iteratedDeriv_of_contDiffAt hAt hk
  simpa only [iteratedDeriv_succ] using hdiff.hasDerivAt

private lemma continuousOn_iteratedDeriv_of_contDiff_two {T : ℝ} {eta : ℝ → ℝ}
    (heta : ContDiff ℝ 2 eta) :
    ∀ k ≤ 2, ContinuousOn (iteratedDeriv k eta) (Icc 0 T) := by
  intro k hk t _
  have h0 := contDiffAt_iteratedDeriv_add k 0
    (by simpa using (heta.of_le (by norm_cast : (k : WithTop ℕ∞) ≤ 2)).contDiffAt (x := t))
  exact h0.continuousAt.continuousWithinAt

private lemma integral_el_mul_eq_zero {lam n T : ℝ} (hT : 0 < T) {x eta : ℝ → ℝ}
    (hel : ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1) = 0) :
    ∫ t in (0 : ℝ)..T, (iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1)) * eta t = 0 := by
  trans (∫ _ in (0 : ℝ)..T, (0 : ℝ))
  · refine intervalIntegral.integral_congr_ae ?_
    have hT_ae : ∀ᵐ t ∂volume, t ≠ T := ae_iff.mpr (by simp)
    filter_upwards [hT_ae] with t htT ht
    rw [uIoc_of_le (le_of_lt hT)] at ht
    have ht_oo : t ∈ Ioo 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
    rw [hel t ht_oo, zero_mul]
  · exact intervalIntegral.integral_zero

/-! ### First Variation with Moving Endpoint (Eqs. --) -/

private lemma hasDerivAt_half_sq_linear (u v eps : ℝ) :
    HasDerivAt (fun s ↦ (u + s * v) ^ 2 / 2) ((u + eps * v) * v) eps := by
  have hlin : HasDerivAt (fun s ↦ u + s * v) v eps := by
    simpa using ((hasDerivAt_id eps).mul_const v).const_add u
  refine ((hlin.pow 2).div_const 2).congr_deriv ?_
  ring

private lemma hasDerivAt_rpow_linear {n u v eps : ℝ} (hpos : 0 < u + eps * v) :
    HasDerivAt (fun s ↦ (u + s * v) ^ n) (n * (u + eps * v) ^ (n - 1) * v) eps := by
  have hlin : HasDerivAt (fun s ↦ u + s * v) v eps := by
    simpa using ((hasDerivAt_id eps).mul_const v).const_add u
  exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))).comp eps hlin

/-- Moving-endpoint first variation of the constrained action functional for any real exponent
$n \in \mathbb{R}$ (Eqs. --): when $x, \eta$ are $C^2$ on an open
neighborhood $(-r, T + r)$ of $[0, T]$ and the perturbed trajectory remains strictly positive on
$[-(r/2), T + r/2] \times [-\delta, \delta]$ (guarding `Real.rpow` against nonpositive bases),
the derivative of $\varepsilon \mapsto s_\lambda[x + \varepsilon\eta, T + \varepsilon\tau]$ at
$\varepsilon = 0$ equals `firstVariation lam n T x eta tau`. -/
theorem hasDerivAt_constrainedAction {lam n T tau r δ : ℝ}
    (hT : 0 ≤ T) (hr : 0 < r) (hδ : 0 < δ) {x eta : ℝ → ℝ}
    (hx : ContDiffOn ℝ 2 x (Ioo (-r) (T + r)))
    (heta : ContDiffOn ℝ 2 eta (Ioo (-r) (T + r)))
    (hpos : ∀ t ∈ Icc (-(r / 2)) (T + r / 2), ∀ eps ∈ Icc (-δ) δ, 0 < x t + eps * eta t) :
    HasDerivAt (fun eps ↦ constrainedAction lam n (T + eps * tau) (fun t ↦ x t + eps * eta t))
      (firstVariation lam n T x eta tau) 0 := by
  let A : ℝ := -(r / 2)
  let B : ℝ := T + r / 2
  have hAB_sub : Icc A B ⊆ Ioo (-r) (T + r) := by
    intro t ht
    dsimp only [A, B] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hAt_x : ∀ t ∈ Icc A B, ContDiffAt ℝ (2 : ℕ) x t := fun t ht ↦
    hx.contDiffAt (isOpen_Ioo.mem_nhds (hAB_sub ht))
  have hAt_eta : ∀ t ∈ Icc A B, ContDiffAt ℝ (2 : ℕ) eta t := fun t ht ↦
    heta.contDiffAt (isOpen_Ioo.mem_nhds (hAB_sub ht))
  have hcx : ContinuousOn x (Icc A B) := fun t ht ↦
    (hAt_x t ht).continuousAt.continuousWithinAt
  have hceta : ContinuousOn eta (Icc A B) := fun t ht ↦
    (hAt_eta t ht).continuousAt.continuousWithinAt
  have hcx2 : ContinuousOn (iteratedDeriv 2 x) (Icc A B) := fun t ht ↦ by
    have h0 := contDiffAt_iteratedDeriv_add 2 0 (by simpa using hAt_x t ht)
    exact h0.continuousAt.continuousWithinAt
  have hceta2 : ContinuousOn (iteratedDeriv 2 eta) (Icc A B) := fun t ht ↦ by
    have h0 := contDiffAt_iteratedDeriv_add 2 0 (by simpa using hAt_eta t ht)
    exact h0.continuousAt.continuousWithinAt
  let F : ℝ → ℝ → ℝ := fun t eps ↦
    (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2 - lam * (x t + eps * eta t) ^ n
  let Ft : ℝ → ℝ → ℝ := fun t eps ↦
    (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) * iteratedDeriv 2 eta t -
      lam * n * (x t + eps * eta t) ^ (n - 1) * eta t
  have hlin0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1 + p.2 * eta p.1)
      (Icc A B ×ˢ Icc (-δ) δ) := by
    have hp3 : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1) (Icc A B ×ˢ Icc (-δ) δ) :=
      hcx.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp4 : ContinuousOn (fun p : ℝ × ℝ ↦ eta p.1) (Icc A B ×ˢ Icc (-δ) δ) :=
      hceta.comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact hp3.add (continuousOn_snd.mul hp4)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (-δ) δ) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 x p.1)
        (Icc A B ×ˢ Icc (-δ) δ) := hcx2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 eta p.1)
        (Icc A B ×ˢ Icc (-δ) δ) := hceta2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hlin2 := hp1.add (continuousOn_snd.mul hp2)
    have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ (x p.1 + p.2 * eta p.1) ^ n)
        (Icc A B ×ˢ Icc (-δ) δ) := fun p hp ↦
      ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ n)
        (Real.continuousAt_rpow_const (x p.1 + p.2 * eta p.1) n
          (Or.inl (ne_of_gt (hpos p.1 hp.1 p.2 hp.2))))
        (hlin0_cont p hp)
    exact ((hlin2.pow 2).div_const 2).sub (continuousOn_const.mul hrpow)
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (-δ) δ) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 x p.1)
        (Icc A B ×ˢ Icc (-δ) δ) := hcx2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 eta p.1)
        (Icc A B ×ˢ Icc (-δ) δ) := hceta2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp4 : ContinuousOn (fun p : ℝ × ℝ ↦ eta p.1) (Icc A B ×ˢ Icc (-δ) δ) :=
      hceta.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hterm1 := (hp1.add (continuousOn_snd.mul hp2)).mul hp2
    have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ (x p.1 + p.2 * eta p.1) ^ (n - 1))
        (Icc A B ×ˢ Icc (-δ) δ) := fun p hp ↦
      ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ (n - 1))
        (Real.continuousAt_rpow_const (x p.1 + p.2 * eta p.1) (n - 1)
          (Or.inl (ne_of_gt (hpos p.1 hp.1 p.2 hp.2))))
        (hlin0_cont p hp)
    exact hterm1.sub ((continuousOn_const.mul hrpow).mul hp4)
  have hderiv : ∀ t ∈ Icc A B, ∀ eps ∈ Icc (-δ) δ,
      HasDerivAt (fun s ↦ F t s) (Ft t eps) eps := by
    intro t ht eps heps
    have h1 := hasDerivAt_half_sq_linear (iteratedDeriv 2 x t) (iteratedDeriv 2 eta t) eps
    have h2 := (hasDerivAt_rpow_linear (n := n) (hpos t ht eps heps)).const_mul lam
    refine (h1.sub h2).congr_deriv ?_
    ring
  have ha : (0 : ℝ) ∈ Icc A B := by
    dsimp only [A, B]
    exact ⟨by linarith, by linarith⟩
  have hs_deriv : HasDerivAt (fun eps : ℝ ↦ T + eps * tau) tau 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const tau).const_add T
  have hs_mem : ∀ᶠ eps in 𝓝 (0 : ℝ), T + eps * tau ∈ Icc A B := by
    have hT_mem : (fun eps : ℝ ↦ T + eps * tau) 0 ∈ Ioo A B := by
      dsimp only [A, B]
      simp only [zero_mul, add_zero]
      exact ⟨by linarith, by linarith⟩
    exact (hs_deriv.continuousAt.eventually (Ioo_mem_nhds hT_mem.1 hT_mem.2)).mono
      fun _ h ↦ Ioo_subset_Icc_self h
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := A) (B := B) (δ := δ) (a := 0) (t₀ := 0) (s := fun eps ↦ T + eps * tau) (s' := tau)
    hδ (by simpa using hF_cont) (by simpa using hFt_cont)
    (by simpa using hderiv) ha hs_mem hs_deriv
  have heps_mem : ∀ᶠ eps in 𝓝 (0 : ℝ), eps ∈ Icc (-δ) δ :=
    Icc_mem_nhds (by linarith) hδ
  have heq_nhds :
      (fun eps ↦ constrainedAction lam n (T + eps * tau) (fun t ↦ x t + eps * eta t)) =ᶠ[𝓝 0]
      (fun eps ↦ ∫ t in (0 : ℝ)..(T + eps * tau), F t eps) := by
    filter_upwards [hs_mem, heps_mem] with eps heps hε
    have huIcc : uIcc 0 (T + eps * tau) ⊆ Icc A B :=
      uIcc_subset_Icc ha heps
    have hlin_id : ∀ t ∈ uIcc 0 (T + eps * tau),
        iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t =
          iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t := by
      intro t ht
      have htx := hAt_x t (huIcc ht)
      have hteta := hAt_eta t (huIcc ht)
      have hsmul : ContDiffAt ℝ (2 : ℕ) (fun s ↦ eps * eta s) t :=
        contDiffAt_const.mul hteta
      change iteratedDeriv 2 (x + fun s ↦ eps * eta s) t = _
      rw [iteratedDeriv_add htx hsmul, iteratedDeriv_const_mul eps hteta]
    have hInt1 : IntervalIntegrable
        (fun t ↦ (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2)
        volume 0 (T + eps * tau) := by
      have hc : ContinuousOn
          (fun t ↦ (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2)
          (uIcc 0 (T + eps * tau)) :=
        (((hcx2.mono huIcc).add (continuousOn_const.mul (hceta2.mono huIcc))).pow 2).div_const 2
      exact hc.intervalIntegrable
    have hInt2 : IntervalIntegrable (fun t ↦ lam * (x t + eps * eta t) ^ n)
        volume 0 (T + eps * tau) := by
      have hc : ContinuousOn (fun t ↦ lam * (x t + eps * eta t) ^ n) (uIcc 0 (T + eps * tau)) := by
        intro t ht
        have hct : ContinuousWithinAt (fun s ↦ x s + eps * eta s) (uIcc 0 (T + eps * tau)) t :=
          ((hcx.mono huIcc) t ht).add (continuousWithinAt_const.mul ((hceta.mono huIcc) t ht))
        exact continuousWithinAt_const.mul
          (ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ n)
            (Real.continuousAt_rpow_const (x t + eps * eta t) n
              (Or.inl (ne_of_gt (hpos t (huIcc ht) eps hε))))
            hct)
      exact hc.intervalIntegrable
    rw [constrainedAction_def, rescaledAction_def, firstPassageFunctional_def]
    have h1 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T + eps * tau),
          (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2 =
        ∫ t in (0 : ℝ)..(T + eps * tau),
          (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hlin_id t ht]
      ring
    have h2 : lam * ∫ t in (0 : ℝ)..(T + eps * tau), (x t + eps * eta t) ^ n =
        ∫ t in (0 : ℝ)..(T + eps * tau), lam * (x t + eps * eta t) ^ n :=
      (intervalIntegral.integral_const_mul lam _).symm
    rw [h1, h2, ← intervalIntegral.integral_sub hInt1 hInt2]
  refine (hleib.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
  simp only [F, Ft, zero_mul, add_zero, firstVariation_def]
  ring

/-- Moving-endpoint first variation for any natural number exponent $m \in \mathbb{N}$
(covering $n = 0, 1, 2, 3, \dots$ seamlessly across $x(T) = 0$ and $\dot{x}(T) < 0$ using genuine
polynomial powers $y^m$ with no nonpositive-base `Real.rpow` issues). -/
theorem hasDerivAt_constrainedAction_nat {lam T tau r : ℝ} (m : ℕ)
    (hT : 0 ≤ T) (hr : 0 < r) {x eta : ℝ → ℝ}
    (hx : ContDiffOn ℝ 2 x (Ioo (-r) (T + r)))
    (heta : ContDiffOn ℝ 2 eta (Ioo (-r) (T + r))) :
    HasDerivAt (fun eps ↦ constrainedAction lam (m : ℝ) (T + eps * tau)
        (fun t ↦ x t + eps * eta t))
      (firstVariation lam (m : ℝ) T x eta tau) 0 := by
  let A : ℝ := -(r / 2)
  let B : ℝ := T + r / 2
  have hAB_sub : Icc A B ⊆ Ioo (-r) (T + r) := by
    intro t ht
    dsimp only [A, B] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hAt_x : ∀ t ∈ Icc A B, ContDiffAt ℝ (2 : ℕ) x t := fun t ht ↦
    hx.contDiffAt (isOpen_Ioo.mem_nhds (hAB_sub ht))
  have hAt_eta : ∀ t ∈ Icc A B, ContDiffAt ℝ (2 : ℕ) eta t := fun t ht ↦
    heta.contDiffAt (isOpen_Ioo.mem_nhds (hAB_sub ht))
  have hcx : ContinuousOn x (Icc A B) := fun t ht ↦
    (hAt_x t ht).continuousAt.continuousWithinAt
  have hceta : ContinuousOn eta (Icc A B) := fun t ht ↦
    (hAt_eta t ht).continuousAt.continuousWithinAt
  have hcx2 : ContinuousOn (iteratedDeriv 2 x) (Icc A B) := fun t ht ↦ by
    have h0 := contDiffAt_iteratedDeriv_add 2 0 (by simpa using hAt_x t ht)
    exact h0.continuousAt.continuousWithinAt
  have hceta2 : ContinuousOn (iteratedDeriv 2 eta) (Icc A B) := fun t ht ↦ by
    have h0 := contDiffAt_iteratedDeriv_add 2 0 (by simpa using hAt_eta t ht)
    exact h0.continuousAt.continuousWithinAt
  let F : ℝ → ℝ → ℝ := fun t eps ↦
    (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2 - lam * (x t + eps * eta t) ^ m
  let Ft : ℝ → ℝ → ℝ := fun t eps ↦
    (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) * iteratedDeriv 2 eta t -
      lam * (m : ℝ) * (x t + eps * eta t) ^ (m - 1) * eta t
  have hlin0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1 + p.2 * eta p.1)
      (Icc A B ×ˢ Icc (-1 : ℝ) 1) := by
    have hp3 : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1) (Icc A B ×ˢ Icc (-1 : ℝ) 1) :=
      hcx.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp4 : ContinuousOn (fun p : ℝ × ℝ ↦ eta p.1) (Icc A B ×ˢ Icc (-1 : ℝ) 1) :=
      hceta.comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact hp3.add (continuousOn_snd.mul hp4)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (-1 : ℝ) 1) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 x p.1)
        (Icc A B ×ˢ Icc (-1 : ℝ) 1) := hcx2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 eta p.1)
        (Icc A B ×ˢ Icc (-1 : ℝ) 1) := hceta2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact (((hp1.add (continuousOn_snd.mul hp2)).pow 2).div_const 2).sub
      (continuousOn_const.mul (hlin0_cont.pow m))
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (-1 : ℝ) 1) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 x p.1)
        (Icc A B ×ˢ Icc (-1 : ℝ) 1) := hcx2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 eta p.1)
        (Icc A B ×ˢ Icc (-1 : ℝ) 1) := hceta2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp4 : ContinuousOn (fun p : ℝ × ℝ ↦ eta p.1) (Icc A B ×ˢ Icc (-1 : ℝ) 1) :=
      hceta.comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact ((hp1.add (continuousOn_snd.mul hp2)).mul hp2).sub
      ((continuousOn_const.mul (hlin0_cont.pow (m - 1))).mul hp4)
  have hderiv : ∀ t ∈ Icc A B, ∀ eps ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ F t s) (Ft t eps) eps := by
    intro t _ eps _
    have h1 := hasDerivAt_half_sq_linear (iteratedDeriv 2 x t) (iteratedDeriv 2 eta t) eps
    have hlin0 : HasDerivAt (fun s ↦ x t + s * eta t) (eta t) eps := by
      simpa using ((hasDerivAt_id eps).mul_const (eta t)).const_add (x t)
    have hpow : HasDerivAt (fun s ↦ (x t + s * eta t) ^ m)
        ((m : ℝ) * (x t + eps * eta t) ^ (m - 1) * eta t) eps := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hlin0.fun_pow m
    refine (h1.sub (hpow.const_mul lam)).congr_deriv ?_
    ring
  have ha : (0 : ℝ) ∈ Icc A B := by
    dsimp only [A, B]
    exact ⟨by linarith, by linarith⟩
  have hs_deriv : HasDerivAt (fun eps : ℝ ↦ T + eps * tau) tau 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const tau).const_add T
  have hs_mem : ∀ᶠ eps in 𝓝 (0 : ℝ), T + eps * tau ∈ Icc A B := by
    have hT_mem : (fun eps : ℝ ↦ T + eps * tau) 0 ∈ Ioo A B := by
      dsimp only [A, B]
      simp only [zero_mul, add_zero]
      exact ⟨by linarith, by linarith⟩
    exact (hs_deriv.continuousAt.eventually (Ioo_mem_nhds hT_mem.1 hT_mem.2)).mono
      fun _ h ↦ Ioo_subset_Icc_self h
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := A) (B := B) (δ := 1) (a := 0) (t₀ := 0) (s := fun eps ↦ T + eps * tau) (s' := tau)
    (by norm_num) (by simpa using hF_cont) (by simpa using hFt_cont)
    (by simpa using hderiv) ha hs_mem hs_deriv
  have heq_nhds :
      (fun eps ↦ constrainedAction lam (m : ℝ) (T + eps * tau) (fun t ↦ x t + eps * eta t))
        =ᶠ[𝓝 0] (fun eps ↦ ∫ t in (0 : ℝ)..(T + eps * tau), F t eps) := by
    filter_upwards [hs_mem] with eps heps
    have huIcc : uIcc 0 (T + eps * tau) ⊆ Icc A B := uIcc_subset_Icc ha heps
    have hlin_id : ∀ t ∈ uIcc 0 (T + eps * tau),
        iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t =
          iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t := by
      intro t ht
      have htx := hAt_x t (huIcc ht)
      have hteta := hAt_eta t (huIcc ht)
      have hsmul : ContDiffAt ℝ (2 : ℕ) (fun s ↦ eps * eta s) t :=
        contDiffAt_const.mul hteta
      change iteratedDeriv 2 (x + fun s ↦ eps * eta s) t = _
      rw [iteratedDeriv_add htx hsmul, iteratedDeriv_const_mul eps hteta]
    have hInt1 : IntervalIntegrable
        (fun t ↦ (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2)
        volume 0 (T + eps * tau) :=
      ((((hcx2.mono huIcc).add (continuousOn_const.mul (hceta2.mono huIcc))).pow 2).div_const
        2).intervalIntegrable
    have hInt2 : IntervalIntegrable (fun t ↦ lam * (x t + eps * eta t) ^ m)
        volume 0 (T + eps * tau) :=
      (continuousOn_const.mul
        (((hcx.mono huIcc).add
          (continuousOn_const.mul (hceta.mono huIcc))).pow m)).intervalIntegrable
    rw [constrainedAction_def, rescaledAction_def, firstPassageFunctional_def]
    have h1 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T + eps * tau),
          (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2 =
        ∫ t in (0 : ℝ)..(T + eps * tau),
          (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hlin_id t ht]
      ring
    have h2 : lam * ∫ t in (0 : ℝ)..(T + eps * tau), (x t + eps * eta t) ^ (m : ℝ) =
        ∫ t in (0 : ℝ)..(T + eps * tau), lam * (x t + eps * eta t) ^ m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.rpow_natCast]
    rw [h1, h2, ← intervalIntegral.integral_sub hInt1 hInt2]
  refine (hleib.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
  simp only [F, Ft, zero_mul, add_zero, firstVariation_def]
  have hrpow_m : ∀ y : ℝ, y ^ (m : ℝ) = y ^ m := fun y ↦ Real.rpow_natCast y m
  have hrpow_pred : ∀ y : ℝ, (m : ℝ) * y ^ ((m : ℝ) - 1) = (m : ℝ) * y ^ (m - 1) := by
    intro y
    rcases m with _ | m'
    · simp
    · have : ((m' + 1 : ℕ) : ℝ) - 1 = (m' : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
      simp
  simp_rw [hrpow_m]
  have hint_eq :
      ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t * iteratedDeriv 2 eta t -
          lam * (m : ℝ) * (x t) ^ (m - 1) * eta t) =
      ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t * iteratedDeriv 2 eta t -
          lam * (m : ℝ) * (x t) ^ ((m : ℝ) - 1) * eta t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h := hrpow_pred (x t)
    calc
      iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * (m : ℝ) * (x t) ^ (m - 1) * eta t
        = iteratedDeriv 2 x t * iteratedDeriv 2 eta t -
            lam * ((m : ℝ) * (x t) ^ (m - 1)) * eta t := by ring
      _ = iteratedDeriv 2 x t * iteratedDeriv 2 eta t -
            lam * ((m : ℝ) * (x t) ^ ((m : ℝ) - 1)) * eta t := by rw [← h]
      _ = iteratedDeriv 2 x t * iteratedDeriv 2 eta t -
            lam * (m : ℝ) * (x t) ^ ((m : ℝ) - 1) * eta t := by ring
  rw [hint_eq]
  ring

/-- Fixed-endpoint interior first variation for any real exponent $n \in \mathbb{R}$ (including
$0 < n < 1$) on a path with $x(t) > 0$ on $(0, T)$ and possibly $x(T) = 0$: for any $C^2$
variation $\eta$ supported in a compact subinterval $[a, b] \subset (0, T)$, the perturbed
trajectory stays strictly positive on $[a, b]$ and unperturbed outside $[a, b]$, so
$\varepsilon \mapsto s_\lambda[x + \varepsilon\eta, T]$ has derivative
`firstVariation lam n T x eta 0` at $\varepsilon = 0$ without ever evaluating `Real.rpow` on
nonpositive bases. -/
theorem hasDerivAt_constrainedAction_interior {lam n T a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < T) {x eta : ℝ → ℝ}
    (hpos : PositiveOnOpen T x)
    (hxC2 : ContDiffOn ℝ 2 x (Ioo 0 T))
    (hx2int : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 x t) ^ 2) volume 0 T)
    (hxpowint : IntervalIntegrable (fun t ↦ (x t) ^ n) volume 0 T)
    (heta : ContDiff ℝ 2 eta)
    (hsupp : ∀ t, t ∉ Icc a b → eta t = 0) :
    HasDerivAt (fun eps ↦ constrainedAction lam n T (fun t ↦ x t + eps * eta t))
      (firstVariation lam n T x eta 0) 0 := by
  have hT : 0 < T := by linarith
  have hab_sub : Icc a b ⊆ Ioo 0 T := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hAt_x : ∀ t ∈ Icc a b, ContDiffAt ℝ (2 : ℕ) x t := fun t ht ↦
    hxC2.contDiffAt (isOpen_Ioo.mem_nhds (hab_sub ht))
  have hcx : ContinuousOn x (Icc a b) := fun t ht ↦
    (hAt_x t ht).continuousAt.continuousWithinAt
  have hcx2 : ContinuousOn (iteratedDeriv 2 x) (Icc a b) := fun t ht ↦ by
    have h0 := contDiffAt_iteratedDeriv_add 2 0 (by simpa using hAt_x t ht)
    exact h0.continuousAt.continuousWithinAt
  have hceta : ContinuousOn eta (Icc a b) := heta.continuous.continuousOn
  have hceta2 : ContinuousOn (iteratedDeriv 2 eta) (Icc a b) := fun t _ ↦ by
    have h0 := contDiffAt_iteratedDeriv_add 2 0 (by simpa using heta.contDiffAt (x := t))
    exact h0.continuousAt.continuousWithinAt
  obtain ⟨tmin, htmin, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr (le_of_lt hab)⟩ hcx
  obtain ⟨tmax, htmax, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr (le_of_lt hab)⟩ hceta.abs
  have hm_pos : 0 < x tmin := hpos tmin (hab_sub htmin)
  let M : ℝ := |eta tmax| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := x tmin / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hpos_ab : ∀ t ∈ Icc a b, ∀ eps ∈ Icc (-δ) δ, 0 < x t + eps * eta t := by
    intro t ht eps heps
    have hxt : x tmin ≤ x t := hmin ht
    have het : |eta t| ≤ |eta tmax| := hmax ht
    have habs_eps : |eps| ≤ δ := abs_le.mpr heps
    have hprod : |eps * eta t| ≤ x tmin / 2 := by
      rw [abs_mul]
      calc |eps| * |eta t| ≤ δ * M :=
            mul_le_mul habs_eps (by dsimp [M]; linarith) (abs_nonneg _) (le_of_lt hδ_pos)
        _ = x tmin / 2 := by dsimp [δ]; field_simp [ne_of_gt hM_pos]
    have hneg : -(x tmin / 2) ≤ eps * eta t := neg_le_of_abs_le hprod
    linarith
  have hsupp2 : ∀ t, t ∉ Icc a b → iteratedDeriv 2 eta t = 0 := by
    intro t ht
    have hev : eta =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
      exact hsupp s hs
    rw [(hev.iteratedDeriv 2).self_of_nhds, iteratedDeriv_const]
    norm_num
  have hlin_outside : ∀ eps : ℝ, ∀ t, t ∉ Icc a b →
      iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t = iteratedDeriv 2 x t := by
    intro eps t ht
    have hev : (fun s ↦ x s + eps * eta s) =ᶠ[𝓝 t] x := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
      simp [hsupp s hs]
    exact (hev.iteratedDeriv 2).self_of_nhds
  have hlin_ab : ∀ eps : ℝ, ∀ t ∈ Icc a b,
      iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t =
        iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t := by
    intro eps t ht
    have htx := hAt_x t ht
    have hteta : ContDiffAt ℝ (2 : ℕ) eta t := heta.contDiffAt
    have hsmul : ContDiffAt ℝ (2 : ℕ) (fun s ↦ eps * eta s) t := contDiffAt_const.mul hteta
    change iteratedDeriv 2 (x + fun s ↦ eps * eta s) t = _
    rw [iteratedDeriv_add htx hsmul, iteratedDeriv_const_mul eps hteta]
  let F : ℝ → ℝ → ℝ := fun t eps ↦
    (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2 - lam * (x t + eps * eta t) ^ n
  let Ft : ℝ → ℝ → ℝ := fun t eps ↦
    (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) * iteratedDeriv 2 eta t -
      lam * n * (x t + eps * eta t) ^ (n - 1) * eta t
  have hlin0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1 + p.2 * eta p.1)
      (Icc a b ×ˢ Icc (-δ) δ) := by
    have hp3 : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1) (Icc a b ×ˢ Icc (-δ) δ) :=
      hcx.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp4 : ContinuousOn (fun p : ℝ × ℝ ↦ eta p.1) (Icc a b ×ˢ Icc (-δ) δ) :=
      hceta.comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact hp3.add (continuousOn_snd.mul hp4)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (-δ) δ) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 x p.1)
        (Icc a b ×ˢ Icc (-δ) δ) := hcx2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 eta p.1)
        (Icc a b ×ˢ Icc (-δ) δ) := hceta2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ (x p.1 + p.2 * eta p.1) ^ n)
        (Icc a b ×ˢ Icc (-δ) δ) := fun p hp ↦
      ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ n)
        (Real.continuousAt_rpow_const (x p.1 + p.2 * eta p.1) n
          (Or.inl (ne_of_gt (hpos_ab p.1 hp.1 p.2 hp.2))))
        (hlin0_cont p hp)
    exact (((hp1.add (continuousOn_snd.mul hp2)).pow 2).div_const 2).sub
      (continuousOn_const.mul hrpow)
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc a b ×ˢ Icc (-δ) δ) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 x p.1)
        (Icc a b ×ˢ Icc (-δ) δ) := hcx2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 eta p.1)
        (Icc a b ×ˢ Icc (-δ) δ) := hceta2.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hp4 : ContinuousOn (fun p : ℝ × ℝ ↦ eta p.1) (Icc a b ×ˢ Icc (-δ) δ) :=
      hceta.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ (x p.1 + p.2 * eta p.1) ^ (n - 1))
        (Icc a b ×ˢ Icc (-δ) δ) := fun p hp ↦
      ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ (n - 1))
        (Real.continuousAt_rpow_const (x p.1 + p.2 * eta p.1) (n - 1)
          (Or.inl (ne_of_gt (hpos_ab p.1 hp.1 p.2 hp.2))))
        (hlin0_cont p hp)
    exact ((hp1.add (continuousOn_snd.mul hp2)).mul hp2).sub
      ((continuousOn_const.mul hrpow).mul hp4)
  have hderiv : ∀ t ∈ Icc a b, ∀ eps ∈ Icc (-δ) δ, HasDerivAt (fun s ↦ F t s) (Ft t eps) eps := by
    intro t ht eps heps
    have h1 := hasDerivAt_half_sq_linear (iteratedDeriv 2 x t) (iteratedDeriv 2 eta t) eps
    have h2 := (hasDerivAt_rpow_linear (n := n) (hpos_ab t ht eps heps)).const_mul lam
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := a) (B := b) (δ := δ) (a := a) (t₀ := 0) (s := fun _ ↦ b) (s' := 0)
    hδ_pos (by simpa using hF_cont) (by simpa using hFt_cont) (by simpa using hderiv)
    ⟨le_refl a, le_of_lt hab⟩ (Filter.Eventually.of_forall fun _ ↦ ⟨le_of_lt hab, le_refl b⟩)
    (hasDerivAt_const (0 : ℝ) b)
  let C0 : ℝ := constrainedAction lam n T x - ∫ t in a..b, F t 0
  have ha_ae : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
  have hdiff : ∀ eps ∈ Icc (-δ) δ,
      constrainedAction lam n T (fun t ↦ x t + eps * eta t) = C0 + ∫ t in a..b, F t eps := by
    intro eps heps
    have hInt_x2_0a : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 x t) ^ 2) volume 0 a :=
      hx2int.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le (le_of_lt hT)]; exact ⟨le_of_lt ha, by linarith⟩))
    have hInt_x2_ab : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 x t) ^ 2) volume a b :=
      (hcx2.pow 2).intervalIntegrable_of_Icc (le_of_lt hab)
    have hInt_x2_bT : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 x t) ^ 2) volume b T :=
      hx2int.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le (le_of_lt hT)]; exact ⟨by linarith, le_of_lt hb⟩))
    have hInt_xp_0a : IntervalIntegrable (fun t ↦ (x t) ^ n) volume 0 a :=
      hxpowint.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le (le_of_lt hT)]; exact ⟨le_of_lt ha, by linarith⟩))
    have hInt_xp_ab : IntervalIntegrable (fun t ↦ (x t) ^ n) volume a b := by
      have hc : ContinuousOn (fun t ↦ (x t) ^ n) (Icc a b) := fun t ht ↦
        ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ n)
          (Real.continuousAt_rpow_const (x t) n (Or.inl (ne_of_gt (hpos t (hab_sub ht)))))
          (hcx t ht)
      exact hc.intervalIntegrable_of_Icc (le_of_lt hab)
    have hInt_xp_bT : IntervalIntegrable (fun t ↦ (x t) ^ n) volume b T :=
      hxpowint.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le (le_of_lt hT)]; exact ⟨by linarith, le_of_lt hb⟩))
    have hInt_p2_ab : IntervalIntegrable
        (fun t ↦ (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2) volume a b := by
      have hc : ContinuousOn (fun t ↦ (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2)
          (Icc a b) := (hcx2.add (continuousOn_const.mul hceta2)).pow 2
      refine (hc.intervalIntegrable_of_Icc (le_of_lt hab)).congr fun t ht ↦ ?_
      rw [uIoc_of_le (le_of_lt hab)] at ht
      rw [hlin_ab eps t ⟨le_of_lt ht.1, ht.2⟩]
    have hInt_pp_ab : IntervalIntegrable (fun t ↦ (x t + eps * eta t) ^ n) volume a b := by
      have hc : ContinuousOn (fun t ↦ (x t + eps * eta t) ^ n) (Icc a b) := fun t ht ↦ by
        have hct : ContinuousWithinAt (fun s ↦ x s + eps * eta s) (Icc a b) t :=
          (hcx t ht).add (continuousWithinAt_const.mul (hceta t ht))
        exact ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ n)
          (Real.continuousAt_rpow_const (x t + eps * eta t) n
            (Or.inl (ne_of_gt (hpos_ab t ht eps heps))))
          hct
      exact hc.intervalIntegrable_of_Icc (le_of_lt hab)
    have hae_p2_0a : ∀ᵐ t ∂volume, t ∈ uIoc 0 a →
        (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2 = (iteratedDeriv 2 x t) ^ 2 := by
      filter_upwards [ha_ae] with t hta ht
      rw [uIoc_of_le (le_of_lt ha)] at ht
      have hnot : t ∉ Icc a b := fun h ↦ lt_irrefl a (lt_of_le_of_lt h.1 (lt_of_le_of_ne ht.2 hta))
      rw [hlin_outside eps t hnot]
    have heq_p2_bT : ∀ t ∈ uIoc b T,
        (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2 = (iteratedDeriv 2 x t) ^ 2 := by
      intro t ht
      rw [uIoc_of_le (le_of_lt hb)] at ht
      have hnot : t ∉ Icc a b := fun h ↦ not_lt_of_ge h.2 ht.1
      rw [hlin_outside eps t hnot]
    have hae_pp_0a : ∀ᵐ t ∂volume, t ∈ uIoc 0 a → (x t + eps * eta t) ^ n = (x t) ^ n := by
      filter_upwards [ha_ae] with t hta ht
      rw [uIoc_of_le (le_of_lt ha)] at ht
      have hnot : t ∉ Icc a b := fun h ↦ lt_irrefl a (lt_of_le_of_lt h.1 (lt_of_le_of_ne ht.2 hta))
      simp [hsupp t hnot]
    have heq_pp_bT : ∀ t ∈ uIoc b T, (x t + eps * eta t) ^ n = (x t) ^ n := by
      intro t ht
      rw [uIoc_of_le (le_of_lt hb)] at ht
      have hnot : t ∉ Icc a b := fun h ↦ not_lt_of_ge h.2 ht.1
      simp [hsupp t hnot]
    have hInt_p2_0a : IntervalIntegrable
        (fun t ↦ (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2) volume 0 a := by
      refine hInt_x2_0a.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hae_p2_0a.mono fun t ht hm ↦ (ht hm).symm
    have hInt_p2_bT : IntervalIntegrable
        (fun t ↦ (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2) volume b T :=
      hInt_x2_bT.congr fun t ht ↦ (heq_p2_bT t ht).symm
    have hInt_pp_0a : IntervalIntegrable (fun t ↦ (x t + eps * eta t) ^ n) volume 0 a := by
      refine hInt_xp_0a.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hae_pp_0a.mono fun t ht hm ↦ (ht hm).symm
    have hInt_pp_bT : IntervalIntegrable (fun t ↦ (x t + eps * eta t) ^ n) volume b T :=
      hInt_xp_bT.congr fun t ht ↦ (heq_pp_bT t ht).symm
    have hsplit_p2 :
        ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 (fun s ↦ x s + eps * eta s) t) ^ 2 =
          (∫ t in (0 : ℝ)..a, (iteratedDeriv 2 x t) ^ 2) +
          (∫ t in a..b, (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2) +
          (∫ t in b..T, (iteratedDeriv 2 x t) ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hInt_p2_0a.trans hInt_p2_ab) hInt_p2_bT,
        ← intervalIntegral.integral_add_adjacent_intervals hInt_p2_0a hInt_p2_ab]
      congr 1
      · congr 1
        · exact intervalIntegral.integral_congr_ae hae_p2_0a
        · refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (le_of_lt hab)] at ht
          rw [hlin_ab eps t ht]
      · exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq_p2_bT)
    have hsplit_x2 :
        ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 =
          (∫ t in (0 : ℝ)..a, (iteratedDeriv 2 x t) ^ 2) +
          (∫ t in a..b, (iteratedDeriv 2 x t) ^ 2) +
          (∫ t in b..T, (iteratedDeriv 2 x t) ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hInt_x2_0a.trans hInt_x2_ab) hInt_x2_bT,
        ← intervalIntegral.integral_add_adjacent_intervals hInt_x2_0a hInt_x2_ab]
    have hsplit_pp :
        ∫ t in (0 : ℝ)..T, (x t + eps * eta t) ^ n =
          (∫ t in (0 : ℝ)..a, (x t) ^ n) +
          (∫ t in a..b, (x t + eps * eta t) ^ n) +
          (∫ t in b..T, (x t) ^ n) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hInt_pp_0a.trans hInt_pp_ab) hInt_pp_bT,
        ← intervalIntegral.integral_add_adjacent_intervals hInt_pp_0a hInt_pp_ab]
      congr 1
      · congr 1
        · exact intervalIntegral.integral_congr_ae hae_pp_0a
      · exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq_pp_bT)
    have hsplit_xp :
        ∫ t in (0 : ℝ)..T, (x t) ^ n =
          (∫ t in (0 : ℝ)..a, (x t) ^ n) +
          (∫ t in a..b, (x t) ^ n) +
          (∫ t in b..T, (x t) ^ n) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hInt_xp_0a.trans hInt_xp_ab) hInt_xp_bT,
        ← intervalIntegral.integral_add_adjacent_intervals hInt_xp_0a hInt_xp_ab]
    have hFeps : ∫ t in a..b, F t eps =
        (1 / 2) * (∫ t in a..b, (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2) -
          lam * (∫ t in a..b, (x t + eps * eta t) ^ n) := by
      have hc1 : IntervalIntegrable
          (fun t ↦ (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2) volume a b :=
        (((hcx2.add (continuousOn_const.mul hceta2)).pow 2).div_const 2).intervalIntegrable_of_Icc
          (le_of_lt hab)
      rw [show ∫ t in a..b, F t eps =
            (∫ t in a..b, (iteratedDeriv 2 x t + eps * iteratedDeriv 2 eta t) ^ 2 / 2) -
            (∫ t in a..b, lam * (x t + eps * eta t) ^ n)
          from intervalIntegral.integral_sub hc1 (hInt_pp_ab.const_mul lam)]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
      ring
    have hF0 : ∫ t in a..b, F t 0 =
        (1 / 2) * (∫ t in a..b, (iteratedDeriv 2 x t) ^ 2) - lam * (∫ t in a..b, (x t) ^ n) := by
      have hc1 : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 x t) ^ 2 / 2) volume a b :=
        hInt_x2_ab.div_const 2
      have hsub := intervalIntegral.integral_sub hc1 (hInt_xp_ab.const_mul lam)
      simp only [F, zero_mul, add_zero]
      rw [hsub, intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
      ring
    dsimp only [C0]
    rw [constrainedAction_def, rescaledAction_def, firstPassageFunctional_def,
      constrainedAction_def, rescaledAction_def, firstPassageFunctional_def,
      hsplit_p2, hsplit_x2, hsplit_pp, hsplit_xp, hFeps, hF0]
    ring
  have heq_nhds :
      (fun eps ↦ constrainedAction lam n T (fun t ↦ x t + eps * eta t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun eps ↦ C0 + ∫ t in a..b, F t eps) := by
    filter_upwards [Icc_mem_nhds (by linarith : -δ < 0) hδ_pos] with eps heps
    exact hdiff eps heps
  have hderiv_full := (hleib.const_add C0).congr_of_eventuallyEq heq_nhds
  refine hderiv_full.congr_deriv ?_
  rw [mul_zero, zero_add]
  rw [firstVariation_def, mul_zero, add_zero]
  have hFt0_int : IntervalIntegrable
      (fun t ↦ iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * n * (x t) ^ (n - 1) * eta t)
      volume a b := by
    have h1 : ContinuousOn (fun t ↦ iteratedDeriv 2 x t * iteratedDeriv 2 eta t) (Icc a b) :=
      hcx2.mul hceta2
    have h2 : ContinuousOn (fun t ↦ lam * n * (x t) ^ (n - 1) * eta t) (Icc a b) := by
      refine (continuousOn_const.mul ?_).mul hceta
      intro t ht
      exact ContinuousAt.comp_continuousWithinAt (g := fun u : ℝ ↦ u ^ (n - 1))
        (Real.continuousAt_rpow_const (x t) (n - 1) (Or.inl (ne_of_gt (hpos t (hab_sub ht)))))
        (hcx t ht)
    exact (h1.sub h2).intervalIntegrable_of_Icc (le_of_lt hab)
  have hFt0_0a :
      ∫ t in (0 : ℝ)..a,
        (iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * n * (x t) ^ (n - 1) * eta t) = 0 := by
    trans (∫ _ in (0 : ℝ)..a, (0 : ℝ))
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ha_ae] with t hta ht
      rw [uIoc_of_le (le_of_lt ha)] at ht
      have hnot : t ∉ Icc a b := fun h ↦ lt_irrefl a (lt_of_le_of_lt h.1 (lt_of_le_of_ne ht.2 hta))
      simp [hsupp t hnot, hsupp2 t hnot]
    · exact intervalIntegral.integral_zero
  have hFt0_bT :
      ∫ t in b..T,
        (iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * n * (x t) ^ (n - 1) * eta t) = 0 := by
    trans (∫ _ in b..T, (0 : ℝ))
    · refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le (le_of_lt hb)] at ht
      have hnot : t ∉ Icc a b := fun h ↦ not_lt_of_ge h.2 ht.1
      simp [hsupp t hnot, hsupp2 t hnot]
    · exact intervalIntegral.integral_zero
  have hInt_0a : IntervalIntegrable
      (fun t ↦ iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * n * (x t) ^ (n - 1) * eta t)
      volume 0 a := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ha_ae] with t hta ht
    rw [uIoc_of_le (le_of_lt ha)] at ht
    have hnot : t ∉ Icc a b := fun h ↦ lt_irrefl a (lt_of_le_of_lt h.1 (lt_of_le_of_ne ht.2 hta))
    simp [hsupp t hnot, hsupp2 t hnot]
  have hInt_bT : IntervalIntegrable
      (fun t ↦ iteratedDeriv 2 x t * iteratedDeriv 2 eta t - lam * n * (x t) ^ (n - 1) * eta t)
      volume b T := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le (le_of_lt hb)] at ht
    have hnot : t ∉ Icc a b := fun h ↦ not_lt_of_ge h.2 ht.1
    simp [hsupp t hnot, hsupp2 t hnot]
  have htot := intervalIntegral.integral_add_adjacent_intervals (hInt_0a.trans hFt0_int) hInt_bT
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt_0a hFt0_int, hFt0_0a, zero_add,
    hFt0_bT, add_zero] at htot
  simpa only [Ft, zero_mul, add_zero] using htot

/-- Moving-endpoint compatibility condition: if the perturbed trajectory satisfies
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
(x(T + \varepsilon\tau) + \varepsilon\eta(T + \varepsilon\tau)) = 0$, then
$\eta(T) = -\dot{x}(T)\tau$. -/
theorem moving_endpoint_compatibility {T tau : ℝ} {x eta : ℝ → ℝ}
    (hx : DifferentiableAt ℝ x T) (heta : ContinuousAt eta T)
    (hzero : HasDerivAt (fun eps ↦ x (T + eps * tau) + eps * eta (T + eps * tau)) 0 0) :
    eta T = -(deriv x T * tau) := by
  have hs : HasDerivAt (fun eps : ℝ ↦ T + eps * tau) tau 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const tau).const_add T
  have h1 : HasDerivAt (fun eps ↦ x (T + eps * tau)) (deriv x T * tau) 0 := by
    have hT0 : T + 0 * tau = T := by ring
    have hx' : HasDerivAt x (deriv x T) (T + 0 * tau) := by rw [hT0]; exact hx.hasDerivAt
    exact hx'.comp (0 : ℝ) hs
  have h2 : HasDerivAt (fun eps ↦ eps * eta (T + eps * tau)) (eta T) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Tendsto (fun eps : ℝ ↦ eta (T + eps * tau)) (𝓝[≠] 0) (𝓝 (eta T)) := by
      have hts : Tendsto (fun eps : ℝ ↦ T + eps * tau) (𝓝[≠] 0) (𝓝 T) := by
        simpa only [zero_mul, add_zero] using hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact heta.tendsto.comp hts
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps (heps : eps ≠ 0)
    simp [heps, smul_eq_mul]
  have hsum := h1.add h2
  have huniq : deriv x T * tau + eta T = 0 := hsum.unique hzero
  linarith

/-- Corollary of `moving_endpoint_compatibility`: if
$(x + \varepsilon\eta)(T + \varepsilon\tau) = 0$ for all sufficiently small $\varepsilon$,
then $\eta(T) = -\dot{x}(T)\tau$. -/
theorem moving_endpoint_compatibility_of_eventually_zero {T tau : ℝ} {x eta : ℝ → ℝ}
    (hx : DifferentiableAt ℝ x T) (heta : ContinuousAt eta T)
    (hzero : ∀ᶠ eps in 𝓝 (0 : ℝ), x (T + eps * tau) + eps * eta (T + eps * tau) = 0) :
    eta T = -(deriv x T * tau) :=
  moving_endpoint_compatibility hx heta ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    hzero)

/-! ### Integration by Parts and Repaired Eq.  -/

/-- Two-step integration by parts for $\int_0^T \ddot{x}(t)\ddot{\eta}(t)\,dt$. -/
theorem integral_accel_mul_accel_eq {T : ℝ} (hT : 0 ≤ T) {x eta : ℝ → ℝ}
    (hxC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hxcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    (hetaC2 : ContDiffOn ℝ 2 eta (Ioo 0 T))
    (hetacont : ∀ k ≤ 2, ContinuousOn (iteratedDeriv k eta) (Icc 0 T))
    (hint4 : IntervalIntegrable (fun t ↦ iteratedDeriv 4 x t * eta t) volume 0 T) :
    ∫ t in (0 : ℝ)..T, iteratedDeriv 2 x t * iteratedDeriv 2 eta t =
      (iteratedDeriv 2 x T * deriv eta T - iteratedDeriv 2 x 0 * deriv eta 0) -
      (iteratedDeriv 3 x T * eta T - iteratedDeriv 3 x 0 * eta 0) +
      ∫ t in (0 : ℝ)..T, iteratedDeriv 4 x t * eta t := by
  have hx2c : ContinuousOn (iteratedDeriv 2 x) (Icc 0 T) := hxcont 2 (by omega)
  have hx3c : ContinuousOn (iteratedDeriv 3 x) (Icc 0 T) := hxcont 3 (by omega)
  have he0c : ContinuousOn eta (Icc 0 T) := by
    simpa only [iteratedDeriv_zero] using hetacont 0 (by omega)
  have he1c : ContinuousOn (deriv eta) (Icc 0 T) := by
    simpa only [iteratedDeriv_one] using hetacont 1 (by omega)
  have he2c : ContinuousOn (iteratedDeriv 2 eta) (Icc 0 T) := hetacont 2 (by omega)
  have hint22 : IntervalIntegrable (fun t ↦ iteratedDeriv 2 x t * iteratedDeriv 2 eta t)
      volume 0 T := (hx2c.mul he2c).intervalIntegrable_of_Icc hT
  have hint31 : IntervalIntegrable (fun t ↦ iteratedDeriv 3 x t * deriv eta t) volume 0 T :=
    (hx3c.mul he1c).intervalIntegrable_of_Icc hT
  have hF1 : ∫ t in (0 : ℝ)..T,
        (iteratedDeriv 3 x t * deriv eta t + iteratedDeriv 2 x t * iteratedDeriv 2 eta t) =
      iteratedDeriv 2 x T * deriv eta T - iteratedDeriv 2 x 0 * deriv eta 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hx2c.mul he1c) ?_
      (hint31.add hint22)
    intro t ht
    have hd1 := hasDerivAt_iteratedDeriv_of_contDiffOn (N := 4) hxC4 ht 2 (by omega)
    have hd2 := hasDerivAt_iteratedDeriv_of_contDiffOn (N := 2) hetaC2 ht 1 (by omega)
    rw [iteratedDeriv_one] at hd2
    exact hd1.mul hd2
  have hF2 : ∫ t in (0 : ℝ)..T,
        (iteratedDeriv 4 x t * eta t + iteratedDeriv 3 x t * deriv eta t) =
      iteratedDeriv 3 x T * eta T - iteratedDeriv 3 x 0 * eta 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hx3c.mul he0c) ?_
      (hint4.add hint31)
    intro t ht
    have hd1 := hasDerivAt_iteratedDeriv_of_contDiffOn (N := 4) hxC4 ht 3 (by omega)
    have hd2 := hasDerivAt_iteratedDeriv_of_contDiffOn (N := 2) hetaC2 ht 0 (by omega)
    rw [iteratedDeriv_zero, iteratedDeriv_one] at hd2
    exact hd1.mul hd2
  rw [intervalIntegral.integral_add hint31 hint22] at hF1
  rw [intervalIntegral.integral_add hint4 hint31] at hF2
  linarith

/-- Repaired Eq. : after two integrations by parts and substitution of the fixed
initial conditions $\eta(0) = \dot{\eta}(0) = 0$ and the moving-endpoint condition
$\eta(T) = -\dot{x}(T)\tau$, the first variation becomes
$\int_0^T (x^{(4)} - \lambda n x^{n-1})\eta\,dt + \ddot{x}(T)\dot{\eta}(T)
+ \left(\frac{1}{2}\ddot{x}(T)^2 - \lambda x(T)^n + \dddot{x}(T)\dot{x}(T)\right)\tau$. -/
theorem firstVariation_eq_ibp {lam n T tau : ℝ} (hT : 0 ≤ T) {x eta : ℝ → ℝ}
    (hxC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hxcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    (hetaC2 : ContDiffOn ℝ 2 eta (Ioo 0 T))
    (hetacont : ∀ k ≤ 2, ContinuousOn (iteratedDeriv k eta) (Icc 0 T))
    (hint4 : IntervalIntegrable (fun t ↦ iteratedDeriv 4 x t * eta t) volume 0 T)
    (hint_pow : IntervalIntegrable (fun t ↦ (x t) ^ (n - 1) * eta t) volume 0 T)
    (heta0 : eta 0 = 0) (hdeta0 : deriv eta 0 = 0)
    (hetaT : eta T = -(deriv x T * tau)) :
    firstVariation lam n T x eta tau =
      (∫ t in (0 : ℝ)..T, (iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1)) * eta t) +
      iteratedDeriv 2 x T * deriv eta T +
      ((iteratedDeriv 2 x T) ^ 2 / 2 - lam * (x T) ^ n + iteratedDeriv 3 x T * deriv x T) *
        tau := by
  have hx2c : ContinuousOn (iteratedDeriv 2 x) (Icc 0 T) := hxcont 2 (by omega)
  have he2c : ContinuousOn (iteratedDeriv 2 eta) (Icc 0 T) := hetacont 2 (by omega)
  have hint22 : IntervalIntegrable (fun t ↦ iteratedDeriv 2 x t * iteratedDeriv 2 eta t)
      volume 0 T := (hx2c.mul he2c).intervalIntegrable_of_Icc hT
  have hint_lam : IntervalIntegrable (fun t ↦ lam * n * (x t) ^ (n - 1) * eta t) volume 0 T := by
    have heq : (fun t ↦ lam * n * (x t) ^ (n - 1) * eta t) =
        fun t ↦ (lam * n) * ((x t) ^ (n - 1) * eta t) := by ext t; ring
    rw [heq]
    exact hint_pow.const_mul (lam * n)
  rw [firstVariation_def, intervalIntegral.integral_sub hint22 hint_lam,
    integral_accel_mul_accel_eq hT hxC4 hxcont hetaC2 hetacont hint4, heta0, hdeta0, hetaT]
  have hcomb :
      (∫ t in (0 : ℝ)..T, iteratedDeriv 4 x t * eta t) -
        (∫ t in (0 : ℝ)..T, lam * n * (x t) ^ (n - 1) * eta t) =
      ∫ t in (0 : ℝ)..T, (iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1)) * eta t := by
    rw [← intervalIntegral.integral_sub hint4 hint_lam]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  linarith

/-! ### Explicit $C^2$ Polynomial Bump and Fundamental Lemma of Calculus of Variations -/

private lemma hasDerivAt_ite_Icc {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hga : g a = 0) (hgb : g b = 0) (hg'a : g' a = 0) (hg'b : g' b = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ∈ Icc a b then g s else 0)
      (if t ∈ Icc a b then g' t else 0) t := by
  by_cases hta : t < a
  · have hmem : t ∉ Icc a b := fun h ↦ not_le_of_gt hta h.1
    rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hta] with s (hs : s < a)
    exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hs h.1).elim
  · by_cases htb : b < t
    · have hmem : t ∉ Icc a b := fun h ↦ not_le_of_gt htb h.2
      rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds htb] with s (hs : b < s)
      exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hs h.2).elim
    · push Not at hta htb
      by_cases heqa : t = a
      · rcases heqa with rfl
        have hmem : t ∈ Icc t b := ⟨le_refl t, le_of_lt hab⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, hg'a]
        have hleft : HasDerivWithinAt (fun s ↦ if s ∈ Icc t b then g s else 0) 0 (Iic t) t := by
          refine (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
          · by_cases h : s = t
            · rcases h with rfl; simp [hmem, hga]
            · exact ite_eq_right_iff.mpr fun h' ↦ (h (le_antisymm hs h'.1)).elim
          · simp [hmem, hga]
        have hright : HasDerivWithinAt (fun s ↦ if s ∈ Icc t b then g s else 0) 0 (Ici t) t := by
          have hg0 : HasDerivWithinAt g 0 (Ici t) t := by
            simpa only [hg'a] using (hg t).hasDerivWithinAt
          refine hg0.congr_of_eventuallyEq ?_ (by simp [hmem])
          filter_upwards [Ico_mem_nhdsGE hab] with s hs
          exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hs.1, le_of_lt hs.2⟩).elim
        have hunion := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · by_cases heqb : t = b
        · rcases heqb with rfl
          have hmem : t ∈ Icc a t := ⟨le_of_lt hab, le_refl t⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, hg'b]
          have hleft : HasDerivWithinAt (fun s ↦ if s ∈ Icc a t then g s else 0) 0 (Iic t) t := by
            have hg0 : HasDerivWithinAt g 0 (Iic t) t := by
              simpa only [hg'b] using (hg t).hasDerivWithinAt
            refine hg0.congr_of_eventuallyEq ?_ (by simp [hmem])
            filter_upwards [Ioc_mem_nhdsLE hab] with s hs
            exact ite_eq_left_iff.mpr fun h ↦ (h ⟨le_of_lt hs.1, hs.2⟩).elim
          have hright : HasDerivWithinAt (fun s ↦ if s ∈ Icc a t then g s else 0) 0 (Ici t) t := by
            refine (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
            · by_cases h : s = t
              · rcases h with rfl; simp [hmem, hgb]
              · exact ite_eq_right_iff.mpr fun h' ↦ (h (le_antisymm h'.2 hs)).elim
            · simp [hmem, hgb]
          have hunion := hleft.union hright
          rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        · have ht_oo : t ∈ Ioo a b :=
            ⟨lt_of_le_of_ne hta (Ne.symm heqa), lt_of_le_of_ne htb heqb⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h (Ioo_subset_Icc_self ht_oo)).elim]
          refine (hg t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
          exact ite_eq_left_iff.mpr fun h ↦ (h (Ioo_subset_Icc_self hs)).elim

private lemma continuous_ite_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hga : g a = 0) (hgb : g b = 0) :
    Continuous (fun s ↦ if s ∈ Icc a b then g s else 0) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hta : t < a
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hta] with s (hs : s < a)
    exact (ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hs h.1).elim).symm
  · by_cases htb : b < t
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds htb] with s (hs : b < s)
      exact (ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hs h.2).elim).symm
    · push Not at hta htb
      have hmem : t ∈ Icc a b := ⟨hta, htb⟩
      by_cases heqa : t = a
      · rcases heqa with rfl
        rw [ContinuousAt, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, hga, Metric.tendsto_nhds]
        intro eps heps
        have hgt := Metric.tendsto_nhds.mp (hg.continuousAt (x := t)) eps heps
        filter_upwards [hgt] with s hs
        split_ifs
        · simpa only [hga] using hs
        · simpa only [dist_self] using heps
      · by_cases heqb : t = b
        · rcases heqb with rfl
          rw [ContinuousAt, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, hgb, Metric.tendsto_nhds]
          intro eps heps
          have hgt := Metric.tendsto_nhds.mp (hg.continuousAt (x := t)) eps heps
          filter_upwards [hgt] with s hs
          split_ifs
          · simpa only [hgb] using hs
          · simpa only [dist_self] using heps
        · have ht_oo : t ∈ Ioo a b :=
            ⟨lt_of_le_of_ne hta (Ne.symm heqa), lt_of_le_of_ne htb heqb⟩
          refine hg.continuousAt.congr ?_
          filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
          exact (ite_eq_left_iff.mpr fun h ↦ (h (Ioo_subset_Icc_self hs)).elim).symm

private noncomputable def polyBump (a b t : ℝ) : ℝ :=
  if t ∈ Icc a b then ((t - a) * (b - t)) ^ 3 else 0

private lemma contDiff_polyBump {a b : ℝ} (hab : a < b) : ContDiff ℝ 2 (polyBump a b) := by
  let p0 : ℝ → ℝ := fun t ↦ ((t - a) * (b - t)) ^ 3
  let p1 : ℝ → ℝ := fun t ↦ 3 * ((t - a) * (b - t)) ^ 2 * (a + b - 2 * t)
  let p2 : ℝ → ℝ := fun t ↦
    6 * ((t - a) * (b - t)) * (a + b - 2 * t) ^ 2 - 6 * ((t - a) * (b - t)) ^ 2
  have hp01 : ∀ t, HasDerivAt p0 (p1 t) t := by
    intro t
    have hq : HasDerivAt (fun s ↦ (s - a) * (b - s)) (a + b - 2 * t) t := by
      have h1 : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 : HasDerivAt (fun s ↦ b - s) (-1) t := (hasDerivAt_id t).const_sub b
      exact (h1.mul h2).congr_deriv (by ring)
    exact (hq.pow 3).congr_deriv (by simp only [p1]; ring)
  have hp12 : ∀ t, HasDerivAt p1 (p2 t) t := by
    intro t
    have hq : HasDerivAt (fun s ↦ (s - a) * (b - s)) (a + b - 2 * t) t := by
      have h1 : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 : HasDerivAt (fun s ↦ b - s) (-1) t := (hasDerivAt_id t).const_sub b
      exact (h1.mul h2).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s ↦ a + b - 2 * s) (-2) t := by
      have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (a + b)
      exact h.congr_deriv (by ring)
    have hprod := ((hq.pow 2).const_mul (3 : ℝ)).mul hlin
    exact hprod.congr_deriv (by simp only [Pi.pow_apply, p2]; ring)
  have h1 : ∀ t, HasDerivAt (polyBump a b) (if t ∈ Icc a b then p1 t else 0) t :=
    hasDerivAt_ite_Icc hab hp01 (by simp) (by simp) (by simp [p1]) (by simp [p1])
  have h2 : ∀ t, HasDerivAt (fun s ↦ if s ∈ Icc a b then p1 s else 0)
      (if t ∈ Icc a b then p2 t else 0) t :=
    hasDerivAt_ite_Icc hab hp12 (by simp [p1]) (by simp [p1]) (by simp [p2]) (by simp [p2])
  have hc2 : Continuous (fun t ↦ if t ∈ Icc a b then p2 t else 0) :=
    continuous_ite_Icc (by fun_prop) (by simp [p2]) (by simp [p2])
  have hcd2 : ContDiff ℝ 0 (fun t ↦ if t ∈ Icc a b then p2 t else 0) :=
    contDiff_zero.mpr hc2
  have hcd1 : ContDiff ℝ 1 (fun t ↦ if t ∈ Icc a b then p1 t else 0) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (h2 t).differentiableAt, by simp, ?_⟩
    have hdeq : deriv (fun s ↦ if s ∈ Icc a b then p1 s else 0) =
        fun t ↦ if t ∈ Icc a b then p2 t else 0 := funext fun t ↦ (h2 t).deriv
    rw [hdeq]
    exact hcd2
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast]
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (h1 t).differentiableAt, by simp, ?_⟩
  have hdeq : deriv (polyBump a b) = fun t ↦ if t ∈ Icc a b then p1 t else 0 :=
    funext fun t ↦ (h1 t).deriv
  rw [hdeq]
  exact hcd1

private lemma continuousOn_mul_of_support_Icc {T a b : ℝ} (ha : 0 < a) (hb : b < T)
    {g eta : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 T)) (heta : Continuous eta)
    (hsupp : ∀ t ∉ Icc a b, eta t = 0) :
    ContinuousOn (fun t ↦ g t * eta t) (Icc 0 T) := by
  have hsub_oo : Icc a b ⊆ Ioo 0 T := fun t ht ↦ ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  intro t _
  by_cases hmem : t ∈ Ioo 0 T
  · exact ((hg.continuousAt (Ioo_mem_nhds hmem.1 hmem.2)).mul heta.continuousAt).continuousWithinAt
  · have hnot : t ∉ Icc a b := fun h ↦ hmem (hsub_oo h)
    have heq : (fun s ↦ g s * eta s) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with s hs
      simp only [hsupp s hs, mul_zero]
    exact (continuousAt_const.congr heq.symm).continuousWithinAt

private lemma not_pos_of_integral_mul_eq_zero {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 T))
    (hvanish : ∀ (a b : ℝ), 0 < a → a < b → b < T →
      ∀ eta : ℝ → ℝ, ContDiff ℝ 2 eta → (∀ t ∉ Icc a b, eta t = 0) →
        ∫ t in (0 : ℝ)..T, f t * eta t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hpos : 0 < f t₀) : False := by
  have hcont_at : ContinuousAt f t₀ := hf.continuousAt (Ioo_mem_nhds ht₀.1 ht₀.2)
  have hnhds : ∀ᶠ t in 𝓝 t₀, 0 < f t ∧ t ∈ Ioo 0 T :=
    (hcont_at.eventually (Ioi_mem_nhds hpos)).and (Ioo_mem_nhds ht₀.1 ht₀.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let a := t₀ - δ / 2
  let b := t₀ + δ / 2
  have ha_eq : a = t₀ - δ / 2 := rfl
  have hb_eq : b = t₀ + δ / 2 := rfl
  have hsub : Icc a b ⊆ Metric.ball t₀ δ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha0 : 0 < a := (hball (hsub ⟨le_refl a, by linarith⟩)).2.1
  have hab : a < b := by linarith
  have hbT : b < T := (hball (hsub ⟨by linarith, le_refl b⟩)).2.2
  have hsupp : ∀ t ∉ Icc a b, polyBump a b t = 0 := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ (ht h).elim
  have hzero := hvanish a b ha0 hab hbT (polyBump a b) (contDiff_polyBump hab) hsupp
  have hcont_prod : ContinuousOn (fun t ↦ f t * polyBump a b t) (Icc 0 T) :=
    continuousOn_mul_of_support_Icc ha0 hbT hf (contDiff_polyBump hab).continuous hsupp
  have hsplit : ∫ t in (0 : ℝ)..T, f t * polyBump a b t =
      (∫ t in (0 : ℝ)..a, f t * polyBump a b t) +
      (∫ t in a..b, f t * polyBump a b t) +
      (∫ t in b..T, f t * polyBump a b t) := by
    have hi1 : IntervalIntegrable (fun t ↦ f t * polyBump a b t) volume 0 a :=
      (hcont_prod.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (le_of_lt ha0)
    have hi2 : IntervalIntegrable (fun t ↦ f t * polyBump a b t) volume a b :=
      (hcont_prod.mono (Icc_subset_Icc (le_of_lt ha0) (le_of_lt hbT))).intervalIntegrable_of_Icc
        (le_of_lt hab)
    have hi3 : IntervalIntegrable (fun t ↦ f t * polyBump a b t) volume b T :=
      (hcont_prod.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        (le_of_lt hbT)
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hI1 : ∫ t in (0 : ℝ)..a, f t * polyBump a b t = 0 := by
    trans (∫ _ in (0 : ℝ)..a, (0 : ℝ))
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le (le_of_lt ha0)] at ht
      by_cases h : t = a
      · rcases h with rfl; simp [polyBump, le_of_lt hab]
      · have hnot : t ∉ Icc a b := fun h' ↦ h (le_antisymm ht.2 h'.1)
        simp [polyBump, hnot]
    · exact intervalIntegral.integral_zero
  have hI3 : ∫ t in b..T, f t * polyBump a b t = 0 := by
    trans (∫ _ in b..T, (0 : ℝ))
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le (le_of_lt hbT)] at ht
      have hnot : t ∉ Icc a b := fun h' ↦ not_le_of_gt ht.1 h'.2
      simp [polyBump, hnot]
    · exact intervalIntegral.integral_zero
  have hI2_pos : ∫ t in a..b, f t * polyBump a b t > 0 := by
    refine intervalIntegral.integral_pos hab ?_ ?_ ⟨t₀, ⟨by linarith, by linarith⟩, ?_⟩
    · exact hcont_prod.mono (Icc_subset_Icc (le_of_lt ha0) (le_of_lt hbT))
    · intro t ht
      have htcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have hfpos : 0 < f t := (hball (hsub htcc)).1
      have hbp : 0 ≤ polyBump a b t := by
        rw [polyBump, ite_eq_left_iff.mpr fun h ↦ (h htcc).elim]
        exact pow_nonneg (mul_nonneg (sub_nonneg.mpr htcc.1) (sub_nonneg.mpr htcc.2)) 3
      nlinarith
    · have hmem : t₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
      have hbp : 0 < polyBump a b t₀ := by
        rw [polyBump, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
        exact pow_pos (mul_pos (by linarith) (by linarith)) 3
      nlinarith
  linarith

/-- Fundamental Lemma of the Calculus of Variations for $C^2$ compactly supported test functions:
if $f$ is continuous on $(0, T)$ and $\int_0^T f(t)\eta(t)\,dt = 0$ for every $C^2$ function
$\eta$ supported in a closed subinterval $[a, b] \subset (0, T)$, then $f = 0$ on $(0, T)$. -/
theorem fundamental_lemma_calc_var {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 T))
    (hvanish : ∀ (a b : ℝ), 0 < a → a < b → b < T →
      ∀ eta : ℝ → ℝ, ContDiff ℝ 2 eta → (∀ t ∉ Icc a b, eta t = 0) →
        ∫ t in (0 : ℝ)..T, f t * eta t = 0) :
    ∀ t ∈ Ioo 0 T, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine not_pos_of_integral_mul_eq_zero (f := fun t ↦ -f t) hf.neg ?_ ht₀ (by linarith)
    intro a b ha hab hb eta heta hsupp
    have h := hvanish a b ha hab hb eta heta hsupp
    have heq : (fun t ↦ -f t * eta t) = fun t ↦ -(f t * eta t) := by ext t; ring
    rw [heq, intervalIntegral.integral_neg, h, neg_zero]
  · exact not_pos_of_integral_mul_eq_zero hf hvanish ht₀ hpos

/-! ### Necessary Conditions: Euler-Lagrange Equation and Boundary Conditions -/

/-- Necessary Euler-Lagrange equation from stationarity of `firstVariation`: if the first
variation with $\tau = 0$ vanishes for all $C^2$ test functions $\eta$ with
$\eta(0) = \dot{\eta}(0) = \eta(T) = \dot{\eta}(T) = 0$, then
$x^{(4)}(t) - \lambda n x(t)^{n-1} = 0$ on $(0, T)$. -/
theorem eulerLagrange_of_firstVariation_eq_zero {lam n T : ℝ} (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x)
    (hxC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hxcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    (hstat : ∀ eta : ℝ → ℝ, ContDiff ℝ 2 eta →
      eta 0 = 0 → deriv eta 0 = 0 → eta T = 0 → deriv eta T = 0 →
      firstVariation lam n T x eta 0 = 0) :
    ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1) = 0 := by
  have hx4cont : ContinuousOn (iteratedDeriv 4 x) (Ioo 0 T) := fun t ht ↦ by
    have h0 := contDiffAt_iteratedDeriv_add 4 0
      (by simpa using hxC4.contDiffAt (Ioo_mem_nhds ht.1 ht.2))
    exact h0.continuousAt.continuousWithinAt
  have hcx_cc : ContinuousOn x (Icc 0 T) := by
    simpa only [iteratedDeriv_zero] using hxcont 0 (by omega)
  have hcx_oo : ContinuousOn x (Ioo 0 T) := hcx_cc.mono Ioo_subset_Icc_self
  have hpow_cont : ContinuousOn (fun t ↦ (x t) ^ (n - 1)) (Ioo 0 T) := by
    intro t ht
    exact ((Real.continuousAt_rpow_const (x t) (n - 1) (Or.inl (ne_of_gt (hpos t ht)))).comp
      (hcx_oo.continuousAt (Ioo_mem_nhds ht.1 ht.2))).continuousWithinAt
  have hf_cont : ContinuousOn (fun t ↦ iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1))
      (Ioo 0 T) := hx4cont.sub (continuousOn_const.mul hpow_cont)
  refine fundamental_lemma_calc_var hf_cont ?_
  intro a b ha hab hb eta heta hsupp
  have he0 : eta 0 = 0 := hsupp 0 (fun h ↦ not_le_of_gt ha h.1)
  have heT : eta T = 0 := hsupp T (fun h ↦ not_le_of_gt hb h.2)
  have hde0 : deriv eta 0 = 0 := by
    have heq : eta =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ha] with s (hs : s < a)
      exact hsupp s (fun h ↦ not_le_of_gt hs h.1)
    rw [heq.deriv_eq, deriv_const]
  have hdeT : deriv eta T = 0 := by
    have heq : eta =ᶠ[𝓝 T] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hb] with s (hs : b < s)
      exact hsupp s (fun h ↦ not_le_of_gt hs h.2)
    rw [heq.deriv_eq, deriv_const]
  have hetacont := continuousOn_iteratedDeriv_of_contDiff_two (T := T) heta
  have hint4 : IntervalIntegrable (fun t ↦ iteratedDeriv 4 x t * eta t) volume 0 T :=
    (continuousOn_mul_of_support_Icc ha hb hx4cont heta.continuous
      hsupp).intervalIntegrable_of_Icc (le_of_lt hT)
  have hint_pow : IntervalIntegrable (fun t ↦ (x t) ^ (n - 1) * eta t) volume 0 T :=
    (continuousOn_mul_of_support_Icc ha hb hpow_cont heta.continuous
      hsupp).intervalIntegrable_of_Icc (le_of_lt hT)
  have hfv := hstat eta heta he0 hde0 heT hdeT
  have hibp := firstVariation_eq_ibp (lam := lam) (n := n) (tau := 0) (le_of_lt hT)
    hxC4 hxcont heta.contDiffOn hetacont hint4 hint_pow he0 hde0 (by simp [heT])
  rw [hfv, hdeT, mul_zero, mul_zero, add_zero, add_zero] at hibp
  exact hibp.symm

/-- For $\lambda = -1$, vanishing of `firstVariation` yields `SatisfiesEL n T x`. -/
theorem satisfiesEL_of_lam_neg_one {n T : ℝ} (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x)
    (hxC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hxcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    (hstat : ∀ eta : ℝ → ℝ, ContDiff ℝ 2 eta →
      eta 0 = 0 → deriv eta 0 = 0 → eta T = 0 → deriv eta T = 0 →
      firstVariation (-1) n T x eta 0 = 0) :
    SatisfiesEL n T x := by
  intro t ht
  have h := eulerLagrange_of_firstVariation_eq_zero hT hpos hxC4 hxcont hstat t ht
  linarith

/-- Rescaling from $\lambda = -\Lambda^4$ ($\Lambda > 0$) to the dimensionless Euler-Lagrange
equation (Eq. ): if $x^{(4)} + \Lambda^4 n x^{n-1} = 0$ on $(0, T)$, then
$\hat{x}(u) = x(u / \Lambda)$ satisfies `SatisfiesEL n (Λ * T) x̂`. -/
theorem satisfiesEL_of_rescaled_lam {lam n Lam T : ℝ} (hLam : 0 < Lam)
    (hlam : lam = -(Lam ^ 4)) {x : ℝ → ℝ}
    (hel : ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1) = 0) :
    SatisfiesEL n (Lam * T) (fun u ↦ x (u / Lam)) := by
  intro u hu
  have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
  have ht : u / Lam ∈ Ioo 0 T := by
    refine ⟨div_pos hu.1 hLam, ?_⟩
    exact (div_lt_iff₀ hLam).mpr (by linarith [hu.2])
  have hderiv : iteratedDeriv 4 (fun s ↦ x (s / Lam)) u =
      Lam⁻¹ ^ 4 * iteratedDeriv 4 x (u / Lam) := by
    have hfun : (fun s ↦ x (s / Lam)) = (fun s ↦ x (Lam⁻¹ * s)) := by
      ext s; rw [div_eq_inv_mul]
    rw [hfun]
    have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left 4 Lam⁻¹ x) u
    simpa only [smul_eq_mul, div_eq_inv_mul] using h
  have hx4 := hel (u / Lam) ht
  rw [hlam] at hx4
  rw [hderiv]
  have hLam4 : Lam ^ 4 ≠ 0 := pow_ne_zero 4 hLam_ne
  have hinv4 : Lam⁻¹ ^ 4 * Lam ^ 4 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hLam_ne, one_pow]
  calc
    Lam⁻¹ ^ 4 * iteratedDeriv 4 x (u / Lam) + n * x (u / Lam) ^ (n - 1)
      = Lam⁻¹ ^ 4 * (iteratedDeriv 4 x (u / Lam) - -(Lam ^ 4) * n * x (u / Lam) ^ (n - 1)) := by
        have h1 : Lam⁻¹ ^ 4 * (-(Lam ^ 4) * n * x (u / Lam) ^ (n - 1)) =
            -(n * x (u / Lam) ^ (n - 1)) := by
          calc
            Lam⁻¹ ^ 4 * (-(Lam ^ 4) * n * x (u / Lam) ^ (n - 1))
              = -(Lam⁻¹ ^ 4 * Lam ^ 4) * (n * x (u / Lam) ^ (n - 1)) := by ring
            _ = -(n * x (u / Lam) ^ (n - 1)) := by rw [hinv4]; ring
        linarith
    _ = 0 := by rw [hx4, mul_zero]

/-- Natural boundary condition (Eq. ): varying $\dot{\eta}(T)$ via the cubic test
function $\eta(t) = t^2(t - T)$ with $\tau = 0$ yields $\ddot{x}(T) = 0$. -/
theorem naturalBC_of_firstVariation_eq_zero {lam n T : ℝ} (hT : 0 < T) {x : ℝ → ℝ}
    (hxC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hxcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    (hel : ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1) = 0)
    (hint4 : IntervalIntegrable (fun t ↦ iteratedDeriv 4 x t * (t ^ 2 * (t - T))) volume 0 T)
    (hint_pow : IntervalIntegrable (fun t ↦ (x t) ^ (n - 1) * (t ^ 2 * (t - T))) volume 0 T)
    (hstat : firstVariation lam n T x (fun t ↦ t ^ 2 * (t - T)) 0 = 0) :
    SatisfiesNaturalBC T x := by
  let eta : ℝ → ℝ := fun t ↦ t ^ 2 * (t - T)
  have heta : ContDiff ℝ 2 eta := by fun_prop
  have hd_eta : ∀ t, HasDerivAt eta (3 * t ^ 2 - 2 * T * t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ ↦ s - T) 1 t := (hasDerivAt_id t).sub_const T
    exact (h1.mul h2).congr_deriv (by ring)
  have he0 : eta 0 = 0 := by simp [eta]
  have heT : eta T = 0 := by simp [eta]
  have hde0 : deriv eta 0 = 0 := by rw [(hd_eta 0).deriv]; ring
  have hdeT : deriv eta T = T ^ 2 := by rw [(hd_eta T).deriv]; ring
  have hetacont := continuousOn_iteratedDeriv_of_contDiff_two (T := T) heta
  have hibp := firstVariation_eq_ibp (lam := lam) (n := n) (tau := 0) (le_of_lt hT)
    hxC4 hxcont heta.contDiffOn hetacont hint4 hint_pow he0 hde0 (by simp [heT])
  have hint0 := integral_el_mul_eq_zero (eta := eta) hT hel
  rw [hstat, hint0, hdeT, zero_add, mul_zero, add_zero] at hibp
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hT)
  rw [satisfiesNaturalBC_iff]
  exact (mul_eq_zero.mp hibp.symm).resolve_right hT2

/-- Free-endpoint condition (Eq. ): varying the endpoint time with $\tau = 1$ and
$\eta(t) = -\dot{x}(T)(t / T)^2$ when $x(T) = \ddot{x}(T) = 0$ and $n > 0$ yields
$\dddot{x}(T)\dot{x}(T) = 0$, hence $\dot{x}(T) = 0$ or `SatisfiesFreeTimeBC T x`. -/
theorem freeTimeBC_or_deriv_zero_of_firstVariation_eq_zero {lam n T : ℝ} (hn : 0 < n)
    (hT : 0 < T) {x : ℝ → ℝ}
    (hxC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hxcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    (hel : ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t - lam * n * (x t) ^ (n - 1) = 0)
    (hxT : x T = 0) (hnat : SatisfiesNaturalBC T x)
    (hint4 : IntervalIntegrable
      (fun t ↦ iteratedDeriv 4 x t * (-(deriv x T) * (t / T) ^ 2)) volume 0 T)
    (hint_pow : IntervalIntegrable
      (fun t ↦ (x t) ^ (n - 1) * (-(deriv x T) * (t / T) ^ 2)) volume 0 T)
    (hstat : firstVariation lam n T x (fun t ↦ -(deriv x T) * (t / T) ^ 2) 1 = 0) :
    deriv x T = 0 ∨ SatisfiesFreeTimeBC T x := by
  let eta : ℝ → ℝ := fun t ↦ -(deriv x T) * (t / T) ^ 2
  have heta : ContDiff ℝ 2 eta := by fun_prop
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hd_eta : ∀ t, HasDerivAt eta (-(deriv x T) * (2 * t / T ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := (hasDerivAt_id t).div_const T
    have h2 := (h1.pow 2).const_mul (-(deriv x T))
    refine h2.congr_deriv ?_
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    push_cast
    field_simp [hT_ne]
  have he0 : eta 0 = 0 := by simp [eta]
  have heT : eta T = -(deriv x T * 1) := by simp [eta, div_self hT_ne]
  have hde0 : deriv eta 0 = 0 := by rw [(hd_eta 0).deriv]; ring
  have hetacont := continuousOn_iteratedDeriv_of_contDiff_two (T := T) heta
  have hibp := firstVariation_eq_ibp (lam := lam) (n := n) (tau := 1) (le_of_lt hT)
    hxC4 hxcont heta.contDiffOn hetacont hint4 hint_pow he0 hde0 heT
  have hint0 := integral_el_mul_eq_zero (eta := eta) hT hel
  rw [hstat, hint0, hnat, hxT, Real.zero_rpow (ne_of_gt hn)] at hibp
  have hprod : iteratedDeriv 3 x T * deriv x T = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h3 | h1
  · exact Or.inr h3
  · exact Or.inl h1

end Papers.arxiv_2302_04029
