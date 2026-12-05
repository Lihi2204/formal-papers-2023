module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Backward–Forward Systems, Lemma `Lemma_foundation`, and Parameterization Metrics

This module proves the foundational analytical results of Sections 2–3.1 and Appendix A of
`arXiv:2307.06537v2` (`OPM_transitions_arXiv_v2.tex`):

1. **Backward–Forward (BF) ODE solutions** (Eqs. `Eq_BF`, `Eq_h1_tau`, `Eq_BF_withforcing`,
   `eq_h1_NDS0`, `Eq_qn_withF`, `eq_h1_NDS`): `bfBackwardSol` uniquely solves the terminal-value
   coarse-scale ODE `dp/ds = A_c p + F_c(s)` with `p(t) = X`, and `bfForwardSol` uniquely solves
   the initial-value small-scale ODE `dq/ds = A_s q + G_s(p(s)) + F_s(s)` with `q(t - τ) = 0`,
   simplifying via change of variables `s' = s + t` to Eq. `Eq_qn_withF` and (when `F_c = 0`) to
   `bfForwardSolZeroCoarse` (Eq. `eq_h1_NDS`).
2. **Lemma `Lemma_foundation`** (Appendix A, Eqs. `eq_h1_NDS`, `Eq_invariance_NDS`, `Def_L`):
   for `Π_c F = 0`, `Φ_τ(X, t) = Ψ_τ(X) + g_τ(t)` is differentiable in `X` and `t` and satisfies
   the perturbed homological PDE
   `∂_t Φ_τ(X, t) + 𝓛_A[Φ_τ(·, t)](X) = G_s(X) - exp (τ A_s) G_s(exp (-τ A_c) X)`
   `+ F_s(t) - exp (τ A_s) F_s(t - τ)`.
   The proof follows Appendix A verbatim via `φ(r) = Ψ_τ(exp (r A_c) X)` and
   `φ̃(r) = g_τ(t + r)`.
3. **Exogenous memory ODE** (Eqs. `Eq_def_I`, `Eq_for_I`): the integral
   `I(t) = exp (κ t) ∫_{t - τ}^t exp (-κ s) f(s) ds` solves
   `dI/dt = κ I(t) + f(t) - exp (κ τ) f(t - τ)`.
4. **Parameterization defect and correlation properties** (Section 2, Eqs. `Eq_minQnHn`,
   `Eq_geom_interp0`, `Eq_corr_param`): non-negativity of `paramDefect`, Galerkin value `Q_n = 1`
   at `Φ_n = 0`, exact-slaving value `Q_n = 0`, distance bound to the graph manifold
   `dist(y(t), 𝔐_τ(t))² ≤ ∑ 𝒬_n`, and Cauchy–Schwarz bound `|c(t)| ≤ 1` for `paramCorrelation`.
5. **Periodic homological spectrum** (Section 3.1, lines 363–379): eigenfunctions
   `exp (i ν (π / T) t) X_i X_j e_n` of `∂_t + 𝓛_A` have eigenvalues `i ν (π / T) + δ_{ij}^n`.

## Main declarations

- `Papers.arxiv_2307_06537.hasDerivAt_bfBackwardSol`
- `Papers.arxiv_2307_06537.eq_bfBackwardSol_of_hasDerivAt`
- `Papers.arxiv_2307_06537.existsUnique_bfForward_ode`
- `Papers.arxiv_2307_06537.bfForwardSol_eq_shift`
- `Papers.arxiv_2307_06537.bfForwardSol_eq_bfForwardSolZeroCoarse`
- `Papers.arxiv_2307_06537.lemma_foundation_bf_sol`
- `Papers.arxiv_2307_06537.lemma_foundation_partI`
- `Papers.arxiv_2307_06537.lemma_foundation_partII`
- `Papers.arxiv_2307_06537.lemma_foundation_homological_pde`
- `Papers.arxiv_2307_06537.hasDerivAt_exogenousMemoryIntegral`
- `Papers.arxiv_2307_06537.normalizedParamDefect_zero_param`
- `Papers.arxiv_2307_06537.normalizedParamDefect_exact_slaving`
- `Papers.arxiv_2307_06537.timeMean_sq_dist_graph_le_sum_paramDefect`
- `Papers.arxiv_2307_06537.abs_paramCorrelation_le_one`
- `Papers.arxiv_2307_06537.homological_periodic_mode_eigenvalue`

## Source correspondence

Corresponds to Section 2 (`Eq_minQnHn`, `Eq_geom_interp0`), Section 3.1 (`Eq_BF`, `Eq_h1_tau`,
`Eq_BF_withforcing`, `eq_h1_NDS0`, `Eq_qn_withF`, `Lemma_foundation`, `eq_h1_NDS`,
`Eq_invariance_NDS`, `Def_L`, `Eq_homological_NDS`, and lines 363–379), Section 3.3.2
(`Eq_def_I`, `Eq_for_I`), Section 5.4 (`Eq_corr_param`), and Appendix A (`Proof_Lemma`,
`dPhi_eq1`–`Eq_invariance_NDS_partII`) in `OPM_transitions_arXiv_v2.tex` (`arXiv:2307.06537v2`).
-/

public section

open scoped InnerProductSpace
open MeasureTheory NormedSpace Set ContinuousLinearMap

noncomputable section

namespace Papers.arxiv_2307_06537

/-! ### Operator exponential helpers -/

section OpExpHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma opExp_zero (A : E →L[ℝ] E) : opExp A 0 = ContinuousLinearMap.id ℝ E := by
  simp [opExp_apply, ContinuousLinearMap.one_def]

private lemma opExp_comm_apply (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    opExp A t (A x) = A (opExp A t x) := by
  have h : Commute (NormedSpace.exp (t • A)) A := ((Commute.refl A).smul_left t).exp_left
  have h' : (NormedSpace.exp (t • A) * A) x = (A * NormedSpace.exp (t • A)) x :=
    congrArg (fun C : E →L[ℝ] E ↦ C x) h.eq
  simpa only [opExp_apply, mul_apply_eq_comp] using h'

variable [CompleteSpace E]

private lemma opExp_add (A : E →L[ℝ] E) (s t : ℝ) (x : E) :
    opExp A (s + t) x = opExp A s (opExp A t x) := by
  simp only [opExp_apply]
  exact ContinuousLinearMap.exp_add_smul_apply A s t x

private lemma hasDerivAt_opExp_apply (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ opExp A s x) (A (opExp A t x)) t := by
  simpa only [opExp_apply, mul_apply_eq_comp, map_zero, add_zero] using
    (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)

private lemma continuous_opExp (A : E →L[ℝ] E) : Continuous (opExp A) := by
  rw [opExp_def]
  exact (differentiable_exp_smul_const ℝ A).continuous

private lemma continuous_opExp_apply (A : E →L[ℝ] E) (x : E) :
    Continuous (fun s : ℝ ↦ opExp A s x) :=
  (continuous_opExp A).clm_apply continuous_const

private lemma contDiff_opExp_normed (A : E →L[ℝ] E) :
    ContDiff ℝ 1 (fun t : ℝ ↦ opExp A t) := by
  have h1 : ContDiff ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    contDiff_iff_contDiffAt.2 fun B ↦ (exp_analytic (𝕂 := ℝ) B).contDiffAt (n := 1)
  have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ t • A) := contDiff_id.smul contDiff_const
  simpa only [opExp_apply, Function.comp_def] using h1.comp h2

end OpExpHelpers

/-! ### Backward–Forward ODE Solutions (Eqs. `Eq_BF_withforcing`, `eq_h1_NDS0`, `Eq_qn_withF`) -/

section BFSystem

variable {Hc Hs : Type*} [NormedAddCommGroup Hc] [NormedSpace ℝ Hc]
  [NormedAddCommGroup Hs] [NormedSpace ℝ Hs]

/-- Terminal value of the backward solution: `bfBackwardSol Ac Fc t X t = X`. -/
lemma bfBackwardSol_self (Ac : Hc →L[ℝ] Hc) (Fc : ℝ → Hc) (t : ℝ) (X : Hc) :
    bfBackwardSol Ac Fc t X t = X := by
  simp [bfBackwardSol_apply]

/-- When `Fc = 0`, the backward solution reduces to `exp ((s - t) A_c) X`. -/
lemma bfBackwardSol_zero_forcing (Ac : Hc →L[ℝ] Hc) (t : ℝ) (X : Hc) (s : ℝ) :
    bfBackwardSol Ac 0 t X s = opExp Ac (s - t) X := by
  simp [bfBackwardSol_apply]

/-- Change of variables `s' = s + t` in `bfForwardSol` (Eq. `Eq_qn_withF`):
`q_{X,τ}(t) = ∫_{-τ}^0 exp (-s A_s) (G_s(exp (s A_c) X - η(s)) + F_s(s + t)) ds`
where `η(s) = ∫_s^0 exp ((s - r) A_c) F_c(r + t) dr`. -/
theorem bfForwardSol_eq_shift (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fc : ℝ → Hc) (Fs : ℝ → Hs) (τ : ℝ) (X : Hc) (t : ℝ) :
    bfForwardSol Ac As Gs Fc Fs τ X t =
      ∫ s in (-τ)..(0 : ℝ), opExp As (-s)
        (Gs (opExp Ac s X - ∫ r in s..(0 : ℝ), opExp Ac (s - r) (Fc (r + t))) + Fs (s + t)) := by
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun s' ↦ opExp As (t - s') (Gs (bfBackwardSol Ac Fc t X s') + Fs s'))
    (a := -τ) (b := (0 : ℝ)) t
  have ha : -τ + t = t - τ := by ring
  have hb : (0 : ℝ) + t = t := zero_add t
  rw [ha, hb] at hshift
  rw [bfForwardSol_apply, ← hshift]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have ht1 : t - (s + t) = -s := by ring
  have ht2 : s + t - t = s := by ring
  have hη : ∫ r in (s + t)..t, opExp Ac (s + t - r) (Fc r) =
      ∫ r in s..(0 : ℝ), opExp Ac (s - r) (Fc (r + t)) := by
    have h2 := intervalIntegral.integral_comp_add_right
      (f := fun r' ↦ opExp Ac (s + t - r') (Fc r')) (a := s) (b := (0 : ℝ)) t
    rw [zero_add] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hr : s + t - (r + t) = s - r := by ring
    rw [hr]
  simp only [bfBackwardSol_apply, ht1, ht2, hη]

variable [CompleteSpace Hc] [CompleteSpace Hs]

/-- The backward solution `bfBackwardSol` satisfies `dp/ds = A_c p(s) + F_c(s)` everywhere
(Eq. `BF1_withforcing`). -/
theorem hasDerivAt_bfBackwardSol (Ac : Hc →L[ℝ] Hc) {Fc : ℝ → Hc} (hFc : Continuous Fc)
    (t : ℝ) (X : Hc) (s : ℝ) :
    HasDerivAt (bfBackwardSol Ac Fc t X) (Ac (bfBackwardSol Ac Fc t X s) + Fc s) s := by
  let g : ℝ → Hc := fun r ↦ opExp Ac (-r) (Fc r)
  have hg : Continuous g :=
    ((continuous_opExp Ac).comp continuous_neg).clm_apply hFc
  have hrep : bfBackwardSol Ac Fc t X =
      fun u ↦ opExp Ac u (opExp Ac (-t) X + ∫ r in t..u, g r) := by
    funext u
    have hsplit : ∀ r : ℝ, opExp Ac (u - r) (Fc r) = opExp Ac u (g r) := fun r ↦ by
      rw [sub_eq_add_neg, opExp_add]
    simp only [bfBackwardSol_apply, hsplit]
    rw [(opExp Ac u).intervalIntegral_comp_comm (hg.intervalIntegrable u t),
      intervalIntegral.integral_symm t u, map_neg, sub_neg_eq_add,
      sub_eq_add_neg, opExp_add, ← map_add]
  rw [hrep]
  have hi : HasDerivAt (fun u ↦ ∫ r in t..u, g r) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h := (hasDerivAt_exp_smul_const' Ac s).clm_apply
    ((hasDerivAt_const s (opExp Ac (-t) X)).add hi)
  have hinv : NormedSpace.exp (s • Ac) (NormedSpace.exp ((-s) • Ac) (Fc s)) = Fc s := by
    rw [← opExp_apply, ← opExp_apply, ← opExp_add, add_neg_cancel, opExp_zero, id_apply]
  simpa only [opExp_apply, g, Pi.add_apply, zero_add, mul_apply_eq_comp, hinv] using h

/-- Uniqueness for the backward ODE (Eq. `BF1_withforcing`): any global solution `p` of
`dp/ds = A_c p + F_c` with `p(t) = X` coincides with `bfBackwardSol Ac Fc t X`. -/
theorem eq_bfBackwardSol_of_hasDerivAt (Ac : Hc →L[ℝ] Hc) {Fc : ℝ → Hc} (hFc : Continuous Fc)
    {t : ℝ} {X : Hc} {p : ℝ → Hc} (hpt : p t = X)
    (hp : ∀ s : ℝ, HasDerivAt p (Ac (p s) + Fc s) s) :
    p = bfBackwardSol Ac Fc t X := by
  obtain ⟨u, _, huniq⟩ := Ac.existsUnique_hasDerivAt_add hFc X t
  exact (huniq p ⟨hpt, hp⟩).trans (huniq (bfBackwardSol Ac Fc t X)
    ⟨bfBackwardSol_self Ac Fc t X, hasDerivAt_bfBackwardSol Ac hFc t X⟩).symm

/-- The forward trajectory `q(u) = ∫_{t-τ}^u exp ((u - s') A_s) (G_s(p(s')) + F_s(s')) ds'`
solves the forward ODE `dq/du = A_s q(u) + G_s(p(u)) + F_s(u)` with `q(t - τ) = 0`, and its
value at `u = t` is `bfForwardSol` (Eqs. `BF2_withforcing`, `eq_h1_NDS0`). -/
theorem existsUnique_bfForward_ode (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) {Gs : Hc → Hs}
    (hGs : Continuous Gs) {Fc : ℝ → Hc} (hFc : Continuous Fc) {Fs : ℝ → Hs} (hFs : Continuous Fs)
    (τ t : ℝ) (X : Hc) :
    ∃! q : ℝ → Hs, q (t - τ) = 0 ∧
      (∀ u : ℝ, HasDerivAt q (As (q u) + Gs (bfBackwardSol Ac Fc t X u) + Fs u) u) ∧
      q t = bfForwardSol Ac As Gs Fc Fs τ X t := by
  let f : ℝ → Hs := fun u ↦ Gs (bfBackwardSol Ac Fc t X u) + Fs u
  have hp_cont : Continuous (bfBackwardSol Ac Fc t X) :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_bfBackwardSol Ac hFc t X s).continuousAt
  have hf : Continuous f := (hGs.comp hp_cont).add hFs
  let g : ℝ → Hs := fun s' ↦ opExp As (-s') (f s')
  have hg : Continuous g := ((continuous_opExp As).comp continuous_neg).clm_apply hf
  let q : ℝ → Hs := fun u ↦ ∫ s' in (t - τ)..u, opExp As (u - s') (f s')
  have hq_rep : q = fun u ↦ opExp As u (∫ s' in (t - τ)..u, g s') := by
    funext u
    have hsplit : ∀ s' : ℝ, opExp As (u - s') (f s') = opExp As u (g s') := fun s' ↦ by
      rw [sub_eq_add_neg, opExp_add]
    simp only [q, hsplit]
    exact (opExp As u).intervalIntegral_comp_comm (hg.intervalIntegrable (t - τ) u)
  have hq0 : q (t - τ) = 0 := by simp [q]
  have hqt : q t = bfForwardSol Ac As Gs Fc Fs τ X t := by
    simp only [q, f, bfForwardSol_apply]
  have hq_deriv : ∀ u : ℝ, HasDerivAt q (As (q u) + f u) u := by
    intro u
    rw [hq_rep]
    have hi : HasDerivAt (fun v ↦ ∫ s' in (t - τ)..v, g s') (g u) u :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (t - τ) u)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have h := (hasDerivAt_exp_smul_const' As u).clm_apply hi
    have hinv : NormedSpace.exp (u • As) (NormedSpace.exp ((-u) • As) (f u)) = f u := by
      rw [← opExp_apply, ← opExp_apply, ← opExp_add, add_neg_cancel, opExp_zero, id_apply]
    simpa only [opExp_apply, g, mul_apply_eq_comp, hinv] using h
  refine ⟨q, ⟨hq0, fun u ↦ by simpa [f, add_assoc] using hq_deriv u, hqt⟩, ?_⟩
  intro q' ⟨hq'0, hq'd, _⟩
  obtain ⟨u, _, huniq⟩ := As.existsUnique_hasDerivAt_add hf 0 (t - τ)
  have hq'd' : ∀ u : ℝ, HasDerivAt q' (As (q' u) + f u) u := fun u ↦ by
    simpa [f, add_assoc] using hq'd u
  exact (huniq q' ⟨hq'0, hq'd'⟩).trans (huniq q ⟨hq0, hq_deriv⟩).symm

/-- When `Π_c F = 0`, `bfForwardSol` splits into `Ψ_τ(X) + g_τ(t)` (Eq. `eq_h1_NDS` in
Lemma `Lemma_foundation`). -/
theorem bfForwardSol_eq_bfForwardSolZeroCoarse (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs)
    {Gs : Hc → Hs} (hGs : Continuous Gs) {Fs : ℝ → Hs} (hFs : Continuous Fs)
    (τ : ℝ) (X : Hc) (t : ℝ) :
    bfForwardSol Ac As Gs 0 Fs τ X t = bfForwardSolZeroCoarse Ac As Gs Fs τ X t := by
  rw [bfForwardSol_eq_shift]
  simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, sub_zero, map_add]
  have h1 : Continuous fun s : ℝ ↦ opExp As (-s) (Gs (opExp Ac s X)) :=
    ((continuous_opExp As).comp continuous_neg).clm_apply (hGs.comp (continuous_opExp_apply Ac X))
  have h2 : Continuous fun s : ℝ ↦ opExp As (-s) (Fs (s + t)) :=
    ((continuous_opExp As).comp continuous_neg).clm_apply
      (hFs.comp (continuous_id.add continuous_const))
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  simp only [bfForwardSolZeroCoarse_apply, bfNonlinearPart_apply, bfForcingPart_apply]

/-- **First part of Lemma `Lemma_foundation`** (`Eq_BF_withforcing`, `eq_h1_NDS`): when `Π_c F = 0`,
the unique solution of the forward equation `dq/ds = A_s q + G_s(exp ((s - t) A_c) X) + F_s(s)`
with `q(t - τ) = 0` evaluates at `s = t` to
`q_{X,τ}(t) = ∫_{-τ}^0 exp (-s A_s) G_s(exp (s A_c) X) ds + ∫_{-τ}^0 exp (-s A_s) F_s(s + t) ds`. -/
theorem lemma_foundation_bf_sol (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) {Gs : Hc → Hs}
    (hGs : Continuous Gs) {Fs : ℝ → Hs} (hFs : Continuous Fs) (τ t : ℝ) (X : Hc) :
    ∃! q : ℝ → Hs, q (t - τ) = 0 ∧
      (∀ u : ℝ, HasDerivAt q (As (q u) + Gs (opExp Ac (u - t) X) + Fs u) u) ∧
      q t = bfForwardSolZeroCoarse Ac As Gs Fs τ X t := by
  obtain ⟨q, ⟨hq0, hqd, hqt⟩, huniq⟩ :=
    existsUnique_bfForward_ode Ac As hGs continuous_zero hFs τ t X
  simp only [bfBackwardSol_zero_forcing] at hqd
  rw [bfForwardSol_eq_bfForwardSolZeroCoarse Ac As hGs hFs] at hqt
  refine ⟨q, ⟨hq0, hqd, hqt⟩, ?_⟩
  intro q' ⟨hq'0, hq'd, hq't⟩
  exact huniq q' ⟨hq'0, by simpa only [bfBackwardSol_zero_forcing] using hq'd,
    by rwa [bfForwardSol_eq_bfForwardSolZeroCoarse Ac As hGs hFs]⟩

/-! ### Proof of Lemma `Lemma_foundation` (Appendix A: Eqs. `dPhi_eq1`–`Eq_invariance_NDS`) -/

/-- Differentiation of a moving-endpoint integral with operator exponential kernel:
for continuous `h : ℝ → Hs`, the curve `r ↦ ∫_{r - τ}^r exp ((r - s') A_s) (h s') ds'` has
derivative `h(r) - exp (τ A_s) (h (r - τ)) + A_s (∫_{r - τ}^r exp ((r - s') A_s) (h s') ds')`
(Appendix A, Eqs. `dPhi_eq1` and `dPhi_eq3`). -/
private theorem hasDerivAt_moving_exp_integral (As : Hs →L[ℝ] Hs) {h : ℝ → Hs}
    (hh : Continuous h) (τ r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ s' in (u - τ)..u, opExp As (u - s') (h s'))
      (h r - opExp As τ (h (r - τ)) +
        As (∫ s' in (r - τ)..r, opExp As (r - s') (h s'))) r := by
  let g : ℝ → Hs := fun s' ↦ opExp As (-s') (h s')
  have hg : Continuous g := ((continuous_opExp As).comp continuous_neg).clm_apply hh
  have hrep : (fun u : ℝ ↦ ∫ s' in (u - τ)..u, opExp As (u - s') (h s')) =
      fun u ↦ opExp As u (∫ s' in (u - τ)..u, g s') := by
    funext u
    have hsplit : ∀ s' : ℝ, opExp As (u - s') (h s') = opExp As u (g s') := fun s' ↦ by
      rw [sub_eq_add_neg, opExp_add]
    simp only [hsplit]
    exact (opExp As u).intervalIntegral_comp_comm (hg.intervalIntegrable (u - τ) u)
  rw [hrep]
  have hsub : HasDerivAt (fun u : ℝ ↦ u - τ) 1 r := (hasDerivAt_id r).sub_const τ
  have hi_right : HasDerivAt (fun u : ℝ ↦ ∫ s' in (0 : ℝ)..u, g s') (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hi_left : HasDerivAt (fun u : ℝ ↦ ∫ s' in (0 : ℝ)..(u - τ), g s') (g (r - τ)) r := by
    have h1 : HasDerivAt (fun u : ℝ ↦ ∫ s' in (0 : ℝ)..u, g s') (g (r - τ)) (r - τ) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (r - τ))
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa only [Function.comp_def, one_smul] using h1.scomp r hsub
  have hi_diff : HasDerivAt (fun u : ℝ ↦ ∫ s' in (u - τ)..u, g s') (g r - g (r - τ)) r := by
    have heq : (fun u : ℝ ↦ ∫ s' in (u - τ)..u, g s') =
        fun u ↦ (∫ s' in (0 : ℝ)..u, g s') - (∫ s' in (0 : ℝ)..(u - τ), g s') := by
      funext u
      rw [eq_sub_iff_add_eq, add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable 0 (u - τ)) (hg.intervalIntegrable (u - τ) u)]
    rw [heq]
    exact hi_right.sub hi_left
  have hprod := (hasDerivAt_exp_smul_const' As r).clm_apply hi_diff
  have h1 : NormedSpace.exp (r • As) (g r) = h r := by
    rw [← opExp_apply]
    simp only [g]
    rw [← opExp_add, add_neg_cancel, opExp_zero, id_apply]
  have h2 : NormedSpace.exp (r • As) (g (r - τ)) = opExp As τ (h (r - τ)) := by
    rw [← opExp_apply]
    simp only [g]
    rw [← opExp_add]
    have harg : r + -(r - τ) = τ := by ring
    rw [harg]
  have h3 : (As * NormedSpace.exp (r • As)) (∫ s' in (r - τ)..r, g s') =
      As (∫ s' in (r - τ)..r, opExp As (r - s') (h s')) := by
    rw [mul_apply_eq_comp]
    congr 1
    rw [← opExp_apply]
    exact (congrFun hrep r).symm
  have hfun : (fun u : ℝ ↦ opExp As u (∫ s' in (u - τ)..u, g s')) =
      fun u : ℝ ↦ NormedSpace.exp (u • As) (∫ s' in (u - τ)..u, g s') := by
    funext u
    simp only [opExp_apply]
  rw [hfun]
  convert hprod using 1
  rw [map_sub, h1, h2, h3]
  abel

/-- Spatial Fréchet differentiability of `Ψ_τ(X) = ∫_{-τ}^0 exp (-s A_s) G_s(exp (s A_c) X) ds`
when `G_s` is `C¹` on `H_c` (justification of `Eq_invariance_NDS_partI` in Appendix A). -/
theorem differentiableAt_bfNonlinearPart (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) {Gs : Hc → Hs}
    (hGs : ContDiff ℝ 1 Gs) (τ : ℝ) (X : Hc) :
    DifferentiableAt ℝ (bfNonlinearPart Ac As Gs τ) X := by
  let F : Hc → ℝ → Hs := fun Y s ↦ opExp As (-s) (Gs (opExp Ac s Y))
  have hF_contDiff : ContDiff ℝ 1 F.uncurry := by
    have h1 : ContDiff ℝ 1 (fun p : Hc × ℝ ↦ opExp As (-p.2)) :=
      (contDiff_opExp_normed As).comp contDiff_snd.neg
    have h2 : ContDiff ℝ 1 (fun p : Hc × ℝ ↦ opExp Ac p.2) :=
      (contDiff_opExp_normed Ac).comp contDiff_snd
    have h3 : ContDiff ℝ 1 (fun p : Hc × ℝ ↦ Gs (opExp Ac p.2 p.1)) :=
      hGs.comp (h2.clm_apply contDiff_fst)
    exact h1.clm_apply h3
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := X) (u := Set.univ) Filter.univ_mem (a := -τ) (b := (0 : ℝ)) hF_contDiff.contDiffOn
  simpa only [bfNonlinearPart_def, F] using hderiv.differentiableAt

/-- **Appendix A, Part I** (`Eq_invariance_NDS_partI`): for `C¹` nonlinearity `G_s`,
`D Ψ_τ(X)(A_c X) = G_s(X) - exp (τ A_s) G_s(exp (-τ A_c) X) + A_s Ψ_τ(X)`. -/
theorem lemma_foundation_partI (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) {Gs : Hc → Hs}
    (hGs : ContDiff ℝ 1 Gs) (τ : ℝ) (X : Hc) :
    fderiv ℝ (bfNonlinearPart Ac As Gs τ) X (Ac X) =
      Gs X - opExp As τ (Gs (opExp Ac (-τ) X)) + As (bfNonlinearPart Ac As Gs τ X) := by
  let φ : ℝ → Hs := fun r ↦ bfNonlinearPart Ac As Gs τ (opExp Ac r X)
  have hφ_eq : φ = fun r ↦ ∫ s' in (r - τ)..r, opExp As (r - s') (Gs (opExp Ac s' X)) := by
    funext r
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun s' ↦ opExp As (r - s') (Gs (opExp Ac s' X))) (a := -τ) (b := (0 : ℝ)) r
    have ha : -τ + r = r - τ := by ring
    have hb : (0 : ℝ) + r = r := zero_add r
    rw [ha, hb] at hshift
    dsimp only [φ]
    rw [bfNonlinearPart_apply, ← hshift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hr1 : r - (s + r) = -s := by ring
    rw [hr1, ← opExp_add]
  have hh_cont : Continuous fun s' : ℝ ↦ Gs (opExp Ac s' X) :=
    hGs.continuous.comp (continuous_opExp_apply Ac X)
  have hd1 : HasDerivAt φ
      (Gs (opExp Ac 0 X) - opExp As τ (Gs (opExp Ac (0 - τ) X)) +
        As (∫ s' in (0 - τ)..(0 : ℝ), opExp As (0 - s') (Gs (opExp Ac s' X)))) 0 := by
    rw [hφ_eq]
    exact hasDerivAt_moving_exp_integral As hh_cont τ 0
  have hd2 : HasDerivAt φ (fderiv ℝ (bfNonlinearPart Ac As Gs τ) X (Ac X)) 0 := by
    have hΨ : HasFDerivAt (bfNonlinearPart Ac As Gs τ)
        (fderiv ℝ (bfNonlinearPart Ac As Gs τ) X) (opExp Ac 0 X) := by
      rw [opExp_zero, id_apply]
      exact (differentiableAt_bfNonlinearPart Ac As hGs τ X).hasFDerivAt
    have hflow : HasDerivAt (fun r : ℝ ↦ opExp Ac r X) (Ac X) 0 := by
      simpa [opExp_zero] using hasDerivAt_opExp_apply Ac X 0
    exact hΨ.comp_hasDerivAt 0 hflow
  have heq := hd2.unique hd1
  simpa [opExp_zero, bfNonlinearPart_apply] using heq

/-- **Appendix A, Part II** (`Eq_invariance_NDS_partII`): for continuous forcing `F_s`,
`∂_t g_τ(t) = F_s(t) - exp (τ A_s) F_s(t - τ) + A_s g_τ(t)`. -/
theorem lemma_foundation_partII (As : Hs →L[ℝ] Hs) {Fs : ℝ → Hs} (hFs : Continuous Fs)
    (τ t : ℝ) :
    HasDerivAt (bfForcingPart As Fs τ)
      (Fs t - opExp As τ (Fs (t - τ)) + As (bfForcingPart As Fs τ t)) t := by
  let φt : ℝ → Hs := fun r ↦ bfForcingPart As Fs τ (t + r)
  have hφt_eq : φt = fun r ↦ ∫ s' in (r - τ)..r, opExp As (r - s') (Fs (s' + t)) := by
    funext r
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun s' ↦ opExp As (r - s') (Fs (s' + t))) (a := -τ) (b := (0 : ℝ)) r
    have ha : -τ + r = r - τ := by ring
    have hb : (0 : ℝ) + r = r := zero_add r
    rw [ha, hb] at hshift
    dsimp only [φt]
    rw [bfForcingPart_apply, ← hshift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hr1 : r - (s + r) = -s := by ring
    have hr2 : s + r + t = s + (t + r) := by ring
    rw [hr1, hr2]
  have hh_cont : Continuous fun s' : ℝ ↦ Fs (s' + t) :=
    hFs.comp (continuous_id.add continuous_const)
  have hd : HasDerivAt φt
      (Fs (0 + t) - opExp As τ (Fs ((0 - τ) + t)) +
        As (∫ s' in (0 - τ)..(0 : ℝ), opExp As (0 - s') (Fs (s' + t)))) 0 := by
    rw [hφt_eq]
    exact hasDerivAt_moving_exp_integral As hh_cont τ 0
  have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := hd.scomp_of_eq t hsub (sub_self t).symm
  have hfun : (φt ∘ fun u : ℝ ↦ u - t) = bfForcingPart As Fs τ := by
    funext u
    simp [φt, add_sub_cancel]
  have ht1 : (0 : ℝ) + t = t := zero_add t
  have ht2 : -τ + t = t - τ := by ring
  rw [hfun] at hcomp
  simp only [ht1, zero_sub, one_smul] at hcomp
  rw [ht2] at hcomp
  simpa only [bfForcingPart_apply] using hcomp

/-- **Lemma `Lemma_foundation`** (Section 3.1, Eqs. `eq_h1_NDS`, `Eq_invariance_NDS`, `Def_L`):
when `Π_c F = 0`, the BF-system manifold function `Φ_τ(X, t)` satisfies the first-order perturbed
homological PDE
`∂_t Φ_τ(X, t) + 𝓛_A[Φ_τ(·, t)](X) = G_s(X) - exp (τ A_s) G_s(exp (-τ A_c) X)`
`+ F_s(t) - exp (τ A_s) F_s(t - τ)`. -/
theorem lemma_foundation_homological_pde (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) {Gs : Hc → Hs}
    (hGs : ContDiff ℝ 1 Gs) {Fs : ℝ → Hs} (hFs : Continuous Fs) (τ : ℝ) (X : Hc) (t : ℝ) :
    deriv (fun s ↦ bfForwardSolZeroCoarse Ac As Gs Fs τ X s) t +
      homologicalOp Ac As (fun Y ↦ bfForwardSolZeroCoarse Ac As Gs Fs τ Y t) X =
        (Gs X - opExp As τ (Gs (opExp Ac (-τ) X))) +
          (Fs t - opExp As τ (Fs (t - τ))) := by
  have hdt : HasDerivAt (fun s ↦ bfForwardSolZeroCoarse Ac As Gs Fs τ X s)
      (Fs t - opExp As τ (Fs (t - τ)) + As (bfForcingPart As Fs τ t)) t := by
    have h := (hasDerivAt_const t (bfNonlinearPart Ac As Gs τ X)).add
      (lemma_foundation_partII As hFs τ t)
    have heq : (fun s ↦ bfForwardSolZeroCoarse Ac As Gs Fs τ X s) =
        (fun _ ↦ bfNonlinearPart Ac As Gs τ X) + bfForcingPart As Fs τ := by
      funext s
      simp [bfForwardSolZeroCoarse_apply]
    rw [heq]
    simpa only [zero_add] using h
  have hdx : fderiv ℝ (fun Y ↦ bfForwardSolZeroCoarse Ac As Gs Fs τ Y t) X =
      fderiv ℝ (bfNonlinearPart Ac As Gs τ) X := by
    have h := (differentiableAt_bfNonlinearPart Ac As hGs τ X).hasFDerivAt.add
      (hasFDerivAt_const (bfForcingPart As Fs τ t) X)
    have heq : (fun Y ↦ bfForwardSolZeroCoarse Ac As Gs Fs τ Y t) =
        bfNonlinearPart Ac As Gs τ + fun _ ↦ bfForcingPart As Fs τ t := by
      funext Y
      simp [bfForwardSolZeroCoarse_apply]
    rw [heq]
    simpa only [add_zero] using h.fderiv
  rw [hdt.deriv, homologicalOp_apply, hdx, lemma_foundation_partI Ac As hGs τ X,
    bfForwardSolZeroCoarse_apply, map_add]
  abel

end BFSystem

/-! ### Exogenous Memory ODE (Section 3.3.2, Eqs. `Eq_def_I` and `Eq_for_I`) -/

section ExogenousMemory

/-- **Exogenous memory ODE** (Eqs. `Eq_def_I`, `Eq_for_I`): for any continuous forcing `f : ℝ → ℂ`
and decay parameter `κ : ℂ`, `I(t) = exp (κ t) ∫_{t - τ}^t exp (-κ s) f(s) ds` satisfies
`dI/dt = κ I(t) + f(t) - exp (κ τ) f(t - τ)`. -/
theorem hasDerivAt_exogenousMemoryIntegral (κ : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (τ t : ℝ) :
    HasDerivAt (exogenousMemoryIntegral κ f τ)
      (κ * exogenousMemoryIntegral κ f τ t + f t - Complex.exp (κ * (τ : ℂ)) * f (t - τ)) t := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-κ * (s : ℂ)) * f s
  have hg : Continuous g :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hf
  have hsub : HasDerivAt (fun u : ℝ ↦ u - τ) 1 t := (hasDerivAt_id t).sub_const τ
  have hi_right : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hi_left : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..(u - τ), g s) (g (t - τ)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g (t - τ)) (t - τ) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (t - τ))
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa only [Function.comp_def, one_smul] using h1.scomp t hsub
  have hi_diff : HasDerivAt (fun u : ℝ ↦ ∫ s in (u - τ)..u, g s) (g t - g (t - τ)) t := by
    have heq : (fun u : ℝ ↦ ∫ s in (u - τ)..u, g s) =
        fun u ↦ (∫ s in (0 : ℝ)..u, g s) - (∫ s in (0 : ℝ)..(u - τ), g s) := by
      funext u
      rw [eq_sub_iff_add_eq, add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable 0 (u - τ)) (hg.intervalIntegrable (u - τ) u)]
    rw [heq]
    exact hi_right.sub hi_left
  have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (κ * (u : ℂ)))
      (Complex.exp (κ * (t : ℂ)) * κ) t := by
    have hmul : HasDerivAt (fun u : ℝ ↦ κ * (u : ℂ)) κ t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul κ
    simpa using hmul.cexp
  have hprod := hexp.mul hi_diff
  have h1 : Complex.exp (κ * (t : ℂ)) * g t = f t := by
    simp only [g]
    rw [← mul_assoc, ← Complex.exp_add]
    have harg : κ * (t : ℂ) + -κ * (t : ℂ) = 0 := by ring
    rw [harg, Complex.exp_zero, one_mul]
  have h2 : Complex.exp (κ * (t : ℂ)) * g (t - τ) = Complex.exp (κ * (τ : ℂ)) * f (t - τ) := by
    simp only [g]
    rw [← mul_assoc, ← Complex.exp_add]
    have harg : κ * (t : ℂ) + -κ * ((t - τ : ℝ) : ℂ) = κ * (τ : ℂ) := by
      push_cast
      ring
    rw [harg]
  have heq_fun : exogenousMemoryIntegral κ f τ =
      fun u : ℝ ↦ Complex.exp (κ * (u : ℂ)) * ∫ s in (u - τ)..u, g s := by
    funext u
    exact exogenousMemoryIntegral_apply κ f τ u
  rw [heq_fun]
  convert hprod using 1
  simp only [g]
  rw [mul_sub, h1, h2]
  ring

/-- The exogenous memory integral vanishes at `τ = 0`. -/
lemma exogenousMemoryIntegral_zero (κ : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    exogenousMemoryIntegral κ f 0 t = 0 := by
  simp [exogenousMemoryIntegral_apply]

end ExogenousMemory

/-! ### Parameterization Defect, Geometric Distance Bound, and Correlation (Sections 2 & 5.4) -/

section MetricProperties

/-- The parameterization defect `𝒬_n(τ, T)` is nonnegative whenever `T > 0`. -/
theorem paramDefect_nonneg {Hc E : Type*} [SeminormedAddCommGroup E] {t₀ T : ℝ} (hT : 0 < T)
    (yc : ℝ → Hc) (yn : ℝ → E) (Φn : ℝ → Hc → ℝ → E) (τ : ℝ) :
    0 ≤ paramDefect t₀ T yc yn Φn τ := by
  rw [paramDefect_def, timeMean_def]
  refine mul_nonneg (inv_nonneg.2 hT.le) ?_
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ sq_nonneg _

/-- For the flat Galerkin manifold (`Φ_n = 0`), the normalized defect equals `1` whenever
`\overline{|y_n|^2} ≠ 0` (Section 2, line 224). -/
theorem normalizedParamDefect_zero_param {Hc E : Type*} [SeminormedAddCommGroup E]
    {t₀ T : ℝ} {yc : ℝ → Hc} {yn : ℝ → E} {τ : ℝ}
    (hyn : timeMean t₀ T (fun t ↦ ‖yn t‖ ^ 2) ≠ 0) :
    normalizedParamDefect t₀ T yc yn (fun _ _ _ ↦ 0) τ = 1 := by
  rw [normalizedParamDefect_def, paramDefect_def]
  simp only [sub_zero]
  exact div_self hyn

/-- Under exact slaving (`y_n(t) = Φ_n(τ, y_c(t), t)` on `[t₀, t₀ + T]`), the parameterization
defect and normalized parameterization defect both vanish (Section 2, line 224). -/
theorem paramDefect_eq_zero_of_exact_slaving {Hc E : Type*} [SeminormedAddCommGroup E]
    {t₀ T : ℝ} (hT : 0 ≤ T) {yc : ℝ → Hc} {yn : ℝ → E} {Φn : ℝ → Hc → ℝ → E} {τ : ℝ}
    (hslave : ∀ t ∈ Icc t₀ (t₀ + T), yn t = Φn τ (yc t) t) :
    paramDefect t₀ T yc yn Φn τ = 0 := by
  rw [paramDefect_def, timeMean_def]
  have hzero : ∫ t in t₀..(t₀ + T), ‖yn t - Φn τ (yc t) t‖ ^ 2 =
      ∫ _ in t₀..(t₀ + T), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [hslave t ht]
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

/-- Under exact slaving, the normalized parameterization defect equals `0` whenever `T > 0` and
`\overline{|y_n|^2} ≠ 0` (Section 2, line 224). -/
theorem normalizedParamDefect_exact_slaving {Hc E : Type*} [SeminormedAddCommGroup E]
    {t₀ T : ℝ} (hT : 0 < T) {yc : ℝ → Hc} {yn : ℝ → E} {Φn : ℝ → Hc → ℝ → E} {τ : ℝ}
    (hyn : timeMean t₀ T (fun t ↦ ‖yn t‖ ^ 2) ≠ 0)
    (hslave : ∀ t ∈ Icc t₀ (t₀ + T), yn t = Φn τ (yc t) t) :
    normalizedParamDefect t₀ T yc yn Φn τ = 0 := by
  rw [normalizedParamDefect_def]
  exact (div_eq_iff hyn).2 (by rw [zero_mul, paramDefect_eq_zero_of_exact_slaving hT.le hslave])

/-- **Geometric distance inequality** (Section 2, Eq. `Eq_geom_interp0`): for an orthogonal
decomposition `y(t) = (y_c(t), y_s(t))` in the `L²` product space
`WithLp 2 (Hc × EuclideanSpace ℂ (Fin m))` and the time-dependent graph manifold
`𝔐_τ(t) = {(X, Φ_τ(X, t)) | X ∈ H_c}`, the squared Hilbert/`L²` distance from `y(t)` to `𝔐_τ(t)`
is bounded pointwise by `∑_n |y_n(t) - Φ_n(τ_n, y_c(t), t)|²`, and its time mean is bounded by
`∑_n 𝒬_n(τ_n, T)`. -/
theorem timeMean_sq_dist_graph_le_sum_paramDefect {Hc : Type*} [PseudoMetricSpace Hc] {m : ℕ}
    {t₀ T : ℝ} (hT : 0 < T) (yc : ℝ → Hc) (ys : ℝ → EuclideanSpace ℂ (Fin m))
    (Φ : (Fin m → ℝ) → Hc → ℝ → EuclideanSpace ℂ (Fin m)) (τ : Fin m → ℝ)
    (hint : ∀ n : Fin m, IntervalIntegrable
      (fun t ↦ ‖ys t n - Φ τ (yc t) t n‖ ^ 2) volume t₀ (t₀ + T))
    (hdist_int : IntervalIntegrable
      (fun t ↦ Metric.infDist (WithLp.toLp 2 (yc t, ys t))
        {p : WithLp 2 (Hc × EuclideanSpace ℂ (Fin m)) | p.snd = Φ τ p.fst t} ^ 2)
      volume t₀ (t₀ + T)) :
    timeMean t₀ T (fun t ↦ Metric.infDist (WithLp.toLp 2 (yc t, ys t))
        {p : WithLp 2 (Hc × EuclideanSpace ℂ (Fin m)) | p.snd = Φ τ p.fst t} ^ 2) ≤
      ∑ n : Fin m, paramDefect t₀ T yc (fun t ↦ ys t n)
        (fun τn X t ↦ Φ (Function.update τ n τn) X t n) (τ n) := by
  have hpt : ∀ t : ℝ,
      Metric.infDist (WithLp.toLp 2 (yc t, ys t))
        {p : WithLp 2 (Hc × EuclideanSpace ℂ (Fin m)) | p.snd = Φ τ p.fst t} ^ 2 ≤
      ∑ n : Fin m, ‖ys t n - Φ τ (yc t) t n‖ ^ 2 := by
    intro t
    have hmem : WithLp.toLp 2 (yc t, Φ τ (yc t) t) ∈
        {p : WithLp 2 (Hc × EuclideanSpace ℂ (Fin m)) | p.snd = Φ τ p.fst t} := rfl
    have hle : Metric.infDist (WithLp.toLp 2 (yc t, ys t))
        {p : WithLp 2 (Hc × EuclideanSpace ℂ (Fin m)) | p.snd = Φ τ p.fst t} ≤
        dist (WithLp.toLp 2 (yc t, ys t)) (WithLp.toLp 2 (yc t, Φ τ (yc t) t)) :=
      Metric.infDist_le_dist_of_mem hmem
    have hdist_eq :
        dist (WithLp.toLp 2 (yc t, ys t)) (WithLp.toLp 2 (yc t, Φ τ (yc t) t)) =
          ‖ys t - Φ τ (yc t) t‖ := by
      rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num)]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, ENNReal.toReal_ofNat,
        Real.rpow_two, zero_pow two_ne_zero, zero_add, dist_eq_norm,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    calc Metric.infDist (WithLp.toLp 2 (yc t, ys t))
          {p : WithLp 2 (Hc × EuclideanSpace ℂ (Fin m)) | p.snd = Φ τ p.fst t} ^ 2
        ≤ ‖ys t - Φ τ (yc t) t‖ ^ 2 := by
          rw [← hdist_eq]
          exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
      _ = ∑ n : Fin m, ‖ys t n - Φ τ (yc t) t n‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp
  simp only [paramDefect_def, timeMean_def, Function.update_eq_self]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun n _ ↦ hint n]
  have hsum_int : IntervalIntegrable
      (fun t ↦ ∑ n : Fin m, ‖ys t n - Φ τ (yc t) t n‖ ^ 2) volume t₀ (t₀ + T) := by
    have h := IntervalIntegrable.sum (s := Finset.univ) fun n _ ↦ hint n
    have hfun : (∑ n : Fin m, fun t ↦ ‖ys t n - Φ τ (yc t) t n‖ ^ 2) =
        fun t ↦ ∑ n : Fin m, ‖ys t n - Φ τ (yc t) t n‖ ^ 2 := by
      funext t
      exact Finset.sum_apply t Finset.univ _
    rwa [hfun] at h
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by linarith) hdist_int hsum_int fun t _ ↦ hpt t)
    (inv_nonneg.2 hT.le)

/-- **Cauchy–Schwarz bound for the parameterization correlation** (Section 5.4,
Eq. `Eq_corr_param`): `|c(t)| ≤ 1` for nonzero `Φval, ysval ∈ H_s`. -/
theorem abs_paramCorrelation_le_one {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (Φval ysval : Hs) (hΦ : Φval ≠ 0) (hys : ysval ≠ 0) :
    |paramCorrelation Φval ysval| ≤ 1 := by
  rw [paramCorrelation_def]
  have hpos : 0 < ‖Φval‖ * ‖ysval‖ := mul_pos (norm_pos_iff.2 hΦ) (norm_pos_iff.2 hys)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  calc |(inner ℂ Φval ysval).re| ≤ ‖inner ℂ Φval ysval‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Φval‖ * ‖ysval‖ := norm_inner_le_norm Φval ysval

/-- Under exact positive collinearity (`Φval = ysval ≠ 0`), the parameterization correlation equals
`1` (Section 5.4, line 1033). -/
theorem paramCorrelation_self {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    {v : Hs} (hv : v ≠ 0) :
    paramCorrelation v v = 1 := by
  rw [paramCorrelation_def]
  have hre : (inner ℂ v v).re = ‖v‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [hre, sq]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 hv))

end MetricProperties

/-! ### Eigenvalues of `∂_t + 𝓛_A` on Periodic Quadratic Modes (Section 3.1, lines 363–379) -/

section PeriodicHomologicalSpectrum

/-- **Spectrum of `∂_t + 𝓛_A` on periodic quadratic modes** (Section 3.1, lines 363–379):
for a diagonalizable operator `A` with biorthogonal eigenbasis `(e, eStar, lam)` on
`EuclideanSpace ℂ (Fin N)`, each periodic quadratic basis mode
`ψ(X, t) = exp (i ν (π / T) t) ⟨e_i^*, X⟩ ⟨e_j^*, X⟩ e_n` is an eigenfunction of `∂_t + 𝓛_A` with
eigenvalue `i ν (π / T) + λ_i + λ_j - λ_n`. -/
theorem homological_periodic_mode_eigenvalue {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (T : ℝ) (ν : ℤ) (i j n : Fin N) (X : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    let ψ : EuclideanSpace ℂ (Fin N) → ℝ → EuclideanSpace ℂ (Fin N) :=
      fun Y s ↦
        (Complex.exp (Complex.I * (ν : ℂ) * ((Real.pi / T : ℝ) : ℂ) * (s : ℂ)) *
          inner ℂ (eStar i) Y * inner ℂ (eStar j) Y) • e n
    deriv (fun s ↦ ψ X s) t +
      (fderiv ℂ (fun Y ↦ ψ Y t) X (A X) - A (ψ X t)) =
        (Complex.I * (ν : ℂ) * ((Real.pi / T : ℝ) : ℂ) +
          spectralGap (lam i) (lam j) (lam n)) • ψ X t := by
  intro ψ
  obtain ⟨hAe, hbiorth, hexp⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  set ω : ℂ := Complex.I * (ν : ℂ) * ((Real.pi / T : ℝ) : ℂ)
  have hdt : HasDerivAt (fun s : ℝ ↦ ψ X s) (ω • ψ X t) t := by
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)))
        (Complex.exp (ω * (t : ℂ)) * ω) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ ω * (s : ℂ)) ω t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul ω
      simpa using hmul.cexp
    have hcoeff : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)) * inner ℂ (eStar i) X * inner ℂ (eStar j) X)
        (ω * (Complex.exp (ω * (t : ℂ)) * inner ℂ (eStar i) X * inner ℂ (eStar j) X)) t := by
      have h := (hexp_d.mul_const (inner ℂ (eStar i) X)).mul_const (inner ℂ (eStar j) X)
      convert h using 1
      ring
    simpa only [ψ, smul_smul] using hcoeff.smul_const (e n)
  have hcoord : ∀ k : Fin N, inner ℂ (eStar k) (A X) = lam k * inner ℂ (eStar k) X := by
    intro k
    conv_lhs => rw [hexp X]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, hAe, hbiorth, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro b _ hbk
      simp [hbk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hdx : HasFDerivAt (fun Y ↦ ψ Y t)
      (((Complex.exp (ω * (t : ℂ)) * inner ℂ (eStar j) X) • innerSL ℂ (eStar i) +
        (Complex.exp (ω * (t : ℂ)) * inner ℂ (eStar i) X) • innerSL ℂ (eStar j)).smulRight (e n))
      X := by
    let c : ℂ := Complex.exp (ω * (t : ℂ))
    have h1 : HasFDerivAt (fun Y ↦ c * inner ℂ (eStar i) Y) (c • innerSL ℂ (eStar i)) X :=
      (innerSL ℂ (eStar i)).hasFDerivAt.const_mul c
    have h2 : HasFDerivAt (fun Y ↦ inner ℂ (eStar j) Y) (innerSL ℂ (eStar j)) X :=
      (innerSL ℂ (eStar j)).hasFDerivAt
    have hprod := h1.mul h2
    have hderiv_eq :
        (c * inner ℂ (eStar i) X) • innerSL ℂ (eStar j) +
          inner ℂ (eStar j) X • (c • innerSL ℂ (eStar i)) =
        (c * inner ℂ (eStar j) X) • innerSL ℂ (eStar i) +
          (c * inner ℂ (eStar i) X) • innerSL ℂ (eStar j) := by
      rw [smul_smul, mul_comm (inner ℂ (eStar j) X) c, add_comm]
    rw [hderiv_eq] at hprod
    have hfun : (fun Y ↦ ψ Y t) =
        fun Y ↦ ((fun Z ↦ c * inner ℂ (eStar i) Z) * fun Z ↦ inner ℂ (eStar j) Z) Y • e n := by
      funext Y
      simp [ψ, c, ω]
    rw [hfun]
    exact hprod.smul_const (e n)
  rw [hdt.deriv, hdx.fderiv]
  simp only [ψ, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    innerSL_apply_apply, hcoord, map_smul, hAe, spectralGap_def, smul_smul, smul_eq_mul]
  rw [← sub_smul, ← add_smul]
  congr 1
  ring

end PeriodicHomologicalSpectrum

end Papers.arxiv_2307_06537

end
