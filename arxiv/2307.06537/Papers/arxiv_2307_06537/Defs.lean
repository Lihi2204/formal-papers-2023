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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Optimal Parameterizing Manifolds

This file defines the canonical mathematical objects of
M. D. Chekroun, H. Liu, and J. C. McWilliams,
*Optimal Parameterizing Manifolds for Anticipating Tipping Points and Higher-order Critical
Transitions* (`arXiv:2307.06537v2`, compiled from `OPM_transitions_arXiv_v2.tex`):

- The homological differential operator `homologicalOp` ($\mathcal{L}_A[\psi](X)$) acting on maps
  between Banach spaces $H_{\mathfrak{c}}$ and $H_{\mathfrak{s}}$.
- The backward-forward (BF) system solutions `bfBackwardSol`, `bfForwardSol`, and
  `bfForwardSolZeroCoarse` for forced-dissipative systems with bounded linear operators and
  homogeneous polynomial nonlinearities (via `ContinuousMultilinearMap`).
- The Lyapunov–Perron integrals `lyapunovPerronIntegral` ($\mathfrak{J}_F(X)$) and
  `lyapunovPerronIntegralUnforced` ($\mathfrak{J}(X)$).
- The parameterization defect `paramDefect`, normalized defect `normalizedParamDefect`, and
  parameterization correlation `paramCorrelation`.
- The explicit modewise OPM coefficients `opmCoeffD`, `opmCoeffU`, `opmCoeffV`, low-order forcing
  correction `opmLowOrderR`, quadratic constant-forcing parameterization `opmQuadParam`,
  time-dependent parameterization `opmTimeDepParam`, and exogenous memory integral
  `exogenousMemoryIntegral`.
- Biorthogonal spectral-splitting predicates on `EuclideanSpace ℂ (Fin N)` (the complex $N$-space
  of Theorem `Thm_BF` and Sections 3–5).

## Main declarations

- `Papers.arxiv_2307_06537.homologicalOp`
- `Papers.arxiv_2307_06537.bfBackwardSol`
- `Papers.arxiv_2307_06537.bfForwardSol`
- `Papers.arxiv_2307_06537.bfForwardSolZeroCoarse`
- `Papers.arxiv_2307_06537.lyapunovPerronIntegral`
- `Papers.arxiv_2307_06537.paramDefect`
- `Papers.arxiv_2307_06537.normalizedParamDefect`
- `Papers.arxiv_2307_06537.paramCorrelation`
- `Papers.arxiv_2307_06537.opmCoeffD`, `opmCoeffU`, `opmCoeffV`, `opmLowOrderR`,
  `opmQuadParam`, `opmTimeDepParam`, `exogenousMemoryIntegral`
- `Papers.arxiv_2307_06537.IsBiorthogonalEigenbasis`
- `Papers.arxiv_2307_06537.spectralCoarseProj`, `spectralSmallProj`, `spectralModeProj`
- `Papers.arxiv_2307_06537.SatisfiesNonResonance`, `SatisfiesSubsetNonResonance`

## Source correspondence

Corresponds to equations `Eq_Htau`, `Eq_app2`, `Eq_minQnHn`, `Eq_geom_interp0`,
`Eq_LP_integral`, `Fundamental_Eq`, `Eq_BF`, `Eq_h1_tau`, `Eq_BF_withforcing`, `eq_h1_NDS0`,
`Eq_qn_withF`, `eq_h1_NDS`, `Def_L`, `Eq_h1_withforcing`, `Eq_p_soln`, `Eq_NR`,
`Eq_Phi_tau`, `Eq_D_term0`, `Eq_param_timedependent`, `Eq_def_I`, `Eq_corr_param`,
`Formula_GammaF`, `Eq_Un`, `Eq_Vn`, `Eq_h2`, and `Eq_FMT` in `OPM_transitions_arXiv_v2.tex`
(`arXiv:2307.06537v2`).

## Formalization notes

See `Papers/arxiv_2307_06537/README.md` (`## Formalization Notes`) for five verified
statement discrepancies in `Eq_homological_NDS` (lines 354–361) and Theorem `Thm_BF`
(`OPM_transitions_arXiv_v2.tex`, lines 397–421).
-/

public section

open scoped InnerProductSpace
open MeasureTheory Set

noncomputable section

namespace Papers.arxiv_2307_06537

/-! ### Homological operator and backward-forward integrals -/

section Banach

variable {Hc Hs : Type*} [NormedAddCommGroup Hc] [NormedSpace ℝ Hc]
  [NormedAddCommGroup Hs] [NormedSpace ℝ Hs]

/-- The homological differential operator `𝓛_A[ψ](X) = D ψ(X) (A_c X) - A_s (ψ X)` acting on
mappings `ψ : Hc → Hs` (Eq. `Def_L`). -/
def homologicalOp (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (ψ : Hc → Hs) (X : Hc) : Hs :=
  fderiv ℝ ψ X (Ac X) - As (ψ X)

lemma homologicalOp_def (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (ψ : Hc → Hs) :
    homologicalOp Ac As ψ = fun X ↦ fderiv ℝ ψ X (Ac X) - As (ψ X) := by rfl

@[simp]
lemma homologicalOp_apply (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (ψ : Hc → Hs) (X : Hc) :
    homologicalOp Ac As ψ X = fderiv ℝ ψ X (Ac X) - As (ψ X) := by rfl

/-- The real-time exponential `exp (t • A)` of a bounded real-linear endomorphism `A`. -/
def opExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) (t : ℝ) :
    E →L[ℝ] E :=
  NormedSpace.exp (t • A)

lemma opExp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) :
    opExp A = fun t ↦ NormedSpace.exp (t • A) := by rfl

@[simp]
lemma opExp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) (t : ℝ) :
    opExp A t = NormedSpace.exp (t • A) := by rfl

/-- The backward ODE solution `p(s)` of `dp/ds = A_c p + F_c(s)` with terminal condition
`p(t) = X` (Eqs. `BF1_withforcing`, `Eq_p_soln`):
`p(s) = exp ((s - t) A_c) X - ∫ r in s..t, exp ((s - r) A_c) (F_c r)`. -/
def bfBackwardSol (Ac : Hc →L[ℝ] Hc) (Fc : ℝ → Hc) (t : ℝ) (X : Hc) (s : ℝ) : Hc :=
  opExp Ac (s - t) X - ∫ r in s..t, opExp Ac (s - r) (Fc r)

lemma bfBackwardSol_def (Ac : Hc →L[ℝ] Hc) (Fc : ℝ → Hc) (t : ℝ) (X : Hc) :
    bfBackwardSol Ac Fc t X =
      fun s ↦ opExp Ac (s - t) X - ∫ r in s..t, opExp Ac (s - r) (Fc r) := by rfl

@[simp]
lemma bfBackwardSol_apply (Ac : Hc →L[ℝ] Hc) (Fc : ℝ → Hc) (t : ℝ) (X : Hc) (s : ℝ) :
    bfBackwardSol Ac Fc t X s =
      opExp Ac (s - t) X - ∫ r in s..t, opExp Ac (s - r) (Fc r) := by rfl

/-- The backward ODE solution at terminal time `t = 0` with constant forcing `F_c`
(Eq. `Eq_p_soln`): `p(s) = exp (s A_c) X - ∫ r in s..0, exp ((s - r) A_c) F_c`. -/
def bfBackwardSolConst (Ac : Hc →L[ℝ] Hc) (Fc : Hc) (X : Hc) (s : ℝ) : Hc :=
  bfBackwardSol Ac (fun _ ↦ Fc) 0 X s

lemma bfBackwardSolConst_def (Ac : Hc →L[ℝ] Hc) (Fc : Hc) (X : Hc) :
    bfBackwardSolConst Ac Fc X = bfBackwardSol Ac (fun _ ↦ Fc) 0 X := by rfl

@[simp]
lemma bfBackwardSolConst_apply (Ac : Hc →L[ℝ] Hc) (Fc : Hc) (X : Hc) (s : ℝ) :
    bfBackwardSolConst Ac Fc X s =
      opExp Ac s X - ∫ r in s..(0 : ℝ), opExp Ac (s - r) Fc := by
  simp [bfBackwardSolConst, bfBackwardSol]

/-- The forward ODE solution `q_{X,τ}(t)` at time `t` of `dq/ds = A_s q + G_s(p(s)) + F_s(s)` on
`[t - τ, t]` with initial condition `q(t - τ) = 0` (Eqs. `BF2_withforcing`, `eq_h1_NDS0`). -/
def bfForwardSol (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fc : ℝ → Hc) (Fs : ℝ → Hs) (τ : ℝ) (X : Hc) (t : ℝ) : Hs :=
  ∫ s' in (t - τ)..t, opExp As (t - s') (Gs (bfBackwardSol Ac Fc t X s') + Fs s')

lemma bfForwardSol_def (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fc : ℝ → Hc) (Fs : ℝ → Hs) (τ : ℝ) :
    bfForwardSol Ac As Gs Fc Fs τ =
      fun X t ↦ ∫ s' in (t - τ)..t,
        opExp As (t - s') (Gs (bfBackwardSol Ac Fc t X s') + Fs s') := by rfl

@[simp]
lemma bfForwardSol_apply (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fc : ℝ → Hc) (Fs : ℝ → Hs) (τ : ℝ) (X : Hc) (t : ℝ) :
    bfForwardSol Ac As Gs Fc Fs τ X t =
      ∫ s' in (t - τ)..t, opExp As (t - s') (Gs (bfBackwardSol Ac Fc t X s') + Fs s') := by rfl

/-- The nonlinear part `Ψ_τ(X) = ∫_{-τ}^0 exp (-s A_s) G_s(exp (s A_c) X) ds` of `q_{X,τ}(t)`
when `Π_c F = 0` (Appendix A, line 1116, and Eq. `Eq_h1_tau`). -/
def bfNonlinearPart (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs) (τ : ℝ) (X : Hc) : Hs :=
  ∫ s in (-τ)..(0 : ℝ), opExp As (-s) (Gs (opExp Ac s X))

lemma bfNonlinearPart_def (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs) (τ : ℝ) :
    bfNonlinearPart Ac As Gs τ =
      fun X ↦ ∫ s in (-τ)..(0 : ℝ), opExp As (-s) (Gs (opExp Ac s X)) := by rfl

@[simp]
lemma bfNonlinearPart_apply (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (τ : ℝ) (X : Hc) :
    bfNonlinearPart Ac As Gs τ X =
      ∫ s in (-τ)..(0 : ℝ), opExp As (-s) (Gs (opExp Ac s X)) := by rfl

/-- The forcing part `g_τ(t) = ∫_{-τ}^0 exp (-s A_s) F_s(s + t) ds` of `q_{X,τ}(t)`
when `Π_c F = 0` (Appendix A, line 1115). -/
def bfForcingPart (As : Hs →L[ℝ] Hs) (Fs : ℝ → Hs) (τ : ℝ) (t : ℝ) : Hs :=
  ∫ s in (-τ)..(0 : ℝ), opExp As (-s) (Fs (s + t))

lemma bfForcingPart_def (As : Hs →L[ℝ] Hs) (Fs : ℝ → Hs) (τ : ℝ) :
    bfForcingPart As Fs τ = fun t ↦ ∫ s in (-τ)..(0 : ℝ), opExp As (-s) (Fs (s + t)) := by rfl

@[simp]
lemma bfForcingPart_apply (As : Hs →L[ℝ] Hs) (Fs : ℝ → Hs) (τ : ℝ) (t : ℝ) :
    bfForcingPart As Fs τ t = ∫ s in (-τ)..(0 : ℝ), opExp As (-s) (Fs (s + t)) := by rfl

/-- The time-dependent parameterization `Φ_τ(X, t) = Ψ_τ(X) + g_τ(t)` when `Π_c F = 0`
(Eq. `eq_h1_NDS` in Lemma `Lemma_foundation`). -/
def bfForwardSolZeroCoarse (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fs : ℝ → Hs) (τ : ℝ) (X : Hc) (t : ℝ) : Hs :=
  bfNonlinearPart Ac As Gs τ X + bfForcingPart As Fs τ t

lemma bfForwardSolZeroCoarse_def (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fs : ℝ → Hs) (τ : ℝ) :
    bfForwardSolZeroCoarse Ac As Gs Fs τ =
      fun X t ↦ bfNonlinearPart Ac As Gs τ X + bfForcingPart As Fs τ t := by rfl

@[simp]
lemma bfForwardSolZeroCoarse_apply (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fs : ℝ → Hs) (τ : ℝ) (X : Hc) (t : ℝ) :
    bfForwardSolZeroCoarse Ac As Gs Fs τ X t =
      bfNonlinearPart Ac As Gs τ X + bfForcingPart As Fs τ t := by rfl

/-- The Lyapunov–Perron integral with constant forcing `F = (F_c, F_s)` (Eq. `Eq_h1_withforcing`):
`𝔍_F(X) = ∫ s in Iic 0, exp (-s A_s) (G_s(p(s)) + F_s)`. -/
def lyapunovPerronIntegral (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fc : Hc) (Fs : Hs) (X : Hc) : Hs :=
  ∫ s in Iic (0 : ℝ), opExp As (-s) (Gs (bfBackwardSolConst Ac Fc X s) + Fs)

lemma lyapunovPerronIntegral_def (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fc : Hc) (Fs : Hs) :
    lyapunovPerronIntegral Ac As Gs Fc Fs =
      fun X ↦ ∫ s in Iic (0 : ℝ), opExp As (-s) (Gs (bfBackwardSolConst Ac Fc X s) + Fs) := by rfl

@[simp]
lemma lyapunovPerronIntegral_apply (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (Fc : Hc) (Fs : Hs) (X : Hc) :
    lyapunovPerronIntegral Ac As Gs Fc Fs X =
      ∫ s in Iic (0 : ℝ), opExp As (-s) (Gs (bfBackwardSolConst Ac Fc X s) + Fs) := by rfl

/-- The unforced Lyapunov–Perron integral `𝔍(X) = ∫_{-∞}^0 exp (-s A_s) G_s(exp (s A_c) X) ds`
(Eq. `Eq_LP_integral`). -/
def lyapunovPerronIntegralUnforced (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (X : Hc) : Hs :=
  ∫ s in Iic (0 : ℝ), opExp As (-s) (Gs (opExp Ac s X))

lemma lyapunovPerronIntegralUnforced_def (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs) :
    lyapunovPerronIntegralUnforced Ac As Gs =
      fun X ↦ ∫ s in Iic (0 : ℝ), opExp As (-s) (Gs (opExp Ac s X)) := by rfl

@[simp]
lemma lyapunovPerronIntegralUnforced_apply (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs)
    (X : Hc) :
    lyapunovPerronIntegralUnforced Ac As Gs X =
      ∫ s in Iic (0 : ℝ), opExp As (-s) (Gs (opExp Ac s X)) := by rfl

end Banach

/-! ### Parameterization defect, normalized defect, and parameterization correlation -/

section Metrics

/-- The time-mean of a real-valued observable over `[t₀, t₀ + T]` (for `T > 0`):
`(1 / T) ∫ t in t₀..(t₀ + T), f t`. -/
def timeMean (t₀ T : ℝ) (f : ℝ → ℝ) : ℝ :=
  T⁻¹ * ∫ t in t₀..(t₀ + T), f t

lemma timeMean_def (t₀ T : ℝ) (f : ℝ → ℝ) :
    timeMean t₀ T f = T⁻¹ * ∫ t in t₀..(t₀ + T), f t := by rfl

/-- The parameterization defect `𝒬_n(τ, T) = \overline{|y_n(t) - Φ_n(τ, y_c(t), t)|^2}`
over `[t₀, t₀ + T]` (Eq. `Eq_minQnHn`). -/
def paramDefect {Hc E : Type*} [SeminormedAddCommGroup E] (t₀ T : ℝ) (yc : ℝ → Hc) (yn : ℝ → E)
    (Φn : ℝ → Hc → ℝ → E) (τ : ℝ) : ℝ :=
  timeMean t₀ T fun t ↦ ‖yn t - Φn τ (yc t) t‖ ^ 2

lemma paramDefect_def {Hc E : Type*} [SeminormedAddCommGroup E] (t₀ T : ℝ) (yc : ℝ → Hc)
    (yn : ℝ → E) (Φn : ℝ → Hc → ℝ → E) (τ : ℝ) :
    paramDefect t₀ T yc yn Φn τ =
      timeMean t₀ T fun t ↦ ‖yn t - Φn τ (yc t) t‖ ^ 2 := by rfl

/-- The normalized parameterization defect `Q_n(τ, T) = 𝒬_n(τ, T) / \overline{|y_n|^2}`
(Section 2, line 224). -/
def normalizedParamDefect {Hc E : Type*} [SeminormedAddCommGroup E] (t₀ T : ℝ) (yc : ℝ → Hc)
    (yn : ℝ → E) (Φn : ℝ → Hc → ℝ → E) (τ : ℝ) : ℝ :=
  paramDefect t₀ T yc yn Φn τ / timeMean t₀ T (fun t ↦ ‖yn t‖ ^ 2)

lemma normalizedParamDefect_def {Hc E : Type*} [SeminormedAddCommGroup E] (t₀ T : ℝ) (yc : ℝ → Hc)
    (yn : ℝ → E) (Φn : ℝ → Hc → ℝ → E) (τ : ℝ) :
    normalizedParamDefect t₀ T yc yn Φn τ =
      paramDefect t₀ T yc yn Φn τ / timeMean t₀ T (fun t ↦ ‖yn t‖ ^ 2) := by rfl

/-- The parameterization correlation
`c(t) = Re ⟨Φ(y_c(t)), y_s(t)⟩ / (‖Φ(y_c(t))‖ ‖y_s(t)‖)` measuring collinearity between
the unresolved component and its parameterization (Eq. `Eq_corr_param`). -/
def paramCorrelation {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (Φval ysval : Hs) : ℝ :=
  (inner ℂ Φval ysval).re / (‖Φval‖ * ‖ysval‖)

lemma paramCorrelation_def {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (Φval ysval : Hs) :
    paramCorrelation Φval ysval = (inner ℂ Φval ysval).re / (‖Φval‖ * ‖ysval‖) := by rfl

end Metrics

/-! ### Explicit OPM coefficients and exogenous memory integral -/

section ExplicitCoeffs

/-- The spectral resonance denominator `δ_{ij}^n = l_i + l_j - l_n` (Section 3.3, line 463). -/
def spectralGap (li lj ln : ℂ) : ℂ :=
  li + lj - ln

lemma spectralGap_def (li lj ln : ℂ) : spectralGap li lj ln = li + lj - ln := by rfl

/-- The elementary exponential integral kernel `φ(τ, δ) = (1 - exp(-δ τ)) / δ` for `δ ≠ 0`,
and `τ` for `δ = 0` (Eq. `Eq_D_term0`). -/
def opmExpKernel (τ : ℝ) (δ : ℂ) : ℂ :=
  if δ = 0 then (τ : ℂ) else (1 - Complex.exp (-δ * (τ : ℂ))) / δ

lemma opmExpKernel_def (τ : ℝ) (δ : ℂ) :
    opmExpKernel τ δ = if δ = 0 then (τ : ℂ) else (1 - Complex.exp (-δ * (τ : ℂ))) / δ := by rfl

@[simp]
lemma opmExpKernel_zero_denom (τ : ℝ) : opmExpKernel τ 0 = (τ : ℂ) := by
  simp [opmExpKernel]

lemma opmExpKernel_of_ne_zero (τ : ℝ) {δ : ℂ} (hδ : δ ≠ 0) :
    opmExpKernel τ δ = (1 - Complex.exp (-δ * (τ : ℂ))) / δ := by
  simp [opmExpKernel, hδ]

/-- The quadratic OPM interaction coefficient `D_{ij}^n(τ, λ)` (Eq. `Eq_D_term0`):
`(1 - exp(-δ_{ij}^n τ)) / δ_{ij}^n` if `δ_{ij}^n ≠ 0`, and `τ` otherwise. -/
def opmCoeffD (τ : ℝ) (li lj ln : ℂ) : ℂ :=
  opmExpKernel τ (spectralGap li lj ln)

lemma opmCoeffD_def (τ : ℝ) (li lj ln : ℂ) :
    opmCoeffD τ li lj ln = opmExpKernel τ (spectralGap li lj ln) := by rfl

/-- Auxiliary integral `∫_{-τ}^0 s exp (a s) ds` in closed form for `a ≠ 0`
(occurring in `Eq_Un` and `Eq_Vn`):
`τ exp(-a τ) / a - (1 - exp(-a τ)) / a^2`. -/
def opmLinearExpKernel (τ : ℝ) (a : ℂ) : ℂ :=
  if a = 0 then -((τ : ℂ) ^ 2 / 2)
  else (τ : ℂ) * Complex.exp (-a * (τ : ℂ)) / a - (1 - Complex.exp (-a * (τ : ℂ))) / a ^ 2

lemma opmLinearExpKernel_def (τ : ℝ) (a : ℂ) :
    opmLinearExpKernel τ a =
      if a = 0 then -((τ : ℂ) ^ 2 / 2)
      else (τ : ℂ) * Complex.exp (-a * (τ : ℂ)) / a -
        (1 - Complex.exp (-a * (τ : ℂ))) / a ^ 2 := by rfl

/-- The low-order forcing–forcing coefficient `U_{ij}^n(τ, λ)` (Appendix B, Eq. `Eq_Un`). -/
def opmCoeffU (τ : ℝ) (li lj ln : ℂ) : ℂ :=
  if li ≠ 0 ∧ lj ≠ 0 then
    (li * lj)⁻¹ * (opmCoeffD τ li lj ln - opmExpKernel τ (li - ln) -
      opmExpKernel τ (lj - ln) - (1 - Complex.exp ((τ : ℂ) * ln)) / ln)
  else if li ≠ 0 ∧ lj = 0 then
    li⁻¹ * ((τ : ℂ) * Complex.exp (-(τ : ℂ) * (li - ln)) / (li - ln) -
      (1 - Complex.exp (-(τ : ℂ) * (li - ln))) / (li - ln) ^ 2 +
      (τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
      (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)
  else if li = 0 ∧ lj ≠ 0 then
    lj⁻¹ * ((τ : ℂ) * Complex.exp (-(τ : ℂ) * (lj - ln)) / (lj - ln) -
      (1 - Complex.exp (-(τ : ℂ) * (lj - ln))) / (lj - ln) ^ 2 +
      (τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
      (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)
  else
    (τ : ℂ) ^ 2 * Complex.exp ((τ : ℂ) * ln) / ln -
      (2 / ln) * ((τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
        (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)

lemma opmCoeffU_def (τ : ℝ) (li lj ln : ℂ) :
    opmCoeffU τ li lj ln =
      if li ≠ 0 ∧ lj ≠ 0 then
        (li * lj)⁻¹ * (opmCoeffD τ li lj ln - opmExpKernel τ (li - ln) -
          opmExpKernel τ (lj - ln) - (1 - Complex.exp ((τ : ℂ) * ln)) / ln)
      else if li ≠ 0 ∧ lj = 0 then
        li⁻¹ * ((τ : ℂ) * Complex.exp (-(τ : ℂ) * (li - ln)) / (li - ln) -
          (1 - Complex.exp (-(τ : ℂ) * (li - ln))) / (li - ln) ^ 2 +
          (τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
          (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)
      else if li = 0 ∧ lj ≠ 0 then
        lj⁻¹ * ((τ : ℂ) * Complex.exp (-(τ : ℂ) * (lj - ln)) / (lj - ln) -
          (1 - Complex.exp (-(τ : ℂ) * (lj - ln))) / (lj - ln) ^ 2 +
          (τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
          (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)
      else
        (τ : ℂ) ^ 2 * Complex.exp ((τ : ℂ) * ln) / ln -
          (2 / ln) * ((τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
            (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2) := by rfl

/-- The low-order state–forcing coefficient `V_{ij}^n(τ, λ)` (Appendix B, Eq. `Eq_Vn`,
using `opmCoeffD` so the resonant case `l_i + l_j - l_n = 0` is handled continuously). -/
def opmCoeffV (τ : ℝ) (li lj ln : ℂ) : ℂ :=
  if lj ≠ 0 then
    (opmCoeffD τ li lj ln - opmExpKernel τ (li - ln)) / lj
  else
    (τ : ℂ) * Complex.exp (-(τ : ℂ) * (li - ln)) / (li - ln) -
      (1 - Complex.exp (-(τ : ℂ) * (li - ln))) / (li - ln) ^ 2

lemma opmCoeffV_def (τ : ℝ) (li lj ln : ℂ) :
    opmCoeffV τ li lj ln =
      if lj ≠ 0 then
        (opmCoeffD τ li lj ln - opmExpKernel τ (li - ln)) / lj
      else
        (τ : ℂ) * Complex.exp (-(τ : ℂ) * (li - ln)) / (li - ln) -
          (1 - Complex.exp (-(τ : ℂ) * (li - ln))) / (li - ln) ^ 2 := by rfl

/-- The low-order forcing correction `R_n(F, λ, τ, X)` in the constant-forcing quadratic OPM
formula (Appendix B, Eq. `Formula_GammaF`). -/
def opmLowOrderR {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (Fc : Fin mc → ℂ) (τ : ℝ) (X : Fin mc → ℂ) : ℂ :=
  (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffU τ (lc i) (lc j) ln * Bn i j * Fc i * Fc j) +
    ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Fc j * (Bn i j + Bn j i) * X i

lemma opmLowOrderR_def {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (Fc : Fin mc → ℂ) (τ : ℝ) (X : Fin mc → ℂ) :
    opmLowOrderR lc ln Bn Fc τ X =
      (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffU τ (lc i) (lc j) ln * Bn i j * Fc i * Fc j) +
        ∑ i : Fin mc, ∑ j : Fin mc,
          opmCoeffV τ (lc i) (lc j) ln * Fc j * (Bn i j + Bn j i) * X i := by rfl

/-- The explicit constant-forcing quadratic OPM parameterization `Φ_n(τ, λ, X)`
(Section 3.3.1, Eq. `Eq_Phi_tau`). -/
def opmQuadParam {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (Fc : Fin mc → ℂ) (Fn : ℂ) (τ : ℝ) (X : Fin mc → ℂ) : ℂ :=
  opmLowOrderR lc ln Bn Fc τ X - (1 - Complex.exp ((τ : ℂ) * ln)) / ln * Fn +
    ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j

lemma opmQuadParam_def {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (Fc : Fin mc → ℂ) (Fn : ℂ) (τ : ℝ) (X : Fin mc → ℂ) :
    opmQuadParam lc ln Bn Fc Fn τ X =
      opmLowOrderR lc ln Bn Fc τ X - (1 - Complex.exp ((τ : ℂ) * ln)) / ln * Fn +
        ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j := by rfl

/-- The exogenous memory integral `I(t) = exp (κ t) ∫_{t-τ}^t exp (-κ s) f(s) ds`
(Section 3.3.2, Eq. `Eq_def_I`). -/
def exogenousMemoryIntegral (κ : ℂ) (f : ℝ → ℂ) (τ t : ℝ) : ℂ :=
  Complex.exp (κ * (t : ℂ)) * ∫ s in (t - τ)..t, Complex.exp (-κ * (s : ℂ)) * f s

lemma exogenousMemoryIntegral_def (κ : ℂ) (f : ℝ → ℂ) (τ : ℝ) :
    exogenousMemoryIntegral κ f τ =
      fun t : ℝ ↦ Complex.exp (κ * (t : ℂ)) *
        ∫ s in (t - τ)..t, Complex.exp (-κ * (s : ℂ)) * f s := by rfl

@[simp]
lemma exogenousMemoryIntegral_apply (κ : ℂ) (f : ℝ → ℂ) (τ t : ℝ) :
    exogenousMemoryIntegral κ f τ t =
      Complex.exp (κ * (t : ℂ)) * ∫ s in (t - τ)..t, Complex.exp (-κ * (s : ℂ)) * f s := by rfl

/-- The explicit time-dependent OPM parameterization `Φ_n(τ, λ, X, t)` with non-zero initial
condition `q_n(t - τ) = ζ` and small-scale forcing `σ_n f_n(t)` (Eq. `Eq_param_timedependent`). -/
def opmTimeDepParam {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (σn ζ : ℂ) (fn : ℝ → ℂ) (τ : ℝ) (X : Fin mc → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (ln * (τ : ℂ)) * ζ + σn * exogenousMemoryIntegral ln fn τ t +
    ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j

lemma opmTimeDepParam_def {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (σn ζ : ℂ) (fn : ℝ → ℂ) (τ : ℝ) (X : Fin mc → ℂ) (t : ℝ) :
    opmTimeDepParam lc ln Bn σn ζ fn τ X t =
      Complex.exp (ln * (τ : ℂ)) * ζ + σn * exogenousMemoryIntegral ln fn τ t +
        ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j := by rfl

/-- The quadratic local invariant manifold approximation `h_n(X) = ∑ B_{ij}^n / δ_{ij}^n X_i X_j`
(Appendix D, Eq. `Eq_h2`). -/
def imQuadParam {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (X : Fin mc → ℂ) : ℂ :=
  ∑ i : Fin mc, ∑ j : Fin mc, Bn i j / spectralGap (lc i) (lc j) ln * X i * X j

lemma imQuadParam_def {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ)
    (X : Fin mc → ℂ) :
    imQuadParam lc ln Bn X =
      ∑ i : Fin mc, ∑ j : Fin mc, Bn i j / spectralGap (lc i) (lc j) ln * X i * X j := by rfl

/-- The Foias–Manley–Temam (FMT) approximate inertial manifold parameterization
`h_n^{FMT}(X) = - ∑ (B_{ij}^n / l_n) X_i X_j` (Appendix D, Eq. `Eq_FMT`). -/
def fmtQuadParam {mc : ℕ} (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ) (X : Fin mc → ℂ) : ℂ :=
  -(∑ i : Fin mc, ∑ j : Fin mc, Bn i j / ln * X i * X j)

lemma fmtQuadParam_def {mc : ℕ} (ln : ℂ) (Bn : Fin mc → Fin mc → ℂ) (X : Fin mc → ℂ) :
    fmtQuadParam ln Bn X = -(∑ i : Fin mc, ∑ j : Fin mc, Bn i j / ln * X i * X j) := by rfl

end ExplicitCoeffs

/-! ### Biorthogonal eigenbasis and spectral projections on `EuclideanSpace ℂ (Fin N)` -/

section SpectralSplitting

/-- Predicate asserting that `(e, eStar, lam)` is a biorthogonal eigenbasis of a linear operator
`A` on `EuclideanSpace ℂ (Fin N)`:
- `A (e j) = lam j • e j` for all `j`,
- `⟨e i, eStar j⟩_ℂ = 1` if `i = j` and `0` otherwise (written via `inner ℂ (eStar j) (e i)` in
  Mathlib's conjugate-linear-first convention),
- Every vector expands as `x = ∑ j, ⟨eStar j, x⟩_ℂ • e j`. -/
def IsBiorthogonalEigenbasis {N : ℕ} (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (lam : Fin N → ℂ) (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) : Prop :=
  (∀ j : Fin N, A (e j) = lam j • e j) ∧
  (∀ i j : Fin N, inner ℂ (eStar j) (e i) = if i = j then 1 else 0) ∧
  (∀ x : EuclideanSpace ℂ (Fin N), x = ∑ j : Fin N, inner ℂ (eStar j) x • e j)

lemma isBiorthogonalEigenbasis_def {N : ℕ}
    (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (lam : Fin N → ℂ) (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) :
    IsBiorthogonalEigenbasis A lam e eStar =
      ((∀ j : Fin N, A (e j) = lam j • e j) ∧
      (∀ i j : Fin N, inner ℂ (eStar j) (e i) = if i = j then 1 else 0) ∧
      (∀ x : EuclideanSpace ℂ (Fin N), x = ∑ j : Fin N, inner ℂ (eStar j) x • e j)) := by rfl

@[simp]
lemma isBiorthogonalEigenbasis_iff {N : ℕ}
    (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (lam : Fin N → ℂ) (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) :
    IsBiorthogonalEigenbasis A lam e eStar ↔
      (∀ j : Fin N, A (e j) = lam j • e j) ∧
      (∀ i j : Fin N, inner ℂ (eStar j) (e i) = if i = j then 1 else 0) ∧
      (∀ x : EuclideanSpace ℂ (Fin N), x = ∑ j : Fin N, inner ℂ (eStar j) x • e j) := by rfl

/-- The oblique projection onto mode `j` with respect to the biorthogonal pair `(e, eStar)`:
`Π_j x = ⟨e_j^*, x⟩ • e_j`. -/
def spectralModeProj {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (innerSL ℂ (eStar j)).smulRight (e j)

lemma spectralModeProj_def {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    spectralModeProj e eStar j = (innerSL ℂ (eStar j)).smulRight (e j) := by rfl

@[simp]
lemma spectralModeProj_apply {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (j : Fin N)
    (x : EuclideanSpace ℂ (Fin N)) :
    spectralModeProj e eStar j x = inner ℂ (eStar j) x • e j := by rfl

/-- The coarse-scale spectral projector `Π_c` onto modes with index `j.val < mc`. -/
def spectralCoarseProj {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc), spectralModeProj e eStar j

lemma spectralCoarseProj_def {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    spectralCoarseProj e eStar mc =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc), spectralModeProj e eStar j := by rfl

@[simp]
lemma spectralCoarseProj_apply {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (x : EuclideanSpace ℂ (Fin N)) :
    spectralCoarseProj e eStar mc x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc),
        inner ℂ (eStar j) x • e j := by
  simp [spectralCoarseProj]

/-- The small-scale spectral projector `Π_s` onto modes with index `mc ≤ j.val`. -/
def spectralSmallProj {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ mc ≤ j.val), spectralModeProj e eStar j

lemma spectralSmallProj_def {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    spectralSmallProj e eStar mc =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ mc ≤ j.val), spectralModeProj e eStar j := by rfl

@[simp]
lemma spectralSmallProj_apply {N : ℕ} (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (x : EuclideanSpace ℂ (Fin N)) :
    spectralSmallProj e eStar mc x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ mc ≤ j.val),
        inner ℂ (eStar j) x • e j := by
  simp [spectralSmallProj]

/-- Interaction tensor coefficient `G_{j_1 ... j_k}^n = ⟨e_n^*, G_k(e_{j_1}, ..., e_{j_k})⟩`
for a continuous `k`-multilinear map `Gk` on `EuclideanSpace ℂ (Fin N)` (Eq. `Eq_NR`). -/
def interactionCoeff {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (j : Fin k → Fin N) (n : Fin N) : ℂ :=
  inner ℂ (eStar n) (Gk (fun p ↦ e (j p)))

lemma interactionCoeff_def {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (j : Fin k → Fin N) (n : Fin N) :
    interactionCoeff Gk e eStar j n = inner ℂ (eStar n) (Gk (fun p ↦ e (j p))) := by rfl

/-- The non-resonance condition of Theorem `Thm_BF` (Eq. `Eq_NR`):
for all coarse mode tuples `j : Fin k → Fin N` (`(j p).val < mc`) and small mode `n` (`mc ≤ n.val`),
`G_{j_1 ... j_k}^n ≠ 0 → Re (λ_n - ∑_p λ_{j_p}) < 0`. -/
def SatisfiesNonResonance {N k : ℕ} (mc : ℕ) (lam : Fin N → ℂ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ (j : Fin k → Fin N) (n : Fin N),
    (∀ p : Fin k, (j p).val < mc) → mc ≤ n.val →
    interactionCoeff Gk e eStar j n ≠ 0 →
    (lam n - ∑ p : Fin k, lam (j p)).re < 0

lemma satisfiesNonResonance_def {N k : ℕ} (mc : ℕ) (lam : Fin N → ℂ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) :
    SatisfiesNonResonance mc lam Gk e eStar =
      (∀ (j : Fin k → Fin N) (n : Fin N),
        (∀ p : Fin k, (j p).val < mc) → mc ≤ n.val →
        interactionCoeff Gk e eStar j n ≠ 0 →
        (lam n - ∑ p : Fin k, lam (j p)).re < 0) := by rfl

/-- The subset-sum non-resonance condition required for convergence of `𝔍_F(X)` when `Π_c F ≠ 0`
and `k ≥ 3`: for every nonzero interaction `G_{j_1 ... j_k}^n ≠ 0` and every subset `S ⊆ Fin k`,
`Re (λ_n - ∑_{p ∈ S} λ_{j_p}) < 0`. For `k ≤ 2` or `Π_c F = 0` or `Re λ_j ≥ 0` on `H_c`, this
follows automatically from `SatisfiesNonResonance`, spectral separation, and `Re σ(A_s) < 0`. -/
def SatisfiesSubsetNonResonance {N k : ℕ} (mc : ℕ) (lam : Fin N → ℂ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ (j : Fin k → Fin N) (n : Fin N) (S : Finset (Fin k)),
    (∀ p : Fin k, (j p).val < mc) → mc ≤ n.val →
    interactionCoeff Gk e eStar j n ≠ 0 →
    (lam n - ∑ p ∈ S, lam (j p)).re < 0

lemma satisfiesSubsetNonResonance_def {N k : ℕ} (mc : ℕ) (lam : Fin N → ℂ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) :
    SatisfiesSubsetNonResonance mc lam Gk e eStar =
      (∀ (j : Fin k → Fin N) (n : Fin N) (S : Finset (Fin k)),
        (∀ p : Fin k, (j p).val < mc) → mc ≤ n.val →
        interactionCoeff Gk e eStar j n ≠ 0 →
        (lam n - ∑ p ∈ S, lam (j p)).re < 0) := by rfl

/-- Full non-resonance up to order `k`: for every `2 ≤ m ≤ k`, every coarse index tuple
`j : Fin m → Fin N`, and every small index `n`, `∑_p λ_{j_p} - λ_n ≠ 0`. Required for the
Taylor-jet uniqueness of an invariant manifold `h(X) = 𝔍_0(X) + o(‖X‖^k)`. -/
def SatisfiesFullNonResonance {N : ℕ} (mc k : ℕ) (lam : Fin N → ℂ) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → m ≤ k → ∀ (j : Fin m → Fin N) (n : Fin N),
    (∀ p : Fin m, (j p).val < mc) → mc ≤ n.val →
    (∑ p : Fin m, lam (j p)) - lam n ≠ 0

lemma satisfiesFullNonResonance_def {N : ℕ} (mc k : ℕ) (lam : Fin N → ℂ) :
    SatisfiesFullNonResonance mc k lam =
      (∀ (m : ℕ), 2 ≤ m → m ≤ k → ∀ (j : Fin m → Fin N) (n : Fin N),
        (∀ p : Fin m, (j p).val < mc) → mc ≤ n.val →
        (∑ p : Fin m, lam (j p)) - lam n ≠ 0) := by rfl

end SpectralSplitting

end Papers.arxiv_2307_06537

end
