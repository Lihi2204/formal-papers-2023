module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.BesselI
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions for `arXiv:2305.18155v2` (Directed Spherical Model)

Shared canonical definitions for the formalization of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)).

All declarations live strictly in `namespace Papers.arxiv_2305_18155`. Definitions use plain
(non-`@[expose]`) `public section` visibility accompanied by explicit `_def` and `@[simp]` `_apply`
API theorems to prevent downstream unfolding cascades.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open MeasureTheory Set
open scoped Topology

section SphericalModelDefs

/-- Preferred-direction bias vector $\vec{v} = v \vec{e}_1 \in \mathbb{R}^d$. -/
def preferredBias (d : ℕ) (v : ℝ) : Fin d → ℝ :=
  fun a => if a.1 = 0 then v else 0

theorem preferredBias_def (d : ℕ) (v : ℝ) :
    preferredBias d v = fun a => if a.1 = 0 then v else 0 := by
  unfold preferredBias; rfl

@[simp]
theorem preferredBias_apply (d : ℕ) (v : ℝ) (a : Fin d) :
    preferredBias d v a = if a.1 = 0 then v else 0 := by
  unfold preferredBias; rfl

/-- Symmetric part $\omega(\vec{q}) = 2 \sum_{a=1}^d (1 - \cos q_a)$ of the lattice dispersion
relation (eq. (5)). -/
def dispOmegaSymm {d : ℕ} (q : Fin d → ℝ) : ℝ :=
  2 * ∑ a : Fin d, (1 - Real.cos (q a))

theorem dispOmegaSymm_def {d : ℕ} (q : Fin d → ℝ) :
    dispOmegaSymm q = 2 * ∑ a : Fin d, (1 - Real.cos (q a)) := by
  unfold dispOmegaSymm; rfl

@[simp]
theorem dispOmegaSymm_apply {d : ℕ} (q : Fin d → ℝ) :
    dispOmegaSymm q = 2 * ∑ a : Fin d, (1 - Real.cos (q a)) := by
  unfold dispOmegaSymm; rfl

/-- Full complex lattice dispersion relation
$\Omega(\vec{q}) = \omega(\vec{q}) + 2\mathrm{i} \sum_{a=1}^d v_a \sin q_a$ (eq. (5)). -/
def dispOmega {d : ℕ} (v q : Fin d → ℝ) : ℂ :=
  (dispOmegaSymm q : ℂ) + 2 * Complex.I * ∑ a : Fin d, ((v a * Real.sin (q a) : ℝ) : ℂ)

theorem dispOmega_def {d : ℕ} (v q : Fin d → ℝ) :
    dispOmega v q =
      (dispOmegaSymm q : ℂ) + 2 * Complex.I * ∑ a : Fin d, ((v a * Real.sin (q a) : ℝ) : ℂ) := by
  unfold dispOmega; rfl

@[simp]
theorem dispOmega_apply {d : ℕ} (v q : Fin d → ℝ) :
    dispOmega v q =
      (dispOmegaSymm q : ℂ) + 2 * Complex.I * ∑ a : Fin d, ((v a * Real.sin (q a) : ℝ) : ℂ) := by
  unfold dispOmega; rfl

/-- Low-momentum approximation
$\Omega(\vec{q}) \simeq (q_1^2 + \vec{q}_\perp^2) + 2\mathrm{i} v q_1$ (eq. (18)). -/
def lowMomentumOmega (v q₁ qPerpSq : ℝ) : ℂ :=
  ((q₁ ^ 2 + qPerpSq : ℝ) : ℂ) + 2 * Complex.I * ((v * q₁ : ℝ) : ℂ)

theorem lowMomentumOmega_def (v q₁ qPerpSq : ℝ) :
    lowMomentumOmega v q₁ qPerpSq =
      ((q₁ ^ 2 + qPerpSq : ℝ) : ℂ) + 2 * Complex.I * ((v * q₁ : ℝ) : ℂ) := by
  unfold lowMomentumOmega; rfl

/-- Initial-correlation Fourier prefactor
$c_\alpha = \Gamma(1 + \alpha/2)^2 / \Gamma(1 + \alpha)$ (Appendix, eq. (A.5)). -/
def kummerInitCoeff (α : ℝ) : ℝ :=
  Real.Gamma (1 + α / 2) ^ 2 / Real.Gamma (1 + α)

theorem kummerInitCoeff_def (α : ℝ) :
    kummerInitCoeff α = Real.Gamma (1 + α / 2) ^ 2 / Real.Gamma (1 + α) := by
  unfold kummerInitCoeff; rfl

/-- Normalized long-range initial correlator $C_n(0)$ in the preferred direction (eq. (A.4)). -/
def initCorrSpace (aleph : ℝ) (n : ℤ) : ℝ :=
  Real.Gamma ((|n| : ℝ) + (1 - aleph) / 2) / Real.Gamma ((|n| : ℝ) + (1 + aleph) / 2) *
    (Real.Gamma ((1 + aleph) / 2) / Real.Gamma ((1 - aleph) / 2))

theorem initCorrSpace_def (aleph : ℝ) (n : ℤ) :
    initCorrSpace aleph n =
      Real.Gamma ((|n| : ℝ) + (1 - aleph) / 2) / Real.Gamma ((|n| : ℝ) + (1 + aleph) / 2) *
        (Real.Gamma ((1 + aleph) / 2) / Real.Gamma ((1 - aleph) / 2)) := by
  unfold initCorrSpace; rfl

/-- One-dimensional initial correlator in Fourier space
$\widehat{C}(0, q) = c_\alpha (2 \sin(|q|/2))^\alpha$ (eq. (A.5)). -/
def initCorrFourier1D (α q : ℝ) : ℝ :=
  kummerInitCoeff α * (2 * Real.sin (|q| / 2)) ^ α

theorem initCorrFourier1D_def (α q : ℝ) :
    initCorrFourier1D α q = kummerInitCoeff α * (2 * Real.sin (|q| / 2)) ^ α := by
  unfold initCorrFourier1D; rfl

/-- Small-momentum initial correlator $\widehat{C}(0, \vec{q}) = c_\alpha |q_1|^\alpha$
(eq. (10)). -/
def initCorrSmallMom (α q₁ : ℝ) : ℝ :=
  kummerInitCoeff α * |q₁| ^ α

theorem initCorrSmallMom_def (α q₁ : ℝ) :
    initCorrSmallMom α q₁ = kummerInitCoeff α * |q₁| ^ α := by
  unfold initCorrSmallMom; rfl

/-- Analytic auxiliary kernel $f(t) = (e^{-4t} I_0(4t))^d$ (eq. (9)). -/
def auxF (d t : ℝ) : ℝ :=
  (Real.exp (-4 * t) * Real.besselI 0 (4 * t)) ^ d

theorem auxF_def (d t : ℝ) :
    auxF d t = (Real.exp (-4 * t) * Real.besselI 0 (4 * t)) ^ d := by
  unfold auxF; rfl

/-- Brillouin-zone integral representation of $f(t)$ for $d \in \mathbb{N}$ (eq. (9)). -/
def brillouinAuxF (d : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ d *
    ∫ q in Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi),
      Real.exp (-2 * dispOmegaSymm q * t)

theorem brillouinAuxF_def (d : ℕ) (t : ℝ) :
    brillouinAuxF d t =
      (2 * Real.pi)⁻¹ ^ d *
        ∫ q in Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi),
          Real.exp (-2 * dispOmegaSymm q * t) := by
  unfold brillouinAuxF; rfl

/-- Analytic auxiliary inhomogeneous term
$A(t) = (e^{-4t} I_0(4t))^{d-1} \, {}_1F_1((1+\alpha)/2, (2+\alpha)/2; -8t)$ (eq. (A.6)). -/
def auxA (d α t : ℝ) : ℝ :=
  (Real.exp (-4 * t) * Real.besselI 0 (4 * t)) ^ (d - 1) *
    SpecialFunctions.confluentHypergeometric ((1 + α) / 2) ((2 + α) / 2) (-8 * t)

theorem auxA_def (d α t : ℝ) :
    auxA d α t =
      (Real.exp (-4 * t) * Real.besselI 0 (4 * t)) ^ (d - 1) *
        SpecialFunctions.confluentHypergeometric ((1 + α) / 2) ((2 + α) / 2) (-8 * t) := by
  unfold auxA; rfl

/-- Brillouin-zone integral representation of $A(t)$ for $d \ge 1$ (eqs. (9), (A.6)). -/
def brillouinAuxA (d : ℕ) [NeZero d] (α t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ d *
    ∫ q in Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi),
      initCorrFourier1D α (q 0) * Real.exp (-2 * dispOmegaSymm q * t)

theorem brillouinAuxA_def (d : ℕ) [NeZero d] (α t : ℝ) :
    brillouinAuxA d α t =
      (2 * Real.pi)⁻¹ ^ d *
        ∫ q in Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi),
          initCorrFourier1D α (q 0) * Real.exp (-2 * dispOmegaSymm q * t) := by
  unfold brillouinAuxA; rfl

/-- Moment $A_i = \int_0^\infty t^i f(t)\,dt$ (eq. (A.3)). -/
def momentF (d : ℝ) (i : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ i * auxF d t

theorem momentF_def (d : ℝ) (i : ℕ) :
    momentF d i = ∫ t in Set.Ioi (0 : ℝ), t ^ i * auxF d t := by
  unfold momentF; rfl

/-- Moment $\mathscr{A}_i = \int_0^\infty t^i A(t)\,dt$ (corrected eq. (A.7)). -/
def momentA (d α : ℝ) (i : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ i * auxA d α t

theorem momentA_def (d α : ℝ) (i : ℕ) :
    momentA d α i = ∫ t in Set.Ioi (0 : ℝ), t ^ i * auxA d α t := by
  unfold momentA; rfl

/-- Critical temperature $T_c(d) = (2 \bar{f}(0))^{-1} = (2 A_0)^{-1}$ (eq. (A.10)). -/
def criticalTemp (d : ℝ) : ℝ :=
  (2 * momentF d 0)⁻¹

theorem criticalTemp_def (d : ℝ) :
    criticalTemp d = (2 * momentF d 0)⁻¹ := by
  unfold criticalTemp; rfl

/-- Equilibrium magnetisation squared $M^2 = 1 - T / T_c(d)$ (eq. (A.11)). -/
def magnetisationSq (d T : ℝ) : ℝ :=
  1 - T / criticalTemp d

theorem magnetisationSq_def (d T : ℝ) :
    magnetisationSq d T = 1 - T / criticalTemp d := by
  unfold magnetisationSq; rfl

/-- Volterra integral equation for the spherical constraint (eq. (8)):
$g(t) = A(t) + 2T \int_0^t f(t - \tau) g(\tau)\,d\tau$ on $t \ge 0$. -/
def IsVolterraSol (d α T : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → g t = auxA d α t + 2 * T * ∫ τ in (0 : ℝ)..t, auxF d (t - τ) * g τ

theorem isVolterraSol_def (d α T : ℝ) (g : ℝ → ℝ) :
    IsVolterraSol d α T g ↔
      ContinuousOn g (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → g t = auxA d α t + 2 * T * ∫ τ in (0 : ℝ)..t, auxF d (t - τ) * g τ :=
  Iff.rfl

/-- Single-time Fourier-space correlator $\widehat{C}(t, \vec{q})$ (eq. (7)). -/
def singleTimeCorr {d : ℕ} (T : ℝ) (g : ℝ → ℝ) (initC : (Fin d → ℝ) → ℝ)
    (t : ℝ) (q : Fin d → ℝ) : ℝ :=
  Real.exp (-2 * dispOmegaSymm q * t) / g t *
    (initC q + 2 * T * ∫ τ in (0 : ℝ)..t, Real.exp (2 * dispOmegaSymm q * τ) * g τ)

theorem singleTimeCorr_def {d : ℕ} (T : ℝ) (g : ℝ → ℝ) (initC : (Fin d → ℝ) → ℝ)
    (t : ℝ) (q : Fin d → ℝ) :
    singleTimeCorr T g initC t q =
      Real.exp (-2 * dispOmegaSymm q * t) / g t *
        (initC q + 2 * T * ∫ τ in (0 : ℝ)..t, Real.exp (2 * dispOmegaSymm q * τ) * g τ) := by
  unfold singleTimeCorr; rfl

/-- Two-time Fourier-space correlator $\widehat{C}(t, s; \vec{q})$ (eq. (11)). -/
def twoTimeCorr {d : ℕ} (v : Fin d → ℝ) (T : ℝ) (g : ℝ → ℝ) (initC : (Fin d → ℝ) → ℝ)
    (t s : ℝ) (q : Fin d → ℝ) : ℂ :=
  Complex.exp (-dispOmega v q * (t : ℂ) - dispOmega v (-q) * (s : ℂ)) /
      ((Real.sqrt (g t * g s) : ℝ) : ℂ) *
    ((initC q + 2 * T * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm q * τ) * g τ : ℝ) : ℂ)

theorem twoTimeCorr_def {d : ℕ} (v : Fin d → ℝ) (T : ℝ) (g : ℝ → ℝ) (initC : (Fin d → ℝ) → ℝ)
    (t s : ℝ) (q : Fin d → ℝ) :
    twoTimeCorr v T g initC t s q =
      Complex.exp (-dispOmega v q * (t : ℂ) - dispOmega v (-q) * (s : ℂ)) /
          ((Real.sqrt (g t * g s) : ℝ) : ℂ) *
        ((initC q + 2 * T * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm q * τ) * g τ : ℝ) :
          ℂ) := by
  unfold twoTimeCorr; rfl

/-- Two-time Fourier-space response $\widehat{R}(t, s, \vec{q})$ (eq. (13)). -/
def twoTimeResp {d : ℕ} (v : Fin d → ℝ) (g : ℝ → ℝ) (t s : ℝ) (q : Fin d → ℝ) : ℂ :=
  Complex.exp (-dispOmega v q * ((t - s : ℝ) : ℂ)) * ((Real.sqrt (g s / g t) : ℝ) : ℂ)

theorem twoTimeResp_def {d : ℕ} (v : Fin d → ℝ) (g : ℝ → ℝ) (t s : ℝ) (q : Fin d → ℝ) :
    twoTimeResp v g t s q =
      Complex.exp (-dispOmega v q * ((t - s : ℝ) : ℂ)) * ((Real.sqrt (g s / g t) : ℝ) : ℂ) := by
  unfold twoTimeResp; rfl

/-- Algebraic amplitude $f_d = (8\pi)^{-d/2} \Gamma(1 - d/2)$ of $\bar{f}(p)$ (eq. (A.3)). -/
def algebraicAmpF (d : ℝ) : ℝ :=
  (8 * Real.pi) ^ (-d / 2) * Real.Gamma (1 - d / 2)

theorem algebraicAmpF_def (d : ℝ) :
    algebraicAmpF d = (8 * Real.pi) ^ (-d / 2) * Real.Gamma (1 - d / 2) := by
  unfold algebraicAmpF; rfl

/-- Algebraic amplitude
$a_\alpha = (8\pi)^{-(d+\alpha)/2} \pi^{\alpha/2} \Gamma((2+\alpha)/2) \Gamma(1-(d+\alpha)/2)$
of $\bar{A}(p)$ (eq. (A.7)). -/
def algebraicAmpA (d α : ℝ) : ℝ :=
  (8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) *
    Real.Gamma ((2 + α) / 2) * Real.Gamma (1 - (d + α) / 2)

theorem algebraicAmpA_def (d α : ℝ) :
    algebraicAmpA d α =
      (8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) *
        Real.Gamma ((2 + α) / 2) * Real.Gamma (1 - (d + α) / 2) := by
  unfold algebraicAmpA; rfl

/-- Long-time power-law exponent $\digamma$ of $g(t) \sim g_\infty t^\digamma$ for $T \le T_c$
(Table A2). -/
def digammaExp (d α T : ℝ) : ℝ :=
  if T < criticalTemp d then -(d + α) / 2
  else if T = criticalTemp d then
    if d < 2 - α then -1 - α / 2
    else if d < 4 then d / 2 - 2
    else 0
  else 0

theorem digammaExp_below_tc {d α T : ℝ} (hT : T < criticalTemp d) :
    digammaExp d α T = -(d + α) / 2 := by
  simp [digammaExp, hT]

theorem digammaExp_tc_low_dim {d α : ℝ} (hd : d < 2 - α) :
    digammaExp d α (criticalTemp d) = -1 - α / 2 := by
  simp [digammaExp, hd]

theorem digammaExp_tc_mid_dim {d α : ℝ} (hd1 : 2 - α ≤ d) (hd2 : d < 4) :
    digammaExp d α (criticalTemp d) = d / 2 - 2 := by
  simp [digammaExp, not_lt.mpr hd1, hd2]

theorem digammaExp_tc_high_dim {d α : ℝ} (hα : -1 < α) (hd : 4 ≤ d) :
    digammaExp d α (criticalTemp d) = 0 := by
  have h1 : 2 - α ≤ d := by linarith
  simp [digammaExp, not_lt.mpr h1, not_lt.mpr hd]

end SphericalModelDefs

section ScalingLimitDefs

/-- Relevance condition $\alpha < -1 - \digamma$ for initial correlations (eq. (27)). -/
def isInitialNoiseRelevant (α digamma : ℝ) : Prop :=
  α < -1 - digamma

theorem isInitialNoiseRelevant_def (α digamma : ℝ) :
    isInitialNoiseRelevant α digamma ↔ α < -1 - digamma := Iff.rfl

/-- Shaded domain in Fig. 2 where initial correlations are relevant at $T = T_c(d)$:
$-1 < \alpha < 0$, $2 < d < 4$, and $d < 2 - 2\alpha$. -/
def fig2ShadedRegion : Set (ℝ × ℝ) :=
  { p | -1 < p.1 ∧ p.1 < 0 ∧ 2 < p.2 ∧ p.2 < 4 ∧ p.2 < 2 - 2 * p.1 }

theorem fig2ShadedRegion_def :
    fig2ShadedRegion =
      { p : ℝ × ℝ | -1 < p.1 ∧ p.1 < 0 ∧ 2 < p.2 ∧ p.2 < 4 ∧ p.2 < 2 - 2 * p.1 } := by
  unfold fig2ShadedRegion; rfl

@[simp]
theorem mem_fig2ShadedRegion_iff (p : ℝ × ℝ) :
    p ∈ fig2ShadedRegion ↔ -1 < p.1 ∧ p.1 < 0 ∧ 2 < p.2 ∧ p.2 < 4 ∧ p.2 < 2 - 2 * p.1 :=
  Iff.rfl

/-- Meta-conformal two-time response in Fourier space (eq. (19)). -/
def mcRespFourier (v digamma t s q₁ : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ)) *
    (((s / t) ^ (digamma / 2) : ℝ) : ℂ)

theorem mcRespFourier_def (v digamma t s q₁ : ℝ) :
    mcRespFourier v digamma t s q₁ =
      Complex.exp (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ)) *
        (((s / t) ^ (digamma / 2) : ℝ) : ℂ) := by
  unfold mcRespFourier; rfl

/-- Meta-Schrödinger two-time response in Fourier space (eq. (21)). -/
def msRespFourier (v digamma t s q₁ qPerpSq : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t - s) : ℝ) : ℂ)) *
    (((s / t) ^ (digamma / 2) : ℝ) : ℂ)

theorem msRespFourier_def (v digamma t s q₁ qPerpSq : ℝ) :
    msRespFourier v digamma t s q₁ qPerpSq =
      Complex.exp
          (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t - s) : ℝ) : ℂ)) *
        (((s / t) ^ (digamma / 2) : ℝ) : ℂ) := by
  unfold msRespFourier; rfl

/-- Meta-Schrödinger auto-response amplitude $R^{[\mathrm{ms}]}(t, s)$ (eq. (22)). -/
def msAutoResp (d digamma t s : ℝ) : ℝ :=
  (4 * Real.pi * s) ^ (-(d + 1) / 2) * (t / s - 1) ^ (-(d + 1) / 2) * (t / s) ^ (-digamma / 2)

theorem msAutoResp_def (d digamma t s : ℝ) :
    msAutoResp d digamma t s =
      (4 * Real.pi * s) ^ (-(d + 1) / 2) * (t / s - 1) ^ (-(d + 1) / 2) *
        (t / s) ^ (-digamma / 2) := by
  unfold msAutoResp; rfl

/-- Initial-noise-relevant two-time correlator in Fourier space (eq. (28)). -/
def corrInitFourier (v α cAlpha gInf digamma t s q₁ qPerpSq : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t + s) : ℝ) : ℂ)) *
    (((t * s) ^ (-digamma / 2) * (cAlpha / gInf * |q₁| ^ α) : ℝ) : ℂ)

theorem corrInitFourier_def (v α cAlpha gInf digamma t s q₁ qPerpSq : ℝ) :
    corrInitFourier v α cAlpha gInf digamma t s q₁ qPerpSq =
      Complex.exp
          (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t + s) : ℝ) : ℂ)) *
        (((t * s) ^ (-digamma / 2) * (cAlpha / gInf * |q₁| ^ α) : ℝ) : ℂ) := by
  unfold corrInitFourier; rfl

/-- Thermal-noise-relevant two-time correlator in Fourier space (eq. (31)). -/
def corrThermFourier (v Tc digamma t s q₁ qPerpSq : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t + s) : ℝ) : ℂ)) *
    (((2 * Tc / (1 + digamma) * s * (s / t) ^ (digamma / 2) *
        SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
          (2 * qPerpSq * s) : ℝ) : ℂ))

theorem corrThermFourier_def (v Tc digamma t s q₁ qPerpSq : ℝ) :
    corrThermFourier v Tc digamma t s q₁ qPerpSq =
      Complex.exp
          (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t + s) : ℝ) : ℂ)) *
        (((2 * Tc / (1 + digamma) * s * (s / t) ^ (digamma / 2) *
            SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
              (2 * qPerpSq * s) : ℝ) : ℂ)) := by
  unfold corrThermFourier; rfl

end ScalingLimitDefs

section LieGeneratorDefs

/-- Coordinate partial derivative $\partial_t f(t, q)$ on
$\mathbb{R} \times \mathbb{R} \to \mathbb{C}$. -/
def dt2 (f : ℝ × ℝ → ℂ) (t q : ℝ) : ℂ :=
  deriv (fun s => f (s, q)) t

theorem dt2_def (f : ℝ × ℝ → ℂ) (t q : ℝ) :
    dt2 f t q = deriv (fun s => f (s, q)) t := by
  unfold dt2; rfl

/-- Coordinate partial derivative $\partial_q f(t, q)$ on
$\mathbb{R} \times \mathbb{R} \to \mathbb{C}$. -/
def dq2 (f : ℝ × ℝ → ℂ) (t q : ℝ) : ℂ :=
  deriv (fun r => f (t, r)) q

theorem dq2_def (f : ℝ × ℝ → ℂ) (t q : ℝ) :
    dq2 f t q = deriv (fun r => f (t, r)) q := by
  unfold dq2; rfl

/-- Second derivative $\partial_q^2 f(t, q)$ on $\mathbb{R} \times \mathbb{R} \to \mathbb{C}$. -/
def dq2sq (f : ℝ × ℝ → ℂ) (t q : ℝ) : ℂ :=
  deriv (fun r => dq2 f t r) q

theorem dq2sq_def (f : ℝ × ℝ → ℂ) (t q : ℝ) :
    dq2sq f t q = deriv (fun r => dq2 f t r) q := by
  unfold dq2sq; rfl

/-- Coordinate partial derivative $\partial_t f(t, q, p)$ on $\mathbb{R}^3 \to \mathbb{C}$. -/
def dt3 (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) : ℂ :=
  deriv (fun s => f (s, q, p)) t

theorem dt3_def (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) :
    dt3 f t q p = deriv (fun s => f (s, q, p)) t := by
  unfold dt3; rfl

/-- Coordinate partial derivative $\partial_q f(t, q, p)$ on $\mathbb{R}^3 \to \mathbb{C}$. -/
def dq3 (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) : ℂ :=
  deriv (fun r => f (t, r, p)) q

theorem dq3_def (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) :
    dq3 f t q p = deriv (fun r => f (t, r, p)) q := by
  unfold dq3; rfl

/-- Second derivative $\partial_q^2 f(t, q, p)$ on $\mathbb{R}^3 \to \mathbb{C}$. -/
def dq3sq (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) : ℂ :=
  deriv (fun r => dq3 f t r p) q

theorem dq3sq_def (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) :
    dq3sq f t q p = deriv (fun r => dq3 f t r p) q := by
  unfold dq3sq; rfl

/-- Coordinate partial derivative $\partial_p f(t, q, p)$ on $\mathbb{R}^3 \to \mathbb{C}$. -/
def dp3 (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) : ℂ :=
  deriv (fun r => f (t, q, r)) p

theorem dp3_def (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) :
    dp3 f t q p = deriv (fun r => f (t, q, r)) p := by
  unfold dp3; rfl

/-- Second derivative $\partial_p^2 f(t, q, p)$ on $\mathbb{R}^3 \to \mathbb{C}$. -/
def dp3sq (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) : ℂ :=
  deriv (fun r => dp3 f t q r) p

theorem dp3sq_def (f : ℝ × ℝ × ℝ → ℂ) (t q p : ℝ) :
    dp3sq f t q p = deriv (fun r => dp3 f t q r) p := by
  unfold dp3sq; rfl

/-- Basis tags for the 6-dimensional finite meta-conformal Lie algebra. -/
inductive MCGenTag : Type
  | xm1 | x0 | x1 | ym1 | y0 | y1
  deriving DecidableEq, Repr

/-- Basis tags for the 9-dimensional finite meta-Schrödinger Lie algebra. -/
inductive MSGenTag : Type
  | xm1 | x0 | x1 | ym1 | y0 | y1 | ypm | ypp | m0
  deriving DecidableEq, Repr

/-- Scaling operator parameters $(\delta, \gamma, \xi)$ in a fixed $(\beta, \mathcal{M})$
sector. -/
structure OpParams : Type where
  /-- Scaling dimension $\delta$. -/
  delta : ℂ
  /-- Rapidity parameter $\gamma$. -/
  gamma : ℂ
  /-- Second (ageing) scaling dimension $\xi$. -/
  xi : ℂ

/-- Action of meta-conformal generators in Fourier space (eqs. (33)–(34), with standard case
$\xi = 0$). -/
def mcGenOp (β : ℂ) (par : OpParams) :
    MCGenTag → (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)
  | .xm1 => fun f (t, q) => -dt2 f t q + (par.xi / (t : ℂ)) * f (t, q)
  | .x0 => fun f (t, q) =>
      -(t : ℂ) * dt2 f t q + (q : ℂ) * dq2 f t q + (-par.delta + par.xi + 1) * f (t, q)
  | .x1 => fun f (t, q) =>
      -((t : ℂ) ^ 2) * dt2 f t q + Complex.I * β * (q : ℂ) * dq2sq f t q +
        2 * (t : ℂ) * (q : ℂ) * dq2 f t q - 2 * Complex.I * (par.gamma - β) * dq2 f t q -
        (2 * par.delta - par.xi - 2) * (t : ℂ) * f (t, q)
  | .ym1 => fun f (t, q) => -Complex.I * (q : ℂ) * f (t, q)
  | .y0 => fun f (t, q) =>
      -Complex.I * (t : ℂ) * (q : ℂ) * f (t, q) + β * (q : ℂ) * dq2 f t q -
        (par.gamma - β) * f (t, q)
  | .y1 => fun f (t, q) =>
      -Complex.I * ((t : ℂ) ^ 2) * (q : ℂ) * f (t, q) +
        2 * β * (t : ℂ) * (q : ℂ) * dq2 f t q -
        2 * Complex.I * β * (par.gamma - β) * dq2 f t q +
        Complex.I * (β ^ 2) * (q : ℂ) * dq2sq f t q -
        2 * (t : ℂ) * (par.gamma - β) * f (t, q)

/-- Action of meta-Schrödinger generators in Fourier space (eqs. (35)–(36), with standard case
$\xi = 0$). -/
def msGenOp (β mass : ℂ) (par : OpParams) :
    MSGenTag → (ℝ × ℝ × ℝ → ℂ) → (ℝ × ℝ × ℝ → ℂ)
  | .xm1 => fun f (t, q, p) => -dt3 f t q p + (par.xi / (t : ℂ)) * f (t, q, p)
  | .x0 => fun f (t, q, p) =>
      -(t : ℂ) * dt3 f t q p + (q : ℂ) * dq3 f t q p + ((p : ℂ) / 2) * dp3 f t q p +
        (-par.delta + par.xi + (3 / 2 : ℂ)) * f (t, q, p)
  | .x1 => fun f (t, q, p) =>
      -((t : ℂ) ^ 2) * dt3 f t q p + Complex.I * β * (q : ℂ) * dq3sq f t q p +
        2 * (t : ℂ) * (q : ℂ) * dq3 f t q p - 2 * Complex.I * (par.gamma - β) * dq3 f t q p +
        (t : ℂ) * (p : ℂ) * dp3 f t q p + (mass / 2) * dp3sq f t q p -
        (2 * par.delta - par.xi - 3) * (t : ℂ) * f (t, q, p)
  | .ym1 => fun f (t, q, p) => -Complex.I * (q : ℂ) * f (t, q, p)
  | .y0 => fun f (t, q, p) =>
      -Complex.I * (t : ℂ) * (q : ℂ) * f (t, q, p) + β * (q : ℂ) * dq3 f t q p -
        (par.gamma - β) * f (t, q, p)
  | .y1 => fun f (t, q, p) =>
      -Complex.I * ((t : ℂ) ^ 2) * (q : ℂ) * f (t, q, p) +
        2 * β * (t : ℂ) * (q : ℂ) * dq3 f t q p -
        2 * Complex.I * β * (par.gamma - β) * dq3 f t q p +
        Complex.I * (β ^ 2) * (q : ℂ) * dq3sq f t q p -
        2 * (t : ℂ) * (par.gamma - β) * f (t, q, p)
  | .ypm => fun f (t, q, p) => -Complex.I * (p : ℂ) * f (t, q, p)
  | .ypp => fun f (t, q, p) =>
      -Complex.I * (t : ℂ) * (p : ℂ) * f (t, q, p) - Complex.I * mass * dp3 f t q p
  | .m0 => fun f (t, q, p) => -mass * f (t, q, p)

theorem mcGenOp_def (β : ℂ) (par : OpParams) (tag : MCGenTag) :
    mcGenOp β par tag = match tag with
      | .xm1 => fun f (t, q) => -dt2 f t q + (par.xi / (t : ℂ)) * f (t, q)
      | .x0 => fun f (t, q) =>
          -(t : ℂ) * dt2 f t q + (q : ℂ) * dq2 f t q + (-par.delta + par.xi + 1) * f (t, q)
      | .x1 => fun f (t, q) =>
          -((t : ℂ) ^ 2) * dt2 f t q + Complex.I * β * (q : ℂ) * dq2sq f t q +
            2 * (t : ℂ) * (q : ℂ) * dq2 f t q - 2 * Complex.I * (par.gamma - β) * dq2 f t q -
            (2 * par.delta - par.xi - 2) * (t : ℂ) * f (t, q)
      | .ym1 => fun f (t, q) => -Complex.I * (q : ℂ) * f (t, q)
      | .y0 => fun f (t, q) =>
          -Complex.I * (t : ℂ) * (q : ℂ) * f (t, q) + β * (q : ℂ) * dq2 f t q -
            (par.gamma - β) * f (t, q)
      | .y1 => fun f (t, q) =>
          -Complex.I * ((t : ℂ) ^ 2) * (q : ℂ) * f (t, q) +
            2 * β * (t : ℂ) * (q : ℂ) * dq2 f t q -
            2 * Complex.I * β * (par.gamma - β) * dq2 f t q +
            Complex.I * (β ^ 2) * (q : ℂ) * dq2sq f t q -
            2 * (t : ℂ) * (par.gamma - β) * f (t, q) := by
  cases tag <;> simp [mcGenOp]

theorem msGenOp_def (β mass : ℂ) (par : OpParams) (tag : MSGenTag) :
    msGenOp β mass par tag = match tag with
      | .xm1 => fun f (t, q, p) => -dt3 f t q p + (par.xi / (t : ℂ)) * f (t, q, p)
      | .x0 => fun f (t, q, p) =>
          -(t : ℂ) * dt3 f t q p + (q : ℂ) * dq3 f t q p + ((p : ℂ) / 2) * dp3 f t q p +
            (-par.delta + par.xi + (3 / 2 : ℂ)) * f (t, q, p)
      | .x1 => fun f (t, q, p) =>
          -((t : ℂ) ^ 2) * dt3 f t q p + Complex.I * β * (q : ℂ) * dq3sq f t q p +
            2 * (t : ℂ) * (q : ℂ) * dq3 f t q p - 2 * Complex.I * (par.gamma - β) * dq3 f t q p +
            (t : ℂ) * (p : ℂ) * dp3 f t q p + (mass / 2) * dp3sq f t q p -
            (2 * par.delta - par.xi - 3) * (t : ℂ) * f (t, q, p)
      | .ym1 => fun f (t, q, p) => -Complex.I * (q : ℂ) * f (t, q, p)
      | .y0 => fun f (t, q, p) =>
          -Complex.I * (t : ℂ) * (q : ℂ) * f (t, q, p) + β * (q : ℂ) * dq3 f t q p -
            (par.gamma - β) * f (t, q, p)
      | .y1 => fun f (t, q, p) =>
          -Complex.I * ((t : ℂ) ^ 2) * (q : ℂ) * f (t, q, p) +
            2 * β * (t : ℂ) * (q : ℂ) * dq3 f t q p -
            2 * Complex.I * β * (par.gamma - β) * dq3 f t q p +
            Complex.I * (β ^ 2) * (q : ℂ) * dq3sq f t q p -
            2 * (t : ℂ) * (par.gamma - β) * f (t, q, p)
      | .ypm => fun f (t, q, p) => -Complex.I * (p : ℂ) * f (t, q, p)
      | .ypp => fun f (t, q, p) =>
          -Complex.I * (t : ℂ) * (p : ℂ) * f (t, q, p) - Complex.I * mass * dp3 f t q p
      | .m0 => fun f (t, q, p) => -mass * f (t, q, p) := by
  cases tag <;> simp [msGenOp]

end LieGeneratorDefs

end Papers.arxiv_2305_18155

end
