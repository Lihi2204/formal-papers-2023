module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized 3D Boussinesq Equations Around Stratified Couette Flow: Definitions

Core spatial and Fourier carriers, mode decompositions, moving-frame coordinates, frequency
weights, Japanese brackets, the moving-frame Laplacian symbol `p(t, k, η, l)`, and the
governing linearized Boussinesq systems in physical and Fourier variables.

## Main declarations

* `Papers.«arxiv-2309.06426».Torus2Pi`: the 1-dimensional periodic torus $\mathbb{T} =
  \mathbb{R} / 2\pi\mathbb{Z}$.
* `Papers.«arxiv-2309.06426».Domain3D`: the spatial channel $\mathbb{T} \times \mathbb{R} \times
  \mathbb{T}$.
* `Papers.«arxiv-2309.06426».xZeroMode`, `Papers.«arxiv-2309.06426».xNonzeroMode`: projection onto
  streamwise streaks ($x$-average) and nonzero $x$-modes.
* `Papers.«arxiv-2309.06426».fourierMode`: Fourier transform on $\mathbb{T} \times \mathbb{R} \times
  \mathbb{T}$ indexed by $(k, \eta, l) \in \mathbb{Z} \times \mathbb{R} \times \mathbb{Z}$.
* `Papers.«arxiv-2309.06426».japaneseBracket`, `Papers.«arxiv-2309.06426».movingSymbol`,
  `Papers.«arxiv-2309.06426».movingSymbolDeriv`: Japanese bracket $\langle v \rangle =
  \sqrt{1 + |v|^2}$ and moving-frame symbol $p(t, k, \eta, l) = k^2 + (\eta - kt)^2 + l^2$.
* `Papers.«arxiv-2309.06426».IsNonzeroFourierSol`, `Papers.«arxiv-2309.06426».IsZeroFourierSol`:
  Fourier-side evolution systems for nonzero ($k \neq 0$) and zero ($k = 0$) modes.

## Source correspondence

* Section 1.1 (`eq:steadystate`, `eq:3DBoussinesqLin`, `eq:defzeromode`, `eq:k=0mode`) and
  Section 2.1 (`eq:changelin`–`eq:defp`) of `CZDZ-Linear3DBoussinesq.tex` (`arXiv:2309.06426`).
-/

@[expose] public section

open MeasureTheory Complex
open scoped Real

namespace Papers.arxiv_2309_06426

/-- Fact instance providing $0 < 2\pi$ for `AddCircle (2 * Real.pi)`. -/
instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-- The periodic coordinate $\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$ of circumference $2\pi$. -/
abbrev Torus2Pi := AddCircle (2 * Real.pi)

/-- The three-dimensional spatial domain $\mathbb{T} \times \mathbb{R} \times \mathbb{T}$. -/
abbrev Domain3D := Torus2Pi × ℝ × Torus2Pi

/-- The Fourier frequency space $\mathbb{Z} \times \mathbb{R} \times \mathbb{Z}$. -/
abbrev FourierLattice := ℤ × ℝ × ℤ

/-- Canonical normalized product measure on $\mathbb{T} \times \mathbb{R} \times \mathbb{T}$,
where each $\mathbb{T}$ carries probability Haar measure $\frac{1}{2\pi}\,\mathrm{d}x$ and
$\mathbb{R}$ carries Lebesgue measure. -/
noncomputable def domainMeasure : Measure Domain3D :=
  AddCircle.haarAddCircle.prod (volume.prod AddCircle.haarAddCircle)

/-- Canonical product measure on $\mathbb{Z} \times \mathbb{R} \times \mathbb{Z}$ (counting
measure on $\mathbb{Z}$ and Lebesgue measure on $\mathbb{R}$). -/
noncomputable def fourierMeasure : Measure FourierLattice :=
  Measure.count.prod (volume.prod Measure.count)

/-- Unfolding lemma for `domainMeasure`. -/
theorem domainMeasure_def :
    domainMeasure = AddCircle.haarAddCircle.prod (volume.prod AddCircle.haarAddCircle) :=
  rfl

/-- Unfolding lemma for `fourierMeasure`. -/
theorem fourierMeasure_def :
    fourierMeasure = Measure.count.prod (volume.prod Measure.count) :=
  rfl

/-- The streamwise average ($x$-zero mode / streak projection)
$\varphi_0(y, z) = \frac{1}{2\pi}\int_{\mathbb{T}} \varphi(x, y, z)\,\mathrm{d}x$. -/
noncomputable def xZeroMode (φ : Domain3D → ℂ) (yz : ℝ × Torus2Pi) : ℂ :=
  ∫ x : Torus2Pi, φ (x, yz.1, yz.2) ∂AddCircle.haarAddCircle

/-- The nonzero streamwise mode projection $\varphi_{\neq}(x, y, z) = \varphi(x, y, z) -
\varphi_0(y, z)$. -/
noncomputable def xNonzeroMode (φ : Domain3D → ℂ) (p : Domain3D) : ℂ :=
  φ p - xZeroMode φ (p.2.1, p.2.2)

/-- Evaluation of `xZeroMode`. -/
@[simp, grind =]
theorem xZeroMode_apply (φ : Domain3D → ℂ) (y : ℝ) (z : Torus2Pi) :
    xZeroMode φ (y, z) = ∫ x : Torus2Pi, φ (x, y, z) ∂AddCircle.haarAddCircle :=
  rfl

/-- Evaluation of `xNonzeroMode`. -/
@[simp, grind =]
theorem xNonzeroMode_apply (φ : Domain3D → ℂ) (x : Torus2Pi) (y : ℝ) (z : Torus2Pi) :
    xNonzeroMode φ (x, y, z) = φ (x, y, z) - xZeroMode φ (y, z) :=
  rfl

/-- The Fourier transform on $\mathbb{T} \times \mathbb{R} \times \mathbb{T}$:
$\varphi_{k,l}(\eta) = \frac{1}{4\pi^2} \int_{\mathbb{T}\times\mathbb{R}\times\mathbb{T}}
\mathrm{e}^{-i(kx + \eta y + lz)} \varphi(x, y, z)\,\mathrm{d}x\,\mathrm{d}y\,\mathrm{d}z$,
realized with normalized Haar measure $\frac{1}{2\pi}\,\mathrm{d}x$ on each $\mathbb{T}$. -/
noncomputable def fourierMode (φ : Domain3D → ℂ) (k l : ℤ) (η : ℝ) : ℂ :=
  ∫ p : Domain3D,
    fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
      fourier (-l) p.2.2 * φ p ∂domainMeasure

/-- Unfolding lemma for `fourierMode`. -/
theorem fourierMode_def (φ : Domain3D → ℂ) (k l : ℤ) (η : ℝ) :
    fourierMode φ k l η =
      ∫ p : Domain3D,
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * φ p ∂domainMeasure :=
  rfl

/-- The linear Couette moving-frame coordinate map $(x, y, z) \mapsto (x - yt, y, z)$. -/
noncomputable def toMovingFrame (t : ℝ) (p : Domain3D) : Domain3D :=
  (p.1 - (p.2.1 * t : ℝ), p.2.1, p.2.2)

/-- The inverse Couette moving-frame coordinate map $(X, Y, Z) \mapsto (X + Yt, Y, Z)$. -/
noncomputable def fromMovingFrame (t : ℝ) (P : Domain3D) : Domain3D :=
  (P.1 + (P.2.1 * t : ℝ), P.2.1, P.2.2)

/-- Evaluation of `toMovingFrame`. -/
@[simp, grind =]
theorem toMovingFrame_apply (t : ℝ) (x : Torus2Pi) (y : ℝ) (z : Torus2Pi) :
    toMovingFrame t (x, y, z) = (x - (y * t : ℝ), y, z) :=
  rfl

/-- Evaluation of `fromMovingFrame`. -/
@[simp, grind =]
theorem fromMovingFrame_apply (t : ℝ) (X : Torus2Pi) (Y : ℝ) (Z : Torus2Pi) :
    fromMovingFrame t (X, Y, Z) = (X + (Y * t : ℝ), Y, Z) :=
  rfl

/-- `fromMovingFrame t` is a right inverse to `toMovingFrame t`. -/
@[simp]
theorem toMovingFrame_fromMovingFrame (t : ℝ) (P : Domain3D) :
    toMovingFrame t (fromMovingFrame t P) = P := by
  rcases P with ⟨X, Y, Z⟩
  simp [add_sub_cancel_right]

/-- `toMovingFrame t` is a right inverse to `fromMovingFrame t`. -/
@[simp]
theorem fromMovingFrame_toMovingFrame (t : ℝ) (p : Domain3D) :
    fromMovingFrame t (toMovingFrame t p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [sub_add_cancel]

/-- Squared Euclidean frequency norm $|k, \eta, l|^2 := k^2 + \eta^2 + l^2$. -/
def freqNormSq (k : ℤ) (η : ℝ) (l : ℤ) : ℝ :=
  (k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2

/-- Squared horizontal frequency norm $|k, l|^2 := k^2 + l^2$. -/
def horizNormSq (k l : ℤ) : ℝ :=
  (k : ℝ) ^ 2 + (l : ℝ) ^ 2

/-- Horizontal frequency modulus $|k, l| := \sqrt{k^2 + l^2}$. -/
noncomputable def horizNorm (k l : ℤ) : ℝ :=
  Real.sqrt (horizNormSq k l)

/-- Two-dimensional zero-mode frequency norm squared $|\eta, l|^2 := \eta^2 + l^2$. -/
def yzNormSq (η : ℝ) (l : ℤ) : ℝ :=
  η ^ 2 + (l : ℝ) ^ 2

/-- Two-dimensional zero-mode frequency modulus $|\eta, l| := \sqrt{\eta^2 + l^2}$. -/
noncomputable def yzNorm (η : ℝ) (l : ℤ) : ℝ :=
  Real.sqrt (yzNormSq η l)

/-- Japanese bracket $\langle r \rangle := \sqrt{1 + r^2}$ on $\mathbb{R}$. -/
noncomputable def japaneseBracket (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2)

/-- Three-dimensional frequency Japanese bracket $\langle (k, \eta, l) \rangle :=
\sqrt{1 + k^2 + \eta^2 + l^2}$. -/
noncomputable def freqBracket (k : ℤ) (η : ℝ) (l : ℤ) : ℝ :=
  Real.sqrt (1 + freqNormSq k η l)

/-- Two-dimensional frequency Japanese bracket $\langle (\eta, l) \rangle :=
\sqrt{1 + \eta^2 + l^2}$. -/
noncomputable def yzBracket (η : ℝ) (l : ℤ) : ℝ :=
  Real.sqrt (1 + yzNormSq η l)

/-- Unfolding lemma for `freqNormSq`. -/
theorem freqNormSq_def (k : ℤ) (η : ℝ) (l : ℤ) :
    freqNormSq k η l = (k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2 :=
  rfl

/-- Unfolding lemma for `horizNormSq`. -/
theorem horizNormSq_def (k l : ℤ) :
    horizNormSq k l = (k : ℝ) ^ 2 + (l : ℝ) ^ 2 :=
  rfl

/-- Unfolding lemma for `horizNorm`. -/
theorem horizNorm_def (k l : ℤ) :
    horizNorm k l = Real.sqrt (horizNormSq k l) :=
  rfl

/-- Unfolding lemma for `yzNormSq`. -/
theorem yzNormSq_def (η : ℝ) (l : ℤ) :
    yzNormSq η l = η ^ 2 + (l : ℝ) ^ 2 :=
  rfl

/-- Unfolding lemma for `yzNorm`. -/
theorem yzNorm_def (η : ℝ) (l : ℤ) :
    yzNorm η l = Real.sqrt (yzNormSq η l) :=
  rfl

/-- Unfolding lemma for `japaneseBracket`. -/
theorem japaneseBracket_def (r : ℝ) :
    japaneseBracket r = Real.sqrt (1 + r ^ 2) :=
  rfl

/-- Unfolding lemma for `freqBracket`. -/
theorem freqBracket_def (k : ℤ) (η : ℝ) (l : ℤ) :
    freqBracket k η l = Real.sqrt (1 + freqNormSq k η l) :=
  rfl

/-- Unfolding lemma for `yzBracket`. -/
theorem yzBracket_def (η : ℝ) (l : ℤ) :
    yzBracket η l = Real.sqrt (1 + yzNormSq η l) :=
  rfl

/-- Fourier-side $L^2$ norm squared $\sum_{(k,l)\in\mathbb{Z}^2}\int_{\mathbb{R}}
|\varphi_{k,l}(\eta)|^2\,\mathrm{d}\eta$. -/
noncomputable def fourierL2NormSq (φhat : ℤ → ℝ → ℤ → ℂ) : ℝ :=
  ∑' kl : ℤ × ℤ, ∫ η : ℝ, ‖φhat kl.1 η kl.2‖ ^ 2

/-- Fourier-side inhomogeneous Sobolev $H^s$ norm squared $\sum_{(k,l)\in\mathbb{Z}^2}
\int_{\mathbb{R}} \langle (k, \eta, l) \rangle^{2s} |\varphi_{k,l}(\eta)|^2\,\mathrm{d}\eta$. -/
noncomputable def fourierSobolevNormSq (s : ℝ) (φhat : ℤ → ℝ → ℤ → ℂ) : ℝ :=
  ∑' kl : ℤ × ℤ, ∫ η : ℝ, freqBracket kl.1 η kl.2 ^ (2 * s) * ‖φhat kl.1 η kl.2‖ ^ 2

/-- Fourier-side $L^2$ norm squared restricted to nonzero streamwise modes ($k \neq 0$). -/
noncomputable def nonzeroL2NormSq (φhat : ℤ → ℝ → ℤ → ℂ) : ℝ :=
  ∑' kl : {kl : ℤ × ℤ // kl.1 ≠ 0}, ∫ η : ℝ, ‖φhat kl.1.1 η kl.1.2‖ ^ 2

/-- Fourier-side $H^s$ norm squared restricted to nonzero streamwise modes ($k \neq 0$). -/
noncomputable def nonzeroSobolevNormSq (s : ℝ) (φhat : ℤ → ℝ → ℤ → ℂ) : ℝ :=
  ∑' kl : {kl : ℤ × ℤ // kl.1 ≠ 0},
    ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ (2 * s) * ‖φhat kl.1.1 η kl.1.2‖ ^ 2

/-- Fourier-side $L^2$ norm squared of a streamwise-independent ($k = 0$) mode $\varphi_0(\eta, l)$
indexed by $(l, \eta) \in \mathbb{Z} \times \mathbb{R}$. -/
noncomputable def zeroModeL2NormSq (φ0 : ℤ → ℝ → ℂ) : ℝ :=
  ∑' l : ℤ, ∫ η : ℝ, ‖φ0 l η‖ ^ 2

/-- Fourier-side $H^s$ norm squared of a streamwise-independent ($k = 0$) mode
$\varphi_0(\eta, l)$. -/
noncomputable def zeroModeSobolevNormSq (s : ℝ) (φ0 : ℤ → ℝ → ℂ) : ℝ :=
  ∑' l : ℤ, ∫ η : ℝ, yzBracket η l ^ (2 * s) * ‖φ0 l η‖ ^ 2

/-- Fourier-side $L^2$ norm squared restricted to $z$-mean-free streak modes ($k = 0, l \neq 0$). -/
noncomputable def streakNonzeroL2NormSq (φ0 : ℤ → ℝ → ℂ) : ℝ :=
  ∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, ‖φ0 l.1 η‖ ^ 2

/-- Fourier-side $H^s$ norm squared restricted to $z$-mean-free streak modes ($k = 0, l \neq 0$). -/
noncomputable def streakNonzeroSobolevNormSq (s : ℝ) (φ0 : ℤ → ℝ → ℂ) : ℝ :=
  ∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ (2 * s) * ‖φ0 l.1 η‖ ^ 2

/-- Unfolding lemma for `nonzeroL2NormSq`. -/
theorem nonzeroL2NormSq_def (φhat : ℤ → ℝ → ℤ → ℂ) :
    nonzeroL2NormSq φhat =
      ∑' kl : {kl : ℤ × ℤ // kl.1 ≠ 0}, ∫ η : ℝ, ‖φhat kl.1.1 η kl.1.2‖ ^ 2 :=
  rfl

/-- Unfolding lemma for `nonzeroSobolevNormSq`. -/
theorem nonzeroSobolevNormSq_def (s : ℝ) (φhat : ℤ → ℝ → ℤ → ℂ) :
    nonzeroSobolevNormSq s φhat =
      ∑' kl : {kl : ℤ × ℤ // kl.1 ≠ 0},
        ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ (2 * s) * ‖φhat kl.1.1 η kl.1.2‖ ^ 2 :=
  rfl

/-- Unfolding lemma for `streakNonzeroL2NormSq`. -/
theorem streakNonzeroL2NormSq_def (φ0 : ℤ → ℝ → ℂ) :
    streakNonzeroL2NormSq φ0 =
      ∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, ‖φ0 l.1 η‖ ^ 2 :=
  rfl

/-- Unfolding lemma for `streakNonzeroSobolevNormSq`. -/
theorem streakNonzeroSobolevNormSq_def (s : ℝ) (φ0 : ℤ → ℝ → ℂ) :
    streakNonzeroSobolevNormSq s φ0 =
      ∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ (2 * s) * ‖φ0 l.1 η‖ ^ 2 :=
  rfl

/-- The moving-frame Laplacian Fourier symbol
$p(t, k, \eta, l) := k^2 + (\eta - kt)^2 + l^2$. -/
def movingSymbol (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) : ℝ :=
  (k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2

/-- Time derivative of the moving-frame Laplacian Fourier symbol:
$p'(t, k, \eta, l) := \partial_t p(t, k, \eta, l) = -2k(\eta - kt)$. -/
def movingSymbolDeriv (t : ℝ) (k : ℤ) (η : ℝ) (_l : ℤ) : ℝ :=
  -2 * (k : ℝ) * (η - (k : ℝ) * t)

/-- Unfolding lemma for `movingSymbol`. -/
theorem movingSymbol_def (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    movingSymbol t k η l = (k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2 :=
  rfl

/-- Unfolding lemma for `movingSymbolDeriv`. -/
theorem movingSymbolDeriv_def (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    movingSymbolDeriv t k η l = -2 * (k : ℝ) * (η - (k : ℝ) * t) :=
  rfl

/-- The explicit amplification constant $C_\beta$ from eq. (1.7) (`eq:Cbeta`) of the paper:
$C_\beta = \left[\frac{2\beta+1}{2\beta-1}\exp\left(\frac{1}{2\beta-1}\right)\right]^{1/2}$. -/
noncomputable def paperBetaConst (β : ℝ) : ℝ :=
  Real.sqrt ((2 * β + 1) / (2 * β - 1) * Real.exp (1 / (2 * β - 1)))

/-- The repaired energy amplification constant
$C_\beta^{\mathrm{rep}} = \left[\frac{2\beta+1}{2\beta-1}
\exp\left(\frac{2}{2\beta-1}\right)\right]^{1/2}$ accounting for the full variation
$\int_0^t \partial_s(p' / (|k,l|p^{1/2}))\,\mathrm{d}s \le 4$. -/
noncomputable def repairedBetaConst (β : ℝ) : ℝ :=
  Real.sqrt ((2 * β + 1) / (2 * β - 1) * Real.exp (2 / (2 * β - 1)))

/-- The enhanced dissipation rate parameter
$\lambda_{\nu,\kappa} := \min\{\nu,\kappa\}\left(1 - \frac{1}{4\beta} -
\frac{1}{4\beta}\frac{\max\{\nu,\kappa\}}{\min\{\nu,\kappa\}}\right)$. -/
noncomputable def enhancedRate (β ν κ : ℝ) : ℝ :=
  min ν κ * (1 - 1 / (4 * β) - 1 / (4 * β) * (max ν κ / min ν κ))

/-- Unfolding lemma for `paperBetaConst`. -/
theorem paperBetaConst_def (β : ℝ) :
    paperBetaConst β =
      Real.sqrt ((2 * β + 1) / (2 * β - 1) * Real.exp (1 / (2 * β - 1))) :=
  rfl

/-- Unfolding lemma for `repairedBetaConst`. -/
theorem repairedBetaConst_def (β : ℝ) :
    repairedBetaConst β =
      Real.sqrt ((2 * β + 1) / (2 * β - 1) * Real.exp (2 / (2 * β - 1))) :=
  rfl

/-- Unfolding lemma for `enhancedRate`. -/
theorem enhancedRate_def (β ν κ : ℝ) :
    enhancedRate β ν κ =
      min ν κ * (1 - 1 / (4 * β) - 1 / (4 * β) * (max ν κ / min ν κ)) :=
  rfl

/-- Fourier-side evolution system for a nonzero streamwise mode ($k \neq 0$) in the moving frame:
$\partial_t Q - \beta |k,l|^2 \Theta = -\nu p Q$,
$\partial_t \Theta + \beta p^{-1} Q = -\kappa p \Theta$,
$\partial_t U^1 + \nu p U^1 = p^{-1} Q + 2k^2 p^{-2} Q + \beta k(\eta - kt) p^{-1} \Theta$,
$\partial_t U^3 + \nu p U^3 = 2kl p^{-2} Q + \beta l(\eta - kt) p^{-1} \Theta$,
with $Q = -p U^2$. -/
def IsNonzeroFourierSol (β ν κ : ℝ) (k : ℤ) (η : ℝ) (l : ℤ)
    (U1 U2 U3 Q Θ : ℝ → ℂ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → Q t = -(movingSymbol t k η l : ℂ) * U2 t) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivAt Q
    ((β : ℂ) * (horizNormSq k l : ℂ) * Θ t - (ν : ℂ) * (movingSymbol t k η l : ℂ) * Q t) t) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivAt Θ
    (-(β : ℂ) * ((movingSymbol t k η l)⁻¹ : ℂ) * Q t -
      (κ : ℂ) * (movingSymbol t k η l : ℂ) * Θ t) t) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivAt U1
    (-(ν : ℂ) * (movingSymbol t k η l : ℂ) * U1 t +
      ((movingSymbol t k η l)⁻¹ : ℂ) * Q t +
      2 * (k : ℂ) ^ 2 * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t +
      (β : ℂ) * (k : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
        ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t) t) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivAt U3
    (-(ν : ℂ) * (movingSymbol t k η l : ℂ) * U3 t +
      2 * (k : ℂ) * (l : ℂ) * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t +
      (β : ℂ) * (l : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
        ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t) t)

/-- Fourier-side evolution system for a streamwise-independent ($k = 0$) streak mode at frequency
$(\eta, l)$ with $|\eta, l|^2 > 0$:
$\partial_t u^1_0 = -u^2_0 - \nu|\eta,l|^2 u^1_0$,
$\partial_t u^2_0 = -\beta \frac{l^2}{|\eta,l|^2} \theta_0 - \nu|\eta,l|^2 u^2_0$,
$\partial_t u^3_0 = \beta \frac{\eta l}{|\eta,l|^2} \theta_0 - \nu|\eta,l|^2 u^3_0$,
$\partial_t \theta_0 = \beta u^2_0 - \kappa|\eta,l|^2 \theta_0$. -/
def IsZeroFourierSol (β ν κ η : ℝ) (l : ℤ)
    (u1 u2 u3 θ : ℝ → ℂ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → HasDerivAt u1
    (-u2 t - (ν : ℂ) * (yzNormSq η l : ℂ) * u1 t) t) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivAt u2
    (-(β : ℂ) * (((l : ℝ) ^ 2 / yzNormSq η l : ℝ) : ℂ) * θ t -
      (ν : ℂ) * (yzNormSq η l : ℂ) * u2 t) t) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivAt u3
    ((β : ℂ) * ((η * (l : ℝ) / yzNormSq η l : ℝ) : ℂ) * θ t -
      (ν : ℂ) * (yzNormSq η l : ℂ) * u3 t) t) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivAt θ
    ((β : ℂ) * u2 t - (κ : ℂ) * (yzNormSq η l : ℂ) * θ t) t)

noncomputable def nonzeroShearPhase (k : ℤ) (η : ℝ) (l : ℤ) (t : ℝ) : ℝ :=
  ((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2) * t - (k : ℝ) * η * (t * t) +
    (1 / 3 : ℝ) * (k : ℝ) ^ 2 * (t * t * t)

/-- Nontrivial horizontal-shear witness for `IsNonzeroFourierSol`:
$U^1(t) = \exp\!\left(-\nu \int_0^t p(s, k, \eta, l)\,\mathrm{d}s\right)$ with
$U^2 = U^3 = Q = \Theta = 0$ and $U^1(0) = 1 \neq 0$. -/
noncomputable def nonzeroShearWitness (ν : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-(ν : ℂ) * (nonzeroShearPhase k η l t : ℂ))

@[simp]
theorem nonzeroShearWitness_zero (ν : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    nonzeroShearWitness ν k η l 0 = 1 := by
  simp [nonzeroShearWitness, nonzeroShearPhase]

/-- `nonzeroShearWitness` solves `IsNonzeroFourierSol` with $U^2 = U^3 = Q = \Theta = 0$
and $U^1(0) = 1 \neq 0$ for all $(\beta, \nu, \kappa, k, \eta, l)$. -/
theorem isNonzeroFourierSol_nonzeroShearWitness (β ν κ : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    IsNonzeroFourierSol β ν κ k η l
      (nonzeroShearWitness ν k η l) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun t _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simpa using hasDerivAt_const _ (0 : ℂ)
  · simpa using hasDerivAt_const _ (0 : ℂ)
  · have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2) * s)
        (((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2) * 1) t := hid.const_mul _
    have h2 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * η * (s * s))
        ((k : ℝ) * η * (1 * t + t * 1)) t := (hid.mul hid).const_mul _
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * (k : ℝ) ^ 2 * (s * s * s))
        ((1 / 3 : ℝ) * (k : ℝ) ^ 2 * ((1 * t + t * 1) * t + (t * t) * 1)) t :=
      ((hid.mul hid).mul hid).const_mul _
    have hP : HasDerivAt (nonzeroShearPhase k η l) (movingSymbol t k η l) t := by
      refine ((h1.sub h2).add h3).congr_deriv ?_
      rw [movingSymbol_def]
      ring
    have hPc : HasDerivAt (fun s : ℝ ↦ (nonzeroShearPhase k η l s : ℂ))
        (movingSymbol t k η l : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hP
    have hexp := (Complex.hasDerivAt_exp _).comp t (hPc.const_mul (-(ν : ℂ)))
    refine hexp.congr_deriv ?_
    change nonzeroShearWitness ν k η l t * (-(ν : ℂ) * (movingSymbol t k η l : ℂ)) = _
    ring
  · simpa using hasDerivAt_const _ (0 : ℂ)

/-! ### Basic positivity and algebraic bounds for symbols and brackets -/

/-- `freqNormSq` is nonnegative. -/
theorem freqNormSq_nonneg (k : ℤ) (η : ℝ) (l : ℤ) : 0 ≤ freqNormSq k η l := by
  unfold freqNormSq
  positivity

/-- `horizNormSq` is nonnegative. -/
theorem horizNormSq_nonneg (k l : ℤ) : 0 ≤ horizNormSq k l := by
  unfold horizNormSq
  positivity

/-- `horizNormSq k l > 0` whenever `k ≠ 0`. -/
theorem horizNormSq_pos_of_ne_zero {k : ℤ} (hk : k ≠ 0) (l : ℤ) : 0 < horizNormSq k l := by
  unfold horizNormSq
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero hk'
  linarith [sq_nonneg (l : ℝ)]

/-- `horizNorm k l > 0` whenever `k ≠ 0`. -/
theorem horizNorm_pos_of_ne_zero {k : ℤ} (hk : k ≠ 0) (l : ℤ) : 0 < horizNorm k l :=
  Real.sqrt_pos.mpr (horizNormSq_pos_of_ne_zero hk l)

/-- `(horizNorm k l) ^ 2 = horizNormSq k l`. -/
@[simp]
theorem horizNorm_sq (k l : ℤ) : horizNorm k l ^ 2 = horizNormSq k l :=
  Real.sq_sqrt (horizNormSq_nonneg k l)

/-- `yzNormSq` is nonnegative. -/
theorem yzNormSq_nonneg (η : ℝ) (l : ℤ) : 0 ≤ yzNormSq η l := by
  unfold yzNormSq
  positivity

/-- `1 ≤ yzNormSq η l` whenever `l ≠ 0`. -/
theorem one_le_yzNormSq_of_ne_zero (η : ℝ) {l : ℤ} (hl : l ≠ 0) : 1 ≤ yzNormSq η l := by
  unfold yzNormSq
  have hl1 : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
  have hl2 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast hl1
    nlinarith [sq_abs (l : ℝ)]
  linarith [sq_nonneg η]

/-- `yzNormSq η l > 0` whenever `l ≠ 0`. -/
theorem yzNormSq_pos_of_ne_zero (η : ℝ) {l : ℤ} (hl : l ≠ 0) : 0 < yzNormSq η l :=
  lt_of_lt_of_le zero_lt_one (one_le_yzNormSq_of_ne_zero η hl)

/-- `yzNorm η l > 0` whenever `l ≠ 0`. -/
theorem yzNorm_pos_of_ne_zero (η : ℝ) {l : ℤ} (hl : l ≠ 0) : 0 < yzNorm η l :=
  Real.sqrt_pos.mpr (yzNormSq_pos_of_ne_zero η hl)

/-- `(yzNorm η l) ^ 2 = yzNormSq η l`. -/
@[simp]
theorem yzNorm_sq (η : ℝ) (l : ℤ) : yzNorm η l ^ 2 = yzNormSq η l :=
  Real.sq_sqrt (yzNormSq_nonneg η l)

/-- `1 ≤ japaneseBracket r` for all `r : ℝ`. -/
theorem one_le_japaneseBracket (r : ℝ) : 1 ≤ japaneseBracket r := by
  unfold japaneseBracket
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + r ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])

/-- `0 < japaneseBracket r` for all `r : ℝ`. -/
theorem japaneseBracket_pos (r : ℝ) : 0 < japaneseBracket r :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket r)

/-- `(japaneseBracket r) ^ 2 = 1 + r ^ 2`. -/
@[simp]
theorem japaneseBracket_sq (r : ℝ) : japaneseBracket r ^ 2 = 1 + r ^ 2 :=
  Real.sq_sqrt (by linarith [sq_nonneg r])

/-- `1 ≤ freqBracket k η l`. -/
theorem one_le_freqBracket (k : ℤ) (η : ℝ) (l : ℤ) : 1 ≤ freqBracket k η l := by
  unfold freqBracket
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + freqNormSq k η l) :=
      Real.sqrt_le_sqrt (by linarith [freqNormSq_nonneg k η l])

/-- `0 < freqBracket k η l`. -/
theorem freqBracket_pos (k : ℤ) (η : ℝ) (l : ℤ) : 0 < freqBracket k η l :=
  lt_of_lt_of_le zero_lt_one (one_le_freqBracket k η l)

/-- `(freqBracket k η l) ^ 2 = 1 + freqNormSq k η l`. -/
@[simp]
theorem freqBracket_sq (k : ℤ) (η : ℝ) (l : ℤ) :
    freqBracket k η l ^ 2 = 1 + freqNormSq k η l :=
  Real.sq_sqrt (by linarith [freqNormSq_nonneg k η l])

/-- `1 ≤ yzBracket η l`. -/
theorem one_le_yzBracket (η : ℝ) (l : ℤ) : 1 ≤ yzBracket η l := by
  unfold yzBracket
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + yzNormSq η l) :=
      Real.sqrt_le_sqrt (by linarith [yzNormSq_nonneg η l])

/-- `(yzBracket η l) ^ 2 = 1 + yzNormSq η l`. -/
@[simp]
theorem yzBracket_sq (η : ℝ) (l : ℤ) : yzBracket η l ^ 2 = 1 + yzNormSq η l :=
  Real.sq_sqrt (by linarith [yzNormSq_nonneg η l])

/-- Lower bound `horizNormSq k l ≤ movingSymbol t k η l`. -/
theorem horizNormSq_le_movingSymbol (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    horizNormSq k l ≤ movingSymbol t k η l := by
  unfold horizNormSq movingSymbol
  linarith [sq_nonneg (η - (k : ℝ) * t)]

/-- Positivity `0 < movingSymbol t k η l` whenever `k ≠ 0`. -/
theorem movingSymbol_pos_of_ne_zero (t : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) :
    0 < movingSymbol t k η l :=
  lt_of_lt_of_le (horizNormSq_pos_of_ne_zero hk l) (horizNormSq_le_movingSymbol t k η l)

/-- Key symbol comparison $1 + k^2 + \eta^2 + l^2 \le 2 (1 + t^2) (k^2 + (\eta - kt)^2 + l^2)$
for $k \neq 0$, yielding $p(t, k, \eta, l)^{-1} \le 2 \langle t \rangle^{-2}
\langle (k, \eta, l) \rangle^2$ (line 329 of `CZDZ-Linear3DBoussinesq.tex`). -/
theorem one_add_freqNormSq_le_two_mul_japaneseBracket_sq_mul_movingSymbol
    (t : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) :
    1 + freqNormSq k η l ≤ 2 * japaneseBracket t ^ 2 * movingSymbol t k η l := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (k : ℝ)]
  rw [japaneseBracket_sq]
  unfold freqNormSq movingSymbol
  have hη : η ^ 2 ≤ 2 * (η - (k : ℝ) * t) ^ 2 + 2 * ((k : ℝ) * t) ^ 2 := by
    nlinarith [sq_nonneg (η - 2 * (k : ℝ) * t)]
  have hkt : ((k : ℝ) * t) ^ 2 ≤ t ^ 2 * ((k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2) := by
    have : ((k : ℝ) * t) ^ 2 = t ^ 2 * (k : ℝ) ^ 2 := by ring
    nlinarith [sq_nonneg t, sq_nonneg (η - (k : ℝ) * t), sq_nonneg (l : ℝ)]
  nlinarith [sq_nonneg (η - (k : ℝ) * t), sq_nonneg (l : ℝ), sq_nonneg t]

/-- Pointwise symbol derivative ratio bound
$|p'(t, k, \eta, l)| \le 2 |k, l| \sqrt{p(t, k, \eta, l)}$. -/
theorem abs_movingSymbolDeriv_le (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    |movingSymbolDeriv t k η l| ≤ 2 * horizNorm k l * Real.sqrt (movingSymbol t k η l) := by
  unfold movingSymbolDeriv horizNorm movingSymbol horizNormSq
  have hk : |(k : ℝ)| ≤ Real.sqrt ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l : ℝ)])
  have hη : |η - (k : ℝ) * t| ≤ Real.sqrt ((k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ), sq_nonneg (l : ℝ)])
  calc
    |-2 * (k : ℝ) * (η - (k : ℝ) * t)|
      = 2 * |(k : ℝ)| * |η - (k : ℝ) * t| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    _ ≤ 2 * Real.sqrt ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) *
          Real.sqrt ((k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2) := by
        gcongr

/-- Strict positivity of the enhanced dissipation rate $\lambda_{\nu,\kappa}$ when
$\nu, \kappa > 0$, $\beta > 1/2$, and $\max\{\nu,\kappa\}/\min\{\nu,\kappa\} < 4\beta - 1$. -/
theorem enhancedRate_pos {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) :
    0 < enhancedRate β ν κ := by
  unfold enhancedRate
  have hmin : 0 < min ν κ := lt_min hν hκ
  have h4β : 0 < 4 * β := by linarith
  have hfactor : 0 < 1 - 1 / (4 * β) - 1 / (4 * β) * (max ν κ / min ν κ) := by
    have hmul : max ν κ / min ν κ < 4 * β - 1 := hratio
    have hdiv : (1 + max ν κ / min ν κ) / (4 * β) < 1 := by
      rw [div_lt_one h4β]
      linarith
    linarith [show 1 / (4 * β) + 1 / (4 * β) * (max ν κ / min ν κ) =
      (1 + max ν κ / min ν κ) / (4 * β) by ring]
  exact mul_pos hmin hfactor

/-- Decomposition $\lambda_{\nu,\kappa} = \min\{\nu - \frac{\nu+\kappa}{4\beta},
\kappa - \frac{\nu+\kappa}{4\beta}\}$ from eq. (2.20) of the paper. -/
theorem enhancedRate_eq_min {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ) :
    enhancedRate β ν κ =
      min (ν - (ν + κ) / (4 * β)) (κ - (ν + κ) / (4 * β)) := by
  unfold enhancedRate
  have hmin : 0 < min ν κ := lt_min hν hκ
  have hmin_ne : min ν κ ≠ 0 := ne_of_gt hmin
  have hsum : min ν κ + max ν κ = ν + κ := min_add_max ν κ
  have hmin_sub : min (ν - (ν + κ) / (4 * β)) (κ - (ν + κ) / (4 * β)) =
      min ν κ - (ν + κ) / (4 * β) :=
    min_sub_sub_right ν κ ((ν + κ) / (4 * β))
  rw [hmin_sub]
  field_simp [hmin_ne]
  linarith

end Papers.arxiv_2309_06426
