module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v2), https://arxiv.org/abs/2305.16010v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.LaplaceTransform
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.RingTheory.Binomial

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Definitions for the Kolmogorov–Feller Equation in the Gene-Expression Model

This module formalizes the mathematical objects and operators of Olga S. Rozanova,
*"On the solution of the Kolmogorov-Feller equation arising in the model of biological evolution"*,
`arXiv:2305.16010v2` (`Vestnik_eng.tex`):

* `KFRates`: positive model rates `β, λ, k > 0` and derived burst ratio `α = λ / β`.
* `kfOperator`: spatial Kolmogorov–Feller integro-differential operator on `(0, ∞)` from Eq.
  (1), `(β x P)_x + λ (k ∫_0^x P(t, z) e^{-k(x - z)} dz - P(t, x))`.
* `solvesKF`: classical solution predicate on `(0, ∞) × (0, ∞)` with boundary condition
  `lim_{x → 0+} x P(t, x) = 0`.
* `shiftedCoord`: characteristic coordinate `x̄(t, x, y) = x - y e^{-β t}`.
* `psiKernel`: Erlang basis functions `Ψ_s(u) = k^s / (s - 1)! * u^{s - 1} e^{-k u}` (`s ≥ 1`)
  from Eq. (5).
* `innerLaguerreSum`: inner finite sum `∑_{s = 1}^i C_i^s ((-1)^s / (s - 1)!) k^s u^{s - 1}` from
  Eq. (6).
* `greenRegTerm`: `i`-th regular series term `C_α^i (e^{-β t} - 1)^i innerLaguerreSum k i u`.
* `greenSingAmp`: singular amplitude `A(t) = e^{-α β t} = e^{-λ t}` of `𝒢_sing`.
* `greenRegKernel`, `greenReg`: regular component `𝒢_reg(t, x, y)` of the Green's function from
  Eq. (6), supported on `x̄ ≥ 0`.
* `greenMeasure`, `greenDistribution`: full Green's function `𝒢(t, ·, y)` realized both as a
  Borel probability measure `A(t) δ_{y e^{-β t}} + 𝒢_reg(t, ·, y) dx` on `ℝ` and as a Schwartz
  distribution `𝓓'((⊤ : Opens ℝ), ℝ)` (`A(t) δ(x - y e^{-β t}) + 𝒢_reg`).
* `stationaryDensity`: stationary Gamma density `𝒢_st(x) = gammaPDFReal α k x` (`Vestnik_eng.tex`,
  Section 2.3).
* `cauchySolSing`, `cauchySolReg`, `cauchySol`: solution `P(t, x) = ∫_0^∞ 𝒢(t, x, y) φ(y) dy` of
  the Cauchy problem Eq. (3), decomposed into propagated singular part
  `e^{(1 - α) β t} φ(x e^{β t})` (from integrating `e^{-α β t} δ(x - y e^{-β t}) φ(y) dy` with
  Jacobian `e^{β t}`) and regular integral part `∫_{0}^{x e^{β t}} 𝒢_reg(t, x, y) φ(y) dy`.
* `expConvTransform`: auxiliary transform `Y(t, x) = ∫_0^x P(t, x - z) e^{-k z} dz` of Section 4.

## Main declarations

* `Papers.arxiv_2305_16010.KFRates`
* `Papers.arxiv_2305_16010.kfOperator`, `Papers.arxiv_2305_16010.solvesKF`
* `Papers.arxiv_2305_16010.psiKernel`, `Papers.arxiv_2305_16010.innerLaguerreSum`,
  `Papers.arxiv_2305_16010.greenRegTerm`
* `Papers.arxiv_2305_16010.greenSingAmp`, `Papers.arxiv_2305_16010.greenRegKernel`,
  `Papers.arxiv_2305_16010.greenReg`, `Papers.arxiv_2305_16010.greenMeasure`,
  `Papers.arxiv_2305_16010.greenDistribution`
* `Papers.arxiv_2305_16010.stationaryDensity`
* `Papers.arxiv_2305_16010.cauchySolSing`, `Papers.arxiv_2305_16010.cauchySolReg`,
  `Papers.arxiv_2305_16010.cauchySol`
* `Papers.arxiv_2305_16010.expConvTransform`

## Source correspondence

* `Vestnik_eng.tex`, lines 135–163:
  `KFRates`, `kfOperator`, `solvesKF`, `cauchySol`.
* `Vestnik_eng.tex`, lines 176–215 (`\label{G1}`, Section 2.3):
  `laplaceGreenImage`, `psiKernel`, `innerLaguerreSum`, `greenRegTerm`, `greenSingAmp`,
  `greenRegKernel`, `greenReg`, `greenMeasure`, `greenDistribution`, `stationaryDensity`.
* `Vestnik_eng.tex`, lines 266–271 (Section 4): `expConvTransform`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for statement discrepancies in the
intermediate Laplace PDE coefficient (`λ k` vs `λ w`), the `n = 1` factor `k`, discontinuity decay
at `α ≤ 1`, and the Section 4 hyperbolic equation coefficient (`+ k β Y` vs `- k β Y`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory
open scoped Real ENNReal Distributions

/-- Positive biological rates `(β, rate, k)` of the Friedman–Cai–Xie / Kolmogorov–Feller model
(`Vestnik_eng.tex`, lines 143–145): `β > 0` is the protein degradation rate, `rate > 0` (`λ` in the
paper) is the transcription rate, and `k > 0` is the reciprocal mean burst size. -/
@[ext]
structure KFRates where
  /-- Protein degradation rate `β > 0`. -/
  β : ℝ
  /-- Transcription / jump arrival rate `λ > 0`. -/
  rate : ℝ
  /-- Reciprocal mean jump size `k > 0`. -/
  k : ℝ
  /-- Positivity of `β`. -/
  β_pos : 0 < β
  /-- Positivity of `λ`. -/
  rate_pos : 0 < rate
  /-- Positivity of `k`. -/
  k_pos : 0 < k

namespace KFRates

/-- Dimensionless burst frequency ratio `α = λ / β` (`Vestnik_eng.tex`, line 144). -/
def α (p : KFRates) : ℝ := p.rate / p.β

theorem α_def (p : KFRates) : p.α = p.rate / p.β := by
  rw [α]

lemma α_pos (p : KFRates) : 0 < p.α := by
  rw [α_def]
  exact div_pos p.rate_pos p.β_pos

@[simp]
lemma α_mul_β (p : KFRates) : p.α * p.β = p.rate := by
  rw [α_def]
  exact div_mul_cancel₀ p.rate p.β_pos.ne'

@[simp]
lemma β_mul_α (p : KFRates) : p.β * p.α = p.rate := by
  rw [mul_comm, α_mul_β]

end KFRates

/-- Spatial jump-integral operator `∫_0^x f(z) e^{-k(x - z)} dz` appearing in Eq. (1) and
Section 4 (`Vestnik_eng.tex`, lines 139–140 and 266). -/
def expJumpIntegral (k : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in Ioc (0 : ℝ) x, f z * Real.exp (-(k * (x - z)))

theorem expJumpIntegral_def (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    expJumpIntegral k f x = ∫ z in Ioc (0 : ℝ) x, f z * Real.exp (-(k * (x - z))) := by
  rw [expJumpIntegral]

@[simp]
lemma expJumpIntegral_of_nonpos (k : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    expJumpIntegral k f x = 0 := by
  simp [expJumpIntegral_def, Ioc_eq_empty (not_lt.mpr hx)]

/-- Right-hand side of the Kolmogorov–Feller equation Eq. (1) (`\label{FPF}`, `Vestnik_eng.tex`,
lines 136–142) acting on a spatial profile `f : ℝ → ℝ` at `x`:
`∂_x (β x f(x)) + λ (k ∫_0^x f(z) e^{-k(x - z)} dz - f(x))`. -/
def kfOperator (p : KFRates) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun u ↦ p.β * u * f u) x +
    p.rate * (p.k * expJumpIntegral p.k f x - f x)

theorem kfOperator_def (p : KFRates) (f : ℝ → ℝ) (x : ℝ) :
    kfOperator p f x = deriv (fun u ↦ p.β * u * f u) x +
      p.rate * (p.k * expJumpIntegral p.k f x - f x) := by
  rw [kfOperator]

/-- Classical solution predicate for the Kolmogorov–Feller equation Eq. (1) (`\label{FPF}`,
`Vestnik_eng.tex`, lines 135–143) on `(0, ∞) × (0, ∞)` with zero boundary flux
`lim_{x → 0+} x P(t, x) = 0`. -/
structure solvesKF (p : KFRates) (P : ℝ → ℝ → ℝ) : Prop where
  /-- Differentiability in `t` on `(0, ∞)` for every `x > 0`. -/
  diff_time : ∀ t > 0, ∀ x > 0, DifferentiableAt ℝ (fun s ↦ P s x) t
  /-- Differentiability of `x ↦ β x P(t, x)` on `(0, ∞)` for every `t > 0`. -/
  diff_flux : ∀ t > 0, ∀ x > 0, DifferentiableAt ℝ (fun u ↦ p.β * u * P t u) x
  /-- Local integrability of `z ↦ P(t, z) e^{-k(x - z)}` on `(0, x]` for `t > 0, x > 0`. -/
  integrable_jump : ∀ t > 0, ∀ x > 0,
    IntegrableOn (fun z ↦ P t z * Real.exp (-(p.k * (x - z)))) (Ioc 0 x)
  /-- Zero boundary flux `lim_{x → 0+} x P(t, x) = 0` (`Vestnik_eng.tex`, line 143). -/
  boundary_zero : ∀ t > 0, Tendsto (fun x ↦ x * P t x) (𝓝[>] 0) (𝓝 0)
  /-- Pointwise validity of Eq. (1) for all `t > 0` and `x > 0`. -/
  eq_kf : ∀ t > 0, ∀ x > 0, deriv (fun s ↦ P s x) t = kfOperator p (P t) x

/-- Characteristic shifted coordinate `x̄(t, x, y) = x - y e^{-β t}`
(`Vestnik_eng.tex`, line 179). -/
def shiftedCoord (β t x y : ℝ) : ℝ := x - y * Real.exp (-(β * t))

@[simp]
lemma shiftedCoord_apply (β t x y : ℝ) :
    shiftedCoord β t x y = x - y * Real.exp (-(β * t)) := by
  rw [shiftedCoord]

/-- Explicit Laplace-space Green's function image (`Vestnik_eng.tex`, lines 176–178):
`((w e^{-β t} + k) / (w + k))^α * e^{-y w e^{-β t}}`. -/
def laplaceGreenImage (p : KFRates) (t w y : ℝ) : ℝ :=
  ((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α *
    Real.exp (-(y * w * Real.exp (-(p.β * t))))

theorem laplaceGreenImage_def (p : KFRates) (t w y : ℝ) :
    laplaceGreenImage p t w y =
      ((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α *
        Real.exp (-(y * w * Real.exp (-(p.β * t)))) := by
  rw [laplaceGreenImage]

/-- Erlang basis function `Ψ_s(u) = (1 / (s - 1)!) k^s u^{s - 1} e^{-k u}` for `s ≥ 1` (`0` at
`s = 0`), from Eq. (5) (`\label{G2}`, `Vestnik_eng.tex`, line 191). -/
def psiKernel (k : ℝ) (s : ℕ) (u : ℝ) : ℝ :=
  if s = 0 then 0
  else (1 / (Nat.factorial (s - 1) : ℝ)) * k ^ s * u ^ (s - 1) * Real.exp (-(k * u))

theorem psiKernel_def (k : ℝ) (s : ℕ) (u : ℝ) :
    psiKernel k s u =
      if s = 0 then 0
      else (1 / (Nat.factorial (s - 1) : ℝ)) * k ^ s * u ^ (s - 1) * Real.exp (-(k * u)) := by
  rw [psiKernel]

@[simp]
lemma psiKernel_zero (k u : ℝ) : psiKernel k 0 u = 0 := by
  simp [psiKernel_def]

@[simp]
lemma psiKernel_succ (k : ℝ) (m : ℕ) (u : ℝ) :
    psiKernel k (m + 1) u =
      (1 / (Nat.factorial m : ℝ)) * k ^ (m + 1) * u ^ m * Real.exp (-(k * u)) := by
  simp [psiKernel_def]

/-- Inner finite sum `∑_{s = 1}^i C_i^s ((-1)^s / (s - 1)!) k^s u^{s - 1}` appearing in Eq. (6)
(`\label{Gfull}`, `Vestnik_eng.tex`, line 201). -/
def innerLaguerreSum (k : ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 i, (i.choose s : ℝ) * ((-1 : ℝ) ^ s / (Nat.factorial (s - 1) : ℝ)) *
    k ^ s * u ^ (s - 1)

theorem innerLaguerreSum_def (k : ℝ) (i : ℕ) (u : ℝ) :
    innerLaguerreSum k i u =
      ∑ s ∈ Finset.Icc 1 i, (i.choose s : ℝ) * ((-1 : ℝ) ^ s / (Nat.factorial (s - 1) : ℝ)) *
        k ^ s * u ^ (s - 1) := by
  rw [innerLaguerreSum]

@[simp]
lemma innerLaguerreSum_zero (k u : ℝ) : innerLaguerreSum k 0 u = 0 := by
  simp [innerLaguerreSum_def]

/-- `i`-th series term (for `i ≥ 1`; `0` at `i = 0`) of the regular Green's function expansion in
Eq. (6) (`\label{Gfull}`, `Vestnik_eng.tex`, lines 199–201), without the outer `e^{-k u}` factor:
`C_α^i (e^{-β t} - 1)^i innerLaguerreSum k i u`. -/
def greenRegTerm (p : KFRates) (t u : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else Ring.choose p.α i * (Real.exp (-(p.β * t)) - 1) ^ i * innerLaguerreSum p.k i u

theorem greenRegTerm_def (p : KFRates) (t u : ℝ) (i : ℕ) :
    greenRegTerm p t u i =
      if i = 0 then 0
      else Ring.choose p.α i * (Real.exp (-(p.β * t)) - 1) ^ i * innerLaguerreSum p.k i u := by
  rw [greenRegTerm]

@[simp]
lemma greenRegTerm_zero (p : KFRates) (t u : ℝ) : greenRegTerm p t u 0 = 0 := by
  simp [greenRegTerm_def]

@[simp]
lemma greenRegTerm_succ (p : KFRates) (t u : ℝ) (m : ℕ) :
    greenRegTerm p t u (m + 1) =
      Ring.choose p.α (m + 1) * (Real.exp (-(p.β * t)) - 1) ^ (m + 1) *
        innerLaguerreSum p.k (m + 1) u := by
  simp [greenRegTerm_def]

/-- Singular amplitude `A(t) = e^{-α β t}` of `𝒢_sing = A(t) δ(x̄)` in Eq. (6) (`\label{Gfull}`,
`Vestnik_eng.tex`, lines 197–203). -/
def greenSingAmp (p : KFRates) (t : ℝ) : ℝ :=
  Real.exp (-(p.α * p.β * t))

theorem greenSingAmp_def (p : KFRates) (t : ℝ) :
    greenSingAmp p t = Real.exp (-(p.α * p.β * t)) := by
  rw [greenSingAmp]

lemma greenSingAmp_eq_exp_rate (p : KFRates) (t : ℝ) :
    greenSingAmp p t = Real.exp (-(p.rate * t)) := by
  simp [greenSingAmp_def]

/-- Regular Green's kernel `𝒢_reg(t, u)` in the shifted variable `u = x̄` (`Vestnik_eng.tex`,
lines 199–201), supported on `u ≥ 0`:
`e^{-k u} ∑'_{i = 0}^∞ greenRegTerm p t u i` for `u ≥ 0` and `0` for `u < 0`. -/
def greenRegKernel (p : KFRates) (t u : ℝ) : ℝ :=
  if 0 ≤ u then Real.exp (-(p.k * u)) * ∑' i : ℕ, greenRegTerm p t u i else 0

theorem greenRegKernel_def (p : KFRates) (t u : ℝ) :
    greenRegKernel p t u =
      if 0 ≤ u then Real.exp (-(p.k * u)) * ∑' i : ℕ, greenRegTerm p t u i else 0 := by
  rw [greenRegKernel]

lemma greenRegKernel_of_nonneg (p : KFRates) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    greenRegKernel p t u = Real.exp (-(p.k * u)) * ∑' i : ℕ, greenRegTerm p t u i := by
  rw [greenRegKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

lemma greenRegKernel_of_neg (p : KFRates) (t : ℝ) {u : ℝ} (hu : u < 0) :
    greenRegKernel p t u = 0 := by
  rw [greenRegKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)]

/-- Two-point regular component `𝒢_reg(t, x, y) = greenRegKernel p t (x - y e^{-β t})` of the
Green's function (`Vestnik_eng.tex`, lines 179 and 199–201). -/
def greenReg (p : KFRates) (t x y : ℝ) : ℝ :=
  greenRegKernel p t (shiftedCoord p.β t x y)

theorem greenReg_def (p : KFRates) (t x y : ℝ) :
    greenReg p t x y = greenRegKernel p t (shiftedCoord p.β t x y) := by
  rw [greenReg]

/-- Full Green's function `𝒢(t, ·, y)` as a Borel measure on `ℝ`:
`e^{-α β t} δ_{y e^{-β t}} + 𝒢_reg(t, x, y) dx` (`Vestnik_eng.tex`, Eq. (6)). -/
def greenMeasure (p : KFRates) (t y : ℝ) : Measure ℝ :=
  ENNReal.ofReal (greenSingAmp p t) • Measure.dirac (y * Real.exp (-(p.β * t))) +
    volume.withDensity (fun x ↦ ENNReal.ofReal (greenReg p t x y))

theorem greenMeasure_def (p : KFRates) (t y : ℝ) :
    greenMeasure p t y =
      ENNReal.ofReal (greenSingAmp p t) • Measure.dirac (y * Real.exp (-(p.β * t))) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (greenReg p t x y)) := by
  rw [greenMeasure]

/-- Full Green's function `𝒢(t, ·, y)` as a Schwartz distribution in `𝓓'((⊤ : Opens ℝ), ℝ)`:
`A(t) δ(x - y e^{-β t}) + 𝒢_reg(t, x, y)` (`Vestnik_eng.tex`, Eq. (6)). -/
def greenDistribution (p : KFRates) (t y : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  greenSingAmp p t • Distribution.delta (y * Real.exp (-(p.β * t))) +
    Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ greenReg p t x y) volume ⊤

theorem greenDistribution_def (p : KFRates) (t y : ℝ) :
    greenDistribution p t y =
      greenSingAmp p t • Distribution.delta (y * Real.exp (-(p.β * t))) +
        Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ greenReg p t x y) volume ⊤ := by
  rw [greenDistribution]

/-- Stationary probability density `𝒢_st(x)` on `[0, ∞)`, equal to the canonical Gamma probability
density `ProbabilityTheory.gammaPDFReal p.α p.k x` (`Vestnik_eng.tex`, lines 208–215). -/
def stationaryDensity (p : KFRates) (x : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal p.α p.k x

theorem stationaryDensity_def (p : KFRates) (x : ℝ) :
    stationaryDensity p x = ProbabilityTheory.gammaPDFReal p.α p.k x := by
  rw [stationaryDensity]

/-- Stationary series term `C_α^i (-1)^i innerLaguerreSum k i x` (`i ≥ 1`) in `Vestnik_eng.tex`,
lines 210–212. -/
def stationarySeriesTerm (p : KFRates) (x : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else Ring.choose p.α i * (-1 : ℝ) ^ i * innerLaguerreSum p.k i x

theorem stationarySeriesTerm_def (p : KFRates) (x : ℝ) (i : ℕ) :
    stationarySeriesTerm p x i =
      if i = 0 then 0 else Ring.choose p.α i * (-1 : ℝ) ^ i * innerLaguerreSum p.k i x := by
  rw [stationarySeriesTerm]

@[simp]
lemma stationarySeriesTerm_zero (p : KFRates) (x : ℝ) : stationarySeriesTerm p x 0 = 0 := by
  simp [stationarySeriesTerm_def]

@[simp]
lemma stationarySeriesTerm_succ (p : KFRates) (x : ℝ) (m : ℕ) :
    stationarySeriesTerm p x (m + 1) =
      Ring.choose p.α (m + 1) * (-1 : ℝ) ^ (m + 1) * innerLaguerreSum p.k (m + 1) x := by
  simp [stationarySeriesTerm_def]

/-- Singular propagated part of the Cauchy solution Eq. (3):
integrating `e^{-α β t} δ(x - y e^{-β t}) φ(y) dy` over `y ∈ [0, ∞)` yields
`e^{(1 - α) β t} φ(x e^{β t})` for `x ≥ 0` (via `δ(x - y e^{-β t}) = e^{β t} δ(y - x e^{β t})`). -/
def cauchySolSing (p : KFRates) (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp ((1 - p.α) * p.β * t) * φ (x * Real.exp (p.β * t)) else 0

theorem cauchySolSing_def (p : KFRates) (φ : ℝ → ℝ) (t x : ℝ) :
    cauchySolSing p φ t x =
      if 0 ≤ x then Real.exp ((1 - p.α) * p.β * t) * φ (x * Real.exp (p.β * t)) else 0 := by
  rw [cauchySolSing]

/-- Regular integral part of the Cauchy solution Eq. (3):
`∫_{y > 0} 𝒢_reg(t, x, y) φ(y) dy` (supported on `0 < y ≤ x e^{β t}`). -/
def cauchySolReg (p : KFRates) (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 ≤ x then ∫ y in Ioc (0 : ℝ) (x * Real.exp (p.β * t)), greenReg p t x y * φ y else 0

theorem cauchySolReg_def (p : KFRates) (φ : ℝ → ℝ) (t x : ℝ) :
    cauchySolReg p φ t x =
      if 0 ≤ x then ∫ y in Ioc (0 : ℝ) (x * Real.exp (p.β * t)), greenReg p t x y * φ y else 0 := by
  rw [cauchySolReg]

/-- Total Cauchy-problem solution `P(t, x) = ∫_0^∞ 𝒢(t, x, y) φ(y) dy` from Eq. (3)
(`\label{conv}`, `Vestnik_eng.tex`, line 159). -/
def cauchySol (p : KFRates) (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  cauchySolSing p φ t x + cauchySolReg p φ t x

theorem cauchySol_def (p : KFRates) (φ : ℝ → ℝ) (t x : ℝ) :
    cauchySol p φ t x = cauchySolSing p φ t x + cauchySolReg p φ t x := by
  rw [cauchySol]

/-- Exponential convolution transform `Y(t, x) = ∫_0^x P(t, x - z) e^{-k z} dz` reducing Eq. (1) to
a second-order hyperbolic PDE (`Vestnik_eng.tex`, Section 4, line 266). -/
def expConvTransform (k : ℝ) (P : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z in Ioc (0 : ℝ) x, P t (x - z) * Real.exp (-(k * z))

theorem expConvTransform_def (k : ℝ) (P : ℝ → ℝ → ℝ) (t x : ℝ) :
    expConvTransform k P t x = ∫ z in Ioc (0 : ℝ) x, P t (x - z) * Real.exp (-(k * z)) := by
  rw [expConvTransform]

end Papers.arxiv_2305_16010
