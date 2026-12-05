module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Microscopic (W)ASEP Kinematics, Discrete Mode Coupling Equations, and Laplace Formulation

This module formalizes the microscopic definitions and algebraic identities for the
one-dimensional asymmetric and weakly asymmetric simple exclusion process ((W)ASEP) and its
discrete mode coupling approximation under standard Lean axioms:

- Thermodynamic compressibility $K(\rho) = \rho(1-\rho)$, stationary particle current
  $j(\rho) = B\rho(1-\rho)$, collective velocity $c(\rho) = B(1-2\rho)$, and coupling strength
  $\check{G}(\rho) = -2B$.
- Stationary Bernoulli product measure on `ℤ → Bool`, centered occupation numbers
  $\bar{\eta}(k) = \eta(k) - \rho$, initial covariance $C(k, 0) = K \delta_{k,0}$, and the
  Galilei-shifted dynamical structure function (DSF) $S(q, \tau)$.
- Discrete lattice gradients ($\nabla$, $\nabla^+$, $\nabla^-$), discrete Laplacian $\Delta$, its
  Fourier eigenvalue $\mathsf{e}(q) = 2(1 - \cos q)$, and the small-momentum limit
  $\mathsf{e}(\varepsilon |p|) / (\varepsilon^2 |p|^2) \to 1$.
- Algebraic identities for the discretized stochastic Burgers generator (including repair of the
  $\nabla^-$ vs $\nabla^+$ discrepancy in the auxiliary flux $F(k)$ and the factor-of-$2$
  discrepancies in the nonlinear generator identities).
- Equivalence between the discrete Volterra mode coupling integro-differential equation and its
  Fourier-Laplace representation via `LaplaceTransform.realLaplaceTransform`.

## Main declarations

- `Papers.arxiv_2306_14825.compressibility`, `Papers.arxiv_2306_14825.stationaryCurrent`,
  `Papers.arxiv_2306_14825.collectiveVelocity`, `Papers.arxiv_2306_14825.couplingStrength`
- `Papers.arxiv_2306_14825.centeredOcc`,
  `Papers.arxiv_2306_14825.integral_centeredOcc_mul_zero_bernoulliHomMeasure`,
  `Papers.arxiv_2306_14825.dsfSum`, `Papers.arxiv_2306_14825.dsfSum_neg_of_vel_zero`
- `Papers.arxiv_2306_14825.discGradSym`, `Papers.arxiv_2306_14825.discGradFwd`,
  `Papers.arxiv_2306_14825.discGradBwd`, `Papers.arxiv_2306_14825.discLap`,
  `Papers.arxiv_2306_14825.lapEigenval`,
  `Papers.arxiv_2306_14825.tendsto_lapEigenval_div_sq`
- `Papers.arxiv_2306_14825.not_discSBEFlux_eq_bwd`,
  `Papers.arxiv_2306_14825.discSBEFlux_eq_fwd`,
  `Papers.arxiv_2306_14825.asepCenteredGen`,
  `Papers.arxiv_2306_14825.not_asepCenteredGenNL_eq_bwd`
- `Papers.arxiv_2306_14825.SatisfiesDMCT`, `Papers.arxiv_2306_14825.SatisfiesDMCTLFT`,
  `Papers.arxiv_2306_14825.satisfiesDMCTLFT_of_satisfiesDMCT`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{ccheckGdef}`: `compressibility`, `stationaryCurrent`, `collectiveVelocity`,
  `couplingStrength`
- `\label{Covktaudef}`, `\label{Covtau0}`: `centeredOcc`,
  `integral_centeredOcc_mul_zero_bernoulliHomMeasure`, `dsfSum`, `dsfSum_neg_of_vel_zero`,
  `dsfSum_init_eq`, `dsfSum_zero_eq`
- `\label{genASEPlin}`, `\label{dSBEnl}`:
  `discGradSym`, `discGradFwd`, `discGradBwd`, `discLap`, `discSBEFlux`, `asepCenteredGen`
- `\label{dMCT}`, `\label{memLFT}`: `lapEigenval`, `memoryIntegral`,
  `memoryLFT`, `SatisfiesDMCT`, `SatisfiesDMCTLFT`, `satisfiesDMCTLFT_of_satisfiesDMCT`

## Formalization Notes

- In `\label{dSBEnl}`, `F(k) = \phi(k)\phi(k+1) + \frac{1}{3}(\nabla^- \phi(k))^2` uses the
  backward difference `\nabla^- \phi(k) = \phi(k) - \phi(k-1)` instead of the forward difference
  `\nabla^+ \phi(k) = \phi(k+1) - \phi(k)` (`not_discSBEFlux_eq_bwd`, `discSBEFlux_eq_fwd`).
- In `\label{genASEPnl}` and `\label{gendSBEnl}`, the factor `1/2` is omitted between the
  symmetric gradient `\nabla` and the backward difference `\nabla^-`, and the ASEP jump-rate
  nonlinear coefficient is `B = -\check{G}/2` rather than `\check{G}`
  (`not_asepCenteredGenNL_eq_bwd`, `discGradBwd_discSBEFlux`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory ProbabilityTheory Complex Real Filter
open scoped Topology

/-! ### Compressibility, current, collective velocity, and coupling strength -/

section MacroscopicCoefficients

/-- Static compressibility $K(\rho) = \rho (1 - \rho)$ of the Bernoulli invariant measure. -/
def compressibility (ρ : ℝ) : ℝ := ρ * (1 - ρ)

/-- Definitional expansion of `compressibility`. -/
theorem compressibility_def (ρ : ℝ) : compressibility ρ = ρ * (1 - ρ) := by rfl

/-- Positivity of compressibility for densities $\rho \in (0, 1)$. -/
theorem compressibility_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < compressibility ρ := by
  rw [compressibility_def]
  exact mul_pos h0 (sub_pos.mpr h1)

/-- Stationary particle current $j(\rho) = B \rho (1 - \rho)$ for hopping bias $B$. -/
def stationaryCurrent (B ρ : ℝ) : ℝ := B * compressibility ρ

/-- Definitional expansion of `stationaryCurrent`. -/
theorem stationaryCurrent_def (B ρ : ℝ) : stationaryCurrent B ρ = B * (ρ * (1 - ρ)) := by rfl

/-- Collective velocity $c(\rho) = B (1 - 2\rho) = j'(\rho)$. -/
def collectiveVelocity (B ρ : ℝ) : ℝ := B * (1 - 2 * ρ)

/-- Definitional expansion of `collectiveVelocity`. -/
theorem collectiveVelocity_def (B ρ : ℝ) : collectiveVelocity B ρ = B * (1 - 2 * ρ) := by rfl

/-- Nonlinear coupling strength $\check{G}(\rho) = -2 B = j''(\rho)$. -/
def couplingStrength (B : ℝ) : ℝ := -2 * B

/-- Definitional expansion of `couplingStrength`. -/
theorem couplingStrength_def (B : ℝ) : couplingStrength B = -2 * B := by rfl

/-- The collective velocity is the derivative of the stationary current with respect to density. -/
theorem hasDerivAt_stationaryCurrent (B ρ : ℝ) :
    HasDerivAt (stationaryCurrent B) (collectiveVelocity B ρ) ρ := by
  have h : stationaryCurrent B = fun r ↦ B * r - B * r ^ 2 := by
    ext r; simp only [stationaryCurrent_def]; ring
  rw [h]
  have h1 : HasDerivAt (fun r : ℝ ↦ B * r) (B * 1) ρ := (hasDerivAt_id ρ).const_mul B
  have h2 : HasDerivAt (fun r : ℝ ↦ B * r ^ 2) (B * (2 * ρ ^ (2 - 1))) ρ :=
    (hasDerivAt_pow 2 ρ).const_mul B
  convert h1.sub h2 using 1
  simp only [collectiveVelocity_def]
  ring

/-- The coupling strength is the derivative of the collective velocity with respect to density. -/
theorem hasDerivAt_collectiveVelocity (B ρ : ℝ) :
    HasDerivAt (collectiveVelocity B) (couplingStrength B) ρ := by
  have h : collectiveVelocity B = fun r ↦ B - (2 * B) * r := by
    ext r; simp only [collectiveVelocity_def]; ring
  rw [h]
  have h1 : HasDerivAt (fun _ : ℝ ↦ B) 0 ρ := hasDerivAt_const ρ B
  have h2 : HasDerivAt (fun r : ℝ ↦ (2 * B) * r) ((2 * B) * 1) ρ :=
    (hasDerivAt_id ρ).const_mul (2 * B)
  convert h1.sub h2 using 1
  simp only [couplingStrength_def]
  ring

end MacroscopicCoefficients

/-! ### Bernoulli invariant measure, centered occupation covariance, and DSF -/

section BernoulliCovarianceAndDSF

/-- Centered occupation number $\bar{\eta}(k) = \eta(k) - \rho$ on `ℤ → Bool`. -/
def centeredOcc (ρ : ℝ) (η : ℤ → Bool) (k : ℤ) : ℝ := occInd (η k) - ρ

/-- Definitional expansion of `centeredOcc`. -/
theorem centeredOcc_def (ρ : ℝ) (η : ℤ → Bool) (k : ℤ) :
    centeredOcc ρ η k = occInd (η k) - ρ := by rfl

/-- Uniform absolute bound $|\bar{\eta}(k)| \le 1$ when $\rho \in [0, 1]$. -/
theorem abs_centeredOcc_le_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (η : ℤ → Bool) (k : ℤ) :
    |centeredOcc ρ η k| ≤ 1 := by
  rw [centeredOcc_def, abs_le]
  have hn0 : 0 ≤ occInd (η k) := occInd_nonneg (η k)
  have hn1 : occInd (η k) ≤ 1 := occInd_le_one (η k)
  constructor <;> linarith

/-- Expectation of `occInd (η k)` under the homogeneous Bernoulli measure on `ℤ → Bool`. -/
theorem integral_occInd_bernoulliHomMeasure (ρ : unitInterval) (k : ℤ) :
    ∫ η : ℤ → Bool, occInd (η k) ∂(bernoulliHomMeasure ℤ ρ) = (ρ : ℝ) := by
  let μ := bernoulliHomMeasure ℤ ρ
  have hmeas : Measurable (fun η : ℤ → Bool ↦ η k) := measurable_pi_apply k
  have hind : (fun η : ℤ → Bool ↦ occInd (η k)) =
      ({η : ℤ → Bool | η k = true}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext η; by_cases hk : η k = true <;> simp [occInd_def, hk]
  have hmset : MeasurableSet {η : ℤ → Bool | η k = true} :=
    hmeas (MeasurableSet.singleton true)
  rw [hind, integral_indicator hmset, setIntegral_const, smul_eq_mul, mul_one]
  simpa only [μ, bernoulliHomMeasure_def] using
    bernoulliProdMeasure_real_eval_true (fun _ : ℤ ↦ ρ) k

/-- Centered occupation numbers have mean zero under `bernoulliHomMeasure ℤ ρ`. -/
theorem integral_centeredOcc_bernoulliHomMeasure (ρ : unitInterval) (k : ℤ) :
    ∫ η : ℤ → Bool, centeredOcc (ρ : ℝ) η k ∂(bernoulliHomMeasure ℤ ρ) = 0 := by
  let μ := bernoulliHomMeasure ℤ ρ
  have hsupp : HasCylinderSupport {k} (fun η : ℤ → Bool ↦ occInd (η k)) := by
    intro η₁ η₂ h; simp [h k (Finset.mem_singleton_self k)]
  have hint : Integrable (fun η : ℤ → Bool ↦ occInd (η k)) μ := hsupp.integrable μ
  have hsub : (fun η : ℤ → Bool ↦ centeredOcc (ρ : ℝ) η k) =
      fun η ↦ occInd (η k) - (ρ : ℝ) := by
    ext η; rw [centeredOcc_def]
  rw [hsub, integral_sub hint (integrable_const _), integral_occInd_bernoulliHomMeasure,
    integral_const, smul_eq_mul]
  have hprob : μ.real Set.univ = 1 := by simp [Measure.real_def]
  rw [hprob, one_mul, sub_self]

/-- Second moment of a centered Bernoulli indicator equals compressibility $K(\rho)$. -/
theorem integral_centeredOcc_sq_bernoulliHomMeasure (ρ : unitInterval) (k : ℤ) :
    ∫ η : ℤ → Bool, centeredOcc (ρ : ℝ) η k * centeredOcc (ρ : ℝ) η k
      ∂(bernoulliHomMeasure ℤ ρ) = compressibility (ρ : ℝ) := by
  let μ := bernoulliHomMeasure ℤ ρ
  have hsupp : HasCylinderSupport {k} (fun η : ℤ → Bool ↦ occInd (η k)) := by
    intro η₁ η₂ h; simp [h k (Finset.mem_singleton_self k)]
  have hint : Integrable (fun η : ℤ → Bool ↦ occInd (η k)) μ := hsupp.integrable μ
  have hid : (fun η : ℤ → Bool ↦ centeredOcc (ρ : ℝ) η k * centeredOcc (ρ : ℝ) η k) =
      fun η ↦ (1 - 2 * (ρ : ℝ)) * occInd (η k) + (ρ : ℝ) ^ 2 := by
    ext η
    simp only [centeredOcc_def]
    have hsq : occInd (η k) * occInd (η k) = occInd (η k) := by
      simpa only [sq] using occInd_sq (η k)
    calc
      (occInd (η k) - (ρ : ℝ)) * (occInd (η k) - (ρ : ℝ))
          = occInd (η k) * occInd (η k) - 2 * (ρ : ℝ) * occInd (η k) + (ρ : ℝ) ^ 2 := by ring
      _ = (1 - 2 * (ρ : ℝ)) * occInd (η k) + (ρ : ℝ) ^ 2 := by rw [hsq]; ring
  rw [hid, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_occInd_bernoulliHomMeasure, integral_const, smul_eq_mul]
  have hprob : μ.real Set.univ = 1 := by simp [Measure.real_def]
  rw [hprob, one_mul, compressibility_def]
  ring

/-- Equal-time covariance of centered occupation numbers under `bernoulliHomMeasure ℤ ρ` equals
$K(\rho) \delta_{k, 0}$. -/
theorem integral_centeredOcc_mul_zero_bernoulliHomMeasure (ρ : unitInterval) (k : ℤ) :
    ∫ η : ℤ → Bool, centeredOcc (ρ : ℝ) η k * centeredOcc (ρ : ℝ) η 0
      ∂(bernoulliHomMeasure ℤ ρ) =
      if k = 0 then compressibility (ρ : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simpa only [↓reduceIte] using integral_centeredOcc_sq_bernoulliHomMeasure ρ 0
  · simp only [hk, ↓reduceIte]
    let μ := bernoulliHomMeasure ℤ ρ
    have hi : iIndepFun (fun i (η : ℤ → Bool) ↦ η i) μ := by
      simpa only [μ, bernoulliHomMeasure_def] using
        iIndepFun_eval_bernoulliProdMeasure (fun _ : ℤ ↦ ρ)
    have hindep_bool : IndepFun (fun η : ℤ → Bool ↦ η k) (fun η : ℤ → Bool ↦ η 0) μ :=
      hi.indepFun hk
    have hindep : IndepFun (fun η : ℤ → Bool ↦ centeredOcc (ρ : ℝ) η k)
        (fun η : ℤ → Bool ↦ centeredOcc (ρ : ℝ) η 0) μ :=
      hindep_bool.comp
        (Measurable.of_discrete (f := fun b : Bool ↦ occInd b - (ρ : ℝ)))
        (Measurable.of_discrete (f := fun b : Bool ↦ occInd b - (ρ : ℝ)))
    have hsupp_k : HasCylinderSupport {k} (fun η : ℤ → Bool ↦ centeredOcc (ρ : ℝ) η k) := by
      intro η₁ η₂ h; simp [centeredOcc_def, h k (Finset.mem_singleton_self k)]
    have hsupp_0 : HasCylinderSupport {0} (fun η : ℤ → Bool ↦ centeredOcc (ρ : ℝ) η 0) := by
      intro η₁ η₂ h; simp [centeredOcc_def, h 0 (Finset.mem_singleton_self 0)]
    have hint_k := hsupp_k.integrable μ
    have hint_0 := hsupp_0.integrable μ
    have hind_mul := hindep.integral_mul_eq_mul_integral hint_k.aestronglyMeasurable
      hint_0.aestronglyMeasurable
    rw [show μ = bernoulliHomMeasure ℤ ρ from rfl] at hind_mul
    change ∫ η : ℤ → Bool, centeredOcc (ρ : ℝ) η k * centeredOcc (ρ : ℝ) η 0
        ∂(bernoulliHomMeasure ℤ ρ) =
      (∫ η : ℤ → Bool, centeredOcc (ρ : ℝ) η k ∂(bernoulliHomMeasure ℤ ρ)) *
        (∫ η : ℤ → Bool, centeredOcc (ρ : ℝ) η 0 ∂(bernoulliHomMeasure ℤ ρ)) at hind_mul
    rw [integral_centeredOcc_bernoulliHomMeasure, integral_centeredOcc_bernoulliHomMeasure,
      zero_mul] at hind_mul
    exact hind_mul

/-- Galilei-shifted Fourier series defining the dynamical structure function $S(q, \tau)$ from
the stationary covariance $C : \mathbb{Z} \to \mathbb{R} \to \mathbb{C}$. -/
def dsfSum (c : ℝ) (C : ℤ → ℝ → ℂ) (q τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (c * Real.sin q * τ : ℝ)) *
    ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∑' k : ℤ, Complex.exp (-Complex.I * ((q * k : ℝ) : ℂ)) * C k τ

/-- Definitional expansion of `dsfSum`. -/
theorem dsfSum_def (c : ℝ) (C : ℤ → ℝ → ℂ) (q τ : ℝ) :
    dsfSum c C q τ =
      Complex.exp (Complex.I * (c * Real.sin q * τ : ℝ)) *
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∑' k : ℤ, Complex.exp (-Complex.I * ((q * k : ℝ) : ℂ)) * C k τ := by rfl

/-- Reflection symmetry $S(-q, \tau) = S(q, \tau)$ when $c = 0$ and $C(-k, \tau) = C(k, \tau)$. -/
theorem dsfSum_neg_of_vel_zero {C : ℤ → ℝ → ℂ} (hC : ∀ k τ, C (-k) τ = C k τ) (q τ : ℝ) :
    dsfSum 0 C (-q) τ = dsfSum 0 C q τ := by
  simp only [dsfSum_def, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  congr 1
  let e : ℤ ≃ ℤ := Equiv.neg ℤ
  rw [← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [e, Equiv.neg_apply, Int.cast_neg, hC k τ]
  congr 2
  push_cast
  ring

/-- Initial value $S(q, 0) = K / \sqrt{2\pi}$ when $C(k, 0) = K \delta_{k, 0}$. -/
theorem dsfSum_init_eq (c K q : ℝ) {C : ℤ → ℝ → ℂ}
    (hinit : ∀ k : ℤ, C k 0 = if k = 0 then (K : ℂ) else 0) :
    dsfSum c C q 0 = ((K / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
  simp only [dsfSum_def, mul_zero, ofReal_zero, Complex.exp_zero, one_mul, hinit]
  have htsum :
      (∑' k : ℤ, Complex.exp (-Complex.I * ((q * k : ℝ) : ℂ)) *
        (if k = 0 then (K : ℂ) else 0)) = (K : ℂ) := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro b hb; simp [hb]
  rw [htsum]
  push_cast
  ring

/-- Zero-momentum value $S(0, \tau) = K / \sqrt{2\pi}$ whenever $\sum_{k} C(k, \tau) = K$. -/
theorem dsfSum_zero_eq (c K τ : ℝ) {C : ℤ → ℝ → ℂ}
    (hsum : (∑' k : ℤ, C k τ) = (K : ℂ)) :
    dsfSum c C 0 τ = ((K / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
  simp only [dsfSum_def, Real.sin_zero, mul_zero, zero_mul, ofReal_zero, Complex.exp_zero,
    one_mul, hsum]
  push_cast
  ring

end BernoulliCovarianceAndDSF

/-! ### Discrete lattice operators, Fourier eigenvalue, and SBE/ASEP identities -/

section DiscreteOperatorsAndGenerator

/-- Symmetric discrete gradient $(\nabla f)(k) = (f(k+1) - f(k-1)) / 2$. -/
def discGradSym (f : ℤ → ℝ) (k : ℤ) : ℝ := (f (k + 1) - f (k - 1)) / 2

/-- Definitional expansion of `discGradSym`. -/
theorem discGradSym_def (f : ℤ → ℝ) (k : ℤ) :
    discGradSym f k = (f (k + 1) - f (k - 1)) / 2 := by rfl

/-- Forward discrete gradient $(\nabla^+ f)(k) = f(k+1) - f(k)$. -/
def discGradFwd (f : ℤ → ℝ) (k : ℤ) : ℝ := f (k + 1) - f k

/-- Definitional expansion of `discGradFwd`. -/
theorem discGradFwd_def (f : ℤ → ℝ) (k : ℤ) : discGradFwd f k = f (k + 1) - f k := by rfl

/-- Backward discrete gradient $(\nabla^- f)(k) = f(k) - f(k-1)$. -/
def discGradBwd (f : ℤ → ℝ) (k : ℤ) : ℝ := f k - f (k - 1)

/-- Definitional expansion of `discGradBwd`. -/
theorem discGradBwd_def (f : ℤ → ℝ) (k : ℤ) : discGradBwd f k = f k - f (k - 1) := by rfl

/-- Discrete Laplacian $(\Delta f)(k) = f(k+1) + f(k-1) - 2 f(k)$. -/
def discLap (f : ℤ → ℝ) (k : ℤ) : ℝ := f (k + 1) + f (k - 1) - 2 * f k

/-- Definitional expansion of `discLap`. -/
theorem discLap_def (f : ℤ → ℝ) (k : ℤ) :
    discLap f k = f (k + 1) + f (k - 1) - 2 * f k := by rfl

/-- Eigenvalue $\mathsf{e}(q) = 2(1 - \cos q)$ of $-\Delta$ in Fourier space. -/
def lapEigenval (q : ℝ) : ℝ := 2 * (1 - Real.cos q)

/-- Definitional expansion of `lapEigenval`. -/
theorem lapEigenval_def (q : ℝ) : lapEigenval q = 2 * (1 - Real.cos q) := by rfl

/-- Nonnegativity $\mathsf{e}(q) \ge 0$ of the discrete Laplacian eigenvalue. -/
theorem lapEigenval_nonneg (q : ℝ) : 0 ≤ lapEigenval q := by
  rw [lapEigenval_def]
  have hle : Real.cos q ≤ 1 := Real.cos_le_one q
  linarith

/-- Evenness $\mathsf{e}(-q) = \mathsf{e}(q)$ of the discrete Laplacian eigenvalue. -/
@[simp]
theorem lapEigenval_neg (q : ℝ) : lapEigenval (-q) = lapEigenval q := by
  simp only [lapEigenval_def, Real.cos_neg]

/-- Zero-momentum vanishing $\mathsf{e}(0) = 0$. -/
@[simp]
theorem lapEigenval_zero : lapEigenval 0 = 0 := by
  simp only [lapEigenval_def, Real.cos_zero, sub_self, mul_zero]

/-- Discrete Laplacian eigenvalue identity on the Fourier mode $k \mapsto e^{-i q k}$. -/
theorem fourier_discLap_eigenval (q : ℝ) (k : ℤ) :
    Complex.exp (-Complex.I * ((q * ((k + 1 : ℤ) : ℝ) : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((q * ((k - 1 : ℤ) : ℝ) : ℝ) : ℂ)) -
      2 * Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) =
      -(lapEigenval q : ℂ) * Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) := by
  have h1 : Complex.exp (-Complex.I * ((q * ((k + 1 : ℤ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (q : ℂ)) *
        Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * ((q * ((k - 1 : ℤ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (q : ℂ)) *
        Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2]
  have hcos : Complex.exp (-Complex.I * (q : ℂ)) + Complex.exp (Complex.I * (q : ℂ)) =
      2 * (Real.cos q : ℂ) := by
    have hp : Complex.exp (Complex.I * (q : ℂ)) =
        (Real.cos q : ℂ) + (Real.sin q : ℂ) * Complex.I := by
      rw [mul_comm]; simpa using Complex.exp_mul_I (q : ℂ)
    have hm : Complex.exp (-Complex.I * (q : ℂ)) =
        (Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I := by
      have hm1 : (-Complex.I * (q : ℂ)) = ((-q : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hm1]
      simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using Complex.exp_mul_I ((-q : ℝ) : ℂ)
    rw [hp, hm]
    ring
  rw [lapEigenval_def]
  calc
    Complex.exp (-Complex.I * (q : ℂ)) *
          Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (q : ℂ)) *
          Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) -
        2 * Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ))
        = (Complex.exp (-Complex.I * (q : ℂ)) + Complex.exp (Complex.I * (q : ℂ)) - 2) *
            Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) := by ring
    _ = (2 * (Real.cos q : ℂ) - 2) * Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) := by
          rw [hcos]
    _ = -((2 * (1 - Real.cos q) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((q * (k : ℝ) : ℝ) : ℂ)) := by
          push_cast; ring

/-- Small-momentum continuum limit $\lim_{\varepsilon \to 0^+} \frac{\mathsf{e}(\varepsilon |p|)}
{\varepsilon^2 |p|^2} = 1$ for $p \neq 0$. -/
theorem tendsto_lapEigenval_div_sq {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun ε : ℝ ↦ lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hpabs : 0 < |p| := abs_pos.mpr hp
  have hsin_div : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at hderiv
    refine hderiv.congr' (Eventually.of_forall fun u ↦ ?_)
    simp [div_eq_inv_mul]
  have hhalf : Tendsto (fun ε : ℝ ↦ ε * |p| / 2) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun ε : ℝ ↦ ε * |p| / 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_ne_zero (mul_ne_zero (ne_of_gt hε) (ne_of_gt hpabs)) two_ne_zero
  have hcomp := (hsin_div.comp hhalf).pow 2
  simp only [one_pow] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hp0 : |p| ≠ 0 := ne_of_gt hpabs
  have hcos : 1 - Real.cos (ε * |p|) = 2 * Real.sin (ε * |p| / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (ε * |p| / 2)
    have h2 := Real.sin_sq_add_cos_sq (ε * |p| / 2)
    rw [show 2 * (ε * |p| / 2) = ε * |p| by ring] at h1
    linarith
  simp only [Function.comp_apply, lapEigenval_def, hcos]
  field_simp [hε0, hp0]

/-- Auxiliary quadratic flux $F(k) = \frac{1}{3}(\phi(k)^2 + \phi(k)\phi(k+1) + \phi(k+1)^2)$ in
the discretized stochastic Burgers generator. -/
def discSBEFlux (φ : ℤ → ℝ) (k : ℤ) : ℝ :=
  (φ k ^ 2 + φ k * φ (k + 1) + φ (k + 1) ^ 2) / 3

/-- Definitional expansion of `discSBEFlux`. -/
theorem discSBEFlux_def (φ : ℤ → ℝ) (k : ℤ) :
    discSBEFlux φ k = (φ k ^ 2 + φ k * φ (k + 1) + φ (k + 1) ^ 2) / 3 := by rfl

/-- Counterexample showing that the literal backward-difference identity
$F(k) = \phi(k)\phi(k+1) + \frac{1}{3}(\nabla^- \phi(k))^2$ fails in general. -/
theorem not_discSBEFlux_eq_bwd :
    ¬ ∀ (φ : ℤ → ℝ) (k : ℤ),
      discSBEFlux φ k = φ k * φ (k + 1) + (discGradBwd φ k) ^ 2 / 3 := by
  intro h
  let φ : ℤ → ℝ := fun k ↦ if k = 1 then 1 else 0
  have h0 := h φ 0
  simp only [discSBEFlux_def, discGradBwd_def, φ] at h0
  norm_num at h0

/-- Repaired identity $F(k) = \phi(k)\phi(k+1) + \frac{1}{3}(\nabla^+ \phi(k))^2$ using the
forward discrete gradient $\nabla^+ \phi(k) = \phi(k+1) - \phi(k)$. -/
theorem discSBEFlux_eq_fwd (φ : ℤ → ℝ) (k : ℤ) :
    discSBEFlux φ k = φ k * φ (k + 1) + (discGradFwd φ k) ^ 2 / 3 := by
  simp only [discSBEFlux_def, discGradFwd_def]
  ring

/-- Exact backward-difference identity $\nabla^- F(k) = \frac{2}{3}(\phi(k-1) + \phi(k) +
\phi(k+1)) \nabla \phi(k)$, differing by a factor of $2$ from the source's `\label{gendSBEnl}`. -/
theorem discGradBwd_discSBEFlux (φ : ℤ → ℝ) (k : ℤ) :
    discGradBwd (discSBEFlux φ) k =
      2 * (((φ (k - 1) + φ k + φ (k + 1)) / 3) * discGradSym φ k) := by
  simp only [discGradBwd_def, discSBEFlux_def, discGradSym_def, sub_add_cancel]
  ring

/-- Action of the nearest-neighbor ASEP generator with hopping rates $p_+ = (1+B)/2$ (right) and
$p_- = (1-B)/2$ (left) on a centered occupation variable $\bar{\eta}(k) = \eta(k) - \rho$. -/
def asepCenteredGen (B : ℝ) (η : ℤ → Bool) (k : ℤ) : ℝ :=
  ((1 + B) / 2) * (occInd (η (k - 1)) * vacInd (η k) - occInd (η k) * vacInd (η (k + 1))) +
  ((1 - B) / 2) * (occInd (η (k + 1)) * vacInd (η k) - occInd (η k) * vacInd (η (k - 1)))

/-- Definitional expansion of `asepCenteredGen`. -/
theorem asepCenteredGen_def (B : ℝ) (η : ℤ → Bool) (k : ℤ) :
    asepCenteredGen B η k =
      ((1 + B) / 2) * (occInd (η (k - 1)) * vacInd (η k) - occInd (η k) * vacInd (η (k + 1))) +
      ((1 - B) / 2) * (occInd (η (k + 1)) * vacInd (η k) - occInd (η k) * vacInd (η (k - 1))) := by
  rfl

/-- Exact decomposition of the ASEP generator acting on $\bar{\eta}(k)$ into linear diffusive,
drift, and nonlinear quadratic parts (with $D = 1/2$, $c = B(1-2\rho)$, $\check{G} = -2B$). -/
theorem asepCenteredGen_eq (B ρ : ℝ) (η : ℤ → Bool) (k : ℤ) :
    asepCenteredGen B η k =
      (1 / 2 : ℝ) * discLap (centeredOcc ρ η) k -
        collectiveVelocity B ρ * discGradSym (centeredOcc ρ η) k -
        (couplingStrength B / 2) *
          discGradBwd (fun j ↦ centeredOcc ρ η j * centeredOcc ρ η (j + 1)) k := by
  simp only [asepCenteredGen_def, discLap_def, discGradSym_def, discGradBwd_def,
    centeredOcc_def, collectiveVelocity_def, couplingStrength_def,
    vacInd_eq_one_sub_occInd, sub_add_cancel]
  ring

/-- Counterexample showing that the literal identity
$\check{G} \bar{\eta}(k) \nabla \bar{\eta}(k) = \check{G} \nabla^- (\bar{\eta}(k)\bar{\eta}(k+1))$
in `\label{genASEPnl}` misses the factor of $2$ (the true identity is
$\nabla^-(\bar{\eta}(k)\bar{\eta}(k+1)) = 2 \bar{\eta}(k) \nabla \bar{\eta}(k)$). -/
theorem not_asepCenteredGenNL_eq_bwd :
    ¬ ∀ (B : ℝ) (f : ℤ → ℝ) (k : ℤ),
      couplingStrength B * f k * discGradSym f k =
        couplingStrength B * discGradBwd (fun j ↦ f j * f (j + 1)) k := by
  intro h
  have hval := h 1 (fun k ↦ if k = 0 ∨ k = 1 then 1 else 0) 0
  simp only [couplingStrength_def, discGradSym_def, discGradBwd_def] at hval
  norm_num at hval

/-- Exact quadratic difference identity $\nabla^-(f(k) f(k+1)) = 2 f(k) \nabla f(k)$. -/
theorem discGradBwd_mul_succ_eq (f : ℤ → ℝ) (k : ℤ) :
    discGradBwd (fun j ↦ f j * f (j + 1)) k = 2 * (f k * discGradSym f k) := by
  simp only [discGradBwd_def, discGradSym_def, sub_add_cancel]
  ring

end DiscreteOperatorsAndGenerator

/-! ### Discrete mode coupling equations in time and Fourier-Laplace space -/

section DiscreteMCTEquations

/-- Memory integrand in the real-time discrete mode coupling equation:
$M(q, \sigma) = \int_{-\pi}^\pi S(q', \sigma) S(q - q', \sigma)\,\mathrm{d}q'$. -/
def memoryIntegral (S : ℝ → ℝ → ℝ) (q σ : ℝ) : ℝ :=
  ∫ q' in (-Real.pi)..Real.pi, S q' σ * S (q - q') σ

/-- Definitional expansion of `memoryIntegral`. -/
theorem memoryIntegral_def (S : ℝ → ℝ → ℝ) (q σ : ℝ) :
    memoryIntegral S q σ = ∫ q' in (-Real.pi)..Real.pi, S q' σ * S (q - q') σ := by rfl

/-- Laplace-transformed memory integral
$\tilde{M}(q, s) = \int_0^\infty \mathrm{e}^{-s \tau} M(q, \tau)\,\mathrm{d}\tau$. -/
def memoryLFT (S : ℝ → ℝ → ℝ) (q s : ℝ) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun τ ↦ memoryIntegral S q τ) s

/-- Definitional expansion of `memoryLFT`. -/
theorem memoryLFT_def (S : ℝ → ℝ → ℝ) (q s : ℝ) :
    memoryLFT S q s = LaplaceTransform.realLaplaceTransform (fun τ ↦ memoryIntegral S q τ) s := by
  rfl

/-- Discrete mode coupling equation in the Fourier-time domain:
for fixed momentum $q$, $S(q, \cdot)$ is continuous on $[0, \infty)$ with initial value
$S(q, 0) = K / \sqrt{2\pi}$ and satisfies the integral Volterra formulation of
$\frac{\mathrm{d}}{\mathrm{d}\tau} S(q, \tau) = -D\mathsf{e}(q) S(q, \tau) - 2\check{G}^2
\mathsf{e}(q) \int_0^\tau S(q, \tau - \sigma) M(q, \sigma)\,\mathrm{d}\sigma$. -/
def SatisfiesDMCT (K D Gcheck : ℝ) (S : ℝ → ℝ → ℝ) (q : ℝ) : Prop :=
  ContinuousOn (S q) (Set.Ici 0) ∧
    S q 0 = K / Real.sqrt (2 * Real.pi) ∧
    ∀ τ ≥ (0 : ℝ),
      S q τ - S q 0 =
        ∫ σ in (0 : ℝ)..τ,
          (-D * lapEigenval q * S q σ -
            2 * Gcheck ^ 2 * lapEigenval q *
              ∫ r in (0 : ℝ)..σ, S q (σ - r) * memoryIntegral S q r)

/-- Definitional expansion of `SatisfiesDMCT`. -/
theorem satisfiesDMCT_def (K D Gcheck : ℝ) (S : ℝ → ℝ → ℝ) (q : ℝ) :
    SatisfiesDMCT K D Gcheck S q =
      (ContinuousOn (S q) (Set.Ici 0) ∧
        S q 0 = K / Real.sqrt (2 * Real.pi) ∧
        ∀ τ ≥ (0 : ℝ),
          S q τ - S q 0 =
            ∫ σ in (0 : ℝ)..τ,
              (-D * lapEigenval q * S q σ -
                2 * Gcheck ^ 2 * lapEigenval q *
                  ∫ r in (0 : ℝ)..σ, S q (σ - r) * memoryIntegral S q r)) := by rfl

/-- Fourier-Laplace form of the discrete mode coupling equation:
$\frac{K}{\sqrt{2\pi}} = [s + D \mathsf{e}(q) + 2\check{G}^2 \mathsf{e}(q) \tilde{M}(q, s)]
\tilde{S}(q, s)$, where $\tilde{S}(q, s)$ is `realLaplaceTransform (S q) s`. -/
def SatisfiesDMCTLFT (K D Gcheck : ℝ) (S : ℝ → ℝ → ℝ) (q s : ℝ) : Prop :=
  K / Real.sqrt (2 * Real.pi) =
    (s + D * lapEigenval q + 2 * Gcheck ^ 2 * lapEigenval q * memoryLFT S q s) *
      LaplaceTransform.realLaplaceTransform (S q) s

/-- Definitional expansion of `SatisfiesDMCTLFT`. -/
theorem satisfiesDMCTLFT_def (K D Gcheck : ℝ) (S : ℝ → ℝ → ℝ) (q s : ℝ) :
    SatisfiesDMCTLFT K D Gcheck S q s =
      (K / Real.sqrt (2 * Real.pi) =
        (s + D * lapEigenval q + 2 * Gcheck ^ 2 * lapEigenval q * memoryLFT S q s) *
          LaplaceTransform.realLaplaceTransform (S q) s) := by rfl

/-- Laplace-transform equivalence: under standard exponential integrability of $S(q, \cdot)$ and
the memory kernel $M(q, \cdot)$, a solution of the time-domain discrete mode coupling equation
(`SatisfiesDMCT`) solves the Fourier-Laplace equation (`SatisfiesDMCTLFT`). -/
theorem satisfiesDMCTLFT_of_satisfiesDMCT {K D Gcheck q s : ℝ} {S : ℝ → ℝ → ℝ}
    (hs : 0 < s)
    (hdmct : SatisfiesDMCT K D Gcheck S q)
    (hS_meas : AEStronglyMeasurable (S q) (volume.restrict (Set.Ioi 0)))
    (hM_meas : AEStronglyMeasurable (fun r ↦ memoryIntegral S q r)
      (volume.restrict (Set.Ioi 0)))
    (hS_int : IntegrableOn (fun τ ↦ Real.exp (-s * τ) * S q τ) (Set.Ioi 0))
    (hM_int : IntegrableOn (fun r ↦ Real.exp (-s * r) * memoryIntegral S q r) (Set.Ioi 0))
    (hConv_int : IntegrableOn
      (fun σ ↦ Real.exp (-s * σ) *
        ∫ r in (0 : ℝ)..σ, S q (σ - r) * memoryIntegral S q r) (Set.Ioi 0))
    (hRHS_int : ∀ τ ≥ (0 : ℝ), IntervalIntegrable
      (fun σ ↦ -D * lapEigenval q * S q σ -
        2 * Gcheck ^ 2 * lapEigenval q *
          ∫ r in (0 : ℝ)..σ, S q (σ - r) * memoryIntegral S q r) volume 0 τ) :
    SatisfiesDMCTLFT K D Gcheck S q s := by
  rw [satisfiesDMCTLFT_def]
  rw [satisfiesDMCT_def] at hdmct
  rcases hdmct with ⟨_, hinit, hvol⟩
  let conv : ℝ → ℝ := fun σ ↦ ∫ r in (0 : ℝ)..σ, S q (σ - r) * memoryIntegral S q r
  let g : ℝ → ℝ := fun σ ↦
    -D * lapEigenval q * S q σ - 2 * Gcheck ^ 2 * lapEigenval q * conv σ
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
    have hconv_meas : AEStronglyMeasurable conv (volume.restrict (Set.Ioi 0)) := by
      have hmeas_mul := hConv_int.aestronglyMeasurable
      have hexp_meas : Measurable (fun σ : ℝ ↦ Real.exp (s * σ)) := by fun_prop
      have hmul := hexp_meas.aestronglyMeasurable.mul hmeas_mul
      refine hmul.congr (ae_of_all _ fun σ ↦ ?_)
      simp only [Pi.mul_apply, ← mul_assoc, ← Real.exp_add]
      rw [show s * σ + -s * σ = 0 by ring, Real.exp_zero, one_mul]
    exact (hS_meas.const_mul (-D * lapEigenval q)).sub
      (hconv_meas.const_mul (2 * Gcheck ^ 2 * lapEigenval q))
  have hg_int : IntegrableOn (fun σ ↦ Real.exp (-s * σ) * g σ) (Set.Ioi 0) := by
    have h1 := hS_int.const_mul (-D * lapEigenval q)
    have h2 := hConv_int.const_mul (2 * Gcheck ^ 2 * lapEigenval q)
    refine IntegrableOn.congr_fun (h1.sub h2) (fun σ _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, g]
    ring
  have hS_eq : ∀ τ > (0 : ℝ), S q τ = S q 0 + ∫ σ in (0 : ℝ)..τ, g σ := fun τ hτ ↦ by
    have hv := hvol τ (le_of_lt hτ)
    linarith
  have hL_add := (LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (f := S q) (g := g) (c₀ := S q 0) hg_meas hRHS_int hg_int hs hS_eq).2
  have hS_int' : IntegrableOn (fun σ ↦ Real.exp (-s * σ) * ((-D * lapEigenval q) * S q σ))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hS_int.const_mul (-D * lapEigenval q))
      (fun σ _ ↦ by ring) measurableSet_Ioi
  have hConv_int' : IntegrableOn
      (fun σ ↦ Real.exp (-s * σ) * ((2 * Gcheck ^ 2 * lapEigenval q) * conv σ)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hConv_int.const_mul (2 * Gcheck ^ 2 * lapEigenval q))
      (fun σ _ ↦ by ring) measurableSet_Ioi
  have hL_g : LaplaceTransform.realLaplaceTransform g s =
      (-D * lapEigenval q) * LaplaceTransform.realLaplaceTransform (S q) s -
        (2 * Gcheck ^ 2 * lapEigenval q) * LaplaceTransform.realLaplaceTransform conv s := by
    have hlin : g = (fun σ ↦ (-D * lapEigenval q) * S q σ) -
        (fun σ ↦ (2 * Gcheck ^ 2 * lapEigenval q) * conv σ) := by
      ext σ; simp [g]
    rw [hlin, LaplaceTransform.realLaplaceTransform_sub hS_int' hConv_int',
      LaplaceTransform.realLaplaceTransform_const_mul,
      LaplaceTransform.realLaplaceTransform_const_mul]
  have hL_conv : LaplaceTransform.realLaplaceTransform conv s =
      LaplaceTransform.realLaplaceTransform (S q) s * memoryLFT S q s := by
    rw [memoryLFT_def]
    have hconv_eq : posConvolution (S q) (fun r ↦ memoryIntegral S q r)
        (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume.restrict (Set.Ioi 0)] conv := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ ↦ ?_)
      rw [Set.mem_Ioi] at hσ
      exact posConvolution_mul_eq_intervalIntegral_swap_of_nonneg
        (S q) (fun r ↦ memoryIntegral S q r) hσ.le
    have hpos := (LaplaceTransform.realLaplaceTransform_posConvolution
      hS_meas hM_meas hS_int hM_int).2
    rw [← LaplaceTransform.realLaplaceTransform_congr_ae hconv_eq]
    exact hpos
  rw [hL_g, hL_conv, hinit] at hL_add
  have hsne : s ≠ 0 := ne_of_gt hs
  have hcalc := congrArg (fun x ↦ s * x) hL_add
  rw [mul_div_cancel₀ _ hsne] at hcalc
  linarith

end DiscreteMCTEquations

end Papers.arxiv_2306_14825

end

end
