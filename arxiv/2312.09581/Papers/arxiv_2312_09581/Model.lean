module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh,
   Arnab Pal, "Directional synchrony among self-propelled particles under spatial influence",
   arXiv:2312.09581 (v1), https://arxiv.org/abs/2312.09581. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Dynamics.Flow.Kuramoto.Network

/-!
# Self-Propelled Particle (SPP) Model and Geometric Setup (`arXiv:2312.09581v1`)

This module formalizes Section II (Eqs. 1–2) and the geometric/mean-field foundations of
Section III (Eqs. 3–6, minimum-image torus distance on `EuclideanSpace ℝ (Fin 2)`, uniform white
noise mean and variance via `TauCeti.Probability.uniformMeasure`, Kuramoto network drift via
`Dynamics.kuramotoNetworkRHS`, and disk-vs-square area ratio) from Pal, Sar, Ghosh, and Pal,
*Directional synchrony among self-propelled particles under spatial influence*
(`arXiv:2312.09581v1`).
-/

namespace Papers.arxiv_2312_09581

open Real Complex MeasureTheory ProbabilityTheory intervalIntegral
open scoped BigOperators

public section

noncomputable section

/-- Spatial self-propulsion velocity vector
$\dot{\vec{R}}_i = v_0(\cos\theta_i, \sin\theta_i) \in \mathbb{R}^2$
from Eq. (1) of `arXiv:2312.09581v1`, valued in `EuclideanSpace ℝ (Fin 2)`. -/
def sppVelocity (v₀ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v₀ * Real.cos θ, v₀ * Real.sin θ]

@[simp]
theorem sppVelocity_zero (v₀ θ : ℝ) : sppVelocity v₀ θ 0 = v₀ * Real.cos θ := by
  unfold sppVelocity; rfl

@[simp]
theorem sppVelocity_one (v₀ θ : ℝ) : sppVelocity v₀ θ 1 = v₀ * Real.sin θ := by
  unfold sppVelocity; rfl

/-- Constant-speed Euclidean norm identity $\|\dot{\vec{R}}_i\|^2 = v_0^2$ for Eq. (1). -/
theorem norm_sq_sppVelocity (v₀ θ : ℝ) : ‖sppVelocity v₀ θ‖ ^ 2 = v₀ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, sppVelocity_zero, sppVelocity_one, Real.norm_eq_abs, sq_abs]
  calc
    (v₀ * Real.cos θ) ^ 2 + (v₀ * Real.sin θ) ^ 2
      = v₀ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = v₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- One-dimensional minimum-image distance $L \cdot \mathrm{torusDist}(x / L)$ on a periodic
interval $[0, L]$ (Section III.B, line 194), defined via `ProbabilityTheory.torusDist`. -/
def minImage1D (L x : ℝ) : ℝ :=
  L * ProbabilityTheory.torusDist (x / L)

theorem minImage1D_def (L x : ℝ) :
    minImage1D L x = L * ProbabilityTheory.torusDist (x / L) := by
  unfold minImage1D; rfl

/-- Nonnegativity of the 1D minimum-image distance for `0 ≤ L`. -/
theorem minImage1D_nonneg {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 0 ≤ minImage1D L x := by
  rw [minImage1D_def]
  exact mul_nonneg hL (ProbabilityTheory.torusDist_nonneg _)

/-- Upper bound `minImage1D L x ≤ L / 2` for `0 ≤ L`. -/
theorem minImage1D_le_half {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : minImage1D L x ≤ L / 2 := by
  rw [minImage1D_def]
  calc
    L * ProbabilityTheory.torusDist (x / L) ≤ L * (1 / 2) :=
      mul_le_mul_of_nonneg_left (ProbabilityTheory.torusDist_le_half _) hL
    _ = L / 2 := by ring

/-- Exact attainment of the half-box bound `minImage1D L (L / 2) = L / 2` for `L ≠ 0`. -/
theorem minImage1D_half {L : ℝ} (hL : L ≠ 0) : minImage1D L (L / 2) = L / 2 := by
  have hdiv : (L / 2) / L = 1 / 2 := by field_simp [hL]
  rw [minImage1D_def, hdiv, ProbabilityTheory.torusDist_eq_abs_of_abs_le_half (by norm_num)]
  norm_num
  ring

/-- Periodicity of `minImage1D L` under shifts by `L ≠ 0`. -/
theorem minImage1D_add_period {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    minImage1D L (x + L) = minImage1D L x := by
  have hdiv : (x + L) / L = x / L + (1 : ℤ) := by
    push_cast
    field_simp [hL]
  rw [minImage1D_def, minImage1D_def, hdiv, ProbabilityTheory.torusDist_add_int]

/-- Two-dimensional minimum-image Euclidean distance on the periodic square $[0, L]^2$
(Section III.B, line 194) on `EuclideanSpace ℝ (Fin 2)` via `ProbabilityTheory.torusNorm`. -/
def torusMinImageDist (L : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  L * ProbabilityTheory.torusNorm (fun k : Fin 2 ↦ (q k - p k) / L)

theorem torusMinImageDist_def (L : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    torusMinImageDist L p q =
      L * ProbabilityTheory.torusNorm (fun k : Fin 2 ↦ (q k - p k) / L) := by
  unfold torusMinImageDist; rfl

theorem torusMinImageDist_nonneg {L : ℝ} (hL : 0 ≤ L) (p q : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ torusMinImageDist L p q := by
  rw [torusMinImageDist_def]
  exact mul_nonneg hL (ProbabilityTheory.torusNorm_nonneg _)

/-- Coordinate decomposition of `torusMinImageDist` in terms of `minImage1D`. -/
theorem torusMinImageDist_eq_sqrt_minImage1D {L : ℝ} (hL : 0 ≤ L)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    torusMinImageDist L p q =
      Real.sqrt ((minImage1D L (q 0 - p 0)) ^ 2 + (minImage1D L (q 1 - p 1)) ^ 2) := by
  have h1 : 0 ≤ torusMinImageDist L p q := torusMinImageDist_nonneg hL p q
  have h2 : 0 ≤ Real.sqrt ((minImage1D L (q 0 - p 0)) ^ 2 + (minImage1D L (q 1 - p 1)) ^ 2) :=
    Real.sqrt_nonneg _
  rw [← sq_eq_sq₀ h1 h2, Real.sq_sqrt (by positivity), torusMinImageDist_def, mul_pow,
    ProbabilityTheory.torusNorm_sq, Fin.sum_univ_two, minImage1D_def, minImage1D_def]
  ring

/-- Half-diagonal bound $d_{ij} \le L / \sqrt{2}$ on $[0, L]^2$ under periodic boundary conditions
and minimum image convention (Section III.B, line 194). -/
theorem torusMinImageDist_le_diag_half {L : ℝ} (hL : 0 ≤ L)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    torusMinImageDist L p q ≤ L / Real.sqrt 2 := by
  rw [torusMinImageDist_def]
  have hnorm :=
    ProbabilityTheory.torusNorm_le_sqrt_card_div_two (fun k : Fin 2 ↦ (q k - p k) / L)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hnorm
  have hsqrt2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_div_iff (by norm_num) hpos.ne', one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  rw [hsqrt2] at hnorm
  calc
    L * ProbabilityTheory.torusNorm (fun k : Fin 2 ↦ (q k - p k) / L)
      ≤ L * (1 / Real.sqrt 2) := mul_le_mul_of_nonneg_left hnorm hL
    _ = L / Real.sqrt 2 := by ring

/-- Attainment of the maximum torus distance $L / \sqrt{2}$ between `(0, 0)` and `(L/2, L/2)`. -/
theorem torusMinImageDist_attained {L : ℝ} (hL : 0 < L) :
    torusMinImageDist L (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![L / 2, L / 2]) =
      L / Real.sqrt 2 := by
  rw [torusMinImageDist_eq_sqrt_minImage1D hL.le]
  have h0 : (WithLp.toLp 2 (![L / 2, L / 2] : Fin 2 → ℝ)) 0 -
      (WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ)) 0 = L / 2 := by
    simp
  have h1 : (WithLp.toLp 2 (![L / 2, L / 2] : Fin 2 → ℝ)) 1 -
      (WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ)) 1 = L / 2 := by
    simp
  rw [h0, h1, minImage1D_half hL.ne']
  have hsq : (L / Real.sqrt 2) ^ 2 = L ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : (L / 2) ^ 2 + (L / 2) ^ 2 = (L / Real.sqrt 2) ^ 2 := by
    rw [hsq]
    ring
  rw [hsum, Real.sqrt_sq (div_nonneg hL.le (Real.sqrt_nonneg _))]

/-- Regularized inter-particle distance $\max(d_{ij}, \Delta(\alpha))$ enforcing the short-range
cutoff $\Delta(\alpha)$ (Section III.B, line 194). -/
def regularizedDist (Δ d : ℝ) : ℝ := max d Δ

@[simp]
theorem regularizedDist_def (Δ d : ℝ) : regularizedDist Δ d = max d Δ := by
  unfold regularizedDist; rfl

theorem le_regularizedDist (Δ d : ℝ) : Δ ≤ regularizedDist Δ d := le_max_right d Δ

theorem regularizedDist_le_diag_half {L Δ d : ℝ} (hΔ : Δ ≤ L / Real.sqrt 2)
    (hd : d ≤ L / Real.sqrt 2) : regularizedDist Δ d ≤ L / Real.sqrt 2 :=
  max_le hd hΔ

/-- Pairwise spatial-dependent coupling coefficient $(K/N) \max(d_{ij}, \Delta)^\alpha$
for $j \ne i$ in Eq. (2) of `arXiv:2312.09581v1`. -/
def spatialCouplingMatrix {N : ℕ} (K α Δ L : ℝ) (R : Fin N → EuclideanSpace ℝ (Fin 2))
    (i j : Fin N) : ℝ :=
  if i ≠ j then
    (K / (N : ℝ)) * (regularizedDist Δ (torusMinImageDist L (R i) (R j))) ^ α
  else 0

theorem spatialCouplingMatrix_def {N : ℕ} (K α Δ L : ℝ)
    (R : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    spatialCouplingMatrix K α Δ L R i j =
      if i ≠ j then
        (K / (N : ℝ)) * (regularizedDist Δ (torusMinImageDist L (R i) (R j))) ^ α
      else 0 := by
  unfold spatialCouplingMatrix; rfl

theorem spatialCouplingMatrix_diag {N : ℕ} (K α Δ L : ℝ)
    (R : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    spatialCouplingMatrix K α Δ L R i i = 0 := by
  simp [spatialCouplingMatrix_def]

/-- Deterministic orientational drift
$\omega + \frac{K}{N}\sum_{j \ne i} d_{ij}^\alpha \sin(\theta_j - \theta_i)$
from Eq. (2) of `arXiv:2312.09581v1`. -/
def spatialKuramotoDrift {N : ℕ} (ω K α Δ L : ℝ) (R : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω + ∑ j : Fin N, spatialCouplingMatrix K α Δ L R i j * Real.sin (θ j - θ i)

theorem spatialKuramotoDrift_def {N : ℕ} (ω K α Δ L : ℝ)
    (R : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    spatialKuramotoDrift ω K α Δ L R θ i =
      ω + ∑ j : Fin N, spatialCouplingMatrix K α Δ L R i j * Real.sin (θ j - θ i) := by
  unfold spatialKuramotoDrift; rfl

/-- Identification of `spatialKuramotoDrift` with the canonical complete-graph Kuramoto network
vector field `Dynamics.kuramotoNetworkRHS (⊤ : SimpleGraph (Fin N))` from
`PaperLib.Dynamics.Kuramoto.Network`. -/
theorem spatialKuramotoDrift_eq_kuramotoNetworkRHS {N : ℕ} (ω K α Δ L : ℝ)
    (R : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    spatialKuramotoDrift ω K α Δ L R θ i =
      PaperLib.Dynamics.kuramotoNetworkRHS (⊤ : SimpleGraph (Fin N)) (fun _ ↦ ω)
        (spatialCouplingMatrix K α Δ L R) θ i := by
  classical
  rw [spatialKuramotoDrift_def, PaperLib.Dynamics.kuramotoNetworkRHS_def]
  simp only [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [spatialCouplingMatrix_diag]
  · have hadj : ((⊤ : SimpleGraph (Fin N)).adjMatrix ℝ) i j = 1 := by
      simp [SimpleGraph.adjMatrix_apply, hij]
    have hsin : Real.sin (θ i - θ j) = -Real.sin (θ j - θ i) := by
      rw [← Real.sin_neg]
      congr 1
      ring
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, hadj, mul_one, hsin]
    ring

/-- Case I ($\alpha = 0$): `spatialKuramotoDrift` with $\omega = 0$ reduces to the standard
all-to-all Kuramoto drift in Eq. (3). -/
theorem spatialKuramotoDrift_alpha_zero {N : ℕ} (K Δ L : ℝ)
    (R : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    spatialKuramotoDrift 0 K 0 Δ L R θ i =
      (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
  rw [spatialKuramotoDrift_def, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [spatialCouplingMatrix_diag]
  · simp [spatialCouplingMatrix_def, hij]

/-- Diffusion constant $D = \eta^2 / 24$ determined by uniform white noise on $[-\eta/2, \eta/2]$
via $2D = \eta^2 / 12$ (Section II, line 125). -/
def noiseDiffusionCoeff (η : ℝ) : ℝ := η ^ 2 / 24

theorem noiseDiffusionCoeff_def (η : ℝ) : noiseDiffusionCoeff η = η ^ 2 / 24 := by
  unfold noiseDiffusionCoeff; rfl

theorem two_mul_noiseDiffusionCoeff (η : ℝ) : 2 * noiseDiffusionCoeff η = η ^ 2 / 12 := by
  rw [noiseDiffusionCoeff_def]
  ring

theorem noiseDiffusionCoeff_pos {η : ℝ} (hη : η ≠ 0) : 0 < noiseDiffusionCoeff η := by
  rw [noiseDiffusionCoeff_def]
  positivity

/-- Vanishing mean $\langle \zeta_i(t) \rangle = 0$ for the uniform white noise distribution
`TauCeti.Probability.uniformMeasure (-(η / 2)) (η / 2)` (Section II, line 123). -/
theorem uniformNoise_mean_eq_zero {η : ℝ} (hη : 0 < η) :
    ∫ x, x ∂TauCeti.Probability.uniformMeasure (-(η / 2)) (η / 2) = 0 := by
  have hab : -(η / 2) < η / 2 := by linarith
  rw [TauCeti.Probability.integral_id_uniformMeasure hab]
  ring

/-- Identification of $2D = \eta^2 / 12$ with the variance of the canonical uniform probability
measure `TauCeti.Probability.uniformMeasure (-(η / 2)) (η / 2)` (Section II, lines 123–125). -/
theorem two_mul_noiseDiffusionCoeff_eq_variance {η : ℝ} (hη : 0 < η) :
    2 * noiseDiffusionCoeff η =
      ProbabilityTheory.variance id (TauCeti.Probability.uniformMeasure (-(η / 2)) (η / 2)) := by
  have hab : -(η / 2) < η / 2 := by linarith
  rw [TauCeti.Probability.variance_id_uniformMeasure hab, two_mul_noiseDiffusionCoeff]
  ring

/-- Second moment $\frac{1}{\eta}\int_{-\eta/2}^{\eta/2} x^2\,dx = \eta^2 / 12$ of a uniform
random variable on $[-\eta/2, \eta/2]$ (Section II, line 125). -/
theorem uniformNoise_second_moment {η : ℝ} (hη : η ≠ 0) :
    (1 / η) * (∫ x in (-(η / 2))..(η / 2), x ^ 2) = η ^ 2 / 12 := by
  rw [integral_pow]
  have h1 : ((η / 2) ^ (2 + 1) - (-(η / 2)) ^ (2 + 1)) / ((2 : ℕ) + 1) = η ^ 3 / 12 := by
    norm_num
    ring
  rw [h1]
  field_simp [hη]

/-- Bounds $0 \le r \le 1$ on the Kuramoto order parameter defined in Eq. (4). -/
theorem orderParam_mem_Icc (N : ℕ) (θ : Fin N → ℝ) :
    0 ≤ Dynamics.kuramotoOrderParam N θ ∧ Dynamics.kuramotoOrderParam N θ ≤ 1 :=
  ⟨Dynamics.kuramotoOrderParam_nonneg N θ, Dynamics.kuramotoOrderParam_le_one N θ⟩

/-- Mean-field trigonometric identity (Eq. 5): writing
$\frac{1}{N}\sum_{j=1}^N e^{i\theta_j} = r e^{i\psi}$, we have
$\frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i) = K r \sin(\psi - \theta_i)$. -/
theorem kuramoto_meanField_sin_identity {N : ℕ} (K r ψ : ℝ) (θ : Fin N → ℝ)
    (hmf : Dynamics.kuramotoMeanField N θ = (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))
    (i : Fin N) :
    (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) = K * r * Real.sin (ψ - θ i) := by
  have hrot := congrArg (fun z : ℂ ↦ (K : ℂ) * (z * Complex.exp (-Complex.I * (θ i : ℂ)))) hmf
  have hre := congrArg Complex.im hrot
  have hlhs :
      ((K : ℂ) * (Dynamics.kuramotoMeanField N θ * Complex.exp (-Complex.I * (θ i : ℂ)))).im =
        (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
    rw [Dynamics.kuramotoMeanField_def]
    have hsum :
        (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))) *
          Complex.exp (-Complex.I * (θ i : ℂ)) =
          ∑ j : Fin N, Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hmul :
        (K : ℂ) * ((((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))) *
          Complex.exp (-Complex.I * (θ i : ℂ))) =
        ((K / (N : ℝ) : ℝ) : ℂ) *
          ∑ j : Fin N, Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
      calc
        (K : ℂ) * ((((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))) *
            Complex.exp (-Complex.I * (θ i : ℂ)))
          = ((K : ℂ) * ((N : ℝ)⁻¹ : ℂ)) *
              ((∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))) *
                Complex.exp (-Complex.I * (θ i : ℂ))) := by ring
        _ = ((K / (N : ℝ) : ℝ) : ℂ) *
              ∑ j : Fin N, Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
            rw [hsum]
            push_cast
            ring
    rw [hmul, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hrhs :
      ((K : ℂ) * (((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) *
        Complex.exp (-Complex.I * (θ i : ℂ)))).im =
        K * r * Real.sin (ψ - θ i) := by
    have hexp :
        Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (θ i : ℂ)) =
          Complex.exp (Complex.I * ((ψ - θ i : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hmul :
        (K : ℂ) * (((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) *
          Complex.exp (-Complex.I * (θ i : ℂ))) =
        ((K * r : ℝ) : ℂ) * Complex.exp (Complex.I * ((ψ - θ i : ℝ) : ℂ)) := by
      calc
        (K : ℂ) * (((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) *
            Complex.exp (-Complex.I * (θ i : ℂ)))
          = ((K : ℂ) * (r : ℂ)) *
              (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (θ i : ℂ))) := by ring
        _ = ((K * r : ℝ) : ℂ) * Complex.exp (Complex.I * ((ψ - θ i : ℝ) : ℂ)) := by
            rw [hexp]
            push_cast
            rfl
    rw [hmul, Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  linarith

/-- Co-rotating frame simplification $\psi = 0$ in Eq. (6):
$K r \sin(0 - \theta_i) = -K r \sin\theta_i$. -/
theorem kuramoto_coRotating_drift (K r θi : ℝ) :
    K * r * Real.sin (0 - θi) = -(K * r * Real.sin θi) := by
  rw [zero_sub, Real.sin_neg]
  ring

/-- End-to-end reduction of `spatialKuramotoDrift` at $\alpha = 0$ (and $\omega = 0$, $\psi = 0$)
to the co-rotating mean-field Langevin drift $-K r \sin\theta_i$ of Eq. (6). -/
theorem spatialKuramotoDrift_alpha_zero_coRotating {N : ℕ} (K Δ L r : ℝ)
    (R : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ)
    (hmf : Dynamics.kuramotoMeanField N θ = (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ)))
    (i : Fin N) :
    spatialKuramotoDrift 0 K 0 Δ L R θ i = -(K * r * Real.sin (θ i)) := by
  rw [spatialKuramotoDrift_alpha_zero, kuramoto_meanField_sin_identity K r 0 θ hmf i,
    kuramoto_coRotating_drift]

/-- Ratio $\pi / (L^2 - \pi)$ of area within unit radius to area outside unit radius in a square
box of side $L$ (Section III.B, line 210). -/
def unitDiskOutsideAreaRatio (L : ℝ) : ℝ := Real.pi / (L ^ 2 - Real.pi)

theorem unitDiskOutsideAreaRatio_def (L : ℝ) :
    unitDiskOutsideAreaRatio L = Real.pi / (L ^ 2 - Real.pi) := by
  unfold unitDiskOutsideAreaRatio; rfl

/-- For box sizes $L > \sqrt{2\pi}$, more area lies outside the unit disk than inside:
$\pi / (L^2 - \pi) < 1$ (Section III.B, line 210). -/
theorem unitDiskOutsideAreaRatio_lt_one {L : ℝ} (hL : Real.sqrt (2 * Real.pi) < L) :
    unitDiskOutsideAreaRatio L < 1 := by
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hL_pos : 0 < L := lt_of_le_of_lt (Real.sqrt_nonneg _) hL
  have hsq : 2 * Real.pi < L ^ 2 := by
    calc
      2 * Real.pi = (Real.sqrt (2 * Real.pi)) ^ 2 := (Real.sq_sqrt h2pi).symm
      _ < L ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hden : 0 < L ^ 2 - Real.pi := by linarith [Real.pi_pos]
  rw [unitDiskOutsideAreaRatio_def, div_lt_one hden]
  linarith

end

end

end Papers.arxiv_2312_09581
