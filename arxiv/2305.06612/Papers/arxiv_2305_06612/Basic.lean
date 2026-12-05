module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.KineticFokkerPlanck.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Phase-Space Carriers, 3D Hermite Polynomials, and the Eight-Moment Shakhov Basis

This module develops the foundational Hilbert-space carriers, Gaussian velocity measures,
three-dimensional probabilists' Hermite polynomials, and the eight-dimensional orthonormal
Shakhov moment basis and projections under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.VelSpace`, `Papers.arxiv_2305_06612.TorusCoord`,
  `Papers.arxiv_2305_06612.TorusSpace`, `Papers.arxiv_2305_06612.WaveVec`,
  `Papers.arxiv_2305_06612.waveNumber`: spatial torus, velocity space, lattice wave vectors,
  and Euclidean wave numbers.
- `Papers.arxiv_2305_06612.gaussDensity1D`, `Papers.arxiv_2305_06612.gaussDensity3D`,
  `Papers.arxiv_2305_06612.velMeasure`, `Papers.arxiv_2305_06612.torusMeasure`,
  `Papers.arxiv_2305_06612.phaseMeasure`, `Papers.arxiv_2305_06612.VelHilbert`,
  `Papers.arxiv_2305_06612.PhaseHilbert`: normalized Gaussian velocity measure, probability
  Haar torus measure, product phase-space measure, and complex $L^2$ Hilbert spaces.
- `Papers.arxiv_2305_06612.hermite3DFun`,
  `Papers.arxiv_2305_06612.hermite3DFun_generating_function`,
  `Papers.arxiv_2305_06612.hermite3DFun_add_single`,
  `Papers.arxiv_2305_06612.integral_hermite3DFun_mul_velMeasure`,
  `eval_hermiteℝ_zero`, `eval_hermiteℝ_one`,
  `Papers.arxiv_2305_06612.eval_hermiteℝ_add_two`,
  `Papers.arxiv_2305_06612.eval_hermiteℝ_succ_eq_sub_derivative`: three-dimensional Hermite
  generating series, three-term and differential recurrences, and Gaussian orthogonality.
- `Papers.arxiv_2305_06612.shakhovBasisFun`, `Papers.arxiv_2305_06612.shakhovBasis`,
  `Papers.arxiv_2305_06612.orthonormal_shakhovBasis`,
  `Papers.arxiv_2305_06612.shakhovCoeff`, `Papers.arxiv_2305_06612.projP5`,
  `Papers.arxiv_2305_06612.projP8`, `Papers.arxiv_2305_06612.diagDr`,
  `Papers.arxiv_2305_06612.shakhovB`: the eight-vector orthonormal Shakhov basis, orthogonal
  projections $\mathbb{P}_5$ and $\mathbb{P}_8$, and compact finite-rank operator
  $\mathbb{B}_{8,r} = \mathbb{P}_5 + r \mathbb{P}_8$.

## Source correspondence

Formalizes Section 2 and the basis and projection framework of
Subsection 4.1 of Florian Kogelbauer and Ilya Karlin, *Spectral Analysis and Hydrodynamic
Manifolds for the Linearized Shakhov Model*, `arXiv:2305.06612v1`.

## Formalization Notes

1. In `arXiv:2305.06612v1` Section 2 (line 200), the three-dimensional Hermite orthogonality
   normalization is printed as $\frac{1}{\mathbf{m}!}\delta_{\mathbf{m},\mathbf{n}}$; for the
   polynomials defined by $e^{\mathbf{a}\cdot\mathbf{v}-|\mathbf{a}|^2/2} =
   \sum_{\mathbf{n}} \frac{\mathbf{a}^{\mathbf{n}}}{\mathbf{n}!} H_{\mathbf{n}}(\mathbf{v})$,
   the squared norm is $\mathbf{m}! \delta_{\mathbf{m},\mathbf{n}}$
   (`integral_hermite3DFun_mul_velMeasure`, witnessed at $\mathbf{m}=(2,0,0)$ by
   `hermite3D_orthogonality_paper_typo_counterexample`).
2. In `arXiv:2305.06612v1` Section 2 (`\label{recHermite2}`, line 208), the differential
   recurrence is printed with reversed sign as $H_{n+1}(v) = H_n'(v) - v H_n(v)$; the exact
   identity is $H_{n+1}(v) = v H_n(v) - H_n'(v)$ (`eval_hermiteℝ_succ_eq_sub_derivative`,
   witnessed at $n=0, v=1$ by `hermite1D_diff_recurrence_paper_typo_counterexample`).
3. In `arXiv:2305.06612v1` Subsection 4.1 (`\label{basis}`, line 331), $e_2(\mathbf{v})$ is
   printed as $v_1$ instead of the second velocity coordinate $v_2$; `shakhovBasisFun` uses the
   second coordinate `v 1` (`shakhovBasis_e2_paper_typo_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter InnerProductSpace MeasureTheory Polynomial ProbabilityTheory
  Real WithLp
open scoped ENNReal InnerProductSpace Nat NNReal Topology

/-! ### 1. Canonical Phase-Space and Velocity Carriers -/

/-- Three-dimensional Euclidean velocity space $\mathbb{R}^3$. -/
abbrev VelSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- Scoped positivity witness $0 < 2\pi$ for the period of `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- One-dimensional periodic spatial coordinate $\mathbb{R} / (2\pi\mathbb{Z})$. -/
abbrev TorusCoord : Type := AddCircle (2 * Real.pi)

/-- Three-dimensional spatial torus $\mathbb{T}^3 = (\mathbb{R} / 2\pi\mathbb{Z})^3$. -/
abbrev TorusSpace : Type := Fin 3 → TorusCoord

/-- Integer lattice wave vector $\mathbf{k} \in \mathbb{Z}^3$. -/
abbrev WaveVec : Type := Fin 3 → ℤ

/-- Euclidean wave number $|\mathbf{k}| = \sqrt{k_1^2 + k_2^2 + k_3^2}$ for
$\mathbf{k} \in \mathbb{Z}^3$. -/
def waveNumber (k : WaveVec) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (k i : ℝ) ^ 2)

/-- Defining formula for `waveNumber`. -/
theorem waveNumber_def (k : WaveVec) :
    waveNumber k = Real.sqrt (∑ i : Fin 3, (k i : ℝ) ^ 2) := by
  unfold waveNumber; rfl

@[simp]
theorem waveNumber_zero : waveNumber 0 = 0 := by
  simp [waveNumber]

/-- Every wave number is nonnegative. -/
theorem waveNumber_nonneg (k : WaveVec) : 0 ≤ waveNumber k :=
  Real.sqrt_nonneg _

/-- Square of `waveNumber` as the sum of squared integer coordinates. -/
theorem waveNumber_sq (k : WaveVec) :
    waveNumber k ^ 2 = ∑ i : Fin 3, (k i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (k i : ℝ))

/-- Embedding a lattice wave vector $\mathbf{k} \in \mathbb{Z}^3$ into `VelSpace`. -/
def waveVecToVel (k : WaveVec) : VelSpace :=
  toLp 2 (fun i : Fin 3 ↦ (k i : ℝ))

@[simp]
theorem waveVecToVel_apply (k : WaveVec) (i : Fin 3) :
    waveVecToVel k i = (k i : ℝ) := by
  unfold waveVecToVel; rfl

/-- The wave number coincides with the Euclidean norm of `waveVecToVel k`. -/
theorem waveNumber_eq_norm (k : WaveVec) :
    waveNumber k = ‖waveVecToVel k‖ := by
  rw [waveNumber_def, EuclideanSpace.norm_eq]
  simp [waveVecToVel]

@[simp]
theorem waveNumber_eq_zero_iff (k : WaveVec) : waveNumber k = 0 ↔ k = 0 := by
  rw [waveNumber_eq_norm, norm_eq_zero]
  constructor
  · intro h
    ext i
    have hi : waveVecToVel k i = 0 := by rw [h]; rfl
    rw [waveVecToVel_apply] at hi
    exact Int.cast_eq_zero.mp hi
  · rintro rfl
    ext i
    simp

/-- Strict positivity characterization of `waveNumber`:
$0 < |\mathbf{k}| \iff \mathbf{k} \neq 0$. -/
theorem waveNumber_pos_iff (k : WaveVec) : 0 < waveNumber k ↔ k ≠ 0 := by
  constructor
  · rintro h rfl
    simp at h
  · intro hk
    exact lt_of_le_of_ne (waveNumber_nonneg k)
      (Ne.symm ((waveNumber_eq_zero_iff k).not.mpr hk))

/-! ### 2. Normalized Gaussian Densities, Probability Measures, and Hilbert Spaces -/

/-- Standard one-dimensional Gaussian density $(2\pi)^{-1/2} e^{-v^2/2}$. -/
def gaussDensity1D (v : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 2)

/-- Defining formula for `gaussDensity1D`. -/
theorem gaussDensity1D_def (v : ℝ) :
    gaussDensity1D v = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 2) := by
  unfold gaussDensity1D; rfl

/-- `gaussDensity1D` is strictly positive everywhere on $\mathbb{R}$. -/
theorem gaussDensity1D_pos (v : ℝ) : 0 < gaussDensity1D v :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- `gaussDensity1D` is nonnegative everywhere on $\mathbb{R}$. -/
theorem gaussDensity1D_nonneg (v : ℝ) : 0 ≤ gaussDensity1D v :=
  (gaussDensity1D_pos v).le

@[simp]
theorem gaussDensity1D_neg (v : ℝ) : gaussDensity1D (-v) = gaussDensity1D v := by
  simp [gaussDensity1D]

/-- Identification of `gaussDensity1D` with Mathlib's `ProbabilityTheory.gaussianPDFReal 0 1`. -/
theorem gaussDensity1D_eq_gaussianPDFReal (v : ℝ) :
    gaussDensity1D v = gaussianPDFReal 0 1 v := by
  rw [gaussDensity1D_def, TauCeti.Probability.gaussianPDFReal_zero_one, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 2
  ring

/-- `gaussDensity1D` is continuous on $\mathbb{R}$. -/
theorem continuous_gaussDensity1D : Continuous gaussDensity1D := by
  unfold gaussDensity1D
  fun_prop

/-- The one-dimensional standard Gaussian density integrates to $1$ on $\mathbb{R}$. -/
theorem integral_gaussDensity1D : (∫ v : ℝ, gaussDensity1D v) = 1 := by
  simp_rw [gaussDensity1D_eq_gaussianPDFReal]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Standard three-dimensional Maxwellian Gaussian density
$(2\pi)^{-3/2} e^{-\|\mathbf{v}\|^2/2}$. -/
def gaussDensity3D (v : VelSpace) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2)

/-- Defining formula for `gaussDensity3D`. -/
theorem gaussDensity3D_def (v : VelSpace) :
    gaussDensity3D v = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
  unfold gaussDensity3D; rfl

/-- `gaussDensity3D` is strictly positive everywhere on `VelSpace`. -/
theorem gaussDensity3D_pos (v : VelSpace) : 0 < gaussDensity3D v :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- `gaussDensity3D` is nonnegative everywhere on `VelSpace`. -/
theorem gaussDensity3D_nonneg (v : VelSpace) : 0 ≤ gaussDensity3D v :=
  (gaussDensity3D_pos v).le

@[simp]
theorem gaussDensity3D_neg (v : VelSpace) : gaussDensity3D (-v) = gaussDensity3D v := by
  simp [gaussDensity3D]

/-- `gaussDensity3D` is continuous on `VelSpace`. -/
theorem continuous_gaussDensity3D : Continuous gaussDensity3D := by
  unfold gaussDensity3D
  fun_prop

/-- Bridge from `gaussDensity3D` on `VelSpace` to `TauCeti.PDE.maxwellian 3` on `Fin 3 → ℝ`. -/
theorem gaussDensity3D_eq_maxwellian (v : VelSpace) :
    gaussDensity3D v = TauCeti.PDE.maxwellian 3 v.ofLp := by
  rw [gaussDensity3D_def, TauCeti.PDE.maxwellian_def, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Tensor-product factorization of `gaussDensity3D` into three one-dimensional Gaussian
factors. -/
theorem gaussDensity3D_eq_prod (v : VelSpace) :
    gaussDensity3D v = ∏ i : Fin 3, gaussDensity1D (v i) := by
  rw [gaussDensity3D_eq_maxwellian, TauCeti.PDE.maxwellian_eq_prod]
  simp only [gaussDensity1D_def]

/-- Transport of Lebesgue integration on `VelSpace` to product Lebesgue integration on
`Fin 3 → ℝ`. -/
theorem integral_velSpace_eq_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : VelSpace → E) :
    (∫ v : VelSpace, g v) = ∫ x : Fin 3 → ℝ, g (toLp 2 x) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  exact (hmp.integral_comp' g).symm

/-- Product integral factorization on `VelSpace` for coordinatewise real functions. -/
theorem integral_velSpace_prod (f : Fin 3 → ℝ → ℝ) :
    (∫ v : VelSpace, ∏ i : Fin 3, f i (v i)) = ∏ i : Fin 3, ∫ x : ℝ, f i x := by
  rw [integral_velSpace_eq_pi]
  exact integral_fintype_prod_eq_prod f

/-- Integrability transfer between `VelSpace` and `Fin 3 → ℝ`. -/
theorem integrable_velSpace_iff_pi {E : Type*} [NormedAddCommGroup E] (g : VelSpace → E) :
    Integrable g (volume : Measure VelSpace) ↔
      Integrable (fun x : Fin 3 → ℝ ↦ g (toLp 2 x)) (volume : Measure (Fin 3 → ℝ)) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).symm

/-- The three-dimensional standard Gaussian density integrates to $1$ over `VelSpace`. -/
theorem integral_gaussDensity3D : (∫ v : VelSpace, gaussDensity3D v) = 1 := by
  simp_rw [gaussDensity3D_eq_prod]
  rw [integral_velSpace_prod (fun _ x ↦ gaussDensity1D x)]
  simp [integral_gaussDensity1D]

/-- `gaussDensity3D` is integrable with respect to Lebesgue volume on `VelSpace`. -/
theorem integrable_gaussDensity3D : Integrable gaussDensity3D (volume : Measure VelSpace) := by
  refine (integrable_of_integral_eq_one integral_gaussDensity3D).mono'
    continuous_gaussDensity3D.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (gaussDensity3D_nonneg v)]

/-- Normalized Gaussian probability measure $(2\pi)^{-3/2} e^{-\|\mathbf{v}\|^2/2}\,d\mathbf{v}$
on `VelSpace`. -/
def velMeasure : Measure VelSpace :=
  Measure.withDensity volume (fun v ↦ ENNReal.ofReal (gaussDensity3D v))

/-- Defining formula for `velMeasure`. -/
theorem velMeasure_def :
    velMeasure = Measure.withDensity volume (fun v ↦ ENNReal.ofReal (gaussDensity3D v)) := by
  unfold velMeasure; rfl

/-- `velMeasure` is a probability measure on `VelSpace`. -/
instance instIsProbabilityMeasureVelMeasure : IsProbabilityMeasure velMeasure where
  measure_univ := by
    rw [velMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_gaussDensity3D
        (Eventually.of_forall gaussDensity3D_nonneg),
      integral_gaussDensity3D, ENNReal.ofReal_one]

/-- Integrability against `velMeasure` reduces to Lebesgue integrability against
`gaussDensity3D`. -/
theorem integrable_velMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : VelSpace → E) :
    Integrable f velMeasure ↔ Integrable (fun v ↦ gaussDensity3D v • f v) volume := by
  rw [velMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    continuous_gaussDensity3D.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussDensity3D_nonneg v)]

/-- Bochner integral against `velMeasure` as a `gaussDensity3D`-weighted volume integral. -/
theorem integral_velMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : VelSpace → E) :
    (∫ v : VelSpace, f v ∂velMeasure) = ∫ v : VelSpace, gaussDensity3D v • f v := by
  rw [velMeasure_def, integral_withDensity_eq_integral_toReal_smul
    continuous_gaussDensity3D.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussDensity3D_nonneg v)]

/-- Real integral against `velMeasure` expressed with `gaussDensity3D` multiplication. -/
theorem integral_velMeasure_real (f : VelSpace → ℝ) :
    (∫ v : VelSpace, f v ∂velMeasure) = ∫ v : VelSpace, gaussDensity3D v * f v := by
  simpa [smul_eq_mul] using integral_velMeasure_eq f

/-- Complex integral against `velMeasure` expressed with `(gaussDensity3D v : ℂ)`
multiplication. -/
theorem integral_velMeasure_complex (f : VelSpace → ℂ) :
    (∫ v : VelSpace, f v ∂velMeasure) = ∫ v : VelSpace, (gaussDensity3D v : ℂ) * f v := by
  rw [integral_velMeasure_eq]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ Complex.real_smul)

/-- Coordinatewise product integrals against `velMeasure` factor into one-dimensional Gaussian
integrals. -/
theorem integral_velMeasure_prod (f : Fin 3 → ℝ → ℝ) :
    (∫ v : VelSpace, (∏ i : Fin 3, f i (v i)) ∂velMeasure) =
      ∏ i : Fin 3, ∫ x : ℝ, gaussDensity1D x * f i x := by
  rw [integral_velMeasure_real]
  simp_rw [gaussDensity3D_eq_prod, ← Finset.prod_mul_distrib]
  exact integral_velSpace_prod (fun i x ↦ gaussDensity1D x * f i x)

/-- Normalized probability Haar measure $(2\pi)^{-3}\,d\mathbf{x}$ on the torus $\mathbb{T}^3$. -/
def torusMeasure : Measure TorusSpace :=
  Measure.pi (fun _ : Fin 3 ↦ (@AddCircle.haarAddCircle (2 * Real.pi) instFactTwoPiPos))

/-- Defining formula for `torusMeasure`. -/
theorem torusMeasure_def :
    torusMeasure =
      Measure.pi (fun _ : Fin 3 ↦ (@AddCircle.haarAddCircle (2 * Real.pi) instFactTwoPiPos)) := by
  unfold torusMeasure; rfl

/-- `torusMeasure` is a probability measure on `TorusSpace`. -/
instance instIsProbabilityMeasureTorusMeasure : IsProbabilityMeasure torusMeasure := by
  unfold torusMeasure
  infer_instance

/-- Joint phase-space probability measure on $\mathbb{T}^3 \times \mathbb{R}^3$. -/
def phaseMeasure : Measure (TorusSpace × VelSpace) :=
  torusMeasure.prod velMeasure

/-- Defining formula for `phaseMeasure`. -/
theorem phaseMeasure_def : phaseMeasure = torusMeasure.prod velMeasure := by
  unfold phaseMeasure; rfl

/-- `phaseMeasure` is a probability measure on `TorusSpace × VelSpace`. -/
instance instIsProbabilityMeasurePhaseMeasure : IsProbabilityMeasure phaseMeasure := by
  unfold phaseMeasure
  infer_instance

/-- Velocity Hilbert space $L^2(\mathbb{R}^3, \mathrm{velMeasure}; \mathbb{C})$. -/
abbrev VelHilbert : Type := Lp ℂ 2 velMeasure

/-- Full phase-space Hilbert space
$L^2(\mathbb{T}^3 \times \mathbb{R}^3, \mathrm{phaseMeasure}; \mathbb{C})$. -/
abbrev PhaseHilbert : Type := Lp ℂ 2 phaseMeasure

/-! ### 3. One-Dimensional and Three-Dimensional Gaussian Moments -/

/-- Every real polynomial times `gaussDensity1D` is Lebesgue-integrable on $\mathbb{R}$. -/
theorem integrable_gaussDensity1D_mul_eval (p : ℝ[X]) :
    Integrable (fun v : ℝ ↦ gaussDensity1D v * p.eval v) := by
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 p (w := 1) one_ne_zero
  refine (h.const_mul ((2 * Real.pi) ^ (-(1 / 2 : ℝ)))).congr
    (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [gaussDensity1D_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  ring

/-- Every monomial $v^k$ is integrable against `gaussDensity1D` on $\mathbb{R}$. -/
theorem integrable_gaussDensity1D_mul_pow (k : ℕ) :
    Integrable (fun v : ℝ ↦ gaussDensity1D v * v ^ k) := by
  simpa using integrable_gaussDensity1D_mul_eval (X ^ k)

/-- Odd moments of `gaussDensity1D` vanish by reflection symmetry $v \mapsto -v$. -/
theorem integral_gaussDensity1D_mul_pow_odd {k : ℕ} (hk : Odd k) :
    (∫ v : ℝ, gaussDensity1D v * v ^ k) = 0 := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ ↦ gaussDensity1D v * v ^ k)
  simp only [gaussDensity1D_neg, hk.neg_pow, mul_neg, integral_neg] at hneg
  linarith

@[simp]
theorem integral_gaussDensity1D_mul_self : (∫ v : ℝ, gaussDensity1D v * v) = 0 := by
  simpa using integral_gaussDensity1D_mul_pow_odd odd_one

@[simp]
theorem integral_gaussDensity1D_mul_sq : (∫ v : ℝ, gaussDensity1D v * v ^ 2) = 1 := by
  have h := TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal 1 1
  simp only [hermite_one, aeval_X, ↓reduceIte, Nat.factorial_one, Nat.cast_one] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [gaussDensity1D_eq_gaussianPDFReal]
  ring

@[simp]
theorem integral_gaussDensity1D_mul_pow_three : (∫ v : ℝ, gaussDensity1D v * v ^ 3) = 0 :=
  integral_gaussDensity1D_mul_pow_odd ⟨1, by ring⟩

@[simp]
theorem integral_gaussDensity1D_mul_pow_four : (∫ v : ℝ, gaussDensity1D v * v ^ 4) = 3 := by
  have h2 : ∀ v : ℝ, aeval v (hermite 2) = v ^ 2 - 1 := fun v ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hermite_succ, hermite_one, derivative_X]
    simp [sq]
  have horth := TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal 2 2
  simp only [h2, ↓reduceIte, Nat.factorial_two, Nat.cast_ofNat] at horth
  have hsub : (∫ v : ℝ, (v ^ 2 - 1) * (v ^ 2 - 1) * gaussianPDFReal 0 1 v) =
      (∫ v : ℝ, gaussDensity1D v * v ^ 4) - 2 * (∫ v : ℝ, gaussDensity1D v * v ^ 2) +
        ∫ v : ℝ, gaussDensity1D v := by
    have h1 := integral_add
      (f := fun v : ℝ ↦ gaussDensity1D v * v ^ 4 - 2 * (gaussDensity1D v * v ^ 2))
      (g := gaussDensity1D)
      ((integrable_gaussDensity1D_mul_pow 4).sub
        ((integrable_gaussDensity1D_mul_pow 2).const_mul 2))
      (by simpa [mul_one] using integrable_gaussDensity1D_mul_pow 0)
    have h2' := integral_sub (integrable_gaussDensity1D_mul_pow 4)
      ((integrable_gaussDensity1D_mul_pow 2).const_mul 2)
    have heq : (∫ v : ℝ, (v ^ 2 - 1) * (v ^ 2 - 1) * gaussianPDFReal 0 1 v) =
        ∫ a : ℝ, (gaussDensity1D a * a ^ 4 - 2 * (gaussDensity1D a * a ^ 2)) +
          gaussDensity1D a :=
      integral_congr_ae (Eventually.of_forall fun v ↦ by
        dsimp only; rw [gaussDensity1D_eq_gaussianPDFReal]; ring)
    rw [heq, h1, h2', integral_const_mul]
  rw [hsub, integral_gaussDensity1D_mul_sq, integral_gaussDensity1D] at horth
  linarith

@[simp]
theorem integral_gaussDensity1D_mul_pow_five : (∫ v : ℝ, gaussDensity1D v * v ^ 5) = 0 :=
  integral_gaussDensity1D_mul_pow_odd ⟨2, by ring⟩

@[simp]
theorem integral_gaussDensity1D_mul_pow_six : (∫ v : ℝ, gaussDensity1D v * v ^ 6) = 15 := by
  have h2 : hermite 2 = X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hermite_succ, hermite_one, derivative_X]; ring
  have h3 : ∀ v : ℝ, aeval v (hermite 3) = v ^ 3 - 3 * v := fun v ↦ by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Polynomial.hermite_add_two, h2, hermite_one]
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_one, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
    ring
  have horth := TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal 3 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  simp only [h3, ↓reduceIte, hfac] at horth
  have hsub : (∫ v : ℝ, (v ^ 3 - 3 * v) * (v ^ 3 - 3 * v) * gaussianPDFReal 0 1 v) =
      (∫ v : ℝ, gaussDensity1D v * v ^ 6) - 6 * (∫ v : ℝ, gaussDensity1D v * v ^ 4) +
        9 * (∫ v : ℝ, gaussDensity1D v * v ^ 2) := by
    have h1 := integral_add
      (f := fun v : ℝ ↦ gaussDensity1D v * v ^ 6 - 6 * (gaussDensity1D v * v ^ 4))
      (g := fun v : ℝ ↦ 9 * (gaussDensity1D v * v ^ 2))
      ((integrable_gaussDensity1D_mul_pow 6).sub
        ((integrable_gaussDensity1D_mul_pow 4).const_mul 6))
      ((integrable_gaussDensity1D_mul_pow 2).const_mul 9)
    have h2' := integral_sub (integrable_gaussDensity1D_mul_pow 6)
      ((integrable_gaussDensity1D_mul_pow 4).const_mul 6)
    have heq : (∫ v : ℝ, (v ^ 3 - 3 * v) * (v ^ 3 - 3 * v) * gaussianPDFReal 0 1 v) =
        ∫ a : ℝ, (gaussDensity1D a * a ^ 6 - 6 * (gaussDensity1D a * a ^ 4)) +
          9 * (gaussDensity1D a * a ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun v ↦ by
        dsimp only; rw [gaussDensity1D_eq_gaussianPDFReal]; ring)
    rw [heq, h1, h2', integral_const_mul, integral_const_mul]
  rw [hsub, integral_gaussDensity1D_mul_pow_four, integral_gaussDensity1D_mul_sq] at horth
  linarith

/-- Coordinatewise polynomial products are integrable with respect to `velMeasure`. -/
theorem integrable_eval_prod_velMeasure (p : Fin 3 → ℝ[X]) :
    Integrable (fun v : VelSpace ↦ ∏ i : Fin 3, (p i).eval (v i)) velMeasure := by
  rw [integrable_velMeasure_iff]
  simp_rw [smul_eq_mul, gaussDensity3D_eq_prod, ← Finset.prod_mul_distrib]
  rw [integrable_velSpace_iff_pi]
  exact Integrable.fintype_prod (f := fun i x ↦ gaussDensity1D x * (p i).eval x)
    (fun i ↦ integrable_gaussDensity1D_mul_eval (p i))

/-- Coordinate monomial products $\prod_i v_i^{p_i}$ are integrable with respect to
`velMeasure`. -/
theorem integrable_coord_pow_prod_velMeasure (p : Fin 3 → ℕ) :
    Integrable (fun v : VelSpace ↦ ∏ i : Fin 3, (v i) ^ (p i)) velMeasure := by
  simpa using integrable_eval_prod_velMeasure (fun i ↦ X ^ (p i))

/-- Integral of $\|\mathbf{v}\|^2$ with respect to `velMeasure` equals $3$. -/
theorem integral_norm_sq_velMeasure :
    (∫ v : VelSpace, ‖v‖ ^ 2 ∂velMeasure) = 3 := by
  have heq : (fun v : VelSpace ↦ ‖v‖ ^ 2) = fun v ↦ ∑ i : Fin 3, (v i) ^ 2 := by
    ext v; exact EuclideanSpace.real_norm_sq_eq v
  have hint : ∀ i : Fin 3, Integrable (fun v : VelSpace ↦ (v i) ^ 2) velMeasure := fun i ↦ by
    refine (integrable_coord_pow_prod_velMeasure (Pi.single i 2)).congr
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp),
      Pi.single_eq_same]
  rw [heq, integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  have hterm : ∀ i : Fin 3, (∫ v : VelSpace, (v i) ^ 2 ∂velMeasure) = 1 := fun i ↦ by
    have hp : (fun v : VelSpace ↦ (v i) ^ 2) =
        fun v : VelSpace ↦ ∏ j : Fin 3, if j = i then (v j) ^ 2 else 1 := by
      ext v
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    rw [hp, integral_velMeasure_prod (fun j x ↦ if j = i then x ^ 2 else 1)]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    split_ifs <;> simp [integral_gaussDensity1D]
  simp [hterm]

/-! ### 4. Three-Dimensional Probabilists' Hermite Polynomials and Errata Witnesses -/

private lemma hermiteℝ_eq_map (n : ℕ) :
    TauCeti.hermiteℝ n = (hermite n).map (Int.castRingHom ℝ) :=
  Polynomial.funext fun x ↦ by
    rw [TauCeti.eval_hermiteℝ, eval_map, aeval_def, algebraMap_int_eq]

/-- Zeroth probabilists' Hermite polynomial evaluated on $\mathbb{R}$: $H_0(v) = 1$. -/
theorem eval_hermiteℝ_zero (v : ℝ) : (TauCeti.hermiteℝ 0).eval v = 1 := by
  simp

/-- First probabilists' Hermite polynomial evaluated on $\mathbb{R}$: $H_1(v) = v$. -/
theorem eval_hermiteℝ_one (v : ℝ) : (TauCeti.hermiteℝ 1).eval v = v := by
  simp

/-- Second probabilists' Hermite polynomial evaluated on $\mathbb{R}$: $H_2(v) = v^2 - 1$. -/
theorem eval_hermiteℝ_two (v : ℝ) : (TauCeti.hermiteℝ 2).eval v = v ^ 2 - 1 := by
  rw [TauCeti.eval_hermiteℝ, show (2 : ℕ) = 1 + 1 from rfl, hermite_succ, hermite_one,
    derivative_X]
  simp [sq]

/-- Third probabilists' Hermite polynomial evaluated on $\mathbb{R}$: $H_3(v) = v^3 - 3v$. -/
theorem eval_hermiteℝ_three (v : ℝ) : (TauCeti.hermiteℝ 3).eval v = v ^ 3 - 3 * v := by
  have h2 : hermite 2 = X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hermite_succ, hermite_one, derivative_X]; ring
  rw [TauCeti.eval_hermiteℝ, show (3 : ℕ) = 1 + 2 from rfl, Polynomial.hermite_add_two, h2,
    hermite_one]
  simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_one, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Three-dimensional probabilists' Hermite polynomial
$H_{\mathbf{n}}(\mathbf{v}) = \prod_{i=0}^2 H_{n_i}(v_i)$ on `VelSpace`. -/
def hermite3DFun (n : Fin 3 → ℕ) (v : VelSpace) : ℝ :=
  ∏ i : Fin 3, (TauCeti.hermiteℝ (n i)).eval (v i)

/-- Defining formula for `hermite3DFun`. -/
theorem hermite3DFun_def (n : Fin 3 → ℕ) (v : VelSpace) :
    hermite3DFun n v = ∏ i : Fin 3, (TauCeti.hermiteℝ (n i)).eval (v i) := by
  unfold hermite3DFun; rfl

@[simp]
theorem hermite3DFun_zero (v : VelSpace) : hermite3DFun 0 v = 1 := by
  simp [hermite3DFun_def]

/-- Product of two `hermite3DFun` polynomials is integrable with respect to `velMeasure`. -/
theorem integrable_hermite3DFun_mul_velMeasure (m n : Fin 3 → ℕ) :
    Integrable (fun v : VelSpace ↦ hermite3DFun m v * hermite3DFun n v) velMeasure := by
  refine (integrable_eval_prod_velMeasure
    (fun i ↦ TauCeti.hermiteℝ (m i) * TauCeti.hermiteℝ (n i))).congr
    (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  simp only [hermite3DFun_def, eval_mul, Finset.prod_mul_distrib]

/-- Each complexified `hermite3DFun n` belongs to $L^2(\mathrm{velMeasure}; \mathbb{C})$. -/
theorem memLp_hermite3DFun (n : Fin 3 → ℕ) :
    MemLp (fun v : VelSpace ↦ (hermite3DFun n v : ℂ)) 2 velMeasure := by
  have hm : AEStronglyMeasurable (fun v : VelSpace ↦ (hermite3DFun n v : ℂ)) velMeasure := by
    refine Continuous.aestronglyMeasurable ?_
    simp_rw [hermite3DFun_def]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (integrable_hermite3DFun_mul_velMeasure n n).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

private lemma hasSum_hermiteℝ_generating_1D (x t : ℝ) :
    HasSum (fun k : ℕ ↦ t ^ k / (k ! : ℝ) * (TauCeti.hermiteℝ k).eval x)
      (Real.exp (t * x - t ^ 2 / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  convert Polynomial.hasSum_hermite_generating_function (x : ℂ) (t : ℂ) using 1
  · ext k
    rw [TauCeti.eval_hermiteℝ]
    have hcast : ((aeval x (hermite k) : ℝ) : ℂ) = aeval (x : ℂ) (hermite k) := by
      simpa using (aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) x (hermite k)).symm
    push_cast
    rw [hcast]
    ring
  · push_cast
    congr 1
    ring

/-- Exponential generating function of the three-dimensional Hermite polynomials:
$\exp(\langle \mathbf{a}, \mathbf{v}\rangle - \|\mathbf{a}\|^2 / 2) =
\sum_{\mathbf{n}\in\mathbb{N}^3} \left(\prod_{i=0}^2 \frac{a_i^{n_i}}{n_i!}\right)
H_{\mathbf{n}}(\mathbf{v})$. -/
theorem hermite3DFun_generating_function (a v : VelSpace) :
    Real.exp (⟪a, v⟫_ℝ - ‖a‖ ^ 2 / 2) =
      ∑' n : Fin 3 → ℕ,
        (∏ i : Fin 3, a i ^ n i / ((n i)! : ℝ)) * hermite3DFun n v := by
  let g : Fin 3 → ℕ → ℝ := fun i k ↦ a i ^ k / (k ! : ℝ) * (TauCeti.hermiteℝ k).eval (v i)
  have hg : ∀ i : Fin 3, HasSum (g i) (Real.exp (a i * v i - a i ^ 2 / 2)) :=
    fun i ↦ hasSum_hermiteℝ_generating_1D (v i) (a i)
  have hsn : ∀ i : Fin 3, Summable (fun k : ℕ ↦ ‖g i k‖) := fun i ↦ (hg i).summable.norm
  have hsn01 : Summable (fun p : ℕ × ℕ ↦ ‖g 0 p.1 * g 1 p.2‖) :=
    (summable_mul_of_summable_norm (hsn 0) (hsn 1)).norm
  have ht01 : (∑' k, g 0 k) * (∑' k, g 1 k) = ∑' p : ℕ × ℕ, g 0 p.1 * g 1 p.2 :=
    tsum_mul_tsum_of_summable_norm (hsn 0) (hsn 1)
  have ht012 : (∑' p : ℕ × ℕ, g 0 p.1 * g 1 p.2) * (∑' k, g 2 k) =
      ∑' p : (ℕ × ℕ) × ℕ, (g 0 p.1.1 * g 1 p.1.2) * g 2 p.2 :=
    tsum_mul_tsum_of_summable_norm hsn01 (hsn 2)
  let e : (Fin 3 → ℕ) ≃ (ℕ × ℕ) × ℕ :=
    { toFun := fun n ↦ ((n 0, n 1), n 2)
      invFun := fun p ↦ ![p.1.1, p.1.2, p.2]
      left_inv := fun n ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hte : (∑' n : Fin 3 → ℕ,
      (∏ i : Fin 3, a i ^ n i / ((n i)! : ℝ)) * hermite3DFun n v) =
      ∑' p : (ℕ × ℕ) × ℕ, (g 0 p.1.1 * g 1 p.1.2) * g 2 p.2 := by
    rw [← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change (∏ i : Fin 3, a i ^ n i / ((n i)! : ℝ)) * hermite3DFun n v =
      (g 0 (n 0) * g 1 (n 1)) * g 2 (n 2)
    simp only [hermite3DFun_def, Fin.prod_univ_three, g]
    ring
  rw [hte, ← ht012, ← ht01, (hg 0).tsum_eq, (hg 1).tsum_eq, (hg 2).tsum_eq, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- One-dimensional three-term recurrence for `TauCeti.hermiteℝ`:
$H_{n+2}(v) = v H_{n+1}(v) - (n + 1) H_n(v)$. -/
theorem eval_hermiteℝ_add_two (n : ℕ) (v : ℝ) :
    (TauCeti.hermiteℝ (n + 2)).eval v =
      v * (TauCeti.hermiteℝ (n + 1)).eval v - ((n + 1 : ℕ) : ℝ) * (TauCeti.hermiteℝ n).eval v := by
  rw [hermiteℝ_eq_map (n + 2), hermiteℝ_eq_map (n + 1), hermiteℝ_eq_map n,
    Polynomial.hermite_add_two]
  simp [nsmul_eq_mul]

/-- One-dimensional three-term recurrence indexed at $n + 1$:
$H_{n+1}(v) = v H_n(v) - n H_{n-1}(v)$ for every $n \in \mathbb{N}$. -/
theorem eval_hermiteℝ_succ_three_term (n : ℕ) (v : ℝ) :
    (TauCeti.hermiteℝ (n + 1)).eval v =
      v * (TauCeti.hermiteℝ n).eval v - (n : ℝ) * (TauCeti.hermiteℝ (n - 1)).eval v := by
  cases n with
  | zero => simp
  | succ m => simpa using eval_hermiteℝ_add_two m v

/-- One-dimensional differential recurrence for `TauCeti.hermiteℝ`:
$H_{n+1}(v) = v H_n(v) - H_n'(v)$. -/
theorem eval_hermiteℝ_succ_eq_sub_derivative (n : ℕ) (v : ℝ) :
    (TauCeti.hermiteℝ (n + 1)).eval v =
      v * (TauCeti.hermiteℝ n).eval v - (Polynomial.derivative (TauCeti.hermiteℝ n)).eval v := by
  rw [hermiteℝ_eq_map (n + 1), hermiteℝ_eq_map n, Polynomial.hermite_succ, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_X, ← Polynomial.derivative_map, eval_sub, eval_mul, eval_X]

/-- Concrete witness at $n = 0, v = 1$ showing that reversing the subtraction order to
$H_n'(v) - v H_n(v)$ does not equal $H_{n+1}(v)$. -/
theorem hermite1D_diff_recurrence_paper_typo_counterexample :
    (TauCeti.hermiteℝ 1).eval 1 ≠
      (Polynomial.derivative (TauCeti.hermiteℝ 0)).eval 1 -
        1 * (TauCeti.hermiteℝ 0).eval 1 := by
  have h0 : TauCeti.hermiteℝ 0 = 1 := by simp [hermiteℝ_eq_map]
  rw [eval_hermiteℝ_one, h0, derivative_one, eval_zero, eval_one]
  norm_num

/-- Three-dimensional three-term coordinate recurrence for `hermite3DFun`:
$H_{\mathbf{n}+\mathbf{e}_j}(\mathbf{v}) =
v_j H_{\mathbf{n}}(\mathbf{v}) - n_j H_{\mathbf{n}-\mathbf{e}_j}(\mathbf{v})$. -/
theorem hermite3DFun_add_single (n : Fin 3 → ℕ) (j : Fin 3) (v : VelSpace) :
    hermite3DFun (n + Pi.single j 1) v =
      v j * hermite3DFun n v -
        (n j : ℝ) *
          (if 1 ≤ n j then hermite3DFun (Function.update n j (n j - 1)) v else 0) := by
  let ej : Fin 3 → ℕ := Pi.single j 1
  have hrest : (∏ i ∈ Finset.univ.erase j,
        (TauCeti.hermiteℝ ((n + ej) i)).eval (v i)) =
      ∏ i ∈ Finset.univ.erase j, (TauCeti.hermiteℝ (n i)).eval (v i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Pi.add_apply]
    dsimp only [ej]
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  have hrest_upd : (∏ i ∈ Finset.univ.erase j,
        (TauCeti.hermiteℝ (Function.update n j (n j - 1) i)).eval (v i)) =
      ∏ i ∈ Finset.univ.erase j, (TauCeti.hermiteℝ (n i)).eval (v i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  change hermite3DFun (n + ej) v = _
  rw [hermite3DFun_def (n + ej) v, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    hrest, Pi.add_apply, show ej j = 1 from Pi.single_eq_same j 1, eval_hermiteℝ_succ_three_term]
  split_ifs with hnj
  · rw [hermite3DFun_def (Function.update n j (n j - 1)) v,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hrest_upd, Function.update_self,
      hermite3DFun_def n v, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  · have hzero : n j = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul, sub_zero, zero_mul, sub_zero, hermite3DFun_def n v,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hzero]
    ring

/-- Repaired three-dimensional Gaussian orthogonality relation for `hermite3DFun`:
$\int_{\mathbb{R}^3} H_{\mathbf{m}}(\mathbf{v}) H_{\mathbf{n}}(\mathbf{v})\,d\mu_{\mathbf{v}} =
\delta_{\mathbf{m},\mathbf{n}} \prod_{i=0}^2 m_i!$. -/
theorem integral_hermite3DFun_mul_velMeasure (m n : Fin 3 → ℕ) :
    (∫ v : VelSpace, hermite3DFun m v * hermite3DFun n v ∂velMeasure) =
      if m = n then (∏ i : Fin 3, ((m i)! : ℝ)) else 0 := by
  have hprod : (fun v : VelSpace ↦ hermite3DFun m v * hermite3DFun n v) =
      fun v : VelSpace ↦
        ∏ i : Fin 3, ((TauCeti.hermiteℝ (m i)).eval (v i) *
          (TauCeti.hermiteℝ (n i)).eval (v i)) := by
    ext v; simp only [hermite3DFun_def, Finset.prod_mul_distrib]
  rw [hprod, integral_velMeasure_prod
    (fun i x ↦ (TauCeti.hermiteℝ (m i)).eval x * (TauCeti.hermiteℝ (n i)).eval x)]
  have h1d : ∀ i : Fin 3,
      (∫ x : ℝ, gaussDensity1D x *
          ((TauCeti.hermiteℝ (m i)).eval x * (TauCeti.hermiteℝ (n i)).eval x)) =
        if m i = n i then ((m i)! : ℝ) else 0 := fun i ↦ by
    have heq : (∫ x : ℝ, gaussDensity1D x *
          ((TauCeti.hermiteℝ (m i)).eval x * (TauCeti.hermiteℝ (n i)).eval x)) =
        ∫ x : ℝ, aeval x (hermite (m i)) * aeval x (hermite (n i)) * gaussianPDFReal 0 1 x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [gaussDensity1D_eq_gaussianPDFReal, TauCeti.eval_hermiteℝ, TauCeti.eval_hermiteℝ]
        ring)
    rw [heq, TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal]
    split_ifs with h
    · rw [h]
    · rfl
  simp_rw [h1d]
  split_ifs with hmn
  · subst hmn; simp
  · have ⟨i, hi⟩ : ∃ i : Fin 3, m i ≠ n i := by
      by_contra hall; push Not at hall; exact hmn (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi)

/-- Concrete witness at $\mathbf{m} = \mathbf{n} = (2, 0, 0)$ showing that the squared Gaussian
norm of $H_{(2,0,0)}$ equals $2! \cdot 0! \cdot 0! = 2 \neq \frac{1}{2! \cdot 0! \cdot 0!}$. -/
theorem hermite3D_orthogonality_paper_typo_counterexample :
    (∫ v : VelSpace, hermite3DFun ![2, 0, 0] v * hermite3DFun ![2, 0, 0] v ∂velMeasure) = 2 ∧
      (2 : ℝ) ≠ 1 / (((2)! * (0)! * (0)! : ℕ) : ℝ) := by
  refine ⟨?_, by norm_num⟩
  rw [integral_hermite3DFun_mul_velMeasure, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Fin.prod_univ_three]
  norm_num

/-! ### 5. Eight-Vector Orthonormal Shakhov Basis and Projections -/

/-- Real pointwise functions $e_0, \dots, e_7 : \mathbb{R}^3 \to \mathbb{R}$ forming the
eight-moment Shakhov orthonormal family with respect to `velMeasure`. -/
def shakhovBasisFun (j : Fin 8) (v : VelSpace) : ℝ :=
  match j with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => v 0
  | ⟨2, _⟩ => v 1
  | ⟨3, _⟩ => v 2
  | ⟨4, _⟩ => (‖v‖ ^ 2 - 3) / Real.sqrt 6
  | ⟨5, _⟩ => v 0 * (‖v‖ ^ 2 - 5) / Real.sqrt 10
  | ⟨6, _⟩ => v 1 * (‖v‖ ^ 2 - 5) / Real.sqrt 10
  | ⟨7, _⟩ => v 2 * (‖v‖ ^ 2 - 5) / Real.sqrt 10

@[simp] theorem shakhovBasisFun_zero (v : VelSpace) : shakhovBasisFun 0 v = 1 := by
  unfold shakhovBasisFun; rfl
@[simp] theorem shakhovBasisFun_one (v : VelSpace) : shakhovBasisFun 1 v = v 0 := by
  unfold shakhovBasisFun; rfl
@[simp] theorem shakhovBasisFun_two (v : VelSpace) : shakhovBasisFun 2 v = v 1 := by
  unfold shakhovBasisFun; rfl
@[simp] theorem shakhovBasisFun_three (v : VelSpace) : shakhovBasisFun 3 v = v 2 := by
  unfold shakhovBasisFun; rfl
@[simp] theorem shakhovBasisFun_four (v : VelSpace) :
    shakhovBasisFun 4 v = (‖v‖ ^ 2 - 3) / Real.sqrt 6 := by
  unfold shakhovBasisFun; rfl
@[simp] theorem shakhovBasisFun_five (v : VelSpace) :
    shakhovBasisFun 5 v = v 0 * (‖v‖ ^ 2 - 5) / Real.sqrt 10 := by
  unfold shakhovBasisFun; rfl
@[simp] theorem shakhovBasisFun_six (v : VelSpace) :
    shakhovBasisFun 6 v = v 1 * (‖v‖ ^ 2 - 5) / Real.sqrt 10 := by
  unfold shakhovBasisFun; rfl
@[simp] theorem shakhovBasisFun_seven (v : VelSpace) :
    shakhovBasisFun 7 v = v 2 * (‖v‖ ^ 2 - 5) / Real.sqrt 10 := by
  unfold shakhovBasisFun; rfl

/-- Witness confirming that setting $e_2(\mathbf{v}) = v_1$ would give
$\langle e_1, e_2\rangle_{\mathbf{v}} = \int v_1^2\,d\mu_{\mathbf{v}} = 1 \neq 0$, violating
orthonormality. -/
theorem shakhovBasis_e2_paper_typo_counterexample :
    (∫ v : VelSpace, v 0 * v 0 ∂velMeasure) = 1 ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨?_, one_ne_zero⟩
  have h1 : (fun v : VelSpace ↦ v 0 * v 0) =
      fun v ↦ hermite3DFun ![1, 0, 0] v * hermite3DFun ![1, 0, 0] v := by
    ext v; simp [hermite3DFun_def, Fin.prod_univ_three]
  rw [h1, integral_hermite3DFun_mul_velMeasure, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Fin.prod_univ_three]
  norm_num

private def shakhovSupport : Fin 8 → Finset (Fin 3 → ℕ)
  | ⟨0, _⟩ => {![0, 0, 0]}
  | ⟨1, _⟩ => {![1, 0, 0]}
  | ⟨2, _⟩ => {![0, 1, 0]}
  | ⟨3, _⟩ => {![0, 0, 1]}
  | ⟨4, _⟩ => {![2, 0, 0], ![0, 2, 0], ![0, 0, 2]}
  | ⟨5, _⟩ => {![3, 0, 0], ![1, 2, 0], ![1, 0, 2]}
  | ⟨6, _⟩ => {![2, 1, 0], ![0, 3, 0], ![0, 1, 2]}
  | ⟨7, _⟩ => {![2, 0, 1], ![0, 2, 1], ![0, 0, 3]}

private def shakhovWeight : Fin 8 → ℝ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => (Real.sqrt 6)⁻¹
  | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => (Real.sqrt 10)⁻¹

private lemma shakhovBasisFun_eq_hermite_sum (j : Fin 8) (v : VelSpace) :
    shakhovBasisFun j v = shakhovWeight j * ∑ m ∈ shakhovSupport j, hermite3DFun m v := by
  have h200 : ![2, 0, 0] ≠ (![0, 2, 0] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h200' : ![2, 0, 0] ≠ (![0, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h020 : ![0, 2, 0] ≠ (![0, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 1; norm_num at this
  have h300 : ![3, 0, 0] ≠ (![1, 2, 0] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h300' : ![3, 0, 0] ≠ (![1, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h120 : ![1, 2, 0] ≠ (![1, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 1; norm_num at this
  have h210 : ![2, 1, 0] ≠ (![0, 3, 0] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h210' : ![2, 1, 0] ≠ (![0, 1, 2] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h030 : ![0, 3, 0] ≠ (![0, 1, 2] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 1; norm_num at this
  have h201 : ![2, 0, 1] ≠ (![0, 2, 1] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h201' : ![2, 0, 1] ≠ (![0, 0, 3] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h021 : ![0, 2, 1] ≠ (![0, 0, 3] : Fin 3 → ℕ) := fun h ↦ by
    have := congrFun h 1; norm_num at this
  fin_cases j <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, shakhovBasisFun_zero,
      shakhovBasisFun_one, shakhovBasisFun_two, shakhovBasisFun_three, shakhovBasisFun_four,
      shakhovBasisFun_five, shakhovBasisFun_six, shakhovBasisFun_seven, shakhovWeight,
      shakhovSupport, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h200, h200',
      h020, h300, h300', h120, h210, h210', h030, h201, h201', h021, or_self, not_false_eq_true,
      Finset.sum_singleton, hermite3DFun_def, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      eval_hermiteℝ_zero, eval_hermiteℝ_one, eval_hermiteℝ_two, eval_hermiteℝ_three,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] <;>
    ring

private lemma shakhovSupport_tag (j : Fin 8) {m : Fin 3 → ℕ} (hm : m ∈ shakhovSupport j) :
    (m 0 + m 1 + m 2, m 0 % 2, m 1 % 2, m 2 % 2) =
      match j with
      | ⟨0, _⟩ => (0, 0, 0, 0)
      | ⟨1, _⟩ => (1, 1, 0, 0)
      | ⟨2, _⟩ => (1, 0, 1, 0)
      | ⟨3, _⟩ => (1, 0, 0, 1)
      | ⟨4, _⟩ => (2, 0, 0, 0)
      | ⟨5, _⟩ => (3, 1, 0, 0)
      | ⟨6, _⟩ => (3, 0, 1, 0)
      | ⟨7, _⟩ => (3, 0, 0, 1) := by
  fin_cases j <;>
    simp only [shakhovSupport, Finset.mem_insert, Finset.mem_singleton] at hm <;>
    rcases hm with rfl | rfl | rfl <;> rfl

/-- Real Gaussian orthonormality of the eight Shakhov basis functions `shakhovBasisFun`. -/
theorem integral_shakhovBasisFun_mul_velMeasure (i j : Fin 8) :
    (∫ v : VelSpace, shakhovBasisFun i v * shakhovBasisFun j v ∂velMeasure) =
      if i = j then 1 else 0 := by
  have hexp : (fun v : VelSpace ↦ shakhovBasisFun i v * shakhovBasisFun j v) =
      fun v ↦ (shakhovWeight i * shakhovWeight j) *
        ∑ m ∈ shakhovSupport i, ∑ n ∈ shakhovSupport j,
          hermite3DFun m v * hermite3DFun n v := by
    ext v
    rw [shakhovBasisFun_eq_hermite_sum i v, shakhovBasisFun_eq_hermite_sum j v,
      mul_mul_mul_comm, Finset.sum_mul_sum]
  rw [hexp, integral_const_mul, integral_finsetSum (shakhovSupport i) (fun m _ ↦
    integrable_finsetSum (shakhovSupport j) (fun n _ ↦ integrable_hermite3DFun_mul_velMeasure m n))]
  have hinner : ∀ m ∈ shakhovSupport i,
      (∫ v : VelSpace, (∑ n ∈ shakhovSupport j,
          hermite3DFun m v * hermite3DFun n v) ∂velMeasure) =
        ∑ n ∈ shakhovSupport j, if m = n then (∏ k : Fin 3, ((m k)! : ℝ)) else 0 := by
    intro m _
    rw [integral_finsetSum (shakhovSupport j)
      (fun n _ ↦ integrable_hermite3DFun_mul_velMeasure m n)]
    exact Finset.sum_congr rfl fun n _ ↦ integral_hermite3DFun_mul_velMeasure m n
  rw [Finset.sum_congr rfl hinner]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hdiag : (∑ m ∈ shakhovSupport i, ∑ n ∈ shakhovSupport i,
        if m = n then (∏ k : Fin 3, ((m k)! : ℝ)) else 0) =
        ∑ m ∈ shakhovSupport i, (∏ k : Fin 3, ((m k)! : ℝ)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_ite_eq]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
    rw [hdiag]
    have h200 : ![2, 0, 0] ≠ (![0, 2, 0] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h200' : ![2, 0, 0] ≠ (![0, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h020 : ![0, 2, 0] ≠ (![0, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 1; norm_num at this
    have h300 : ![3, 0, 0] ≠ (![1, 2, 0] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h300' : ![3, 0, 0] ≠ (![1, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h120 : ![1, 2, 0] ≠ (![1, 0, 2] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 1; norm_num at this
    have h210 : ![2, 1, 0] ≠ (![0, 3, 0] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h210' : ![2, 1, 0] ≠ (![0, 1, 2] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h030 : ![0, 3, 0] ≠ (![0, 1, 2] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 1; norm_num at this
    have h201 : ![2, 0, 1] ≠ (![0, 2, 1] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h201' : ![2, 0, 1] ≠ (![0, 0, 3] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have h021 : ![0, 2, 1] ≠ (![0, 0, 3] : Fin 3 → ℕ) := fun h ↦ by
      have := congrFun h 1; norm_num at this
    fin_cases i <;>
      simp only [shakhovWeight, shakhovSupport, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton, h200, h200', h020, h300, h300', h120, h210, h210', h030, h201,
        h201', h021, or_self, not_false_eq_true, Finset.sum_singleton, Fin.prod_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Nat.factorial]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    · rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    · rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    · rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hzero : (∑ m ∈ shakhovSupport i, ∑ n ∈ shakhovSupport j,
        if m = n then (∏ k : Fin 3, ((m k)! : ℝ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ ?_
      refine ite_eq_right_iff.mpr fun hmn ↦ ?_
      subst hmn
      have hti := shakhovSupport_tag i hm
      have htj := shakhovSupport_tag j hn
      rw [hti] at htj
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | nomatch htj
    rw [hzero, mul_zero]

/-- Each `shakhovBasisFun j` is continuous on `VelSpace`. -/
theorem continuous_shakhovBasisFun (j : Fin 8) : Continuous (shakhovBasisFun j) := by
  have heq : shakhovBasisFun j = fun v ↦
      shakhovWeight j * ∑ m ∈ shakhovSupport j, hermite3DFun m v :=
    funext (shakhovBasisFun_eq_hermite_sum j)
  rw [heq]
  simp_rw [hermite3DFun_def]
  fun_prop

/-- Each complexified Shakhov basis function belongs to $L^2(\mathrm{velMeasure}; \mathbb{C})$. -/
theorem memLp_shakhovBasisFun (j : Fin 8) :
    MemLp (fun v : VelSpace ↦ (shakhovBasisFun j v : ℂ)) 2 velMeasure := by
  have hsum : MemLp (fun v : VelSpace ↦
      (shakhovWeight j : ℂ) * ∑ m ∈ shakhovSupport j, (hermite3DFun m v : ℂ)) 2 velMeasure :=
    (memLp_finsetSum (shakhovSupport j) (fun m _ ↦ memLp_hermite3DFun m)).const_mul
      (shakhovWeight j : ℂ)
  refine hsum.congr_norm
    (Complex.continuous_ofReal.comp (continuous_shakhovBasisFun j)).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  congr 1
  rw [shakhovBasisFun_eq_hermite_sum j v]
  push_cast
  rfl

/-- The eight Shakhov basis vectors $e_0, \dots, e_7$ lifted to `VelHilbert`. -/
def shakhovBasis (j : Fin 8) : VelHilbert :=
  (memLp_shakhovBasisFun j).toLp (fun v ↦ (shakhovBasisFun j v : ℂ))

/-- Almost-everywhere representative of `shakhovBasis j` on `VelSpace`. -/
theorem coeFn_shakhovBasis (j : Fin 8) :
    ⇑(shakhovBasis j) =ᵐ[velMeasure] fun v : VelSpace ↦ (shakhovBasisFun j v : ℂ) :=
  MemLp.coeFn_toLp (memLp_shakhovBasisFun j)

/-- Pairwise complex inner products of `shakhovBasis` in `VelHilbert`:
$\langle e_i, e_j\rangle_{\mathbf{v}} = \delta_{i,j}$. -/
theorem inner_shakhovBasis (i j : Fin 8) :
    ⟪shakhovBasis i, shakhovBasis j⟫_ℂ = if i = j then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun v : VelSpace ↦ ⟪shakhovBasis i v, shakhovBasis j v⟫_ℂ) =ᵐ[velMeasure]
      fun v : VelSpace ↦ ((shakhovBasisFun i v * shakhovBasisFun j v : ℝ) : ℂ) := by
    filter_upwards [coeFn_shakhovBasis i, coeFn_shakhovBasis j] with v hi hj
    rw [hi, hj, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, integral_shakhovBasisFun_mul_velMeasure]
  split_ifs <;> simp

/-- `shakhovBasis` is an orthonormal eight-element family in `VelHilbert`. -/
theorem orthonormal_shakhovBasis : Orthonormal ℂ shakhovBasis := by
  rw [orthonormal_iff_ite]
  exact inner_shakhovBasis

@[simp]
theorem norm_shakhovBasis (j : Fin 8) : ‖shakhovBasis j‖ = 1 :=
  orthonormal_shakhovBasis.1 j

/-- Linear independence of the eight Shakhov basis vectors in `VelHilbert`. -/
theorem linearIndependent_shakhovBasis : LinearIndependent ℂ shakhovBasis :=
  orthonormal_shakhovBasis.linearIndependent

/-- Projection coefficient $f_j = \langle e_j, f\rangle_{\mathbf{v}}$ of $f \in \mathrm{VelHilbert}$
along `shakhovBasis j`. -/
def shakhovCoeff (f : VelHilbert) (j : Fin 8) : ℂ :=
  ⟪shakhovBasis j, f⟫_ℂ

/-- Defining formula for `shakhovCoeff`. -/
theorem shakhovCoeff_def (f : VelHilbert) (j : Fin 8) :
    shakhovCoeff f j = ⟪shakhovBasis j, f⟫_ℂ := by
  unfold shakhovCoeff; rfl

/-- Integral representation of `shakhovCoeff f j` against `velMeasure`. -/
theorem shakhovCoeff_eq_integral (f : VelHilbert) (j : Fin 8) :
    shakhovCoeff f j = ∫ v : VelSpace, (shakhovBasisFun j v : ℂ) * f v ∂velMeasure := by
  rw [shakhovCoeff_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shakhovBasis j] with v hj
  rw [hj, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

@[simp]
theorem shakhovCoeff_shakhovBasis (i j : Fin 8) :
    shakhovCoeff (shakhovBasis i) j = if j = i then 1 else 0 := by
  rw [shakhovCoeff_def, inner_shakhovBasis]

/-- Five-moment collisional-invariant orthogonal projection
$\mathbb{P}_5 f = \sum_{j=0}^4 \langle e_j, f\rangle_{\mathbf{v}} e_j$ on `VelHilbert`. -/
def projP5 : VelHilbert →L[ℂ] VelHilbert :=
  ∑ j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
    (innerSL ℂ (shakhovBasis j)).smulRight (shakhovBasis j)

/-- Three-moment heat-flux orthogonal projection
$\mathbb{P}_8 f = \sum_{j=5}^7 \langle e_j, f\rangle_{\mathbf{v}} e_j$ on `VelHilbert`. -/
def projP8 : VelHilbert →L[ℂ] VelHilbert :=
  ∑ j ∈ ({5, 6, 7} : Finset (Fin 8)),
    (innerSL ℂ (shakhovBasis j)).smulRight (shakhovBasis j)

/-- Eight-by-eight Shakhov relaxation weight matrix
$\mathbf{D}_r = \mathrm{diag}(1, 1, 1, 1, 1, r, r, r)$. -/
def diagDr (r : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal (fun j : Fin 8 ↦ if j.val < 5 then 1 else (r : ℂ))

/-- Defining formula for `diagDr`. -/
theorem diagDr_def (r : ℝ) :
    diagDr r = Matrix.diagonal (fun j : Fin 8 ↦ if j.val < 5 then 1 else (r : ℂ)) := by
  unfold diagDr; rfl

@[simp]
theorem diagDr_apply_same (r : ℝ) (j : Fin 8) :
    diagDr r j j = if j.val < 5 then 1 else (r : ℂ) := by
  simp [diagDr]

theorem diagDr_apply_of_ne (r : ℝ) {i j : Fin 8} (h : i ≠ j) :
    diagDr r i j = 0 := by
  simp [diagDr, h]

/-- Eight-moment Shakhov operator $\mathbb{B}_{8,r} = \mathbb{P}_5 + r \mathbb{P}_8$ on
`VelHilbert`. -/
def shakhovB (r : ℝ) : VelHilbert →L[ℂ] VelHilbert :=
  projP5 + (r : ℂ) • projP8

/-- Defining formula for `shakhovB`. -/
theorem shakhovB_def (r : ℝ) : shakhovB r = projP5 + (r : ℂ) • projP8 := by
  unfold shakhovB; rfl

@[simp]
theorem shakhovB_apply (r : ℝ) (f : VelHilbert) :
    shakhovB r f = projP5 f + (r : ℂ) • projP8 f := by
  unfold shakhovB; rfl

/-- Explicit expansion of `projP5 f` in `shakhovBasis`. -/
theorem projP5_apply (f : VelHilbert) :
    projP5 f = ∑ j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
      shakhovCoeff f j • shakhovBasis j := by
  simp [projP5, shakhovCoeff_def]

/-- Explicit expansion of `projP8 f` in `shakhovBasis`. -/
theorem projP8_apply (f : VelHilbert) :
    projP8 f = ∑ j ∈ ({5, 6, 7} : Finset (Fin 8)),
      shakhovCoeff f j • shakhovBasis j := by
  simp [projP8, shakhovCoeff_def]

/-- Matrix-weighted expansion $\mathbb{B}_{8,r} f = \sum_{j=0}^7 (\mathbf{D}_r)_{jj} f_j e_j$. -/
theorem shakhovB_apply_eq_sum_diagDr (r : ℝ) (f : VelHilbert) :
    shakhovB r f = ∑ j : Fin 8, (diagDr r j j * shakhovCoeff f j) • shakhovBasis j := by
  rw [shakhovB_apply, projP5_apply, projP8_apply, Finset.smul_sum, Fin.sum_univ_eight]
  simp only [Finset.sum_insert (by decide : (0 : Fin 8) ∉ ({1, 2, 3, 4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (1 : Fin 8) ∉ ({2, 3, 4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))),
    Finset.sum_singleton, diagDr_apply_same, smul_smul]
  norm_num
  module

/-- Action of `projP5` on each basis vector `shakhovBasis j`. -/
theorem projP5_shakhovBasis (j : Fin 8) :
    projP5 (shakhovBasis j) = if j.val < 5 then shakhovBasis j else 0 := by
  rw [projP5_apply]
  fin_cases j <;> simp [shakhovCoeff_shakhovBasis]

/-- Action of `projP8` on each basis vector `shakhovBasis j`. -/
theorem projP8_shakhovBasis (j : Fin 8) :
    projP8 (shakhovBasis j) = if 5 ≤ j.val then shakhovBasis j else 0 := by
  rw [projP8_apply]
  fin_cases j <;> simp [shakhovCoeff_shakhovBasis]

/-- Eigenvalue action of `shakhovB r` on each basis vector `shakhovBasis j`. -/
theorem shakhovB_shakhovBasis (r : ℝ) (j : Fin 8) :
    shakhovB r (shakhovBasis j) = diagDr r j j • shakhovBasis j := by
  rw [shakhovB_apply, projP5_shakhovBasis, projP8_shakhovBasis, diagDr_apply_same]
  fin_cases j <;> simp

/-- `projP5` is symmetric with respect to the inner product on `VelHilbert`. -/
theorem inner_projP5_left (f g : VelHilbert) :
    ⟪projP5 f, g⟫_ℂ = ⟪f, projP5 g⟫_ℂ := by
  rw [projP5_apply, projP5_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, shakhovCoeff_def, shakhovCoeff_def,
    inner_conj_symm f (shakhovBasis j), mul_comm]

/-- `projP8` is symmetric with respect to the inner product on `VelHilbert`. -/
theorem inner_projP8_left (f g : VelHilbert) :
    ⟪projP8 f, g⟫_ℂ = ⟪f, projP8 g⟫_ℂ := by
  rw [projP8_apply, projP8_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, shakhovCoeff_def, shakhovCoeff_def,
    inner_conj_symm f (shakhovBasis j), mul_comm]

/-- `shakhovB r` is symmetric with respect to the inner product on `VelHilbert` for real $r$. -/
theorem inner_shakhovB_left (r : ℝ) (f g : VelHilbert) :
    ⟪shakhovB r f, g⟫_ℂ = ⟪f, shakhovB r g⟫_ℂ := by
  rw [shakhovB_apply, shakhovB_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, inner_projP5_left, inner_projP8_left]

/-- `projP5` is self-adjoint as a bounded operator on `VelHilbert`. -/
theorem isSelfAdjoint_projP5 : IsSelfAdjoint projP5 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr inner_projP5_left

/-- `projP8` is self-adjoint as a bounded operator on `VelHilbert`. -/
theorem isSelfAdjoint_projP8 : IsSelfAdjoint projP8 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr inner_projP8_left

/-- `shakhovB r` is self-adjoint as a bounded operator on `VelHilbert` for real $r$. -/
theorem isSelfAdjoint_shakhovB (r : ℝ) : IsSelfAdjoint (shakhovB r) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (inner_shakhovB_left r)

@[simp]
theorem projP5_idem : projP5.comp projP5 = projP5 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, projP5_apply f, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, projP5_shakhovBasis]
  have hjlt : j.val < 5 := by fin_cases j <;> simp_all
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hjlt h]

@[simp]
theorem projP8_idem : projP8.comp projP8 = projP8 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, projP8_apply f, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, projP8_shakhovBasis]
  have hjge : 5 ≤ j.val := by fin_cases j <;> simp_all
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hjge h]

@[simp]
theorem projP5_comp_projP8 : projP5.comp projP8 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply, projP8_apply f, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [map_smul, projP5_shakhovBasis]
  have hjge : ¬ j.val < 5 := by fin_cases j <;> simp_all
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjge, smul_zero]

@[simp]
theorem projP8_comp_projP5 : projP8.comp projP5 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply, projP5_apply f, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [map_smul, projP8_shakhovBasis]
  have hjlt : ¬ 5 ≤ j.val := by fin_cases j <;> simp_all
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjlt, smul_zero]

@[simp]
theorem projP5_projP5 (f : VelHilbert) : projP5 (projP5 f) = projP5 f :=
  DFunLike.congr_fun projP5_idem f

@[simp]
theorem projP8_projP8 (f : VelHilbert) : projP8 (projP8 f) = projP8 f :=
  DFunLike.congr_fun projP8_idem f

@[simp]
theorem projP5_projP8 (f : VelHilbert) : projP5 (projP8 f) = 0 :=
  DFunLike.congr_fun projP5_comp_projP8 f

@[simp]
theorem projP8_projP5 (f : VelHilbert) : projP8 (projP5 f) = 0 :=
  DFunLike.congr_fun projP8_comp_projP5 f

/-- Orthogonality $\langle \mathbb{P}_5 f, f - \mathbb{P}_5 f\rangle_{\mathbf{v}} = 0$. -/
theorem inner_projP5_sub_self (f : VelHilbert) :
    ⟪projP5 f, f - projP5 f⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_projP5_left f f, inner_projP5_left f (projP5 f), projP5_projP5,
    sub_self]

/-- Orthogonality $\langle \mathbb{P}_8 f, f - \mathbb{P}_8 f\rangle_{\mathbf{v}} = 0$. -/
theorem inner_projP8_sub_self (f : VelHilbert) :
    ⟪projP8 f, f - projP8 f⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_projP8_left f f, inner_projP8_left f (projP8 f), projP8_projP8,
    sub_self]

/-- Mutual orthogonality $\langle \mathbb{P}_5 f, \mathbb{P}_8 g\rangle_{\mathbf{v}} = 0$. -/
theorem inner_projP5_projP8 (f g : VelHilbert) :
    ⟪projP5 f, projP8 g⟫_ℂ = 0 := by
  rw [inner_projP5_left, projP5_projP8, inner_zero_right]

/-- Three-way Pythagorean norm decomposition on `VelHilbert`:
$\|\mathbb{P}_5 f\|^2 + \|\mathbb{P}_8 f\|^2 + \|(I - \mathbb{P}_5 - \mathbb{P}_8) f\|^2
= \|f\|^2$. -/
theorem norm_sq_eq_projP5_add_projP8_add_rem (f : VelHilbert) :
    ‖projP5 f‖ ^ 2 + ‖projP8 f‖ ^ 2 +
      ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) f‖ ^ 2 = ‖f‖ ^ 2 := by
  set u := projP5 f
  set v := projP8 f
  set w := (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) f
  have hw : w = f - u - v := by simp [w, u, v]
  have huv : ⟪u, v⟫_ℂ = 0 := inner_projP5_projP8 f f
  have huw : ⟪u, w⟫_ℂ = 0 := by
    rw [hw, inner_sub_right, huv, sub_zero]
    exact inner_projP5_sub_self f
  have hvw : ⟪v, w⟫_ℂ = 0 := by
    have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm v u, huv, map_zero]
    rw [hw, show f - u - v = (f - v) - u from by abel, inner_sub_right, inner_projP8_sub_self,
      zero_sub, hvu, neg_zero]
  have huwv : ⟪u + v, w⟫_ℂ = 0 := by rw [inner_add_left, huw, hvw, add_zero]
  have hsum : f = (u + v) + w := by rw [hw]; abel
  have h1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv
  have h2 : ‖(u + v) + w‖ ^ 2 = ‖u + v‖ ^ 2 + ‖w‖ ^ 2 := by
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u + v) w huwv
  rw [hsum, h2, h1]

private lemma hasFiniteRange_rankOne (j : Fin 8) :
    LinearMap.HasFiniteRange
      (((innerSL ℂ (shakhovBasis j)).smulRight (shakhovBasis j)).toLinearMap) := by
  have hfac : (((innerSL ℂ (shakhovBasis j)).smulRight (shakhovBasis j)).toLinearMap) =
      (LinearMap.toSpanSingleton ℂ VelHilbert (shakhovBasis j)).comp
        (innerSL ℂ (shakhovBasis j)).toLinearMap := by
    ext f; rfl
  rw [hfac]
  exact (LinearMap.HasFiniteRange.of_finite_dom (K := ℂ) (V := ℂ)).comp_right _

/-- `projP5` has finite-dimensional range. -/
theorem hasFiniteRange_projP5 : LinearMap.HasFiniteRange projP5.toLinearMap := by
  unfold projP5
  rw [ContinuousLinearMap.toLinearMap_sum]
  induction ({0, 1, 2, 3, 4} : Finset (Fin 8)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hasFiniteRange_rankOne a).add ih

/-- `projP8` has finite-dimensional range. -/
theorem hasFiniteRange_projP8 : LinearMap.HasFiniteRange projP8.toLinearMap := by
  unfold projP8
  rw [ContinuousLinearMap.toLinearMap_sum]
  induction ({5, 6, 7} : Finset (Fin 8)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hasFiniteRange_rankOne a).add ih

/-- `shakhovB r` has finite-dimensional range for every $r \in \mathbb{R}$. -/
theorem hasFiniteRange_shakhovB (r : ℝ) :
    LinearMap.HasFiniteRange (shakhovB r).toLinearMap := by
  rw [shakhovB_def, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul]
  exact hasFiniteRange_projP5.add (hasFiniteRange_projP8.smul (r : ℂ))

/-- `shakhovB r` is a compact linear operator on `VelHilbert` for every $r \in \mathbb{R}$. -/
theorem isCompactOperator_shakhovB (r : ℝ) : IsCompactOperator (shakhovB r) :=
  (hasFiniteRange_shakhovB r).isCompactOperator

end Papers.arxiv_2305_06612

end
