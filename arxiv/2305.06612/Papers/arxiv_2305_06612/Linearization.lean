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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2305_06612.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Hydrodynamic Moments, Shakhov Collision Linearization, and Hilbert-Space Bridge

Formalizes macroscopic hydrodynamic fields, raw velocity moments, the nonlinear Shakhov S-model
collision operator, global Maxwellian equilibrium, exact $\varepsilon$-linearization, thermal
non-dimensionalization, and the bridge to $\mathbb{B}_{8,r} = \mathbb{P}_5 + r \mathbb{P}_8$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.numberDensity`, `Papers.arxiv_2305_06612.bulkVelocity`,
  `Papers.arxiv_2305_06612.pressure`, `Papers.arxiv_2305_06612.heatFlux`,
  `Papers.arxiv_2305_06612.temperature`, `Papers.arxiv_2305_06612.rawMomentTensor`,
  `Papers.arxiv_2305_06612.rawMoment0`, `Papers.arxiv_2305_06612.rawMoment1`,
  `Papers.arxiv_2305_06612.rawMoment2`, `Papers.arxiv_2305_06612.rawContractedMoment3`,
  `Papers.arxiv_2305_06612.rawContractedMoment3_identity`,
  `Papers.arxiv_2305_06612.pressure_eq_of_moments`,
  `Papers.arxiv_2305_06612.heatFlux_eq_of_moments`.
- `Papers.arxiv_2305_06612.prandtlNumber`, `Papers.arxiv_2305_06612.shakhovParamR`,
  `Papers.arxiv_2305_06612.localMaxwellian`, `Papers.arxiv_2305_06612.shakhovCollision`,
  `Papers.arxiv_2305_06612.globalMaxwellian`,
  `Papers.arxiv_2305_06612.shakhovCollision_globalMaxwellian`.
- `Papers.arxiv_2305_06612.hasDerivAt_numberDensity`,
  `Papers.arxiv_2305_06612.hasDerivAt_bulkVelocity`,
  `Papers.arxiv_2305_06612.hasDerivAt_pressure`,
  `Papers.arxiv_2305_06612.hasDerivAt_temperature`,
  `Papers.arxiv_2305_06612.hasDerivAt_heatFlux`,
  `Papers.arxiv_2305_06612.hasDerivAt_localMaxwellian`,
  `Papers.arxiv_2305_06612.linearizedShakhovCollisionDim`,
  `Papers.arxiv_2305_06612.hasDerivAt_shakhovCollision`,
  `Papers.arxiv_2305_06612.thermalVelocity`,
  `Papers.arxiv_2305_06612.linearizedShakhovCollisionNonDim`,
  `Papers.arxiv_2305_06612.linearizedShakhovCollisionDim_rescale`,
  `Papers.arxiv_2305_06612.linearizedShakhovCollisionNonDim_gauss_mul`,
  `Papers.arxiv_2305_06612.linearizedShakhovCollisionNonDim_gauss_mul_of_memLp`,
  `Papers.arxiv_2305_06612.coeFn_shakhovB`,
  `Papers.arxiv_2305_06612.relaxation_bridge_velHilbert`.

## Source correspondence & errata

Formalizes Section 3 (`\label{Prelim}`–`\label{linmain}`), Subsection 4.1 (`\label{fcoef}`, lines
338–351), and Appendix A (`\label{lin1}`–`\label{linmainapp}`) of Florian Kogelbauer and Ilya
Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*,
`arXiv:2305.06612v1`. In Section 3 (lines 286, 295), the cubic raw-moment identity omits $n$ on
$|\mathbf{u}|^2\mathbf{u}$ and writes $\frac{3p}{2}\mathbf{u}$ in place of
$\frac{3p}{m}\mathbf{u}$ (`heatFlux_moment_paper_typo_counterexample`). In Section 3 (lines
310–311) and Appendix A (lines 1195, 1213–1214), the collected brackets print
$1 + \frac{r}{2}\frac{|\mathbf{v}|^2 - 5}{5}$ and $\frac{|\mathbf{v}|^2 - 3}{2}$ instead of
$1 - \frac{r}{2}(|\mathbf{v}|^2 - 5)$ and $\frac{|\mathbf{v}|^2 - 3}{6}$
(`linearizedShakhov_sec3_typo_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter InnerProductSpace MeasureTheory Polynomial ProbabilityTheory
  Real WithLp
open scoped ENNReal InnerProductSpace Matrix Nat NNReal Topology

/-! ### 1. Macroscopic Hydrodynamic Fields and Raw Velocity Moments -/

/-- Number density $n[F] = \int_{\mathbb{R}^3} F(\mathbf{v})\,d\mathbf{v}$. -/
def numberDensity (F : VelSpace → ℝ) : ℝ := ∫ v : VelSpace, F v
theorem numberDensity_def (F : VelSpace → ℝ) : numberDensity F = ∫ v : VelSpace, F v := by
  unfold numberDensity; rfl
/-- Bulk velocity $\mathbf{u}[F] = n[F]^{-1} \int_{\mathbb{R}^3} F(\mathbf{v})\mathbf{v}\,
d\mathbf{v}$. -/
def bulkVelocity (F : VelSpace → ℝ) : VelSpace := (numberDensity F)⁻¹ • ∫ v : VelSpace, F v • v
theorem bulkVelocity_def (F : VelSpace → ℝ) :
    bulkVelocity F = (numberDensity F)⁻¹ • ∫ v : VelSpace, F v • v := by unfold bulkVelocity; rfl
/-- Scalar pressure $p[F]$ for molecular mass $m$. -/
def pressure (m : ℝ) (F : VelSpace → ℝ) : ℝ :=
  (m / 3) * ∫ v : VelSpace, ‖v - bulkVelocity F‖ ^ 2 * F v
theorem pressure_def (m : ℝ) (F : VelSpace → ℝ) :
    pressure m F = (m / 3) * ∫ v : VelSpace, ‖v - bulkVelocity F‖ ^ 2 * F v := by
  unfold pressure; rfl
/-- Heat-flux vector $\mathbf{q}[F]$ for molecular mass $m$. -/
def heatFlux (m : ℝ) (F : VelSpace → ℝ) : VelSpace :=
  (m / 2) • ∫ v : VelSpace, (‖v - bulkVelocity F‖ ^ 2 * F v) • (v - bulkVelocity F)
theorem heatFlux_def (m : ℝ) (F : VelSpace → ℝ) :
    heatFlux m F =
      (m / 2) • ∫ v : VelSpace, (‖v - bulkVelocity F‖ ^ 2 * F v) • (v - bulkVelocity F) := by
  unfold heatFlux; rfl
/-- Kinetic temperature $T[F] = \frac{p[F]}{m R n[F]}$. -/
def temperature (m R : ℝ) (F : VelSpace → ℝ) : ℝ := pressure m F / (m * R * numberDensity F)
theorem temperature_def (m R : ℝ) (F : VelSpace → ℝ) :
    temperature m R F = pressure m F / (m * R * numberDensity F) := by unfold temperature; rfl
/-- General $n$-th raw velocity moment tensor entry. -/
def rawMomentTensor (n : ℕ) (F : VelSpace → ℝ) (idx : Fin n → Fin 3) : ℝ :=
  ∫ v : VelSpace, F v * ∏ k : Fin n, v (idx k)
theorem rawMomentTensor_def (n : ℕ) (F : VelSpace → ℝ) (idx : Fin n → Fin 3) :
    rawMomentTensor n F idx = ∫ v : VelSpace, F v * ∏ k : Fin n, v (idx k) := by
  unfold rawMomentTensor; rfl
/-- Zeroth raw scalar moment $\mathbf{M}_0[F]$. -/
def rawMoment0 (F : VelSpace → ℝ) : ℝ := ∫ v : VelSpace, F v
theorem rawMoment0_def (F : VelSpace → ℝ) : rawMoment0 F = ∫ v : VelSpace, F v := by
  unfold rawMoment0; rfl
/-- First raw vector moment $\mathbf{M}_1[F]$. -/
def rawMoment1 (F : VelSpace → ℝ) : VelSpace := ∫ v : VelSpace, F v • v
theorem rawMoment1_def (F : VelSpace → ℝ) : rawMoment1 F = ∫ v : VelSpace, F v • v := by
  unfold rawMoment1; rfl
/-- Second raw matrix moment $\mathbf{M}_2[F]$. -/
def rawMoment2 (F : VelSpace → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ ∫ v : VelSpace, F v * v i * v j
@[simp] theorem rawMoment2_apply (F : VelSpace → ℝ) (i j : Fin 3) :
    rawMoment2 F i j = ∫ v : VelSpace, F v * v i * v j := by unfold rawMoment2; rfl
/-- Contracted third raw vector moment $\tilde{\mathbf{M}}_3[F]$. -/
def rawContractedMoment3 (F : VelSpace → ℝ) : VelSpace := ∫ v : VelSpace, (F v * ‖v‖ ^ 2) • v
theorem rawContractedMoment3_def (F : VelSpace → ℝ) :
    rawContractedMoment3 F = ∫ v : VelSpace, (F v * ‖v‖ ^ 2) • v := by
  unfold rawContractedMoment3; rfl
theorem rawMomentTensor_zero (F : VelSpace → ℝ) (idx : Fin 0 → Fin 3) :
    rawMomentTensor 0 F idx = rawMoment0 F := by simp [rawMomentTensor_def, rawMoment0_def]
theorem rawMomentTensor_one {F : VelSpace → ℝ} (hF1 : Integrable (fun v : VelSpace ↦ F v • v))
    (idx : Fin 1 → Fin 3) : rawMomentTensor 1 F idx = rawMoment1 F (idx 0) := by
  have hproj := ((EuclideanSpace.proj (idx 0) : VelSpace →L[ℝ] ℝ).integral_comp_comm hF1).symm
  simpa [rawMomentTensor_def, rawMoment1_def] using hproj.symm
theorem rawMomentTensor_two (F : VelSpace → ℝ) (idx : Fin 2 → Fin 3) :
    rawMomentTensor 2 F idx = rawMoment2 F (idx 0) (idx 1) := by
  simp [rawMomentTensor_def, Fin.prod_univ_two, mul_assoc]

/-! ### 2. Moment Integrability Domination and Hydrodynamic Inversion Identities -/

private lemma integrable_add' {E : Type*} [NormedAddCommGroup E] {f g : VelSpace → E}
    (hf : Integrable f) (hg : Integrable g) : Integrable (fun v ↦ f v + g v) := hf.add hg
private lemma integrable_sub' {E : Type*} [NormedAddCommGroup E] {f g : VelSpace → E}
    (hf : Integrable f) (hg : Integrable g) : Integrable (fun v ↦ f v - g v) := hf.sub hg
private lemma integrable_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    {f : VelSpace → E} (hf : Integrable f) : Integrable (fun v ↦ c • f v) := hf.smul c
private lemma abs_coord_le_norm (v : VelSpace) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg v, abs_nonneg (v i), sq_abs (v i)]
private lemma self_le_one_add_cube {t : ℝ} (ht : 0 ≤ t) : t ≤ 1 + t ^ 3 := by
  rcases le_or_gt t 1 with h | h
  · linarith [pow_nonneg ht 3]
  · nlinarith [show 1 ≤ t ^ 2 from by nlinarith]
private lemma sq_le_one_add_cube {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 1 + t ^ 3 := by
  rcases le_or_gt t 1 with h | h <;> nlinarith [pow_nonneg ht 3]
private lemma integrable_smul_vel {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) :
    Integrable (fun v : VelSpace ↦ F v • v) := by
  refine (hF0.norm.add hF3.norm).mono'
    (hF0.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
  nlinarith [abs_nonneg (F v), self_le_one_add_cube (norm_nonneg v)]
private lemma integrable_coord_mul {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (i : Fin 3) :
    Integrable (fun v : VelSpace ↦ F v * v i) := by
  simpa using (EuclideanSpace.proj i : VelSpace →L[ℝ] ℝ).integrable_comp
    (integrable_smul_vel hF0 hF3)
private lemma integrable_norm_sq_mul {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) :
    Integrable (fun v : VelSpace ↦ ‖v‖ ^ 2 * F v) := by
  refine (hF0.norm.add hF3.norm).mono'
    ((continuous_norm.pow 2).aestronglyMeasurable.mul hF0.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ‖v‖), abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
  nlinarith [abs_nonneg (F v), sq_le_one_add_cube (norm_nonneg v)]
private lemma integrable_coord_mul_coord {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (i j : Fin 3) :
    Integrable (fun v : VelSpace ↦ F v * v i * v j) := by
  have hci := (EuclideanSpace.proj i : VelSpace →L[ℝ] ℝ).continuous
  have hcj := (EuclideanSpace.proj j : VelSpace →L[ℝ] ℝ).continuous
  refine (integrable_norm_sq_mul hF0 hF3).norm.mono'
    ((hF0.aestronglyMeasurable.mul hci.aestronglyMeasurable).mul hcj.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ‖v‖)]
  have hij : |v i| * |v j| ≤ ‖v‖ ^ 2 := by
    simpa [sq] using mul_le_mul (abs_coord_le_norm v i) (abs_coord_le_norm v j)
      (abs_nonneg _) (norm_nonneg _)
  nlinarith [abs_nonneg (F v)]
private lemma integrable_contracted3 {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) :
    Integrable (fun v : VelSpace ↦ (F v * ‖v‖ ^ 2) • v) := by
  refine hF3.norm.mono'
    ((hF0.aestronglyMeasurable.mul (continuous_norm.pow 2).aestronglyMeasurable).smul
      continuous_id.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ‖v‖), abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
  ring_nf; rfl
private lemma integrable_coord_contracted3 {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (i : Fin 3) :
    Integrable (fun v : VelSpace ↦ F v * ‖v‖ ^ 2 * v i) := by
  simpa [mul_assoc] using (EuclideanSpace.proj i : VelSpace →L[ℝ] ℝ).integrable_comp
    (integrable_contracted3 hF0 hF3)
private lemma velSpace_integral_apply {g : VelSpace → VelSpace} (hg : Integrable g) (i : Fin 3) :
    (∫ v : VelSpace, g v) i = ∫ v : VelSpace, g v i :=
  ((EuclideanSpace.proj i : VelSpace →L[ℝ] ℝ).integral_comp_comm hg).symm

/-- Zeroth raw moment equals `numberDensity`. -/
theorem rawMoment0_eq_numberDensity (F : VelSpace → ℝ) : rawMoment0 F = numberDensity F := by
  rw [rawMoment0_def, numberDensity_def]
/-- `numberDensity` equals `rawMoment0`. -/
theorem numberDensity_eq_rawMoment0 (F : VelSpace → ℝ) : numberDensity F = rawMoment0 F := by
  rw [numberDensity_def, rawMoment0_def]
/-- Expressing `bulkVelocity` in terms of `rawMoment0` and `rawMoment1`. -/
theorem bulkVelocity_eq_of_moments (F : VelSpace → ℝ) :
    bulkVelocity F = (rawMoment0 F)⁻¹ • rawMoment1 F := by
  rw [bulkVelocity_def, numberDensity_eq_rawMoment0, rawMoment1_def]
/-- First raw moment equals `numberDensity F • bulkVelocity F` whenever `numberDensity F ≠ 0`. -/
theorem rawMoment1_eq_smul_bulkVelocity {F : VelSpace → ℝ} (hn : numberDensity F ≠ 0) :
    rawMoment1 F = numberDensity F • bulkVelocity F := by
  rw [bulkVelocity_def, smul_smul, mul_inv_cancel₀ hn, one_smul, rawMoment1_def]

private lemma integral_norm_sq_mul_eq_trace {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) :
    (∫ v : VelSpace, ‖v‖ ^ 2 * F v) = Matrix.trace (rawMoment2 F) := by
  have heq : (fun v : VelSpace ↦ ‖v‖ ^ 2 * F v) = fun v ↦ ∑ i : Fin 3, F v * v i * v i := by
    ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ (fun i _ ↦ integrable_coord_mul_coord hF0 hF3 i i)]
  rfl
private lemma integrable_inner_mul {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (w : VelSpace) :
    Integrable (fun v : VelSpace ↦ ⟪v, w⟫_ℝ * F v) := by
  have heq : (fun v : VelSpace ↦ ⟪v, w⟫_ℝ * F v) = fun v ↦ (innerSL ℝ w) (F v • v) := by
    ext v; simp [real_inner_comm, mul_comm]
  rw [heq]; exact (innerSL ℝ w).integrable_comp (integrable_smul_vel hF0 hF3)
private lemma integral_inner_mul_eq {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (w : VelSpace) :
    (∫ v : VelSpace, ⟪v, w⟫_ℝ * F v) = ⟪rawMoment1 F, w⟫_ℝ := by
  have heq : (fun v : VelSpace ↦ ⟪v, w⟫_ℝ * F v) = fun v ↦ (innerSL ℝ w) (F v • v) := by
    ext v; simp [real_inner_comm, mul_comm]
  rw [heq, (innerSL ℝ w).integral_comp_comm (integrable_smul_vel hF0 hF3)]
  simp [rawMoment1_def, real_inner_comm]
private lemma integral_sub_norm_sq_mul {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (u : VelSpace) :
    (∫ v : VelSpace, ‖v - u‖ ^ 2 * F v) =
      Matrix.trace (rawMoment2 F) - 2 * ⟪rawMoment1 F, u⟫_ℝ + ‖u‖ ^ 2 * rawMoment0 F := by
  have hi1 := integrable_norm_sq_mul hF0 hF3
  have hi2 := (integrable_inner_mul hF0 hF3 u).const_mul 2
  have hi3 := hF0.const_mul (‖u‖ ^ 2)
  have heq : (fun v : VelSpace ↦ ‖v - u‖ ^ 2 * F v) =
      fun v ↦ (‖v‖ ^ 2 * F v - 2 * (⟪v, u⟫_ℝ * F v)) + ‖u‖ ^ 2 * F v := by
    ext v; rw [norm_sub_sq_real]; ring
  rw [heq, integral_add (integrable_sub' hi1 hi2) hi3, integral_sub hi1 hi2, integral_const_mul,
    integral_const_mul, integral_norm_sq_mul_eq_trace hF0 hF3, integral_inner_mul_eq hF0 hF3 u,
    rawMoment0_def]

/-- Division-free relation between `pressure`, `Matrix.trace (rawMoment2 F)`, and `bulkVelocity`. -/
theorem three_mul_pressure_eq (m : ℝ) {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (hn : numberDensity F ≠ 0) :
    3 * pressure m F =
      m * (Matrix.trace (rawMoment2 F) - numberDensity F * ‖bulkVelocity F‖ ^ 2) := by
  rw [pressure_def, integral_sub_norm_sq_mul hF0 hF3 (bulkVelocity F),
    rawMoment1_eq_smul_bulkVelocity hn, real_inner_smul_left, real_inner_self_eq_norm_sq,
    rawMoment0_eq_numberDensity]; ring

/-- Trace of the second raw moment in terms of `numberDensity`, `bulkVelocity`, and `pressure`. -/
theorem trace_rawMoment2_eq {m : ℝ} {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (hn : numberDensity F ≠ 0)
    (hm : m ≠ 0) :
    Matrix.trace (rawMoment2 F) =
      numberDensity F * ‖bulkVelocity F‖ ^ 2 + 3 * pressure m F / m := by
  have h := three_mul_pressure_eq m hF0 hF3 hn; field_simp [hm] at h ⊢; linarith

/-- Trace of the second raw moment via `numberDensity`, `bulkVelocity`, and `temperature`. -/
theorem trace_rawMoment2_eq_temperature {m R : ℝ} {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (hn : numberDensity F ≠ 0)
    (hm : m ≠ 0) (hR : R ≠ 0) :
    Matrix.trace (rawMoment2 F) =
      numberDensity F * (‖bulkVelocity F‖ ^ 2 + 3 * R * temperature m R F) := by
  rw [trace_rawMoment2_eq hF0 hF3 hn hm, temperature_def]; field_simp [hm, hR, hn]

/-- Exact inversion formula expressing `pressure` in terms of raw moments up to order two. -/
theorem pressure_eq_of_moments (m : ℝ) {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (hn : rawMoment0 F ≠ 0) :
    pressure m F =
      (m / 3) * Matrix.trace (rawMoment2 F) - (m / 3) * (‖rawMoment1 F‖ ^ 2 / rawMoment0 F) := by
  have hn' : numberDensity F ≠ 0 := by rwa [numberDensity_eq_rawMoment0]
  have h := three_mul_pressure_eq m hF0 hF3 hn'
  have hu : numberDensity F * ‖bulkVelocity F‖ ^ 2 = ‖rawMoment1 F‖ ^ 2 / rawMoment0 F := by
    rw [bulkVelocity_eq_of_moments, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      numberDensity_eq_rawMoment0]; field_simp [hn]
  rw [hu] at h; linarith

private lemma centered_cubic_coord_eq (F : VelSpace → ℝ) (u : VelSpace) (i : Fin 3) (v : VelSpace) :
    (‖v - u‖ ^ 2 * F v) * (v i - u i) =
      ((F v * ‖v‖ ^ 2 * v i - u i * (‖v‖ ^ 2 * F v)) -
        2 * ∑ j : Fin 3, u j * (F v * v i * v j)) +
      ((2 * u i * (⟪v, u⟫_ℝ * F v) + ‖u‖ ^ 2 * (F v * v i)) - (‖u‖ ^ 2 * u i) * F v) := by
  rw [norm_sub_sq_real, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma integrable_centered_cubic_coord {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (u : VelSpace) (i : Fin 3) :
    Integrable (fun v : VelSpace ↦ (‖v - u‖ ^ 2 * F v) * (v i - u i)) := by
  simp_rw [centered_cubic_coord_eq]
  have h1 := integrable_sub' (integrable_coord_contracted3 hF0 hF3 i)
    ((integrable_norm_sq_mul hF0 hF3).const_mul (u i))
  have h2 := (integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_coord_mul_coord hF0 hF3 i j).const_mul (u j)).const_mul 2
  have h3 := integrable_add' ((integrable_inner_mul hF0 hF3 u).const_mul (2 * u i))
    ((integrable_coord_mul hF0 hF3 i).const_mul (‖u‖ ^ 2))
  exact integrable_add' (integrable_sub' h1 h2) (integrable_sub' h3 (hF0.const_mul (‖u‖ ^ 2 * u i)))
private lemma integral_centered_cubic_coord {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (u : VelSpace) (i : Fin 3) :
    (∫ v : VelSpace, (‖v - u‖ ^ 2 * F v) * (v i - u i)) =
      rawContractedMoment3 F i - Matrix.trace (rawMoment2 F) * u i -
        2 * (rawMoment2 F *ᵥ u.ofLp) i + 2 * ⟪rawMoment1 F, u⟫_ℝ * u i +
        ‖u‖ ^ 2 * rawMoment1 F i - ‖u‖ ^ 2 * u i * rawMoment0 F := by
  have hA := integrable_coord_contracted3 hF0 hF3 i
  have hB := (integrable_norm_sq_mul hF0 hF3).const_mul (u i)
  have hC := (integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_coord_mul_coord hF0 hF3 i j).const_mul (u j)).const_mul 2
  have hD := (integrable_inner_mul hF0 hF3 u).const_mul (2 * u i)
  have hE := (integrable_coord_mul hF0 hF3 i).const_mul (‖u‖ ^ 2)
  have hG := hF0.const_mul (‖u‖ ^ 2 * u i)
  simp_rw [centered_cubic_coord_eq]
  rw [integral_add (integrable_sub' (integrable_sub' hA hB) hC)
      (integrable_sub' (integrable_add' hD hE) hG),
    integral_sub (integrable_sub' hA hB) hC, integral_sub hA hB,
    integral_sub (integrable_add' hD hE) hG, integral_add hD hE, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun j _ ↦
      (integrable_coord_mul_coord hF0 hF3 i j).const_mul (u j)),
    integral_norm_sq_mul_eq_trace hF0 hF3, integral_inner_mul_eq hF0 hF3 u, rawMoment0_def]
  have hm3 : (∫ v : VelSpace, F v * ‖v‖ ^ 2 * v i) = rawContractedMoment3 F i := by
    rw [rawContractedMoment3_def, velSpace_integral_apply (integrable_contracted3 hF0 hF3) i]; simp
  have hm1 : (∫ v : VelSpace, F v * v i) = rawMoment1 F i := by
    rw [rawMoment1_def, velSpace_integral_apply (integrable_smul_vel hF0 hF3) i]; simp
  have hm2 : (∑ j : Fin 3, ∫ v : VelSpace, u j * (F v * v i * v j)) =
      (rawMoment2 F *ᵥ u.ofLp) i := by
    simp only [Matrix.mulVec, dotProduct, rawMoment2_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, mul_comm]
  rw [hm3, hm1, hm2]; ring
private lemma integrable_centered_cubic {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (u : VelSpace) :
    Integrable (fun v : VelSpace ↦ (‖v - u‖ ^ 2 * F v) • (v - u)) := by
  have heq : (fun v : VelSpace ↦ (‖v - u‖ ^ 2 * F v) • (v - u)) =
      fun v ↦ ∑ i : Fin 3, ((‖v - u‖ ^ 2 * F v) * (v i - u i)) • EuclideanSpace.single i 1 := by
    ext v j; rw [Fin.sum_univ_three]; fin_cases j <;> simp [EuclideanSpace.single]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_centered_cubic_coord hF0 hF3 u i).smul_const _

/-- Repaired exact cubic raw-moment identity relating `rawContractedMoment3`, `rawMoment2`,
`numberDensity`, `bulkVelocity`, `pressure`, and `heatFlux`. -/
theorem rawContractedMoment3_identity {m : ℝ} {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (hn : numberDensity F ≠ 0)
    (hm : m ≠ 0) :
    numberDensity F • (‖bulkVelocity F‖ ^ 2 • bulkVelocity F) -
        2 • toLp 2 (rawMoment2 F *ᵥ (bulkVelocity F).ofLp) + rawContractedMoment3 F =
      (2 / m) • heatFlux m F + (3 * pressure m F / m) • bulkVelocity F := by
  ext i
  have hm2 : (2 / m) * (m / 2) = 1 := by field_simp [hm]
  have hq : ((2 / m) • heatFlux m F) i =
      ∫ v : VelSpace, (‖v - bulkVelocity F‖ ^ 2 * F v) * (v i - bulkVelocity F i) := by
    rw [heatFlux_def, smul_smul, hm2, one_smul,
      velSpace_integral_apply (integrable_centered_cubic hF0 hF3 (bulkVelocity F)) i]; rfl
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul] at hq ⊢
  rw [ofLp_toLp, hq, integral_centered_cubic_coord hF0 hF3 (bulkVelocity F) i,
    trace_rawMoment2_eq hF0 hF3 hn hm, rawMoment1_eq_smul_bulkVelocity hn,
    real_inner_smul_left, real_inner_self_eq_norm_sq, rawMoment0_eq_numberDensity,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Repaired exact inversion formula expressing `heatFlux m F` in terms of raw moments. -/
theorem heatFlux_eq_of_moments (m : ℝ) {F : VelSpace → ℝ} (hF0 : Integrable F)
    (hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v)) (hn : rawMoment0 F ≠ 0) :
    heatFlux m F =
      (-(3 / 2) * ((m / 3) * Matrix.trace (rawMoment2 F) -
          (m / 3) * (‖rawMoment1 F‖ ^ 2 / rawMoment0 F))) • ((rawMoment0 F)⁻¹ • rawMoment1 F) +
        (m / 2) • rawContractedMoment3 F +
        ((m / 2) * rawMoment0 F * ‖bulkVelocity F‖ ^ 2) • bulkVelocity F -
        m • toLp 2 (rawMoment2 F *ᵥ (bulkVelocity F).ofLp) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [heatFlux_def]
  · have hn' : numberDensity F ≠ 0 := by rwa [numberDensity_eq_rawMoment0]
    have hid := rawContractedMoment3_identity hF0 hF3 hn' hm
    rw [← pressure_eq_of_moments m hF0 hF3 hn, ← bulkVelocity_eq_of_moments,
      ← numberDensity_eq_rawMoment0]
    ext i
    have hidi := congrArg (fun x : VelSpace ↦ x i) hid
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat] at hidi ⊢
    rw [ofLp_toLp] at hidi ⊢; field_simp [hm] at hidi ⊢; linarith

/-! ### 3. Nonlinear Shakhov Collision Operator and Global Maxwellian Equilibrium -/

/-- Dimensionless Prandtl number $\mathrm{Pr} = \tau_{\mathrm{fast}} / \tau_{\mathrm{slow}}$. -/
def prandtlNumber (τFast τSlow : ℝ) : ℝ := τFast / τSlow
/-- Defining formula for `prandtlNumber`. -/
theorem prandtlNumber_def (τFast τSlow : ℝ) : prandtlNumber τFast τSlow = τFast / τSlow := by
  unfold prandtlNumber; rfl
/-- Dimensionless Shakhov parameter $r = 1 - \mathrm{Pr}$. -/
def shakhovParamR (Pr : ℝ) : ℝ := 1 - Pr
/-- Defining formula for `shakhovParamR`. -/
theorem shakhovParamR_def (Pr : ℝ) : shakhovParamR Pr = 1 - Pr := by unfold shakhovParamR; rfl

/-- Local three-dimensional Maxwellian distribution. -/
def localMaxwellian (R n T : ℝ) (u v : VelSpace) : ℝ :=
  n * (2 * Real.pi * R * T) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T))
/-- Defining formula for `localMaxwellian`. -/
theorem localMaxwellian_def (R n T : ℝ) (u v : VelSpace) :
    localMaxwellian R n T u v =
      n * (2 * Real.pi * R * T) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T)) := by
  unfold localMaxwellian; rfl

/-- Nonlinear Shakhov S-model collision operator $Q_{fs}[F](\mathbf{v})$. -/
def shakhovCollision (m R Pr : ℝ) (F : VelSpace → ℝ) (v : VelSpace) : ℝ :=
  F v - localMaxwellian R (numberDensity F) (temperature m R F) (bulkVelocity F) v *
    (1 + (1 - Pr) *
      (⟪heatFlux m F, v - bulkVelocity F⟫_ℝ / (R * pressure m F * temperature m R F)) *
      (‖v - bulkVelocity F‖ ^ 2 / (5 * R * temperature m R F) - 1))
/-- Defining formula for `shakhovCollision`. -/
theorem shakhovCollision_def (m R Pr : ℝ) (F : VelSpace → ℝ) (v : VelSpace) :
    shakhovCollision m R Pr F v =
      F v - localMaxwellian R (numberDensity F) (temperature m R F) (bulkVelocity F) v *
        (1 + (1 - Pr) *
          (⟪heatFlux m F, v - bulkVelocity F⟫_ℝ / (R * pressure m F * temperature m R F)) *
          (‖v - bulkVelocity F‖ ^ 2 / (5 * R * temperature m R F) - 1)) := by
  unfold shakhovCollision; rfl

/-- Global stationary Maxwellian distribution $F_0^{\mathrm{eq}}(\mathbf{v})$ with zero drift. -/
def globalMaxwellian (R n₀ T₀ : ℝ) (v : VelSpace) : ℝ := localMaxwellian R n₀ T₀ 0 v
/-- Defining formula for `globalMaxwellian`. -/
theorem globalMaxwellian_def (R n₀ T₀ : ℝ) :
    globalMaxwellian R n₀ T₀ = localMaxwellian R n₀ T₀ 0 := by unfold globalMaxwellian; rfl
/-- Explicit Gaussian formula for `globalMaxwellian`. -/
theorem globalMaxwellian_apply (R n₀ T₀ : ℝ) (v : VelSpace) :
    globalMaxwellian R n₀ T₀ v =
      n₀ * (2 * Real.pi * R * T₀) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * R * T₀)) := by
  simp [globalMaxwellian_def, localMaxwellian_def]

/-- Thermal velocity scale $v_{\mathrm{thermal}} = \sqrt{R T_0}$. -/
def thermalVelocity (R T₀ : ℝ) : ℝ := Real.sqrt (R * T₀)
/-- Defining formula for `thermalVelocity`. -/
theorem thermalVelocity_def (R T₀ : ℝ) : thermalVelocity R T₀ = Real.sqrt (R * T₀) := by
  unfold thermalVelocity; rfl

private lemma rpow_two_pi_mul_sq {σ : ℝ} (hσ : 0 < σ) :
    (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ) / 2) = (σ ^ 3)⁻¹ * (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.mul_rpow h2pi.le (sq_nonneg σ), ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
    show (2 : ℕ) * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) from by norm_num,
    Real.rpow_neg hσ.le, Real.rpow_natCast, mul_comm]

/-- Rescaling identity expressing `localMaxwellian` in terms of `gaussDensity3D`. -/
theorem localMaxwellian_eq_gaussDensity3D {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (n : ℝ)
    (u v : VelSpace) :
    localMaxwellian R n T u v =
      n * ((Real.sqrt (R * T)) ^ 3)⁻¹ *
        gaussDensity3D ((Real.sqrt (R * T))⁻¹ • (v - u)) := by
  set σ := Real.sqrt (R * T)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hR hT)
  have hRT : R * T = σ ^ 2 := (Real.sq_sqrt (mul_pos hR hT).le).symm
  rw [localMaxwellian_def, gaussDensity3D_def, mul_assoc (2 * Real.pi) R T, mul_assoc (2 : ℝ) R T,
    hRT, rpow_two_pi_mul_sq hσ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), mul_pow,
    inv_pow]
  have hexp : -((σ ^ 2)⁻¹ * ‖v - u‖ ^ 2) / 2 = -‖v - u‖ ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
  rw [hexp]; ring

private lemma integrable_comp_smul_velSpace {E : Type*} [NormedAddCommGroup E]
    {F : VelSpace → E} (hF : Integrable F) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun w : VelSpace ↦ F (c • w)) := by
  let e : VelSpace ≃ᵐ VelSpace := (Homeomorph.smul (Units.mk0 c hc)).toMeasurableEquiv
  have he : (e : VelSpace → VelSpace) = fun x ↦ c • x := rfl
  have hmap : Measure.map e volume = ENNReal.ofReal (|c| ^ 3)⁻¹ • (volume : Measure VelSpace) := by
    rw [he]; simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (volume : Measure VelSpace) hc
  have hint : Integrable F (Measure.map e volume) := by
    rw [hmap]; exact hF.smul_measure ENNReal.ofReal_ne_top
  exact e.measurableEmbedding.integrable_map_iff.mp hint
private lemma integral_velSpace_eq_zero_of_odd {g : VelSpace → VelSpace}
    (hodd : ∀ v : VelSpace, g (-v) = -g v) : (∫ v : VelSpace, g v) = 0 := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure VelSpace)).integral_comp
    (Homeomorph.neg VelSpace).toMeasurableEquiv.measurableEmbedding g
  change (∫ x : VelSpace, g (-x)) = ∫ x : VelSpace, g x at hneg
  simp_rw [hodd] at hneg; rw [integral_neg] at hneg
  ext i; have hi := congrArg (fun z : VelSpace ↦ z i) hneg
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢; linarith
private lemma memLp_norm_pow_three_velMeasure :
    MemLp (fun w : VelSpace ↦ ‖w‖ ^ 3) 2 velMeasure := by
  refine (memLp_two_iff_integrable_sq (continuous_norm.pow 3).aestronglyMeasurable).mpr ?_
  have heq : (fun x : VelSpace ↦ (‖x‖ ^ 3) ^ 2) =
      fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (w i) ^ 2 * (w j) ^ 2 * (w k) ^ 2 := by
    ext w; rw [show (‖w‖ ^ 3) ^ 2 = (‖w‖ ^ 2) ^ 3 from by ring, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]; ring
  change Integrable (fun x : VelSpace ↦ (‖x‖ ^ 3) ^ 2) velMeasure; rw [heq]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hp : (fun w : VelSpace ↦ (w i) ^ 2 * (w j) ^ 2 * (w k) ^ 2) =
      fun w ↦ ∏ l : Fin 3, (w l) ^
        ((if l = i then 2 else 0) + (if l = j then 2 else 0) + (if l = k then 2 else 0)) := by
    ext w; rw [Fin.prod_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte] <;> ring
  rw [hp]; exact integrable_coord_pow_prod_velMeasure _
private lemma integrable_norm_cube_gaussDensity3D :
    Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * gaussDensity3D w) :=
  ((integrable_velMeasure_iff (fun w : VelSpace ↦ ‖w‖ ^ 3)).mp
    (memLp_norm_pow_three_velMeasure.integrable one_le_two)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Every `localMaxwellian` with $R > 0$ and $T > 0$ is Lebesgue-integrable on `VelSpace`. -/
theorem integrable_localMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (n : ℝ) (u : VelSpace) :
    Integrable (localMaxwellian R n T u) := by
  have hσ : 0 < Real.sqrt (R * T) := Real.sqrt_pos.mpr (mul_pos hR hT)
  rw [funext (localMaxwellian_eq_gaussDensity3D hR hT n u)]
  exact ((integrable_comp_smul_velSpace integrable_gaussDensity3D
    (inv_ne_zero hσ.ne')).comp_sub_right u).const_mul _

/-- Every `localMaxwellian` with $R > 0$ and $T > 0$ has integrable third velocity moment. -/
theorem integrable_norm_cube_localMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (n : ℝ)
    (u : VelSpace) :
    Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * localMaxwellian R n T u v) := by
  set σ := Real.sqrt (R * T)
  have hσ_eq : Real.sqrt (R * T) = σ := rfl
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hR hT)
  have h0 := (integrable_comp_smul_velSpace integrable_gaussDensity3D
    (inv_ne_zero hσ.ne')).comp_sub_right u
  have h3 : Integrable (fun v : VelSpace ↦ ‖v - u‖ ^ 3 * gaussDensity3D (σ⁻¹ • (v - u))) := by
    refine (((integrable_comp_smul_velSpace integrable_norm_cube_gaussDensity3D
      (inv_ne_zero hσ.ne')).comp_sub_right u).const_mul (σ ^ 3)).congr
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), mul_pow, inv_pow]
    field_simp [hσ.ne']
  refine (((h3.const_mul 4).add (h0.const_mul (4 * ‖u‖ ^ 3))).const_mul
      |n * (σ ^ 3)⁻¹|).mono'
    ((continuous_norm.pow 3).aestronglyMeasurable.mul
      (integrable_localMaxwellian hR hT n u).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [localMaxwellian_eq_gaussDensity3D hR hT n u v]
  simp only [hσ_eq, Pi.add_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (norm_nonneg v) 3), abs_of_nonneg (gaussDensity3D_nonneg _)]
  rw [← abs_mul]
  have h1 : ‖v‖ ^ 3 ≤ (‖v - u‖ + ‖u‖) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg v) (norm_le_norm_sub_add v u) 3
  have h2 : (‖v - u‖ + ‖u‖) ^ 3 ≤ 4 * ‖v - u‖ ^ 3 + 4 * ‖u‖ ^ 3 := by
    have : 0 ≤ (‖v - u‖ - ‖u‖) ^ 2 * (‖v - u‖ + ‖u‖) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [pow_nonneg (norm_nonneg (v - u)) 3, pow_nonneg (norm_nonneg u) 3]
  calc ‖v‖ ^ 3 * (|n * (σ ^ 3)⁻¹| * gaussDensity3D (σ⁻¹ • (v - u)))
      ≤ (4 * ‖v - u‖ ^ 3 + 4 * ‖u‖ ^ 3) * (|n * (σ ^ 3)⁻¹| * gaussDensity3D (σ⁻¹ • (v - u))) :=
        mul_le_mul_of_nonneg_right (h1.trans h2)
          (mul_nonneg (abs_nonneg _) (gaussDensity3D_nonneg _))
    _ = |n * (σ ^ 3)⁻¹| * (4 * (‖v - u‖ ^ 3 * gaussDensity3D (σ⁻¹ • (v - u))) +
          4 * ‖u‖ ^ 3 * gaussDensity3D (σ⁻¹ • (v - u))) := by ring

/-- `numberDensity` of `localMaxwellian R n T u` equals $n$ for $R > 0$ and $T > 0$. -/
theorem numberDensity_localMaxwellian {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (n : ℝ) (u : VelSpace) :
    numberDensity (localMaxwellian R n T u) = n := by
  have hσ : 0 < Real.sqrt (R * T) := Real.sqrt_pos.mpr (mul_pos hR hT)
  rw [numberDensity_def]; simp_rw [localMaxwellian_eq_gaussDensity3D hR hT n u]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := (volume : Measure VelSpace))
      (fun w : VelSpace ↦ gaussDensity3D ((Real.sqrt (R * T))⁻¹ • w)) u,
    Measure.integral_comp_inv_smul_of_nonneg volume gaussDensity3D hσ.le,
    finrank_euclideanSpace_fin, integral_gaussDensity3D, smul_eq_mul]; field_simp [hσ.ne']

/-- `bulkVelocity` of `localMaxwellian R n T u` equals $\mathbf{u}$ for $R > 0$, $n \neq 0$,
$T > 0$. -/
theorem bulkVelocity_localMaxwellian {R n T : ℝ} (hR : 0 < R) (hn : n ≠ 0) (hT : 0 < T)
    (u : VelSpace) : bulkVelocity (localMaxwellian R n T u) = u := by
  rw [bulkVelocity_def, numberDensity_localMaxwellian hR hT n u]
  have hshift : (∫ v : VelSpace, localMaxwellian R n T u v • v) =
      ∫ w : VelSpace, localMaxwellian R n T 0 w • (w + u) := by
    rw [← integral_sub_right_eq_self (μ := (volume : Measure VelSpace))
      (fun w : VelSpace ↦ localMaxwellian R n T 0 w • (w + u)) u]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [localMaxwellian_def])
  have h0int := integrable_localMaxwellian hR hT n 0
  have h3int := integrable_norm_cube_localMaxwellian hR hT n 0
  have hsplit : (∫ w : VelSpace, localMaxwellian R n T 0 w • (w + u)) =
      (∫ w : VelSpace, localMaxwellian R n T 0 w • w) +
        (∫ w : VelSpace, localMaxwellian R n T 0 w) • u := by
    simp_rw [smul_add]
    rw [integral_add (integrable_smul_vel h0int h3int) (h0int.smul_const u), integral_smul_const]
  have hodd : (∫ w : VelSpace, localMaxwellian R n T 0 w • w) = 0 :=
    integral_velSpace_eq_zero_of_odd fun v ↦ by ext i; simp [localMaxwellian_def]
  rw [hshift, hsplit, hodd, zero_add, ← numberDensity_def,
    numberDensity_localMaxwellian hR hT n 0, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- `pressure` of `localMaxwellian R n T u` equals $m R n T$ for $R > 0$, $n \neq 0$, $T > 0$. -/
theorem pressure_localMaxwellian (m : ℝ) {R n T : ℝ} (hR : 0 < R) (hn : n ≠ 0) (hT : 0 < T)
    (u : VelSpace) : pressure m (localMaxwellian R n T u) = m * R * n * T := by
  set σ := Real.sqrt (R * T)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hR hT)
  have hσ2 : σ ^ 2 = R * T := Real.sq_sqrt (mul_pos hR hT).le
  rw [pressure_def, bulkVelocity_localMaxwellian hR hn hT u]
  have hshift : (∫ v : VelSpace, ‖v - u‖ ^ 2 * localMaxwellian R n T u v) =
      n * (σ ^ 3)⁻¹ * ∫ w : VelSpace, ‖w‖ ^ 2 * gaussDensity3D (σ⁻¹ • w) := by
    have h1 : (fun v : VelSpace ↦ ‖v - u‖ ^ 2 * localMaxwellian R n T u v) =
        fun v ↦ (n * (σ ^ 3)⁻¹) * (‖v - u‖ ^ 2 * gaussDensity3D (σ⁻¹ • (v - u))) := by
      ext v; rw [localMaxwellian_eq_gaussDensity3D hR hT n u v]; ring
    rw [h1, integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure VelSpace))
      (fun w : VelSpace ↦ ‖w‖ ^ 2 * gaussDensity3D (σ⁻¹ • w)) u]
  have hscale : (∫ w : VelSpace, ‖w‖ ^ 2 * gaussDensity3D (σ⁻¹ • w)) =
      σ ^ 5 * ∫ z : VelSpace, ‖z‖ ^ 2 ∂velMeasure := by
    have hfun : (fun w : VelSpace ↦ ‖w‖ ^ 2 * gaussDensity3D (σ⁻¹ • w)) =
        fun w ↦ σ ^ 2 * (gaussDensity3D (σ⁻¹ • w) * ‖σ⁻¹ • w‖ ^ 2) := by
      ext w; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), mul_pow, inv_pow]
      field_simp [hσ.ne']
    rw [hfun, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun z : VelSpace ↦ gaussDensity3D z * ‖z‖ ^ 2) hσ.le, finrank_euclideanSpace_fin,
      smul_eq_mul, ← integral_velMeasure_real]; ring
  rw [hshift, hscale, integral_norm_sq_velMeasure]
  have hpow : (σ ^ 3)⁻¹ * σ ^ 5 = R * T := by rw [← hσ2]; field_simp [hσ.ne']
  calc (m / 3) * (n * (σ ^ 3)⁻¹ * (σ ^ 5 * 3)) = m * n * ((σ ^ 3)⁻¹ * σ ^ 5) := by ring
    _ = m * R * n * T := by rw [hpow]; ring

/-- `heatFlux` of `localMaxwellian R n T u` vanishes identically for $R > 0$, $n \neq 0$,
$T > 0$. -/
theorem heatFlux_localMaxwellian (m : ℝ) {R n T : ℝ} (hR : 0 < R) (hn : n ≠ 0) (hT : 0 < T)
    (u : VelSpace) : heatFlux m (localMaxwellian R n T u) = 0 := by
  rw [heatFlux_def, bulkVelocity_localMaxwellian hR hn hT u]
  have hshift : (∫ v : VelSpace, (‖v - u‖ ^ 2 * localMaxwellian R n T u v) • (v - u)) =
      ∫ w : VelSpace, (‖w‖ ^ 2 * localMaxwellian R n T 0 w) • w := by
    rw [← integral_sub_right_eq_self (μ := (volume : Measure VelSpace))
      (fun w : VelSpace ↦ (‖w‖ ^ 2 * localMaxwellian R n T 0 w) • w) u]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [localMaxwellian_def])
  have hodd : (∫ w : VelSpace, (‖w‖ ^ 2 * localMaxwellian R n T 0 w) • w) = 0 :=
    integral_velSpace_eq_zero_of_odd fun v ↦ by ext i; simp [localMaxwellian_def]
  rw [hshift, hodd, smul_zero]

/-- `temperature` of `localMaxwellian R n T u` equals $T$ for $m \neq 0$, $R > 0$, $n \neq 0$,
$T > 0$. -/
theorem temperature_localMaxwellian {m R n T : ℝ} (hm : m ≠ 0) (hR : 0 < R) (hn : n ≠ 0)
    (hT : 0 < T) (u : VelSpace) : temperature m R (localMaxwellian R n T u) = T := by
  rw [temperature_def, pressure_localMaxwellian m hR hn hT u,
    numberDensity_localMaxwellian hR hT n u]; field_simp [hm, hR.ne', hn]

/-- Shifted-Maxwellian counterexample ($n = 2$, $\mathbf{u} = \mathbf{e}_1$, $m = 1$, $p = 2$,
$\mathbf{q} = 0$) showing that omitting the factor `numberDensity F` on
`‖bulkVelocity F‖ ^ 2 • bulkVelocity F` falsifies the unscaled cubic moment relations. -/
theorem heatFlux_moment_paper_typo_counterexample :
    let e₁ : VelSpace := EuclideanSpace.single 0 1
    let F : VelSpace → ℝ := localMaxwellian 1 2 1 e₁
    Integrable F ∧ Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v) ∧
      numberDensity F = 2 ∧ bulkVelocity F = e₁ ∧ pressure 1 F = 2 ∧ heatFlux 1 F = 0 ∧
      ‖bulkVelocity F‖ ^ 2 • bulkVelocity F -
          2 • toLp 2 (rawMoment2 F *ᵥ (bulkVelocity F).ofLp) + rawContractedMoment3 F ≠
        (2 / (1 : ℝ)) • heatFlux 1 F + (3 * pressure 1 F / 2) • bulkVelocity F ∧
      ‖bulkVelocity F‖ ^ 2 • bulkVelocity F -
          2 • toLp 2 (rawMoment2 F *ᵥ (bulkVelocity F).ofLp) + rawContractedMoment3 F ≠
        (2 / (1 : ℝ)) • heatFlux 1 F + (3 * pressure 1 F / 1) • bulkVelocity F ∧
      (-(3 / 2) * ((1 / 3 : ℝ) * Matrix.trace (rawMoment2 F) -
          (1 / 3) * (‖rawMoment1 F‖ ^ 2 / rawMoment0 F))) • ((rawMoment0 F)⁻¹ • rawMoment1 F) +
        ((1 : ℝ) / 2) • rawContractedMoment3 F +
        (((1 : ℝ) / 2) * ‖bulkVelocity F‖ ^ 2) • bulkVelocity F -
        (1 : ℝ) • toLp 2 (rawMoment2 F *ᵥ (bulkVelocity F).ofLp) ≠ heatFlux 1 F := by
  intro e₁ F
  have hF0 : Integrable F := integrable_localMaxwellian zero_lt_one zero_lt_one 2 e₁
  have hF3 : Integrable (fun v : VelSpace ↦ ‖v‖ ^ 3 * F v) :=
    integrable_norm_cube_localMaxwellian zero_lt_one zero_lt_one 2 e₁
  have hn : numberDensity F = 2 := numberDensity_localMaxwellian zero_lt_one zero_lt_one 2 e₁
  have hu : bulkVelocity F = e₁ :=
    bulkVelocity_localMaxwellian zero_lt_one two_ne_zero zero_lt_one e₁
  have hp : pressure 1 F = 2 := by
    simpa using pressure_localMaxwellian 1 zero_lt_one two_ne_zero zero_lt_one e₁
  have hq : heatFlux 1 F = 0 := heatFlux_localMaxwellian 1 zero_lt_one two_ne_zero zero_lt_one e₁
  have he1_0 : e₁ 0 = 1 := by simp [e₁]
  have he1_norm : ‖e₁‖ ^ 2 = 1 := by simp [e₁]
  have hid := congrArg (fun z : VelSpace ↦ z 0)
    (rawContractedMoment3_identity (m := 1) hF0 hF3 (by rw [hn]; norm_num) one_ne_zero)
  simp only [hn, hu, hp, hq, he1_norm, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, nsmul_eq_mul, PiLp.zero_apply, he1_0] at hid
  refine ⟨hF0, hF3, hn, hu, hp, hq, fun hbad ↦ ?_, fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · have hb0 := congrArg (fun z : VelSpace ↦ z 0) hbad
    simp only [hu, hp, hq, he1_norm, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, PiLp.zero_apply, he1_0] at hb0; linarith
  · have hb0 := congrArg (fun z : VelSpace ↦ z 0) hbad
    simp only [hu, hp, hq, he1_norm, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, PiLp.zero_apply, he1_0] at hb0; linarith
  · have hm0 : rawMoment0 F ≠ 0 := by rw [rawMoment0_eq_numberDensity, hn]; norm_num
    have htrue := congrArg (fun z : VelSpace ↦ z 0) (heatFlux_eq_of_moments 1 hF0 hF3 hm0)
    have hb0 := congrArg (fun z : VelSpace ↦ z 0) hbad
    rw [rawMoment0_eq_numberDensity, hn] at htrue hb0
    simp only [hu, hq, he1_norm, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, he1_0] at htrue hb0; linarith

/-- `numberDensity` of the stationary `globalMaxwellian R n₀ T₀`. -/
theorem numberDensity_globalMaxwellian {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ : ℝ) :
    numberDensity (globalMaxwellian R n₀ T₀) = n₀ := numberDensity_localMaxwellian hR hT₀ n₀ 0
/-- `bulkVelocity` of the stationary `globalMaxwellian R n₀ T₀`. -/
theorem bulkVelocity_globalMaxwellian {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀) :
    bulkVelocity (globalMaxwellian R n₀ T₀) = 0 := bulkVelocity_localMaxwellian hR hn₀ hT₀ 0
/-- `pressure` of the stationary `globalMaxwellian R n₀ T₀`. -/
theorem pressure_globalMaxwellian (m : ℝ) {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0)
    (hT₀ : 0 < T₀) : pressure m (globalMaxwellian R n₀ T₀) = m * R * n₀ * T₀ :=
  pressure_localMaxwellian m hR hn₀ hT₀ 0
/-- `heatFlux` of the stationary `globalMaxwellian R n₀ T₀`. -/
theorem heatFlux_globalMaxwellian (m : ℝ) {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0)
    (hT₀ : 0 < T₀) : heatFlux m (globalMaxwellian R n₀ T₀) = 0 :=
  heatFlux_localMaxwellian m hR hn₀ hT₀ 0
/-- `temperature` of the stationary `globalMaxwellian R n₀ T₀`. -/
theorem temperature_globalMaxwellian {m R n₀ T₀ : ℝ} (hm : m ≠ 0) (hR : 0 < R) (hn₀ : n₀ ≠ 0)
    (hT₀ : 0 < T₀) : temperature m R (globalMaxwellian R n₀ T₀) = T₀ :=
  temperature_localMaxwellian hm hR hn₀ hT₀ 0
/-- Self-consistency of `localMaxwellian` evaluated at `globalMaxwellian`. -/
theorem localMaxwellian_globalMaxwellian_eq {m R n₀ T₀ : ℝ} (hm : m ≠ 0) (hR : 0 < R)
    (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀) :
    localMaxwellian R (numberDensity (globalMaxwellian R n₀ T₀))
      (temperature m R (globalMaxwellian R n₀ T₀))
      (bulkVelocity (globalMaxwellian R n₀ T₀)) = globalMaxwellian R n₀ T₀ := by
  rw [numberDensity_globalMaxwellian hR hT₀ n₀, temperature_globalMaxwellian hm hR hn₀ hT₀,
    bulkVelocity_globalMaxwellian hR hn₀ hT₀, globalMaxwellian_def]

/-- Every global Maxwellian with $m \neq 0$, $R > 0$, $n_0 \neq 0$, and $T_0 > 0$ is an exact
stationary collision equilibrium: $Q_{fs}[F_0^{\mathrm{eq}}](\mathbf{v}) = 0$. -/
theorem shakhovCollision_globalMaxwellian {m R : ℝ} (Pr : ℝ) {n₀ T₀ : ℝ} (hm : m ≠ 0)
    (hR : 0 < R) (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀) (v : VelSpace) :
    shakhovCollision m R Pr (globalMaxwellian R n₀ T₀) v = 0 := by
  rw [shakhovCollision_def, localMaxwellian_globalMaxwellian_eq hm hR hn₀ hT₀,
    heatFlux_globalMaxwellian m hR hn₀ hT₀, inner_zero_left, zero_div, mul_zero, zero_mul,
    add_zero, mul_one, sub_self]

/-- Zeroth raw velocity moment of `globalMaxwellian R n₀ T₀`. -/
theorem rawMoment0_globalMaxwellian {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ : ℝ) :
    rawMoment0 (globalMaxwellian R n₀ T₀) = n₀ := by
  rw [rawMoment0_eq_numberDensity, numberDensity_globalMaxwellian hR hT₀ n₀]
/-- First raw velocity moment of `globalMaxwellian R n₀ T₀`. -/
theorem rawMoment1_globalMaxwellian {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀) :
    rawMoment1 (globalMaxwellian R n₀ T₀) = 0 := by
  rw [rawMoment1_eq_smul_bulkVelocity (by rw [numberDensity_globalMaxwellian hR hT₀]; exact hn₀),
    bulkVelocity_globalMaxwellian hR hn₀ hT₀, smul_zero]
/-- Second raw velocity moment matrix of `globalMaxwellian R n₀ T₀`. -/
theorem rawMoment2_globalMaxwellian {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ : ℝ) :
    rawMoment2 (globalMaxwellian R n₀ T₀) = (R * n₀ * T₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  set σ := Real.sqrt (R * T₀)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hR hT₀)
  have hσ2 : σ ^ 2 = R * T₀ := Real.sq_sqrt (mul_pos hR hT₀).le
  ext i j; rw [rawMoment2_apply]
  have hfun : (fun v : VelSpace ↦ globalMaxwellian R n₀ T₀ v * v i * v j) =
      fun v ↦ (n₀ * (σ ^ 3)⁻¹ * σ ^ 2) *
        (gaussDensity3D (σ⁻¹ • v) * ((σ⁻¹ • v) i * (σ⁻¹ • v) j)) := by
    ext v; rw [globalMaxwellian_def, localMaxwellian_eq_gaussDensity3D hR hT₀ n₀ 0 v, sub_zero]
    change n₀ * (σ ^ 3)⁻¹ * gaussDensity3D (σ⁻¹ • v) * v i * v j = _
    simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hσ.ne']
  rw [hfun, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : VelSpace ↦ gaussDensity3D z * (z i * z j)) hσ.le, finrank_euclideanSpace_fin,
    smul_eq_mul, ← integral_velMeasure_real]
  have hij : (∫ z : VelSpace, z i * z j ∂velMeasure) = if i = j then 1 else 0 := by
    have hp : (fun z : VelSpace ↦ z i * z j) =
        fun z ↦ hermite3DFun (Pi.single i (1 : ℕ)) z * hermite3DFun (Pi.single j (1 : ℕ)) z := by
      ext z; have hs : ∀ k : Fin 3, hermite3DFun (Pi.single k (1 : ℕ)) z = z k := fun k ↦ by
        rw [hermite3DFun_def, Finset.prod_eq_single k
          (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (by simp), Pi.single_eq_same,
          eval_hermiteℝ_one]
      rw [hs i, hs j]
    rw [hp, integral_hermite3DFun_mul_velMeasure]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        Finset.prod_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (by simp),
        Pi.single_eq_same]; norm_num
    · have hne : (Pi.single i 1 : Fin 3 → ℕ) ≠ Pi.single j 1 := fun heq ↦ by
        have := congrFun heq i; simp [Pi.single_eq_same, Pi.single_eq_of_ne h] at this
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
  rw [hij, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · field_simp [hσ.ne']; rw [hσ2]; ring
  · simp
/-- Contracted third raw velocity moment of `globalMaxwellian R n₀ T₀`. -/
theorem rawContractedMoment3_globalMaxwellian {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0)
    (hT₀ : 0 < T₀) : rawContractedMoment3 (globalMaxwellian R n₀ T₀) = 0 := by
  have h := heatFlux_globalMaxwellian 1 hR hn₀ hT₀
  rw [globalMaxwellian_def] at h ⊢
  rw [heatFlux_def, bulkVelocity_localMaxwellian hR hn₀ hT₀ 0] at h
  have h1 : (∫ v : VelSpace, (‖v - 0‖ ^ 2 * localMaxwellian R n₀ T₀ 0 v) • (v - 0)) =
      rawContractedMoment3 (localMaxwellian R n₀ T₀ 0) := by
    rw [rawContractedMoment3_def]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [mul_comm])
  rw [h1] at h; exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-! ### 4. Rigorous First-Order $\varepsilon$-Linearization Around a Global Maxwellian -/

private lemma integrable_globalMaxwellian {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ : ℝ) :
    Integrable (globalMaxwellian R n₀ T₀) := integrable_localMaxwellian hR hT₀ n₀ 0
private lemma integrable_norm_cube_globalMaxwellian {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀)
    (n₀ : ℝ) : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * globalMaxwellian R n₀ T₀ w) :=
  integrable_norm_cube_localMaxwellian hR hT₀ n₀ 0
private lemma integrable_perturbed {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ ε : ℝ)
    {f : VelSpace → ℝ} (hf0 : Integrable f) :
    Integrable (fun w : VelSpace ↦ globalMaxwellian R n₀ T₀ w + ε * f w) :=
  integrable_add' (integrable_globalMaxwellian hR hT₀ n₀) (hf0.const_mul ε)
private lemma integrable_norm_cube_perturbed {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ ε : ℝ)
    {f : VelSpace → ℝ} (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * (globalMaxwellian R n₀ T₀ w + ε * f w)) := by
  have heq : (fun w : VelSpace ↦ ‖w‖ ^ 3 * (globalMaxwellian R n₀ T₀ w + ε * f w)) =
      fun w ↦ ‖w‖ ^ 3 * globalMaxwellian R n₀ T₀ w + ε * (‖w‖ ^ 3 * f w) := by ext w; ring
  rw [heq]
  exact integrable_add' (integrable_norm_cube_globalMaxwellian hR hT₀ n₀) (hf3.const_mul ε)
private lemma rawMoment0_perturbed {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ ε : ℝ)
    {f : VelSpace → ℝ} (hf0 : Integrable f) :
    rawMoment0 (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w) = n₀ + ε * rawMoment0 f := by
  rw [rawMoment0_def, integral_add (integrable_globalMaxwellian hR hT₀ n₀) (hf0.const_mul ε),
    integral_const_mul, ← rawMoment0_def, ← rawMoment0_def, rawMoment0_globalMaxwellian hR hT₀ n₀]
private lemma rawMoment1_perturbed {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀)
    (ε : ℝ) {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    rawMoment1 (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w) = ε • rawMoment1 f := by
  have heq : (fun w : VelSpace ↦ (globalMaxwellian R n₀ T₀ w + ε * f w) • w) =
      fun w ↦ globalMaxwellian R n₀ T₀ w • w + ε • (f w • w) := by
    ext w i; simp [add_mul, mul_assoc]
  rw [rawMoment1_def, heq,
    integral_add (integrable_smul_vel (integrable_globalMaxwellian hR hT₀ n₀)
      (integrable_norm_cube_globalMaxwellian hR hT₀ n₀))
      (integrable_smul' ε (integrable_smul_vel hf0 hf3)),
    integral_smul, ← rawMoment1_def, ← rawMoment1_def, rawMoment1_globalMaxwellian hR hn₀ hT₀,
    zero_add]
private lemma rawMoment2_perturbed {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ ε : ℝ)
    {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    rawMoment2 (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w) =
      (R * n₀ * T₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ε • rawMoment2 f := by
  ext i j
  have heq : (fun w : VelSpace ↦ (globalMaxwellian R n₀ T₀ w + ε * f w) * w i * w j) =
      fun w ↦ globalMaxwellian R n₀ T₀ w * w i * w j + ε * (f w * w i * w j) := by ext w; ring
  rw [rawMoment2_apply, heq,
    integral_add (integrable_coord_mul_coord (integrable_globalMaxwellian hR hT₀ n₀)
      (integrable_norm_cube_globalMaxwellian hR hT₀ n₀) i j)
      ((integrable_coord_mul_coord hf0 hf3 i j).const_mul ε),
    integral_const_mul, ← rawMoment2_apply, ← rawMoment2_apply,
    rawMoment2_globalMaxwellian hR hT₀ n₀]; simp [smul_eq_mul]
private lemma rawContractedMoment3_perturbed {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0)
    (hT₀ : 0 < T₀) (ε : ℝ) {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    rawContractedMoment3 (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w) =
      ε • rawContractedMoment3 f := by
  have heq : (fun w : VelSpace ↦ ((globalMaxwellian R n₀ T₀ w + ε * f w) * ‖w‖ ^ 2) • w) =
      fun w ↦ (globalMaxwellian R n₀ T₀ w * ‖w‖ ^ 2) • w + ε • ((f w * ‖w‖ ^ 2) • w) := by
    ext w i; simp [add_mul, mul_assoc]
  rw [rawContractedMoment3_def, heq,
    integral_add (integrable_contracted3 (integrable_globalMaxwellian hR hT₀ n₀)
      (integrable_norm_cube_globalMaxwellian hR hT₀ n₀))
      (integrable_smul' ε (integrable_contracted3 hf0 hf3)),
    integral_smul, ← rawContractedMoment3_def, ← rawContractedMoment3_def,
    rawContractedMoment3_globalMaxwellian hR hn₀ hT₀, zero_add]
private lemma hasDerivAt_linear_den (n₀ c : ℝ) : HasDerivAt (fun ε : ℝ ↦ n₀ + ε * c) c 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add n₀
private lemma hasDerivAt_alpha {n₀ : ℝ} (hn₀ : n₀ ≠ 0) (c : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ε / (n₀ + ε * c)) (1 / n₀) 0 := by
  have hq := (hasDerivAt_id (0 : ℝ)).div (hasDerivAt_linear_den n₀ c) (by simpa using hn₀)
  refine (show HasDerivAt (fun ε : ℝ ↦ ε / (n₀ + ε * c)) _ 0 from hq).congr_deriv ?_
  simp only [id_eq]; field_simp [hn₀]; ring
private lemma hasDerivAt_mul_of_eq_zero {H G : ℝ → ℝ} {H' x : ℝ} (hH : HasDerivAt H H' x)
    (hH0 : H x = 0) (hG : ContinuousAt G x) : HasDerivAt (fun t ↦ H t * G t) (H' * G x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hH ⊢
  have hadd : Tendsto (fun d : ℝ ↦ x + d) (𝓝[≠] 0) (𝓝 x) := by
    have h0 := (by fun_prop : Continuous fun d : ℝ ↦ x + d).tendsto 0
    rw [add_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  refine (hH.mul (hG.tendsto.comp hadd)).congr' (Eventually.of_forall fun _ ↦ ?_)
  simp [hH0, mul_assoc]

/-- First-order $\varepsilon$-derivative of `numberDensity` at $\varepsilon = 0$. -/
theorem hasDerivAt_numberDensity {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (n₀ : ℝ)
    {f : VelSpace → ℝ} (hf0 : Integrable f) :
    HasDerivAt (fun ε : ℝ ↦ numberDensity (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w))
      (rawMoment0 f) 0 := by
  have heq : (fun ε : ℝ ↦ numberDensity (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w)) =
      fun ε ↦ n₀ + ε * rawMoment0 f := by
    ext ε; rw [numberDensity_eq_rawMoment0, rawMoment0_perturbed hR hT₀ n₀ ε hf0]
  rw [heq]; exact hasDerivAt_linear_den n₀ (rawMoment0 f)

/-- First-order $\varepsilon$-derivative of `bulkVelocity` at $\varepsilon = 0$. -/
theorem hasDerivAt_bulkVelocity {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀)
    {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    HasDerivAt (fun ε : ℝ ↦ bulkVelocity (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w))
      ((1 / n₀) • rawMoment1 f) 0 := by
  have heq : (fun ε : ℝ ↦ bulkVelocity (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w)) =
      fun ε ↦ (ε / (n₀ + ε * rawMoment0 f)) • rawMoment1 f := by
    ext ε i; rw [bulkVelocity_eq_of_moments, rawMoment0_perturbed hR hT₀ n₀ ε hf0,
      rawMoment1_perturbed hR hn₀ hT₀ ε hf0 hf3]
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]; ring
  rw [heq]; exact (hasDerivAt_alpha hn₀ (rawMoment0 f)).smul_const (rawMoment1 f)

/-- First-order $\varepsilon$-derivative of `pressure` at $\varepsilon = 0$. -/
theorem hasDerivAt_pressure (m : ℝ) {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀)
    {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    HasDerivAt (fun ε : ℝ ↦ pressure m (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w))
      ((m / 3) * Matrix.trace (rawMoment2 f)) 0 := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ n₀ + ε * rawMoment0 f) 0 := by fun_prop
  have hne : ∀ᶠ ε : ℝ in 𝓝 0, n₀ + ε * rawMoment0 f ≠ 0 := hcont.eventually_ne (by simpa using hn₀)
  have hev : (fun ε : ℝ ↦ pressure m (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w)) =ᶠ[𝓝 0]
      fun ε ↦ (m / 3) * (3 * (R * n₀ * T₀) + ε * Matrix.trace (rawMoment2 f)) -
        (m / 3) * (ε ^ 2 * ‖rawMoment1 f‖ ^ 2 / (n₀ + ε * rawMoment0 f)) := by
    filter_upwards [hne] with ε hε
    have hm0 : rawMoment0 (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w) ≠ 0 := by
      rwa [rawMoment0_perturbed hR hT₀ n₀ ε hf0]
    rw [pressure_eq_of_moments m (integrable_perturbed hR hT₀ n₀ ε hf0)
        (integrable_norm_cube_perturbed hR hT₀ n₀ ε hf3) hm0,
      rawMoment0_perturbed hR hT₀ n₀ ε hf0, rawMoment1_perturbed hR hn₀ hT₀ ε hf0 hf3,
      rawMoment2_perturbed hR hT₀ n₀ ε hf0 hf3, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    simp [smul_eq_mul, mul_comm (3 : ℝ)]
  have hsq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ‖rawMoment1 f‖ ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖rawMoment1 f‖ ^ 2)
  have hq2 : HasDerivAt
      (fun ε : ℝ ↦ (m / 3) * (ε ^ 2 * ‖rawMoment1 f‖ ^ 2 / (n₀ + ε * rawMoment0 f))) 0 0 := by
    simpa [hn₀] using (hsq.div (hasDerivAt_linear_den n₀ (rawMoment0 f))
      (by simpa using hn₀)).const_mul (m / 3)
  have hlin :=
    (hasDerivAt_linear_den (3 * (R * n₀ * T₀)) (Matrix.trace (rawMoment2 f))).const_mul (m / 3)
  exact ((hlin.sub hq2).congr_deriv (sub_zero _)).congr_of_eventuallyEq hev

/-- First-order $\varepsilon$-derivative of `temperature` at $\varepsilon = 0$. -/
theorem hasDerivAt_temperature {m R n₀ T₀ : ℝ} (hm : m ≠ 0) (hR : 0 < R) (hn₀ : n₀ ≠ 0)
    (hT₀ : 0 < T₀) {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    HasDerivAt (fun ε : ℝ ↦ temperature m R (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w))
      ((Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / (3 * R * n₀)) 0 := by
  have hp := hasDerivAt_pressure m hR hn₀ hT₀ hf0 hf3
  have hn := (hasDerivAt_numberDensity hR hT₀ n₀ hf0).const_mul (m * R)
  have hp0 : pressure m (fun w ↦ globalMaxwellian R n₀ T₀ w + (0 : ℝ) * f w) =
      m * R * n₀ * T₀ := by simpa using pressure_globalMaxwellian m hR hn₀ hT₀
  have hn0 : m * R * numberDensity (fun w ↦ globalMaxwellian R n₀ T₀ w + (0 : ℝ) * f w) =
      m * R * n₀ := by simpa using congrArg (m * R * ·) (numberDensity_globalMaxwellian hR hT₀ n₀)
  have hdiv := hp.div hn (by rw [hn0]; exact mul_ne_zero (mul_ne_zero hm hR.ne') hn₀)
  rw [hp0, hn0] at hdiv
  refine (show HasDerivAt (fun ε : ℝ ↦
      temperature m R (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w)) _ 0 from hdiv).congr_deriv ?_
  field_simp [hm, hR.ne', hn₀]

/-- First-order $\varepsilon$-derivative of `heatFlux` at $\varepsilon = 0$. -/
theorem hasDerivAt_heatFlux (m : ℝ) {R n₀ T₀ : ℝ} (hR : 0 < R) (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀)
    {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) :
    HasDerivAt (fun ε : ℝ ↦ heatFlux m (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w))
      ((-(5 * m * R * T₀ / 2)) • rawMoment1 f + (m / 2) • rawContractedMoment3 f) 0 := by
  let Fε : ℝ → VelSpace → ℝ := fun ε w ↦ globalMaxwellian R n₀ T₀ w + ε * f w
  have hcont : ContinuousAt (fun ε : ℝ ↦ n₀ + ε * rawMoment0 f) 0 := by fun_prop
  have hne : ∀ᶠ ε : ℝ in 𝓝 0, n₀ + ε * rawMoment0 f ≠ 0 := hcont.eventually_ne (by simpa using hn₀)
  let α : ℝ → ℝ := fun ε ↦ ε / (n₀ + ε * rawMoment0 f)
  have hα0 : α 0 = 0 := by simp [α]
  have hα : HasDerivAt α (1 / n₀) 0 := hasDerivAt_alpha hn₀ (rawMoment0 f)
  have hp : HasDerivAt (fun ε : ℝ ↦ pressure m (Fε ε)) ((m / 3) * Matrix.trace (rawMoment2 f)) 0 :=
    hasDerivAt_pressure m hR hn₀ hT₀ hf0 hf3
  have hp0 : pressure m (Fε 0) = m * R * n₀ * T₀ := by
    simpa [Fε] using pressure_globalMaxwellian m hR hn₀ hT₀
  let K : ℝ → ℝ := fun ε ↦ -(3 / 2) * pressure m (Fε ε) +
    (m / 2) * (n₀ + ε * rawMoment0 f) * (α ε) ^ 2 * ‖rawMoment1 f‖ ^ 2 - m * (R * n₀ * T₀)
  have hev : (fun ε : ℝ ↦ heatFlux m (Fε ε)) =ᶠ[𝓝 0] fun ε ↦
      (α ε * K ε) • rawMoment1 f + (ε * (m / 2)) • rawContractedMoment3 f -
        (α ε * (m * ε)) • toLp 2 (rawMoment2 f *ᵥ (rawMoment1 f).ofLp) := by
    filter_upwards [hne] with ε hε
    have hm0 : rawMoment0 (Fε ε) ≠ 0 := by rwa [rawMoment0_perturbed hR hT₀ n₀ ε hf0]
    have hq := heatFlux_eq_of_moments m (integrable_perturbed hR hT₀ n₀ ε hf0)
      (integrable_norm_cube_perturbed hR hT₀ n₀ ε hf3) hm0
    rw [← pressure_eq_of_moments m (integrable_perturbed hR hT₀ n₀ ε hf0)
        (integrable_norm_cube_perturbed hR hT₀ n₀ ε hf3) hm0] at hq
    have hu : bulkVelocity (Fε ε) = α ε • rawMoment1 f := by
      rw [bulkVelocity_eq_of_moments, rawMoment0_perturbed hR hT₀ n₀ ε hf0,
        rawMoment1_perturbed hR hn₀ hT₀ ε hf0 hf3]
      ext i; simp only [α, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]; ring
    rw [hq, rawMoment0_perturbed hR hT₀ n₀ ε hf0, rawMoment1_perturbed hR hn₀ hT₀ ε hf0 hf3,
      rawContractedMoment3_perturbed hR hn₀ hT₀ ε hf0 hf3,
      rawMoment2_perturbed hR hT₀ n₀ ε hf0 hf3, hu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, ofLp_smul, α, K]; ring
  have hK : ContinuousAt K 0 :=
    ((continuousAt_const.mul hp.continuousAt).add
      (((continuousAt_const.mul hcont).mul (hα.continuousAt.pow 2)).mul continuousAt_const)).sub
      continuousAt_const
  have h1s : HasDerivAt (fun ε : ℝ ↦ α ε * K ε) (-(5 * m * R * T₀ / 2)) 0 := by
    refine (hasDerivAt_mul_of_eq_zero hα hα0 hK).congr_deriv ?_
    dsimp only [K]; rw [hp0, hα0]; field_simp [hn₀]; ring
  have h2s : HasDerivAt (fun ε : ℝ ↦ ε * (m / 2)) (m / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (m / 2)
  have h3s : HasDerivAt (fun ε : ℝ ↦ α ε * (m * ε)) 0 0 := by
    simpa using hasDerivAt_mul_of_eq_zero hα hα0 (by fun_prop : ContinuousAt (fun ε ↦ m * ε) 0)
  exact ((((h1s.smul_const (rawMoment1 f)).add
    (h2s.smul_const (rawContractedMoment3 f))).sub
    (h3s.smul_const (toLp 2 (rawMoment2 f *ᵥ (rawMoment1 f).ofLp)))).congr_deriv
    (by rw [zero_smul, sub_zero])).congr_of_eventuallyEq hev

/-- First-order $\varepsilon$-derivative of `localMaxwellian` along $F_0^{\mathrm{eq}} +
\varepsilon f$ at $\varepsilon = 0$. -/
theorem hasDerivAt_localMaxwellian {m R n₀ T₀ : ℝ} (hm : m ≠ 0) (hR : 0 < R) (hn₀ : n₀ ≠ 0)
    (hT₀ : 0 < T₀) {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) (v : VelSpace) :
    HasDerivAt
      (fun ε : ℝ ↦ localMaxwellian R
        (numberDensity (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w))
        (temperature m R (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w))
        (bulkVelocity (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w)) v)
      ((2 * Real.pi * R * T₀) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * R * T₀)) *
        (rawMoment0 f - (Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / (2 * R * T₀) +
          ⟪rawMoment1 f, v⟫_ℝ / (R * T₀) +
          ((Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / 6) *
            (‖v‖ ^ 2 / (R * T₀) ^ 2))) 0 := by
  let Fε : ℝ → VelSpace → ℝ := fun ε w ↦ globalMaxwellian R n₀ T₀ w + ε * f w
  let T' : ℝ := (Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / (3 * R * n₀)
  have hn : HasDerivAt (fun ε : ℝ ↦ numberDensity (Fε ε)) (rawMoment0 f) 0 :=
    hasDerivAt_numberDensity hR hT₀ n₀ hf0
  have hT : HasDerivAt (fun ε : ℝ ↦ temperature m R (Fε ε)) T' 0 :=
    hasDerivAt_temperature hm hR hn₀ hT₀ hf0 hf3
  have hu : HasDerivAt (fun ε : ℝ ↦ bulkVelocity (Fε ε)) ((1 / n₀) • rawMoment1 f) 0 :=
    hasDerivAt_bulkVelocity hR hn₀ hT₀ hf0 hf3
  have hn0 : numberDensity (Fε 0) = n₀ := by
    simpa [Fε] using numberDensity_globalMaxwellian hR hT₀ n₀
  have hT0 : temperature m R (Fε 0) = T₀ := by
    simpa [Fε] using temperature_globalMaxwellian hm hR hn₀ hT₀
  have hu0 : bulkVelocity (Fε 0) = 0 := by simpa [Fε] using bulkVelocity_globalMaxwellian hR hn₀ hT₀
  have h2piRT : 0 < 2 * Real.pi * R * T₀ := by positivity
  have hrpow : HasDerivAt
      (fun ε : ℝ ↦ (2 * Real.pi * R * temperature m R (Fε ε)) ^ (-(3 : ℝ) / 2))
      ((2 * Real.pi * R * T₀) ^ (-(3 : ℝ) / 2) * (-(3 / 2) * T' / T₀)) 0 := by
    have hr := (hT.const_mul (2 * Real.pi * R)).rpow_const (p := -(3 : ℝ) / 2)
      (Or.inl (by rw [hT0]; exact h2piRT.ne'))
    rw [hT0] at hr; refine hr.congr_deriv ?_
    rw [Real.rpow_sub_one h2piRT.ne']; field_simp [Real.pi_ne_zero, hR.ne', hT₀.ne']
  have hnorm : HasDerivAt (fun ε : ℝ ↦ -‖v - bulkVelocity (Fε ε)‖ ^ 2)
      (2 * ⟪(1 / n₀) • rawMoment1 f, v⟫_ℝ) 0 := by
    have hdiff := hu.const_sub v
    have heq : (fun ε : ℝ ↦ -‖v - bulkVelocity (Fε ε)‖ ^ 2) =
        fun ε ↦ -⟪v - bulkVelocity (Fε ε), v - bulkVelocity (Fε ε)⟫_ℝ := by
      ext ε; rw [real_inner_self_eq_norm_sq]
    rw [heq]; refine (HasDerivAt.inner ℝ hdiff hdiff).neg.congr_deriv ?_
    rw [hu0, sub_zero, inner_neg_right, inner_neg_left, real_inner_comm v]; ring
  have harg : HasDerivAt
      (fun ε : ℝ ↦ -‖v - bulkVelocity (Fε ε)‖ ^ 2 / (2 * R * temperature m R (Fε ε)))
      (⟪(1 / n₀) • rawMoment1 f, v⟫_ℝ / (R * T₀) + ‖v‖ ^ 2 * T' / (2 * R * T₀ ^ 2)) 0 := by
    have hq := hnorm.div (hT.const_mul (2 * R)) (by rw [hT0]; positivity)
    rw [hT0, hu0, sub_zero] at hq
    exact hq.congr_deriv (by field_simp [hR.ne', hT₀.ne']; ring)
  have hexp := harg.exp; rw [hu0, sub_zero, hT0] at hexp
  have hprod := (hn.mul hrpow).mul hexp
  simp only [Pi.mul_apply, hn0, hT0, hu0, sub_zero] at hprod
  refine (show HasDerivAt (fun ε : ℝ ↦
      localMaxwellian R (numberDensity (Fε ε)) (temperature m R (Fε ε))
        (bulkVelocity (Fε ε)) v) _ 0 from hprod).congr_deriv ?_
  rw [real_inner_smul_left]; dsimp only [T']; field_simp [hR.ne', hT₀.ne', hn₀]; ring

/-- Dimensional linearized Shakhov collision operator around a global Maxwellian. -/
def linearizedShakhovCollisionDim (R T₀ r : ℝ) (f : VelSpace → ℝ) (v : VelSpace) : ℝ :=
  f v - (2 * Real.pi * R * T₀) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * R * T₀)) *
    (rawMoment0 f - (Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / (2 * R * T₀) +
      ⟪rawMoment1 f, v⟫_ℝ / (R * T₀) +
      ((Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / 6) *
        (‖v‖ ^ 2 / (R * T₀) ^ 2) +
      r * (‖v‖ ^ 2 / (5 * R * T₀) - 1) * (1 / (R * T₀) ^ 2) *
        ⟪(-(5 * R * T₀ / 2)) • rawMoment1 f + (1 / 2 : ℝ) • rawContractedMoment3 f, v⟫_ℝ)
/-- Defining formula for `linearizedShakhovCollisionDim`. -/
theorem linearizedShakhovCollisionDim_def (R T₀ r : ℝ) (f : VelSpace → ℝ) (v : VelSpace) :
    linearizedShakhovCollisionDim R T₀ r f v =
      f v - (2 * Real.pi * R * T₀) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * R * T₀)) *
        (rawMoment0 f - (Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / (2 * R * T₀) +
          ⟪rawMoment1 f, v⟫_ℝ / (R * T₀) +
          ((Matrix.trace (rawMoment2 f) - 3 * R * T₀ * rawMoment0 f) / 6) *
            (‖v‖ ^ 2 / (R * T₀) ^ 2) +
          r * (‖v‖ ^ 2 / (5 * R * T₀) - 1) * (1 / (R * T₀) ^ 2) *
            ⟪(-(5 * R * T₀ / 2)) • rawMoment1 f + (1 / 2 : ℝ) • rawContractedMoment3 f, v⟫_ℝ) := by
  unfold linearizedShakhovCollisionDim; rfl

/-- Exact Gateaux derivative of `shakhovCollision` around `globalMaxwellian R n₀ T₀` at
$\varepsilon = 0$. -/
theorem hasDerivAt_shakhovCollision {m R : ℝ} (Pr : ℝ) {n₀ T₀ : ℝ} (hm : m ≠ 0) (hR : 0 < R)
    (hn₀ : n₀ ≠ 0) (hT₀ : 0 < T₀) {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) (v : VelSpace) :
    HasDerivAt
      (fun ε : ℝ ↦ shakhovCollision m R Pr (fun w ↦ globalMaxwellian R n₀ T₀ w + ε * f w) v)
      (linearizedShakhovCollisionDim R T₀ (1 - Pr) f v) 0 := by
  let Fε : ℝ → VelSpace → ℝ := fun ε w ↦ globalMaxwellian R n₀ T₀ w + ε * f w
  have hMeq := hasDerivAt_localMaxwellian hm hR hn₀ hT₀ hf0 hf3 v
  have hMeq0 : localMaxwellian R (numberDensity (Fε 0)) (temperature m R (Fε 0))
      (bulkVelocity (Fε 0)) v = globalMaxwellian R n₀ T₀ v := by
    simpa [Fε] using congrFun (localMaxwellian_globalMaxwellian_eq hm hR hn₀ hT₀) v
  have hq : HasDerivAt (fun ε : ℝ ↦ heatFlux m (Fε ε)) _ 0 :=
    hasDerivAt_heatFlux m hR hn₀ hT₀ hf0 hf3
  have hu : HasDerivAt (fun ε : ℝ ↦ bulkVelocity (Fε ε)) ((1 / n₀) • rawMoment1 f) 0 :=
    hasDerivAt_bulkVelocity hR hn₀ hT₀ hf0 hf3
  have hp : HasDerivAt (fun ε : ℝ ↦ pressure m (Fε ε)) _ 0 :=
    hasDerivAt_pressure m hR hn₀ hT₀ hf0 hf3
  have hT : HasDerivAt (fun ε : ℝ ↦ temperature m R (Fε ε)) _ 0 :=
    hasDerivAt_temperature hm hR hn₀ hT₀ hf0 hf3
  have hq0 : heatFlux m (Fε 0) = 0 := by simpa [Fε] using heatFlux_globalMaxwellian m hR hn₀ hT₀
  have hu0 : bulkVelocity (Fε 0) = 0 := by simpa [Fε] using bulkVelocity_globalMaxwellian hR hn₀ hT₀
  have hp0 : pressure m (Fε 0) = m * R * n₀ * T₀ := by
    simpa [Fε] using pressure_globalMaxwellian m hR hn₀ hT₀
  have hT0 : temperature m R (Fε 0) = T₀ := by
    simpa [Fε] using temperature_globalMaxwellian hm hR hn₀ hT₀
  have hH : HasDerivAt (fun ε : ℝ ↦ ⟪heatFlux m (Fε ε), v - bulkVelocity (Fε ε)⟫_ℝ)
      ⟪(-(5 * m * R * T₀ / 2)) • rawMoment1 f + (m / 2) • rawContractedMoment3 f, v⟫_ℝ 0 := by
    have hinn := HasDerivAt.inner ℝ hq (hu.const_sub v)
    rw [hq0, hu0, sub_zero, inner_zero_left, zero_add] at hinn; exact hinn
  have hH0 : ⟪heatFlux m (Fε 0), v - bulkVelocity (Fε 0)⟫_ℝ = 0 := by rw [hq0, inner_zero_left]
  let G : ℝ → ℝ := fun ε ↦
    (‖v - bulkVelocity (Fε ε)‖ ^ 2 / (5 * R * temperature m R (Fε ε)) - 1) /
      (R * pressure m (Fε ε) * temperature m R (Fε ε))
  have hGcont : ContinuousAt G 0 := by
    have hc_num := (continuous_norm.pow 2).continuousAt.comp (hu.const_sub v).continuousAt
    have hd1 : 5 * R * temperature m R (Fε 0) ≠ 0 := by rw [hT0]; positivity
    have hd2 : R * pressure m (Fε 0) * temperature m R (Fε 0) ≠ 0 := by
      rw [hp0, hT0]; exact mul_ne_zero (mul_ne_zero hR.ne'
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hm hR.ne') hn₀) hT₀.ne')) hT₀.ne'
    exact ((hc_num.div (continuousAt_const.mul hT.continuousAt) hd1).sub continuousAt_const).div
      ((continuousAt_const.mul hp.continuousAt).mul hT.continuousAt) hd2
  let S : ℝ → ℝ := fun ε ↦ 1 + (1 - Pr) *
    (⟪heatFlux m (Fε ε), v - bulkVelocity (Fε ε)⟫_ℝ /
      (R * pressure m (Fε ε) * temperature m R (Fε ε))) *
    (‖v - bulkVelocity (Fε ε)‖ ^ 2 / (5 * R * temperature m R (Fε ε)) - 1)
  have hS : HasDerivAt S ((1 - Pr) *
      (⟪(-(5 * m * R * T₀ / 2)) • rawMoment1 f + (m / 2) • rawContractedMoment3 f, v⟫_ℝ * G 0))
      0 := by
    have heq : S = fun ε ↦ 1 + (1 - Pr) * (⟪heatFlux m (Fε ε), v - bulkVelocity (Fε ε)⟫_ℝ * G ε) :=
      by ext ε; dsimp only [S, G]; ring
    rw [heq]; exact ((hasDerivAt_mul_of_eq_zero hH hH0 hGcont).const_mul (1 - Pr)).const_add 1
  have hS0 : S 0 = 1 := by
    dsimp only [S]; rw [hq0, inner_zero_left, zero_div, mul_zero, zero_mul, add_zero]
  have hprod := (show HasDerivAt (fun ε ↦ localMaxwellian R (numberDensity (Fε ε))
      (temperature m R (Fε ε)) (bulkVelocity (Fε ε)) v) _ 0 from hMeq).mul hS
  rw [hMeq0, hS0, mul_one] at hprod
  have hF : HasDerivAt (fun ε : ℝ ↦ Fε ε v) (f v) 0 :=
    hasDerivAt_linear_den (globalMaxwellian R n₀ T₀ v) (f v)
  refine (show HasDerivAt (fun ε : ℝ ↦ shakhovCollision m R Pr (Fε ε) v) _ 0 from
      hF.sub hprod).congr_deriv ?_
  have hG0 : G 0 = (‖v‖ ^ 2 / (5 * R * T₀) - 1) / (R * (m * R * n₀ * T₀) * T₀) := by
    simp [G, hu0, hp0, hT0]
  rw [hG0, globalMaxwellian_apply, linearizedShakhovCollisionDim_def]
  simp only [inner_add_left, real_inner_smul_left]; field_simp [hm, hR.ne', hn₀, hT₀.ne']

/-! ### 5. Thermal Non-Dimensionalization, Basis Identities, and Bridge to `shakhovB` -/

/-- Non-dimensionalized linearized Shakhov collision operator around `gaussDensity3D`. -/
def linearizedShakhovCollisionNonDim (r : ℝ) (f : VelSpace → ℝ) (v : VelSpace) : ℝ :=
  f v - gaussDensity3D v *
    (((5 - ‖v‖ ^ 2) / 2) * rawMoment0 f +
      (1 - (r / 2) * (‖v‖ ^ 2 - 5)) * ⟪v, rawMoment1 f⟫_ℝ +
      ((‖v‖ ^ 2 - 3) / 6) * Matrix.trace (rawMoment2 f) +
      r * ((‖v‖ ^ 2 - 5) / 10) * ⟪v, rawContractedMoment3 f⟫_ℝ)
/-- Defining formula for `linearizedShakhovCollisionNonDim`. -/
theorem linearizedShakhovCollisionNonDim_def (r : ℝ) (f : VelSpace → ℝ) (v : VelSpace) :
    linearizedShakhovCollisionNonDim r f v =
      f v - gaussDensity3D v *
        (((5 - ‖v‖ ^ 2) / 2) * rawMoment0 f +
          (1 - (r / 2) * (‖v‖ ^ 2 - 5)) * ⟪v, rawMoment1 f⟫_ℝ +
          ((‖v‖ ^ 2 - 3) / 6) * Matrix.trace (rawMoment2 f) +
          r * ((‖v‖ ^ 2 - 5) / 10) * ⟪v, rawContractedMoment3 f⟫_ℝ) := by
  unfold linearizedShakhovCollisionNonDim; rfl

private lemma integral_eq_pow_three_mul_comp_smul (h : VelSpace → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ u : VelSpace, h u) = σ ^ 3 * ∫ x : VelSpace, h (σ • x) := by
  have hsc := Measure.integral_comp_smul_of_nonneg volume h σ (hR := hσ.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc; field_simp [hσ.ne'] at hsc ⊢; linarith

/-- Thermal velocity rescaling $\mathbf{v} \mapsto v_{\mathrm{thermal}} \mathbf{v}$ transforms
`linearizedShakhovCollisionDim` directly into `linearizedShakhovCollisionNonDim`. -/
theorem linearizedShakhovCollisionDim_rescale {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (r : ℝ)
    {f : VelSpace → ℝ} (hf0 : Integrable f)
    (hf3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * f w)) (v : VelSpace) :
    linearizedShakhovCollisionDim R T₀ r f (thermalVelocity R T₀ • v) =
      linearizedShakhovCollisionNonDim r (fun w ↦ f (thermalVelocity R T₀ • w)) v := by
  set σ := thermalVelocity R T₀
  set g : VelSpace → ℝ := fun w ↦ f (σ • w)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hR hT₀)
  have hRT : R * T₀ = σ ^ 2 := (Real.sq_sqrt (mul_pos hR hT₀).le).symm
  have hg0 : Integrable g := integrable_comp_smul_velSpace hf0 hσ.ne'
  have hg3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * g w) := by
    refine ((integrable_comp_smul_velSpace hf3 hσ.ne').const_mul (σ ^ 3)⁻¹).congr
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [g]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_pow]; field_simp [hσ.ne']
  have hm0 : rawMoment0 f = σ ^ 3 * rawMoment0 g := by
    rw [rawMoment0_def, rawMoment0_def, integral_eq_pow_three_mul_comp_smul f hσ]
  have hm1 : rawMoment1 f = σ ^ 4 • rawMoment1 g := by
    ext i; rw [rawMoment1_def, PiLp.smul_apply, smul_eq_mul, rawMoment1_def,
      velSpace_integral_apply (integrable_smul_vel hf0 hf3) i,
      velSpace_integral_apply (integrable_smul_vel hg0 hg3) i,
      integral_eq_pow_three_mul_comp_smul (fun u ↦ (f u • u) i) hσ]
    have hfun : (fun x : VelSpace ↦ (f (σ • x) • (σ • x)) i) = fun x ↦ σ * (g x • x) i := by
      ext x; simp [g]; ring
    rw [hfun, integral_const_mul]; ring
  have hm2 : Matrix.trace (rawMoment2 f) = σ ^ 5 * Matrix.trace (rawMoment2 g) := by
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, rawMoment2_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_eq_pow_three_mul_comp_smul (fun u ↦ f u * u i * u i) hσ]
    have hfun : (fun x : VelSpace ↦ f (σ • x) * (σ • x) i * (σ • x) i) =
        fun x ↦ σ ^ 2 * (g x * x i * x i) := by ext x; simp [g]; ring
    rw [hfun, integral_const_mul]; ring
  have hm3 : rawContractedMoment3 f = σ ^ 6 • rawContractedMoment3 g := by
    ext i; rw [rawContractedMoment3_def, PiLp.smul_apply, smul_eq_mul, rawContractedMoment3_def,
      velSpace_integral_apply (integrable_contracted3 hf0 hf3) i,
      velSpace_integral_apply (integrable_contracted3 hg0 hg3) i,
      integral_eq_pow_three_mul_comp_smul (fun u ↦ ((f u * ‖u‖ ^ 2) • u) i) hσ]
    have hfun : (fun x : VelSpace ↦ ((f (σ • x) * ‖σ • x‖ ^ 2) • (σ • x)) i) =
        fun x ↦ σ ^ 3 * ((g x * ‖x‖ ^ 2) • x) i := by
      ext x; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      simp only [g, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]; ring
  rw [linearizedShakhovCollisionDim_def, linearizedShakhovCollisionNonDim_def]
  have hfsv : f (σ • v) = g v := rfl
  have hgauss : (2 * Real.pi * R * T₀) ^ (-(3 : ℝ) / 2) *
      Real.exp (-‖σ • v‖ ^ 2 / (2 * R * T₀)) = (σ ^ 3)⁻¹ * gaussDensity3D v := by
    rw [mul_assoc (2 * Real.pi) R T₀, hRT, rpow_two_pi_mul_sq hσ, norm_smul, Real.norm_eq_abs,
      abs_of_pos hσ, mul_pow, gaussDensity3D_def]
    have hexp : -(σ ^ 2 * ‖v‖ ^ 2) / (2 * (R * T₀)) = -‖v‖ ^ 2 / 2 := by
      rw [hRT]; field_simp [hσ.ne']
    rw [mul_assoc (2 : ℝ) R T₀, hexp, mul_assoc]
  rw [hfsv, hgauss, hm0, hm1, hm2, hm3, norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_pow]
  simp_rw [mul_assoc (3 : ℝ) R T₀, mul_assoc (2 : ℝ) R T₀, mul_assoc (5 : ℝ) R T₀, hRT]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v (rawMoment1 g), real_inner_comm v (rawContractedMoment3 g)]
  field_simp [hσ.ne']; ring

private lemma integrable_gauss_mul {h : VelSpace → ℝ} (hh0 : Integrable h velMeasure) :
    Integrable (fun w : VelSpace ↦ gaussDensity3D w * h w) := by
  simpa [smul_eq_mul] using (integrable_velMeasure_iff h).mp hh0
private lemma integrable_norm_cube_gauss_mul {h : VelSpace → ℝ}
    (hh3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * h w) velMeasure) :
    Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * (gaussDensity3D w * h w)) :=
  ((integrable_velMeasure_iff (fun w ↦ ‖w‖ ^ 3 * h w)).mp hh3).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [smul_eq_mul]; ring)

/-- Zeroth moment-to-basis identity for `gaussDensity3D * h`. -/
theorem moment_to_shakhovBasisFun_m0 {h : VelSpace → ℝ} (_hh0 : Integrable h velMeasure)
    (v : VelSpace) :
    let c := fun j : Fin 8 ↦ ∫ w : VelSpace, shakhovBasisFun j w * h w ∂velMeasure
    ((5 - ‖v‖ ^ 2) / 2) * rawMoment0 (fun w ↦ gaussDensity3D w * h w) =
      c 0 * shakhovBasisFun 0 v - (Real.sqrt 6 / 2) * c 0 * shakhovBasisFun 4 v := by
  intro c
  have hc0 : rawMoment0 (fun w ↦ gaussDensity3D w * h w) = c 0 := by
    simp [c, rawMoment0_def, integral_velMeasure_real, shakhovBasisFun_zero]
  rw [hc0, shakhovBasisFun_zero, shakhovBasisFun_four]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]; ring

/-- First moment-to-basis identity for `gaussDensity3D * h`. -/
theorem moment_to_shakhovBasisFun_m1 {h : VelSpace → ℝ} (hh0 : Integrable h velMeasure)
    (hh3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * h w) velMeasure) (r : ℝ) (v : VelSpace) :
    let c := fun j : Fin 8 ↦ ∫ w : VelSpace, shakhovBasisFun j w * h w ∂velMeasure
    (1 - (r / 2) * (‖v‖ ^ 2 - 5)) * ⟪v, rawMoment1 (fun w ↦ gaussDensity3D w * h w)⟫_ℝ =
      c 1 * shakhovBasisFun 1 v + c 2 * shakhovBasisFun 2 v + c 3 * shakhovBasisFun 3 v -
        (r * Real.sqrt 10 / 2) *
          (c 1 * shakhovBasisFun 5 v + c 2 * shakhovBasisFun 6 v + c 3 * shakhovBasisFun 7 v) := by
  intro c
  have hf0 := integrable_gauss_mul hh0; have hf3 := integrable_norm_cube_gauss_mul hh3
  have hm1 : ∀ i : Fin 3, rawMoment1 (fun w ↦ gaussDensity3D w * h w) i =
      ∫ w : VelSpace, w i * h w ∂velMeasure := fun i ↦ by
    rw [rawMoment1_def, velSpace_integral_apply (integrable_smul_vel hf0 hf3) i,
      integral_velMeasure_real]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, hm1 0, hm1 1, hm1 2, c, shakhovBasisFun_one,
    shakhovBasisFun_two, shakhovBasisFun_three, shakhovBasisFun_five, shakhovBasisFun_six,
    shakhovBasisFun_seven]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 10)]

/-- Second moment-to-basis identity for `gaussDensity3D * h`. -/
theorem moment_to_shakhovBasisFun_m2 {h : VelSpace → ℝ} (hh0 : Integrable h velMeasure)
    (hh3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * h w) velMeasure) (v : VelSpace) :
    let c := fun j : Fin 8 ↦ ∫ w : VelSpace, shakhovBasisFun j w * h w ∂velMeasure
    ((‖v‖ ^ 2 - 3) / 6) * Matrix.trace (rawMoment2 (fun w ↦ gaussDensity3D w * h w)) =
      c 4 * shakhovBasisFun 4 v + (3 / Real.sqrt 6) * c 0 * shakhovBasisFun 4 v := by
  intro c
  have hf0 := integrable_gauss_mul hh0; have hf3 := integrable_norm_cube_gauss_mul hh3
  have htr : Matrix.trace (rawMoment2 (fun w ↦ gaussDensity3D w * h w)) =
      Real.sqrt 6 * c 4 + 3 * c 0 := by
    rw [← integral_norm_sq_mul_eq_trace hf0 hf3]
    have hc4 : c 4 = (Real.sqrt 6)⁻¹ *
        ((∫ w : VelSpace, ‖w‖ ^ 2 * (gaussDensity3D w * h w)) -
          3 * ∫ w : VelSpace, gaussDensity3D w * h w) := by
      simp only [c, shakhovBasisFun_four, integral_velMeasure_real]
      have heq : (fun w : VelSpace ↦ gaussDensity3D w * ((‖w‖ ^ 2 - 3) / Real.sqrt 6 * h w)) =
          fun w ↦ (Real.sqrt 6)⁻¹ *
            (‖w‖ ^ 2 * (gaussDensity3D w * h w) - 3 * (gaussDensity3D w * h w)) := by ext w; ring
      rw [heq, integral_const_mul,
        integral_sub (integrable_norm_sq_mul hf0 hf3) (hf0.const_mul 3), integral_const_mul]
    have hc0 : c 0 = ∫ w : VelSpace, gaussDensity3D w * h w := by
      simp [c, shakhovBasisFun_zero, integral_velMeasure_real]
    rw [hc4, hc0, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
    ring
  rw [htr, shakhovBasisFun_four]
  have hs6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]; rw [hs6sq]

/-- Contracted third moment-to-basis identity for `gaussDensity3D * h`. -/
theorem moment_to_shakhovBasisFun_m3 {h : VelSpace → ℝ} (hh0 : Integrable h velMeasure)
    (hh3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * h w) velMeasure) (r : ℝ) (v : VelSpace) :
    let c := fun j : Fin 8 ↦ ∫ w : VelSpace, shakhovBasisFun j w * h w ∂velMeasure
    r * ((‖v‖ ^ 2 - 5) / 10) *
        ⟪v, rawContractedMoment3 (fun w ↦ gaussDensity3D w * h w)⟫_ℝ =
      r * (c 5 * shakhovBasisFun 5 v + c 6 * shakhovBasisFun 6 v + c 7 * shakhovBasisFun 7 v) +
        (5 * r / Real.sqrt 10) *
          (c 1 * shakhovBasisFun 5 v + c 2 * shakhovBasisFun 6 v + c 3 * shakhovBasisFun 7 v) := by
  intro c
  have hf0 := integrable_gauss_mul hh0; have hf3 := integrable_norm_cube_gauss_mul hh3
  have hm3 : ∀ (i : Fin 3) (j1 j5 : Fin 8),
      (∀ w, shakhovBasisFun j1 w = w i) →
      (∀ w, shakhovBasisFun j5 w = w i * (‖w‖ ^ 2 - 5) / Real.sqrt 10) →
      rawContractedMoment3 (fun w ↦ gaussDensity3D w * h w) i =
        Real.sqrt 10 * c j5 + 5 * c j1 := by
    intro i j1 j5 hj1 hj5
    rw [rawContractedMoment3_def, velSpace_integral_apply (integrable_contracted3 hf0 hf3) i]
    have hcj5 : c j5 = (Real.sqrt 10)⁻¹ *
        ((∫ w : VelSpace, (gaussDensity3D w * h w) * ‖w‖ ^ 2 * w i) -
          5 * ∫ w : VelSpace, (gaussDensity3D w * h w) * w i) := by
      simp only [c, hj5, integral_velMeasure_real]
      have heq : (fun w : VelSpace ↦
          gaussDensity3D w * (w i * (‖w‖ ^ 2 - 5) / Real.sqrt 10 * h w)) =
          fun w ↦ (Real.sqrt 10)⁻¹ * ((gaussDensity3D w * h w) * ‖w‖ ^ 2 * w i -
            5 * ((gaussDensity3D w * h w) * w i)) := by ext w; ring
      rw [heq, integral_const_mul, integral_sub (integrable_coord_contracted3 hf0 hf3 i)
        ((integrable_coord_mul hf0 hf3 i).const_mul 5), integral_const_mul]
    have hcj1 : c j1 = ∫ w : VelSpace, (gaussDensity3D w * h w) * w i := by
      simp only [c, hj1, integral_velMeasure_real]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    rw [hcj5, hcj1, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial,
    hm3 0 1 5 shakhovBasisFun_one shakhovBasisFun_five,
    hm3 1 2 6 shakhovBasisFun_two shakhovBasisFun_six,
    hm3 2 3 7 shakhovBasisFun_three shakhovBasisFun_seven,
    shakhovBasisFun_five, shakhovBasisFun_six, shakhovBasisFun_seven]
  have hs10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 10)]; rw [hs10sq]; ring

/-- Fundamental real linearization bridge expressing `linearizedShakhovCollisionNonDim` on
`gaussDensity3D * h` via `shakhovBasisFun`. -/
theorem linearizedShakhovCollisionNonDim_gauss_mul {h : VelSpace → ℝ}
    (hh0 : Integrable h velMeasure)
    (hh3 : Integrable (fun w : VelSpace ↦ ‖w‖ ^ 3 * h w) velMeasure) (r : ℝ) (v : VelSpace) :
    linearizedShakhovCollisionNonDim r (fun w ↦ gaussDensity3D w * h w) v =
      gaussDensity3D v *
        (h v - ∑ j : Fin 8, (if j.val < 5 then 1 else r) *
          (∫ w : VelSpace, shakhovBasisFun j w * h w ∂velMeasure) * shakhovBasisFun j v) := by
  rw [linearizedShakhovCollisionNonDim_def, moment_to_shakhovBasisFun_m0 hh0 v,
    moment_to_shakhovBasisFun_m1 hh0 hh3 r v, moment_to_shakhovBasisFun_m2 hh0 hh3 v,
    moment_to_shakhovBasisFun_m3 hh0 hh3 r v, Fin.sum_univ_eight]
  have hv3 : (3 : Fin 8).val < 5 := by decide
  have hv4 : (4 : Fin 8).val < 5 := by decide
  have hv5 : ¬ (5 : Fin 8).val < 5 := by decide
  have hv6 : ¬ (6 : Fin 8).val < 5 := by decide
  have hv7 : ¬ (7 : Fin 8).val < 5 := by decide
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, hv3, hv4, hv5, hv6, hv7,
    ↓reduceIte]
  have hs6 : Real.sqrt 6 / 2 = 3 / Real.sqrt 6 := by
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]; rw [hsq]; ring
  have hs10 : r * Real.sqrt 10 / 2 = 5 * r / Real.sqrt 10 := by
    have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 10)]; rw [hsq]; ring
  rw [hs6, hs10]; ring

/-- $L^2$-version of the real linearization bridge for $h \in L^2(\mathrm{velMeasure};
\mathbb{R})$. -/
theorem linearizedShakhovCollisionNonDim_gauss_mul_of_memLp {h : VelSpace → ℝ}
    (hh : MemLp h 2 velMeasure) (r : ℝ) (v : VelSpace) :
    linearizedShakhovCollisionNonDim r (fun w ↦ gaussDensity3D w * h w) v =
      gaussDensity3D v *
        (h v - ∑ j : Fin 8, (if j.val < 5 then 1 else r) *
          (∫ w : VelSpace, shakhovBasisFun j w * h w ∂velMeasure) * shakhovBasisFun j v) :=
  linearizedShakhovCollisionNonDim_gauss_mul (hh.integrable one_le_two)
    (memLp_norm_pow_three_velMeasure.integrable_mul hh) r v

private lemma coeFn_finset_sum_velHilbert {ι : Type*} (s : Finset ι) (F : ι → VelHilbert) :
    ⇑(∑ i ∈ s, F i) =ᵐ[velMeasure] fun v : VelSpace ↦ ∑ i ∈ s, F i v := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]; filter_upwards [Lp.coeFn_zero ℂ 2 velMeasure] with v hv
    rw [hv, Pi.zero_apply, Finset.sum_empty]
  | cons a s ha ih =>
    rw [Finset.sum_cons]; filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with v hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_cons]

/-- Almost-everywhere pointwise formula for `shakhovB r g` on `VelHilbert`. -/
theorem coeFn_shakhovB (r : ℝ) (g : VelHilbert) :
    ⇑(shakhovB r g) =ᵐ[velMeasure]
      fun v : VelSpace ↦
        ∑ j : Fin 8, diagDr r j j * shakhovCoeff g j * (shakhovBasisFun j v : ℂ) := by
  rw [shakhovB_apply_eq_sum_diagDr]
  have hsum := coeFn_finset_sum_velHilbert Finset.univ
    (fun j : Fin 8 ↦ (diagDr r j j * shakhovCoeff g j) • shakhovBasis j)
  have hall : ∀ᵐ v ∂velMeasure, ∀ j : Fin 8,
      ((diagDr r j j * shakhovCoeff g j) • shakhovBasis j) v =
        diagDr r j j * shakhovCoeff g j * (shakhovBasisFun j v : ℂ) := by
    rw [ae_all_iff]; intro j
    filter_upwards [Lp.coeFn_smul (diagDr r j j * shakhovCoeff g j) (shakhovBasis j),
      coeFn_shakhovBasis j] with v hsm hb
    rw [hsm, Pi.smul_apply, hb, smul_eq_mul]
  filter_upwards [hsum, hall] with v hv hallv
  rw [hv]; exact Finset.sum_congr rfl fun j _ ↦ hallv j

/-- Hilbert-space relaxation bridge identifying $-(1/\tau)(I - \mathbb{B}_{8,r})$ on `VelHilbert`
with dividing `linearizedShakhovCollisionNonDim` by `gaussDensity3D` and scaling by $-1/\tau$. -/
theorem relaxation_bridge_velHilbert {h : VelSpace → ℝ} (hh : MemLp h 2 velMeasure) (τ r : ℝ) :
    let hC : MemLp (fun v : VelSpace ↦ (h v : ℂ)) 2 velMeasure := hh.ofReal
    let hLp : VelHilbert := hC.toLp (fun v ↦ (h v : ℂ))
    ⇑(((-(1 / τ) : ℝ) : ℂ) • ((1 - shakhovB r : VelHilbert →L[ℂ] VelHilbert) hLp)) =ᵐ[velMeasure]
      fun v : VelSpace ↦
        ((-(1 / τ) * ((gaussDensity3D v)⁻¹ *
          linearizedShakhovCollisionNonDim r (fun w ↦ gaussDensity3D w * h w) v) : ℝ) : ℂ) := by
  intro hC hLp
  have hcoeff : ∀ j : Fin 8,
      shakhovCoeff hLp j = ((∫ w : VelSpace, shakhovBasisFun j w * h w ∂velMeasure : ℝ) : ℂ) := by
    intro j; rw [shakhovCoeff_eq_integral]
    have hae : (fun w : VelSpace ↦ (shakhovBasisFun j w : ℂ) * hLp w) =ᵐ[velMeasure]
        fun w ↦ ((shakhovBasisFun j w * h w : ℝ) : ℂ) := by
      filter_upwards [MemLp.coeFn_toLp hC] with w hw; rw [hw]; push_cast; rfl
    rw [integral_congr_ae hae, integral_complex_ofReal]
  have hsub : ((1 - shakhovB r : VelHilbert →L[ℂ] VelHilbert) hLp) = hLp - shakhovB r hLp := by
    simp
  rw [hsub]
  filter_upwards [Lp.coeFn_smul ((-(1 / τ) : ℝ) : ℂ) (hLp - shakhovB r hLp),
    Lp.coeFn_sub hLp (shakhovB r hLp), MemLp.coeFn_toLp hC, coeFn_shakhovB r hLp]
    with v hsm hsb hv hB
  rw [hsm, Pi.smul_apply, hsb, Pi.sub_apply, hv, hB,
    linearizedShakhovCollisionNonDim_gauss_mul_of_memLp hh r v,
    inv_mul_cancel_left₀ (gaussDensity3D_pos v).ne', smul_eq_mul]
  simp_rw [hcoeff, diagDr_apply_same]; push_cast; rfl

/-- Counterexample showing that replacing the linearized coefficients on $\mathbf{v}\cdot
\mathbf{m}_1$ and $\mathrm{tr}\,\mathbf{m}_2$ by $1 + \frac{r}{2}\frac{\|\mathbf{v}\|^2 - 5}{5}$
and $\frac{\|\mathbf{v}\|^2 - 3}{2}$ fails to conserve `gaussDensity3D`. -/
theorem linearizedShakhov_sec3_typo_counterexample (r : ℝ) :
    let literalSec3 : (VelSpace → ℝ) → VelSpace → ℝ := fun f v ↦
      f v - gaussDensity3D v *
        (((5 - ‖v‖ ^ 2) / 2) * rawMoment0 f +
          (1 + (r / 2) * ((‖v‖ ^ 2 - 5) / 5)) * ⟪v, rawMoment1 f⟫_ℝ +
          ((‖v‖ ^ 2 - 3) / 2) * Matrix.trace (rawMoment2 f) +
          r * ((‖v‖ ^ 2 - 5) / 10) * ⟪v, rawContractedMoment3 f⟫_ℝ)
    (∀ v : VelSpace,
      literalSec3 gaussDensity3D v = gaussDensity3D v * (3 - ‖v‖ ^ 2)) ∧
      literalSec3 gaussDensity3D 0 ≠ 0 ∧
      (∀ v : VelSpace, linearizedShakhovCollisionNonDim r gaussDensity3D v = 0) := by
  intro literalSec3
  have hg : gaussDensity3D = globalMaxwellian 1 1 1 := by
    ext w; rw [globalMaxwellian_def, localMaxwellian_eq_gaussDensity3D zero_lt_one zero_lt_one 1 0]
    simp
  have hm0 : rawMoment0 gaussDensity3D = 1 := by
    rw [hg]; exact rawMoment0_globalMaxwellian zero_lt_one zero_lt_one 1
  have hm1 : rawMoment1 gaussDensity3D = 0 := by
    rw [hg]; exact rawMoment1_globalMaxwellian zero_lt_one one_ne_zero zero_lt_one
  have hm2 : Matrix.trace (rawMoment2 gaussDensity3D) = 3 := by
    rw [hg, rawMoment2_globalMaxwellian zero_lt_one zero_lt_one 1, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]; norm_num
  have hm3 : rawContractedMoment3 gaussDensity3D = 0 := by
    rw [hg]; exact rawContractedMoment3_globalMaxwellian zero_lt_one one_ne_zero zero_lt_one
  have hlit : ∀ v : VelSpace,
      literalSec3 gaussDensity3D v = gaussDensity3D v * (3 - ‖v‖ ^ 2) := fun v ↦ by
    simp only [literalSec3, hm0, hm1, hm2, hm3, inner_zero_right, mul_zero, add_zero]; ring
  refine ⟨hlit, ?_, fun v ↦ ?_⟩
  · rw [hlit 0, norm_zero]; linarith [gaussDensity3D_pos 0]
  · simp only [linearizedShakhovCollisionNonDim_def, hm0, hm1, hm2, hm3, inner_zero_right,
      mul_zero, add_zero]; ring

end Papers.arxiv_2305_06612
end
