module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohdai Kuroiwa, Yuya O. Nakagawa,
   "Averaging gate approximation error and performance of Unitary Coupled Cluster ansatz in
   Pre-FTQC Era", arXiv:2301.04150, https://arxiv.org/abs/2301.04150, DOI:
   https://doi.org/10.22331/q-2025-07-21-1800. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_04150.RotationError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Haar Averaging of Gate Approximation Error into Depolarizing Noise

Formalizes the Haar averaging integrals and asymptotic error scaling in Section 4
(`\label{sec:average_SK}`, `main.tex:266-452`) of Kuroiwa and Nakagawa (`arXiv:2301.04150`).

## Main definitions

- `sphereMeasure`: surface area measure `volume.toSphere` on `S² ⊂ ℝ³` (total mass `4π`).
- `sphereAvgRotConj`: normalized `S²` average of `R_n(φ) A R_n(φ)ᴴ`.
- `angleRegion`: parameter domain `{(φ, α) | |φ/2 + α| ≤ δ ∧ |φ/2 - α| ≤ δ}`.
- `depolarizingChannel`: single-qubit depolarizing channel
  `A ↦ (1 - p) A + p Tr(A) (I / 2)`.
- `exactDepolProb`: exact depolarizing probability
  `(24 δ² + 16 cos(2 δ) - cos(4 δ) - 15) / (12 (2 δ² + cos(2 δ) - 1))`.
- `averagedErrorChannel`: Haar-averaged single-qubit error channel over `angleRegion δ × S²`.

## Main results

- `integral_sphere_rotGate_conj` and `sphereAvgRotConj_eq`: exact `S²` integral (`main.tex:300`,
  `308`).
- `integral_angleRegion_sin_sq`, `integral_angleRegion_sin_sq_cos_sq`,
  `integral_angleRegion_sin_pow_four`: exact 2D Haar integrals (`main.tex:313-318`).
- `averagedErrorChannel_eq_pauli_form` and `averagedErrorChannel_eq_depolarizingChannel`: exact
  Pauli-channel and depolarizing-channel identities (`main.tex:322`, `331`, `418`).
- `haarCoeff_sin_pow_four_isBigO`, `haarCoeff_sin_sq_cos_sq_isBigO`,
  `exactDepolProb_sub_isBigO`, `arccos_one_sub_isBigO`, `depolProb_asymp_isBigO_sq`,
  `exactDepolProb_errorAngle_isBigO_sq`: rigorous `O(δ⁴)`, `O(x^{3/2})`, and `O(ε²)` asymptotics
  (`\label{eq:epsilon_quadratic}`, `main.tex:326-327`, `434-439`).
-/

public section

namespace Papers.arxiv_2301_04150

open scoped Matrix Matrix.Norms.L2Operator Topology
open MeasureTheory Filter

section SphereIntegrals

/-- Canonical surface area measure on the unit 2-sphere `S² ⊂ ℝ³` (total measure `4π`). -/
noncomputable abbrev sphereMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Any linear isometry equivalence of `ℝ³` induces a measure-preserving map on `S²`. -/
private theorem measurePreserving_restrictSphere
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving
      (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (⟨e n.1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      sphereMeasure sphereMeasure := by
  refine ⟨((e.continuous.comp continuous_subtype_val).subtype_mk (fun n => by simp)).measurable, ?_⟩
  change (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
      (Subtype.map e (fun x hx => by simpa using hx)) = sphereMeasure
  rw [LinearIsometryEquiv.map_toSphere, e.measurePreserving.map_eq]

/-- Linear isometry flipping the sign of coordinate `i` in `ℝ³`. -/
private noncomputable def flipCoord (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => WithLp.toLp 2 (fun k => if k = i then -x.ofLp k else x.ofLp k)
      invFun := fun x => WithLp.toLp 2 (fun k => if k = i then -x.ofLp k else x.ofLp k)
      map_add' := fun x y => by ext k; by_cases hk : k = i <;> simp [hk, add_comm]
      map_smul' := fun c x => by ext k; by_cases hk : k = i <;> simp [hk]
      left_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk] }
    (fun x => by
      have h : ‖WithLp.toLp 2 (fun k => if k = i then -x.ofLp k else x.ofLp k)‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i <;> simp [hk]
      simpa using h.le)
    (fun x => by
      have h : ‖WithLp.toLp 2 (fun k => if k = i then -x.ofLp k else x.ofLp k)‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i <;> simp [hk]
      simpa using h.le)

private theorem flipCoord_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (flipCoord i x).ofLp k = if k = i then -x.ofLp k else x.ofLp k := rfl

/-- Linear isometry swapping coordinates `i` and `j` in `ℝ³`. -/
private noncomputable def swapCoord (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x : EuclideanSpace ℝ (Fin 3) =>
        WithLp.toLp 2 (fun k => x.ofLp (Equiv.swap i j k))
      invFun := fun x : EuclideanSpace ℝ (Fin 3) =>
        WithLp.toLp 2 (fun k => x.ofLp (Equiv.swap i j k))
      map_add' := fun x y => by ext k; simp
      map_smul' := fun c x => by ext k; simp
      left_inv := fun x => by ext k; simp
      right_inv := fun x => by ext k; simp }
    (fun x => by
      have h : ‖WithLp.toLp 2 (fun k => x.ofLp (Equiv.swap i j k))‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Equiv.sum_comp (Equiv.swap i j) (fun k => ‖x.ofLp k‖ ^ 2)
      simpa using h.le)
    (fun x => by
      have h : ‖WithLp.toLp 2 (fun k => x.ofLp (Equiv.swap i j k))‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Equiv.sum_comp (Equiv.swap i j) (fun k => ‖x.ofLp k‖ ^ 2)
      simpa using h.le)

private theorem swapCoord_apply (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (swapCoord i j x).ofLp k = x.ofLp (Equiv.swap i j k) := rfl

/-- Surface area of the unit 2-sphere: `∫_{|n|=1} dS = 4π` (`main.tex:295`, `304`). -/
theorem sphereMeasure_real_univ :
    sphereMeasure.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hvol]
  ring

/-- Measurable equivalence on `S²` induced by a linear isometry equivalence of `ℝ³`. -/
private noncomputable def sphereIsometryMeasurableEquiv
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun n := ⟨e n.1, by simp⟩
  invFun n := ⟨e.symm n.1, by simp⟩
  left_inv n := by ext1; exact e.symm_apply_apply n.1
  right_inv n := by ext1; exact e.apply_symm_apply n.1
  measurable_toFun :=
    ((e.continuous.comp continuous_subtype_val).subtype_mk (fun n => by simp)).measurable
  measurable_invFun :=
    ((e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun n => by simp)).measurable

/-- Rotation/reflection invariance of integration over `S²` under linear isometries of `ℝ³`. -/
private theorem integral_sphere_comp_isometry
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      g ⟨e n.1, by simp⟩ ∂sphereMeasure =
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g n ∂sphereMeasure := by
  have hmp : MeasurePreserving (sphereIsometryMeasurableEquiv e) sphereMeasure sphereMeasure :=
    measurePreserving_restrictSphere e
  exact hmp.integral_comp' g

/-- Odd coordinate integral vanishes on `S²`: `∫_{|n|=1} n_i dS = 0` (`main.tex:288`). -/
theorem integral_sphere_coord (i : Fin 3) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, n.1.ofLp i ∂sphereMeasure = 0 := by
  have hcomp := integral_sphere_comp_isometry (flipCoord i)
    (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => n.1.ofLp i)
  have hneg : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (flipCoord i n.1).ofLp i = -(n.1.ofLp i) := fun n => by simp [flipCoord_apply]
  simp_rw [hneg, integral_neg] at hcomp
  linarith

/-- Off-diagonal quadratic integral vanishes on `S²`: `∫_{|n|=1} n_j n_k dS = 0` for `j ≠ k`
(`main.tex:289`). -/
theorem integral_sphere_coord_mul_ne {j k : Fin 3} (hjk : j ≠ k) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      n.1.ofLp j * n.1.ofLp k ∂sphereMeasure = 0 := by
  have hcomp := integral_sphere_comp_isometry (flipCoord j)
    (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => n.1.ofLp j * n.1.ofLp k)
  have hneg : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (flipCoord j n.1).ofLp j * (flipCoord j n.1).ofLp k = -(n.1.ofLp j * n.1.ofLp k) :=
    fun n => by simp [flipCoord_apply, hjk.symm]
  simp_rw [hneg, integral_neg] at hcomp
  linarith

/-- Diagonal quadratic integral on `S²`: `∫_{|n|=1} n_i² dS = 4π / 3` (`main.tex:296`). -/
theorem integral_sphere_coord_sq (i : Fin 3) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (n.1.ofLp i) ^ 2 ∂sphereMeasure = 4 * Real.pi / 3 := by
  have heq : ∀ j : Fin 3,
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (n.1.ofLp j) ^ 2 ∂sphereMeasure =
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (n.1.ofLp i) ^ 2 ∂sphereMeasure := by
    intro j
    have hcomp := integral_sphere_comp_isometry (swapCoord i j)
      (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (n.1.ofLp i) ^ 2)
    have hval : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((swapCoord i j n.1).ofLp i) ^ 2 = (n.1.ofLp j) ^ 2 := fun n => by
      rw [swapCoord_apply, Equiv.swap_apply_left]
    simpa [hval] using hcomp
  have hint : ∀ j : Fin 3,
      Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (n.1.ofLp j) ^ 2)
        sphereMeasure := by
    intro j
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hcont : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        n.1.ofLp j) := (EuclideanSpace.proj j).continuous.comp continuous_subtype_val
    exact hcont.pow 2
  have hsum_one : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (n.1.ofLp 0) ^ 2 + (n.1.ofLp 1) ^ 2 + (n.1.ofLp 2) ^ 2 = 1 := by
    intro n
    have hnorm : ‖n.1‖ = 1 := by simp
    have hsq := EuclideanSpace.norm_sq_eq n.1
    rw [hnorm, one_pow, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hint01 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (n.1.ofLp 0) ^ 2 + (n.1.ofLp 1) ^ 2) sphereMeasure := (hint 0).add (hint 1)
  have hsum_int :
      (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (n.1.ofLp 0) ^ 2 ∂sphereMeasure) +
      (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (n.1.ofLp 1) ^ 2 ∂sphereMeasure) +
      (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (n.1.ofLp 2) ^ 2 ∂sphereMeasure) =
      4 * Real.pi := by
    rw [← integral_add (hint 0) (hint 1), ← integral_add hint01 (hint 2)]
    simp_rw [hsum_one]
    rw [integral_const, sphereMeasure_real_univ]
    ring
  rw [heq 0, heq 1, heq 2] at hsum_int
  linarith

/-- Expansion of `R_n(φ) A R_n(φ)ᴴ` into constant, linear, diagonal-quadratic, and cross-quadratic
terms in `n` (`main.tex:281-284`). -/
theorem rotGate_conj_expand {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    rotGate n φ * A * (rotGate n φ)ᴴ =
      ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) • A +
      ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
        (((n 0 ^ 2 : ℝ) : ℂ) • (pauliX * A * pauliX) +
          ((n 1 ^ 2 : ℝ) : ℂ) • (pauliY * A * pauliY) +
          ((n 2 ^ 2 : ℝ) : ℂ) • (pauliZ * A * pauliZ)) +
      (Complex.I * ((Real.cos (φ / 2) * Real.sin (φ / 2) : ℝ) : ℂ)) •
        ((n 0 : ℂ) • (A * pauliX - pauliX * A) +
          (n 1 : ℂ) • (A * pauliY - pauliY * A) +
          (n 2 : ℂ) • (A * pauliZ - pauliZ * A)) +
      ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
        (((n 0 * n 1 : ℝ) : ℂ) • (pauliX * A * pauliY + pauliY * A * pauliX) +
          ((n 1 * n 2 : ℝ) : ℂ) • (pauliY * A * pauliZ + pauliZ * A * pauliY) +
          ((n 2 * n 0 : ℝ) : ℂ) • (pauliZ * A * pauliX + pauliX * A * pauliZ)) := by
  have hR := rotGate_eq_cos_sub_sin hn φ
  have hRh : (rotGate n φ)ᴴ = (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n := by
    rw [rotGate_conjTranspose, rotGate_eq_cos_sub_sin hn]
    simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
      sub_neg_eq_add]
  set c : ℂ := (Real.cos (φ / 2) : ℂ)
  set s : ℂ := (Real.sin (φ / 2) : ℂ)
  set P : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli n
  have hstep1 : rotGate n φ * A * (rotGate n φ)ᴴ =
      (c * c) • A + (Complex.I * (c * s)) • (A * P - P * A) + (s * s) • (P * A * P) := by
    rw [hRh, hR]
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub]
    have hcoeff : (Complex.I * s) * (Complex.I * s) = -(s * s) := by
      calc
        (Complex.I * s) * (Complex.I * s) = (Complex.I * Complex.I) * (s * s) := by ring
        _ = -(s * s) := by rw [hi]; ring
    rw [hcoeff, neg_smul]
    have hcs : c * (Complex.I * s) = Complex.I * (c * s) := by ring
    have hsc : (Complex.I * s) * c = Complex.I * (c * s) := by ring
    rw [hcs, hsc]
    abel
  have hPAP : P * A * P =
      (((n 0 ^ 2 : ℝ) : ℂ) • (pauliX * A * pauliX) +
        ((n 1 ^ 2 : ℝ) : ℂ) • (pauliY * A * pauliY) +
        ((n 2 ^ 2 : ℝ) : ℂ) • (pauliZ * A * pauliZ)) +
      (((n 0 * n 1 : ℝ) : ℂ) • (pauliX * A * pauliY + pauliY * A * pauliX) +
        ((n 1 * n 2 : ℝ) : ℂ) • (pauliY * A * pauliZ + pauliZ * A * pauliY) +
        ((n 2 * n 0 : ℝ) : ℂ) • (pauliZ * A * pauliX + pauliX * A * pauliZ)) := by
    simp only [P, pauli_eq_linear_comb]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    push_cast
    simp only [sq, mul_comm (n 1 : ℂ) (n 0 : ℂ), mul_comm (n 2 : ℂ) (n 1 : ℂ),
      mul_comm (n 0 : ℂ) (n 2 : ℂ)]
    abel
  have hcommP : A * P - P * A =
      (n 0 : ℂ) • (A * pauliX - pauliX * A) +
      (n 1 : ℂ) • (A * pauliY - pauliY * A) +
      (n 2 : ℂ) • (A * pauliZ - pauliZ * A) := by
    simp only [P, pauli_eq_linear_comb, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have hc2 : c * c = ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) := by simp [c, sq]
  have hs2 : s * s = ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) := by simp [s, sq]
  have hcs2 : c * s = ((Real.cos (φ / 2) * Real.sin (φ / 2) : ℝ) : ℂ) := by simp [c, s]
  rw [hstep1, hc2, hs2, hcs2, hPAP, smul_add ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ), hcommP]
  abel

/-- Coercion from real to complex scalar multiplication on matrices. -/
private theorem ofReal_smul_matrix (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

/-- Exact surface integral of `R_n(φ) A R_n(φ)ᴴ` over `S²` (`main.tex:300`). -/
theorem integral_sphere_rotGate_conj (φ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        rotGate n.1.ofLp φ * A * (rotGate n.1.ofLp φ)ᴴ ∂sphereMeasure) =
      (4 * Real.pi : ℝ) •
        (((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) • A +
          ((Real.sin (φ / 2) ^ 2 / 3 : ℝ) : ℂ) •
            (pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ)) := by
  have hdot : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      n.1.ofLp ⬝ᵥ n.1.ofLp = 1 := by
    intro n
    have hnorm : ‖n.1‖ = 1 := by simp
    have hsq := EuclideanSpace.norm_sq_eq n.1
    rw [hnorm, one_pow] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq.symm
  have hfun : (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      rotGate n.1.ofLp φ * A * (rotGate n.1.ofLp φ)ᴴ) =
      fun n =>
        ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) • A +
        ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
          (((n.1.ofLp 0 ^ 2 : ℝ) : ℂ) • (pauliX * A * pauliX) +
            ((n.1.ofLp 1 ^ 2 : ℝ) : ℂ) • (pauliY * A * pauliY) +
            ((n.1.ofLp 2 ^ 2 : ℝ) : ℂ) • (pauliZ * A * pauliZ)) +
        (Complex.I * ((Real.cos (φ / 2) * Real.sin (φ / 2) : ℝ) : ℂ)) •
          ((n.1.ofLp 0 : ℂ) • (A * pauliX - pauliX * A) +
            (n.1.ofLp 1 : ℂ) • (A * pauliY - pauliY * A) +
            (n.1.ofLp 2 : ℂ) • (A * pauliZ - pauliZ * A)) +
        ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
          (((n.1.ofLp 0 * n.1.ofLp 1 : ℝ) : ℂ) • (pauliX * A * pauliY + pauliY * A * pauliX) +
            ((n.1.ofLp 1 * n.1.ofLp 2 : ℝ) : ℂ) • (pauliY * A * pauliZ + pauliZ * A * pauliY) +
            ((n.1.ofLp 2 * n.1.ofLp 0 : ℝ) : ℂ) • (pauliZ * A * pauliX + pauliX * A * pauliZ)) := by
    funext n
    exact rotGate_conj_expand (hdot n) φ A
  rw [hfun]
  have hint_c : ∀ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℂ), Continuous f →
      Integrable (fun n => (f n : ℂ) • M) sphereMeasure := by
    intro f M hf
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (Complex.continuous_ofReal.comp hf).smul continuous_const
  have hint_eval : ∀ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℂ),
      (∫ n, (f n : ℂ) • M ∂sphereMeasure) = ((∫ n, f n ∂sphereMeasure : ℝ) : ℂ) • M := by
    intro f M
    simp_rw [ofReal_smul_matrix]
    rw [integral_smul_const]
  have hc0 : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => n.1.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  have hc1 : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => n.1.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
  have hc2 : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => n.1.ofLp 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hint_add : ∀ {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Matrix (Fin 2) (Fin 2) ℂ},
      Integrable f sphereMeasure → Integrable g sphereMeasure →
      Integrable (fun n => f n + g n) sphereMeasure :=
    fun hf hg => hf.add hg
  have hint_smul : ∀ (c : ℂ) {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Matrix (Fin 2) (Fin 2) ℂ}, Integrable f sphereMeasure →
      Integrable (fun n => c • f n) sphereMeasure :=
    fun c _ hf => hf.smul c
  have hint_const : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) • A) sphereMeasure := integrable_const _
  have hint_diag0 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((n.1.ofLp 0 ^ 2 : ℝ) : ℂ) • (pauliX * A * pauliX)) sphereMeasure :=
    hint_c (fun n => n.1.ofLp 0 ^ 2) _ (hc0.pow 2)
  have hint_diag1 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((n.1.ofLp 1 ^ 2 : ℝ) : ℂ) • (pauliY * A * pauliY)) sphereMeasure :=
    hint_c (fun n => n.1.ofLp 1 ^ 2) _ (hc1.pow 2)
  have hint_diag2 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((n.1.ofLp 2 ^ 2 : ℝ) : ℂ) • (pauliZ * A * pauliZ)) sphereMeasure :=
    hint_c (fun n => n.1.ofLp 2 ^ 2) _ (hc2.pow 2)
  have hint_diag01 := hint_add hint_diag0 hint_diag1
  have hint_diag : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
        (((n.1.ofLp 0 ^ 2 : ℝ) : ℂ) • (pauliX * A * pauliX) +
          ((n.1.ofLp 1 ^ 2 : ℝ) : ℂ) • (pauliY * A * pauliY) +
          ((n.1.ofLp 2 ^ 2 : ℝ) : ℂ) • (pauliZ * A * pauliZ))) sphereMeasure :=
    hint_smul _ (hint_add hint_diag01 hint_diag2)
  have hint_lin0 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (n.1.ofLp 0 : ℂ) • (A * pauliX - pauliX * A)) sphereMeasure :=
    hint_c (fun n => n.1.ofLp 0) _ hc0
  have hint_lin1 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (n.1.ofLp 1 : ℂ) • (A * pauliY - pauliY * A)) sphereMeasure :=
    hint_c (fun n => n.1.ofLp 1) _ hc1
  have hint_lin2 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (n.1.ofLp 2 : ℂ) • (A * pauliZ - pauliZ * A)) sphereMeasure :=
    hint_c (fun n => n.1.ofLp 2) _ hc2
  have hint_lin01 := hint_add hint_lin0 hint_lin1
  have hint_lin : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (Complex.I * ((Real.cos (φ / 2) * Real.sin (φ / 2) : ℝ) : ℂ)) •
        ((n.1.ofLp 0 : ℂ) • (A * pauliX - pauliX * A) +
          (n.1.ofLp 1 : ℂ) • (A * pauliY - pauliY * A) +
          (n.1.ofLp 2 : ℂ) • (A * pauliZ - pauliZ * A))) sphereMeasure :=
    hint_smul _ (hint_add hint_lin01 hint_lin2)
  have hint_cross0 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((n.1.ofLp 0 * n.1.ofLp 1 : ℝ) : ℂ) • (pauliX * A * pauliY + pauliY * A * pauliX))
      sphereMeasure :=
    hint_c (fun n => n.1.ofLp 0 * n.1.ofLp 1) _ (hc0.mul hc1)
  have hint_cross1 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((n.1.ofLp 1 * n.1.ofLp 2 : ℝ) : ℂ) • (pauliY * A * pauliZ + pauliZ * A * pauliY))
      sphereMeasure :=
    hint_c (fun n => n.1.ofLp 1 * n.1.ofLp 2) _ (hc1.mul hc2)
  have hint_cross2 : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((n.1.ofLp 2 * n.1.ofLp 0 : ℝ) : ℂ) • (pauliZ * A * pauliX + pauliX * A * pauliZ))
      sphereMeasure :=
    hint_c (fun n => n.1.ofLp 2 * n.1.ofLp 0) _ (hc2.mul hc0)
  have hint_cross01 := hint_add hint_cross0 hint_cross1
  have hint_cross : Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
        (((n.1.ofLp 0 * n.1.ofLp 1 : ℝ) : ℂ) • (pauliX * A * pauliY + pauliY * A * pauliX) +
          ((n.1.ofLp 1 * n.1.ofLp 2 : ℝ) : ℂ) • (pauliY * A * pauliZ + pauliZ * A * pauliY) +
          ((n.1.ofLp 2 * n.1.ofLp 0 : ℝ) : ℂ) • (pauliZ * A * pauliX + pauliX * A * pauliZ)))
      sphereMeasure :=
    hint_smul _ (hint_add hint_cross01 hint_cross2)
  rw [integral_add (hint_add (hint_add hint_const hint_diag) hint_lin) hint_cross,
    integral_add (hint_add hint_const hint_diag) hint_lin,
    integral_add hint_const hint_diag]
  have hI_const : (∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) • A ∂sphereMeasure) =
      (4 * Real.pi : ℝ) • (((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) • A) := by
    rw [integral_const, sphereMeasure_real_univ]
  have hI_diag : (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
        (((n.1.ofLp 0 ^ 2 : ℝ) : ℂ) • (pauliX * A * pauliX) +
          ((n.1.ofLp 1 ^ 2 : ℝ) : ℂ) • (pauliY * A * pauliY) +
          ((n.1.ofLp 2 ^ 2 : ℝ) : ℂ) • (pauliZ * A * pauliZ)) ∂sphereMeasure) =
      (4 * Real.pi : ℝ) • (((Real.sin (φ / 2) ^ 2 / 3 : ℝ) : ℂ) •
        (pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ)) := by
    rw [integral_smul, integral_add hint_diag01 hint_diag2,
      integral_add hint_diag0 hint_diag1, hint_eval, hint_eval, hint_eval,
      integral_sphere_coord_sq 0, integral_sphere_coord_sq 1, integral_sphere_coord_sq 2]
    rw [← smul_add, ← smul_add, smul_smul, ← ofReal_smul_matrix, smul_smul]
    congr 1
    push_cast
    ring
  have hI_lin : (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Complex.I * ((Real.cos (φ / 2) * Real.sin (φ / 2) : ℝ) : ℂ)) •
        ((n.1.ofLp 0 : ℂ) • (A * pauliX - pauliX * A) +
          (n.1.ofLp 1 : ℂ) • (A * pauliY - pauliY * A) +
          (n.1.ofLp 2 : ℂ) • (A * pauliZ - pauliZ * A)) ∂sphereMeasure) = 0 := by
    rw [integral_smul, integral_add hint_lin01 hint_lin2,
      integral_add hint_lin0 hint_lin1, hint_eval, hint_eval, hint_eval,
      integral_sphere_coord 0, integral_sphere_coord 1, integral_sphere_coord 2]
    simp
  have hI_cross : (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) •
        (((n.1.ofLp 0 * n.1.ofLp 1 : ℝ) : ℂ) • (pauliX * A * pauliY + pauliY * A * pauliX) +
          ((n.1.ofLp 1 * n.1.ofLp 2 : ℝ) : ℂ) • (pauliY * A * pauliZ + pauliZ * A * pauliY) +
          ((n.1.ofLp 2 * n.1.ofLp 0 : ℝ) : ℂ) • (pauliZ * A * pauliX + pauliX * A * pauliZ))
        ∂sphereMeasure) = 0 := by
    rw [integral_smul, integral_add hint_cross01 hint_cross2,
      integral_add hint_cross0 hint_cross1, hint_eval, hint_eval, hint_eval,
      integral_sphere_coord_mul_ne (by decide : (0 : Fin 3) ≠ 1),
      integral_sphere_coord_mul_ne (by decide : (1 : Fin 3) ≠ 2),
      integral_sphere_coord_mul_ne (by decide : (2 : Fin 3) ≠ 0)]
    simp
  rw [hI_const, hI_diag, hI_lin, hI_cross, add_zero, add_zero, ← smul_add]

/-- Normalized spherical average of `R_n(φ) A R_n(φ)ᴴ` (`main.tex:308`). -/
noncomputable def sphereAvgRotConj (φ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (4 * Real.pi)⁻¹ •
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      rotGate n.1.ofLp φ * A * (rotGate n.1.ofLp φ)ᴴ ∂sphereMeasure

/-- Closed form of the normalized `S²` average (`main.tex:308`). -/
theorem sphereAvgRotConj_eq (φ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    sphereAvgRotConj φ A =
      ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) • A +
        ((Real.sin (φ / 2) ^ 2 / 3 : ℝ) : ℂ) •
          (pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ) := by
  unfold sphereAvgRotConj
  rw [integral_sphere_rotGate_conj, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

end SphereIntegrals

section AngleIntegralsAndChannel

/-- The `(φ, α)` integration region `|φ/2 + α| ≤ δ ∧ |φ/2 - α| ≤ δ` (`main.tex:250`, `272`). -/
def angleRegion (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 / 2 + p.2| ≤ δ ∧ |p.1 / 2 - p.2| ≤ δ}

/-- Linear change of variables `(u, v) ↦ (u + v, (u - v) / 2)` mapping `[-δ, δ]²` onto
`angleRegion δ` with Jacobian determinant `-1`. -/
private noncomputable def angleChangeCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1 + p.2, (p.1 - p.2) / 2)
      invFun := fun q => (q.1 / 2 + q.2, q.1 / 2 - q.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      left_inv := fun p => by ext <;> ring
      right_inv := fun q => by ext <;> ring }

private theorem angleChangeCLE_apply (p : ℝ × ℝ) :
    angleChangeCLE p = (p.1 + p.2, (p.1 - p.2) / 2) := rfl

private theorem det_angleChangeCLE :
    LinearMap.det (angleChangeCLE : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -1 := by
  let b := Pi.basisFun ℝ (Fin 2)
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := e.conj (angleChangeCLE : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
  have hconj : LinearMap.det (angleChangeCLE : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = LinearMap.det f :=
    (LinearMap.det_conj (angleChangeCLE : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) e).symm
  rw [hconj, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b f 0 0 = 1 := by simp [f, b, e, angleChangeCLE_apply]
  have h01 : LinearMap.toMatrix b b f 0 1 = 1 := by simp [f, b, e, angleChangeCLE_apply]
  have h10 : LinearMap.toMatrix b b f 1 0 = 1 / 2 := by simp [f, b, e, angleChangeCLE_apply]
  have h11 : LinearMap.toMatrix b b f 1 1 = -(1 / 2) := by
    simp [f, b, e, angleChangeCLE_apply]
    ring
  rw [h00, h01, h10, h11]
  ring

private theorem measurePreserving_angleChangeCLE :
    MeasurePreserving angleChangeCLE (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  refine ⟨angleChangeCLE.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply angleChangeCLE.continuous.measurable hs, Measure.volume_eq_prod]
  have hpre := Measure.addHaar_preimage_continuousLinearEquiv
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) angleChangeCLE s
  have hdet_symm : LinearMap.det (angleChangeCLE.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -1 := by
    have hmul := LinearMap.det_comp (angleChangeCLE.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      (angleChangeCLE : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    have hcomp : (angleChangeCLE.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp
        (angleChangeCLE : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = LinearMap.id := by
      ext <;> simp
    rw [hcomp, LinearMap.det_id, det_angleChangeCLE] at hmul
    linarith
  rw [hpre, hdet_symm]
  simp

private theorem angleChangeCLE_preimage_angleRegion (δ : ℝ) :
    angleChangeCLE ⁻¹' angleRegion δ = Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, angleRegion, Set.mem_ofPred_eq, angleChangeCLE_apply,
    Set.mem_prod, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Change of variables from `angleRegion δ` to the square `[-δ, δ]²`. -/
private theorem setIntegral_angleRegion_eq_box {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (δ : ℝ) (g : ℝ → E) :
    (∫ p in angleRegion δ, g p.1 ∂(volume : Measure (ℝ × ℝ))) =
      ∫ q in Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ, g (q.1 + q.2) ∂(volume : Measure (ℝ × ℝ)) := by
  have hcomp := measurePreserving_angleChangeCLE.setIntegral_preimage_emb
    angleChangeCLE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun p : ℝ × ℝ => g p.1) (angleRegion δ)
  rw [angleChangeCLE_preimage_angleRegion] at hcomp
  simpa [angleChangeCLE_apply] using hcomp.symm

/-- Master box integral: `∬_{[-δ, δ]²} cos(c (u + v)) du dv = (2 / c²) (1 - cos(2 c δ))`
for `c ≠ 0` and `0 ≤ δ`. -/
private theorem setIntegral_box_cos {c δ : ℝ} (hc : c ≠ 0) (hδ : 0 ≤ δ) :
    (∫ q in Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ, Real.cos (c * (q.1 + q.2))
      ∂(volume : Measure (ℝ × ℝ))) =
      (2 / c ^ 2) * (1 - Real.cos (2 * c * δ)) := by
  have hcos_expand : (fun q : ℝ × ℝ => Real.cos (c * (q.1 + q.2))) =
      fun q => Real.cos (c * q.1) * Real.cos (c * q.2) -
        Real.sin (c * q.1) * Real.sin (c * q.2) := by
    funext q
    rw [mul_add, Real.cos_add]
  rw [hcos_expand]
  have hbox : IsCompact (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) := isCompact_Icc.prod isCompact_Icc
  have hint1 : IntegrableOn (fun q : ℝ × ℝ => Real.cos (c * q.1) * Real.cos (c * q.2))
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) volume :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_snd))).continuousOn.integrableOn_compact hbox
  have hint2 : IntegrableOn (fun q : ℝ × ℝ => Real.sin (c * q.1) * Real.sin (c * q.2))
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) volume :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_sin.comp
        (continuous_const.mul continuous_snd))).continuousOn.integrableOn_compact hbox
  rw [integral_sub hint1 hint2]
  have hprod1 : (∫ q in Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ,
      Real.cos (c * q.1) * Real.cos (c * q.2) ∂(volume : Measure (ℝ × ℝ))) =
      (∫ u in Set.Icc (-δ) δ, Real.cos (c * u)) * (∫ v in Set.Icc (-δ) δ, Real.cos (c * v)) := by
    simpa [Measure.volume_eq_prod] using
      setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun u => Real.cos (c * u)) (fun v => Real.cos (c * v)) (Set.Icc (-δ) δ) (Set.Icc (-δ) δ)
  have hprod2 : (∫ q in Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ,
      Real.sin (c * q.1) * Real.sin (c * q.2) ∂(volume : Measure (ℝ × ℝ))) =
      (∫ u in Set.Icc (-δ) δ, Real.sin (c * u)) * (∫ v in Set.Icc (-δ) δ, Real.sin (c * v)) := by
    simpa [Measure.volume_eq_prod] using
      setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun u => Real.sin (c * u)) (fun v => Real.sin (c * v)) (Set.Icc (-δ) δ) (Set.Icc (-δ) δ)
  rw [hprod1, hprod2]
  have hle : -δ ≤ δ := by linarith
  have hIcos : (∫ u in Set.Icc (-δ) δ, Real.cos (c * u)) = 2 * Real.sin (c * δ) / c := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hderiv : ∀ x ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun u => Real.sin (c * u) / c) (Real.cos (c * x)) x := by
      intro x _
      have h1 := ((Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id x).const_mul c)).div_const c
      refine h1.congr_deriv ?_
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_neg, Real.sin_neg]
    ring
  have hIsin : (∫ u in Set.Icc (-δ) δ, Real.sin (c * u)) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hderiv : ∀ x ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun u => -(Real.cos (c * u) / c)) (Real.sin (c * x)) x := by
      intro x _
      have h1 := (((Real.hasDerivAt_cos (c * x)).comp x
        ((hasDerivAt_id x).const_mul c)).div_const c).neg
      refine h1.congr_deriv ?_
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_neg, Real.cos_neg]
    ring
  rw [hIcos, hIsin, mul_zero, sub_zero]
  have hdouble : 1 - Real.cos (2 * c * δ) = 2 * Real.sin (c * δ) ^ 2 := by
    have h : 2 * c * δ = 2 * (c * δ) := by ring
    rw [h, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (c * δ)]
  rw [hdouble]
  field_simp [hc]

private theorem setIntegral_box_one {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ _ in Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ, (1 : ℝ) ∂(volume : Measure (ℝ × ℝ))) =
      4 * δ ^ 2 := by
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-δ) δ) (Set.Icc (-δ) δ)
  simp only [mul_one] at h
  rw [Measure.volume_eq_prod, h, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ δ - -δ), smul_eq_mul, mul_one]
  ring

/-- Normalization constant of the 2D Haar integral (`main.tex:318`):
`∬_{|φ/2 ± α| ≤ δ} sin²(φ/2) dφ dα = 2 δ² + cos(2 δ) - 1`. -/
theorem integral_angleRegion_sin_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ p in angleRegion δ, Real.sin (p.1 / 2) ^ 2 ∂(volume : Measure (ℝ × ℝ))) =
      2 * δ ^ 2 + Real.cos (2 * δ) - 1 := by
  rw [setIntegral_angleRegion_eq_box (g := fun φ => Real.sin (φ / 2) ^ 2)]
  have htrig : (fun q : ℝ × ℝ => Real.sin ((q.1 + q.2) / 2) ^ 2) =
      fun q => (1 / 2 : ℝ) * ((1 : ℝ) - Real.cos (1 * (q.1 + q.2))) := by
    funext q
    have h := Real.cos_two_mul' ((q.1 + q.2) / 2)
    have h2 : 2 * ((q.1 + q.2) / 2) = 1 * (q.1 + q.2) := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq ((q.1 + q.2) / 2)]
  rw [htrig, integral_const_mul]
  have hbox : IsCompact (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) := isCompact_Icc.prod isCompact_Icc
  have hint1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) volume :=
    continuousOn_const.integrableOn_compact hbox
  have hint2 : IntegrableOn (fun q : ℝ × ℝ => Real.cos (1 * (q.1 + q.2)))
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) volume :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_fst.add continuous_snd))).continuousOn.integrableOn_compact
      hbox
  rw [integral_sub hint1 hint2, setIntegral_box_one hδ, setIntegral_box_cos one_ne_zero hδ]
  simp only [one_pow, div_one, mul_one]
  ring

/-- First Haar moment integral (`main.tex:313`):
`∬_{|φ/2 ± α| ≤ δ} sin²(φ/2) cos²(φ/2) dφ dα = (8 δ² + cos(4 δ) - 1) / 16`. -/
theorem integral_angleRegion_sin_sq_cos_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ p in angleRegion δ,
        Real.sin (p.1 / 2) ^ 2 * Real.cos (p.1 / 2) ^ 2 ∂(volume : Measure (ℝ × ℝ))) =
      (8 * δ ^ 2 + Real.cos (4 * δ) - 1) / 16 := by
  rw [setIntegral_angleRegion_eq_box (g := fun φ => Real.sin (φ / 2) ^ 2 * Real.cos (φ / 2) ^ 2)]
  have htrig : (fun q : ℝ × ℝ =>
      Real.sin ((q.1 + q.2) / 2) ^ 2 * Real.cos ((q.1 + q.2) / 2) ^ 2) =
      fun q => (1 / 8 : ℝ) * ((1 : ℝ) - Real.cos (2 * (q.1 + q.2))) := by
    funext q
    have h1 := Real.sin_two_mul ((q.1 + q.2) / 2)
    have h2 := Real.cos_two_mul' (q.1 + q.2)
    have h3 : 2 * ((q.1 + q.2) / 2) = q.1 + q.2 := by ring
    rw [h3] at h1
    have h1sq : Real.sin (q.1 + q.2) ^ 2 =
        4 * (Real.sin ((q.1 + q.2) / 2) ^ 2 * Real.cos ((q.1 + q.2) / 2) ^ 2) := by
      rw [h1]; ring
    linarith [h1sq, h2, Real.sin_sq_add_cos_sq (q.1 + q.2)]
  rw [htrig, integral_const_mul]
  have hbox : IsCompact (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) := isCompact_Icc.prod isCompact_Icc
  have hint1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) volume :=
    continuousOn_const.integrableOn_compact hbox
  have hint2 : IntegrableOn (fun q : ℝ × ℝ => Real.cos (2 * (q.1 + q.2)))
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) volume :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_fst.add continuous_snd))).continuousOn.integrableOn_compact
      hbox
  rw [integral_sub hint1 hint2, setIntegral_box_one hδ, setIntegral_box_cos two_ne_zero hδ]
  have h4 : 2 * (2 : ℝ) * δ = 4 * δ := by ring
  rw [h4]
  ring

/-- Second Haar moment integral (`main.tex:314`):
`∬_{|φ/2 ± α| ≤ δ} sin⁴(φ/2) dφ dα = (24 δ² + 16 cos(2 δ) - cos(4 δ) - 15) / 16`. -/
theorem integral_angleRegion_sin_pow_four {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ p in angleRegion δ, Real.sin (p.1 / 2) ^ 4 ∂(volume : Measure (ℝ × ℝ))) =
      (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / 16 := by
  have hsplit : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 4) =
      fun p => Real.sin (p.1 / 2) ^ 2 - Real.sin (p.1 / 2) ^ 2 * Real.cos (p.1 / 2) ^ 2 := by
    funext p
    have h := Real.sin_sq_add_cos_sq (p.1 / 2)
    nlinarith
  rw [hsplit]
  have hreg_compact : IsCompact (angleRegion δ) := by
    have himg : angleRegion δ = angleChangeCLE '' (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) := by
      ext q
      simp only [Set.mem_image]
      constructor
      · intro hq
        refine ⟨angleChangeCLE.symm q, ?_, angleChangeCLE.apply_symm_apply q⟩
        have h := Set.ext_iff.mp (angleChangeCLE_preimage_angleRegion δ) (angleChangeCLE.symm q)
        simpa using h.mp (by simpa using hq)
      · rintro ⟨p, hp, rfl⟩
        exact (Set.ext_iff.mp (angleChangeCLE_preimage_angleRegion δ) p).mpr hp
    rw [himg]
    exact (isCompact_Icc.prod isCompact_Icc).image angleChangeCLE.continuous
  have hint1 : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2) (angleRegion δ) volume :=
    ((Real.continuous_sin.comp
      (continuous_fst.div_const 2)).pow 2).continuousOn.integrableOn_compact hreg_compact
  have hint2 : IntegrableOn (fun p : ℝ × ℝ =>
      Real.sin (p.1 / 2) ^ 2 * Real.cos (p.1 / 2) ^ 2) (angleRegion δ) volume :=
    (((Real.continuous_sin.comp (continuous_fst.div_const 2)).pow 2).mul
      ((Real.continuous_cos.comp
        (continuous_fst.div_const 2)).pow 2)).continuousOn.integrableOn_compact hreg_compact
  rw [integral_sub hint1 hint2, integral_angleRegion_sin_sq hδ,
    integral_angleRegion_sin_sq_cos_sq hδ]
  ring

/-- Elementary 8th-order Taylor sandwich for `Real.cos` on `ℝ`, derived from repeated
monotonicity on `[0, ∞)`. -/
private theorem cos_taylor_bounds (t : ℝ) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t ∧
      Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x →
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · have h := hnonneg (-t) (neg_nonneg.mpr ht)
      rw [Real.cos_neg] at h
      have h2 : (-t) ^ 2 = t ^ 2 := by ring
      have h4 : (-t) ^ 4 = t ^ 4 := by ring
      have h6 : (-t) ^ 6 = t ^ 6 := by ring
      have h8 : (-t) ^ 8 = t ^ 8 := by ring
      rwa [h2, h4, h6, h8] at h
  have hmono : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, 0 ≤ x → 0 ≤ f' x) →
      f 0 = 0 → ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro f f' hf hf' h0 x hx
    have hdiff : Differentiable ℝ f := fun y => (hf y).differentiableAt
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn (fun y hy => by
          rw [(hf y).deriv]
          exact hf' y (interior_subset hy))
    rw [← h0]
    exact hm (le_rfl : (0 : ℝ) ≤ 0) hx hx
  have h1 : ∀ x, 0 ≤ x → 0 ≤ x - Real.sin x := by
    refine hmono (fun x => x - Real.sin x) (fun x => 1 - Real.cos x)
      (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
      (fun x _ => by linarith [Real.cos_le_one x]) (by simp)
  have h2 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
    refine hmono (fun x => Real.cos x - (1 - x ^ 2 / 2)) (fun x => x - Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).sub
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
        refine hd.congr_deriv ?_; norm_num; ring)
      h1 (by simp)
  have h3 : ∀ x, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) := by
    refine hmono (fun x => Real.sin x - (x - x ^ 3 / 6))
      (fun x => Real.cos x - (1 - x ^ 2 / 2))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).sub
          ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
        refine hd.congr_deriv ?_; norm_num; ring)
      h2 (by simp)
  have h4 : ∀ x, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
    refine hmono (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (fun x => Real.sin x - (x - x ^ 3 / 6))
      (fun x => by
        have hd := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
        refine hd.congr_deriv ?_; norm_num; ring)
      h3 (by simp)
  have h5 : ∀ x, 0 ≤ x → 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by
    refine hmono (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (fun x => by
        have hd := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
        refine hd.congr_deriv ?_; norm_num; ring)
      h4 (by simp)
  have h6 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
    refine hmono (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).sub
          ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
        refine hd.congr_deriv ?_; norm_num; ring)
      h5 (by simp)
  have h7 : ∀ x, 0 ≤ x →
      0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
    refine hmono (fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).sub
          ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
        refine hd.congr_deriv ?_; norm_num; ring)
      h6 (by simp)
  have h8 : ∀ x, 0 ≤ x →
      0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x := by
    refine hmono (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (fun x => by
        have hd := (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x)
        refine hd.congr_deriv ?_; norm_num; ring)
      h7 (by simp)
  intro x hx
  exact ⟨by linarith [h6 x hx], by linarith [h8 x hx]⟩

/-- Positivity of the 2D Haar normalization constant `2 δ² + cos(2 δ) - 1` for all `δ > 0`. -/
theorem haarNormConst_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < 2 * δ ^ 2 + Real.cos (2 * δ) - 1 := by
  by_cases h1 : δ ≤ 1
  · have hlb := (cos_taylor_bounds (2 * δ)).1
    have hpow : δ ^ 6 ≤ δ ^ 4 := by
      have hsq : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (δ ^ 2)]
    have h4 : 0 < δ ^ 4 := pow_pos hδ 4
    nlinarith
  · push Not at h1
    nlinarith [Real.neg_one_le_cos (2 * δ)]

/-- `angleRegion δ` is compact for every `δ : ℝ`. -/
theorem isCompact_angleRegion (δ : ℝ) : IsCompact (angleRegion δ) := by
  have himg : angleRegion δ = angleChangeCLE '' (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) := by
    ext q
    simp only [Set.mem_image]
    constructor
    · intro hq
      refine ⟨angleChangeCLE.symm q, ?_, angleChangeCLE.apply_symm_apply q⟩
      have h := Set.ext_iff.mp (angleChangeCLE_preimage_angleRegion δ) (angleChangeCLE.symm q)
      simpa using h.mp (by simpa using hq)
    · rintro ⟨p, hp, rfl⟩
      exact (Set.ext_iff.mp (angleChangeCLE_preimage_angleRegion δ) p).mpr hp
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image angleChangeCLE.continuous

/-- Single-qubit depolarizing channel `A ↦ (1 - p) A + p Tr(A) (I / 2)` (`main.tex:418`). -/
noncomputable def depolarizingChannel (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • A + ((p / 2 : ℝ) : ℂ) • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Entrywise evaluation of `depolarizingChannel p A`. -/
theorem depolarizingChannel_apply (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    depolarizingChannel p A i j =
      ((1 - p : ℝ) : ℂ) * A i j +
        ((p / 2 : ℝ) : ℂ) * (A.trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  simp [depolarizingChannel]

/-- The depolarizing channel commutes with conjugate transpose. -/
theorem depolarizingChannel_conjTranspose (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (depolarizingChannel p A)ᴴ = depolarizingChannel p Aᴴ := by
  simp only [depolarizingChannel, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.trace_conjTranspose]

/-- Exact depolarizing probability produced by Haar averaging over `|φ/2 ± α| ≤ δ`
(`main.tex:322`, `331`):
`p_exact(δ) = (24 δ² + 16 cos(2 δ) - cos(4 δ) - 15) / (12 (2 δ² + cos(2 δ) - 1))`. -/
noncomputable def exactDepolProb (δ : ℝ) : ℝ :=
  (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
    (12 * (2 * δ ^ 2 + Real.cos (2 * δ) - 1))

/-- Normalized Haar expectation `𝔼_δ[F(n, φ)]` over `angleRegion δ × S²` weighted by `sin²(φ/2)`
(`main.tex:272`, `934`). -/
noncomputable def haarExpect (δ : ℝ) (F : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * δ ^ 2 + Real.cos (2 * δ) - 1)⁻¹ •
    ∫ p in angleRegion δ,
      Real.sin (p.1 / 2) ^ 2 •
        ((4 * Real.pi)⁻¹ •
          ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F n.1.ofLp p.1 ∂sphereMeasure)
      ∂(volume : Measure (ℝ × ℝ))

/-- `haarExpect δ` preserves constants for `δ > 0`. -/
theorem haarExpect_const {δ : ℝ} (hδ : 0 < δ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    haarExpect δ (fun _ _ => C) = C := by
  have hnorm_ne : 2 * δ ^ 2 + Real.cos (2 * δ) - 1 ≠ 0 := ne_of_gt (haarNormConst_pos hδ)
  unfold haarExpect
  simp only [integral_const, sphereMeasure_real_univ, smul_smul,
    inv_mul_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0), one_smul]
  rw [integral_smul_const, integral_angleRegion_sin_sq hδ.le, smul_smul,
    inv_mul_cancel₀ hnorm_ne, one_smul]

/-- Congruence of `haarExpect` for functions agreeing on unit vectors `n ⬝ᵥ n = 1`. -/
theorem haarExpect_congr {δ : ℝ} {F G : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hFG : ∀ (n : Fin 3 → ℝ), n ⬝ᵥ n = 1 → ∀ φ : ℝ, F n φ = G n φ) :
    haarExpect δ F = haarExpect δ G := by
  have hdot : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, n.1.ofLp ⬝ᵥ n.1.ofLp = 1 := by
    intro n
    have hnorm : ‖n.1‖ = 1 := by simp
    have hsq := EuclideanSpace.norm_sq_eq n.1
    rw [hnorm, one_pow] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq.symm
  unfold haarExpect
  congr 1
  refine setIntegral_congr_fun (isCompact_angleRegion δ).measurableSet fun p _ => ?_
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => hFG n.1.ofLp (hdot n) p.1)

/-- Additivity of `haarExpect` under inner and outer integrability. -/
theorem haarExpect_add (δ : ℝ) {F G : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hFi : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      F n.1.ofLp φ) sphereMeasure)
    (hGi : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      G n.1.ofLp φ) sphereMeasure)
    (hFo : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 •
      ((4 * Real.pi)⁻¹ • ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F n.1.ofLp p.1 ∂sphereMeasure)) (angleRegion δ) volume)
    (hGo : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 •
      ((4 * Real.pi)⁻¹ • ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        G n.1.ofLp p.1 ∂sphereMeasure)) (angleRegion δ) volume) :
    haarExpect δ (fun n φ => F n φ + G n φ) = haarExpect δ F + haarExpect δ G := by
  unfold haarExpect
  have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F n.1.ofLp p.1 + G n.1.ofLp p.1 ∂sphereMeasure)) =
      fun p => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F n.1.ofLp p.1 ∂sphereMeasure) +
      Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, G n.1.ofLp p.1 ∂sphereMeasure) := by
    funext p
    rw [integral_add (hFi p.1) (hGi p.1), smul_add, smul_add]
  rw [hfun, integral_add hFo hGo, smul_add]

/-- Subtractivity of `haarExpect` under inner and outer integrability. -/
theorem haarExpect_sub (δ : ℝ) {F G : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hFi : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      F n.1.ofLp φ) sphereMeasure)
    (hGi : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      G n.1.ofLp φ) sphereMeasure)
    (hFo : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 •
      ((4 * Real.pi)⁻¹ • ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F n.1.ofLp p.1 ∂sphereMeasure)) (angleRegion δ) volume)
    (hGo : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 •
      ((4 * Real.pi)⁻¹ • ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        G n.1.ofLp p.1 ∂sphereMeasure)) (angleRegion δ) volume) :
    haarExpect δ (fun n φ => F n φ - G n φ) = haarExpect δ F - haarExpect δ G := by
  unfold haarExpect
  have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F n.1.ofLp p.1 - G n.1.ofLp p.1 ∂sphereMeasure)) =
      fun p => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F n.1.ofLp p.1 ∂sphereMeasure) -
      Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, G n.1.ofLp p.1 ∂sphereMeasure) := by
    funext p
    rw [integral_sub (hFi p.1) (hGi p.1), smul_sub, smul_sub]
  rw [hfun, integral_sub hFo hGo, smul_sub]

/-- Any `ℝ`-linear map on `2 × 2` complex matrices commutes with `haarExpect`. -/
theorem haarExpect_map_linear (δ : ℝ)
    (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    {F : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hFi : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      F n.1.ofLp φ) sphereMeasure)
    (hFo : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 •
      ((4 * Real.pi)⁻¹ • ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F n.1.ofLp p.1 ∂sphereMeasure)) (angleRegion δ) volume) :
    haarExpect δ (fun n φ => L (F n φ)) = L (haarExpect δ F) := by
  let Lc : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := L.toContinuousLinearMap
  unfold haarExpect
  have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        L (F n.1.ofLp p.1) ∂sphereMeasure)) =
      fun p => Lc (Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F n.1.ofLp p.1 ∂sphereMeasure)) := by
    funext p
    have h1 := Lc.integral_comp_comm (hFi p.1)
    change Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Lc (F n.1.ofLp p.1) ∂sphereMeasure) = _
    rw [h1, map_smul, map_smul]
  rw [hfun, Lc.integral_comp_comm hFo, ← map_smul]
  rfl

/-- Normalized Haar-averaged single-qubit error channel over `angleRegion δ × S²`
(`main.tex:272`, `322`). -/
noncomputable def averagedErrorChannel (δ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  haarExpect δ (fun n φ => rotGate n φ * A * (rotGate n φ)ᴴ)

/-- `averagedErrorChannel δ A` is the normalized Haar expectation of `R_n(φ) A R_n(φ)ᴴ`. -/
theorem averagedErrorChannel_eq_haarExpect (δ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    averagedErrorChannel δ A = haarExpect δ (fun n φ => rotGate n φ * A * (rotGate n φ)ᴴ) := by
  unfold averagedErrorChannel
  rfl

/-- Exact Pauli-channel representation of the normalized Haar-averaged error channel
(`main.tex:322`). -/
theorem averagedErrorChannel_eq_pauli_form {δ : ℝ} (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    averagedErrorChannel δ A =
      (((8 * δ ^ 2 + Real.cos (4 * δ) - 1) /
          (16 * (2 * δ ^ 2 + Real.cos (2 * δ) - 1)) : ℝ) : ℂ) • A +
        (((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
            (48 * (2 * δ ^ 2 + Real.cos (2 * δ) - 1)) : ℝ) : ℂ) •
          (pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ) := by
  have hnorm_pos : 0 < 2 * δ ^ 2 + Real.cos (2 * δ) - 1 := haarNormConst_pos hδ
  have hnorm_ne : 2 * δ ^ 2 + Real.cos (2 * δ) - 1 ≠ 0 := ne_of_gt hnorm_pos
  unfold averagedErrorChannel haarExpect
  have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        rotGate n.1.ofLp p.1 * A * (rotGate n.1.ofLp p.1)ᴴ ∂sphereMeasure)) =
      fun p => (Real.sin (p.1 / 2) ^ 2 * Real.cos (p.1 / 2) ^ 2) • A +
        (Real.sin (p.1 / 2) ^ 4 / 3) •
          (pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ) := by
    funext p
    change Real.sin (p.1 / 2) ^ 2 • sphereAvgRotConj p.1 A = _
    rw [sphereAvgRotConj_eq, smul_add, ofReal_smul_matrix, ofReal_smul_matrix, smul_smul, smul_smul]
    congr 1
    congr 1
    ring
  rw [hfun]
  have hreg_compact : IsCompact (angleRegion δ) := isCompact_angleRegion δ
  have hint1 : IntegrableOn (fun p : ℝ × ℝ =>
      (Real.sin (p.1 / 2) ^ 2 * Real.cos (p.1 / 2) ^ 2) • A) (angleRegion δ) volume :=
    ((((Real.continuous_sin.comp (continuous_fst.div_const 2)).pow 2).mul
      ((Real.continuous_cos.comp (continuous_fst.div_const 2)).pow 2)).smul
      continuous_const).continuousOn.integrableOn_compact hreg_compact
  have hint2 : IntegrableOn (fun p : ℝ × ℝ =>
      (Real.sin (p.1 / 2) ^ 4 / 3) •
        (pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ))
      (angleRegion δ) volume :=
    (((((Real.continuous_sin.comp (continuous_fst.div_const 2)).pow 4).div_const 3)).smul
      continuous_const).continuousOn.integrableOn_compact hreg_compact
  rw [integral_add hint1 hint2, integral_smul_const, integral_smul_const, integral_div,
    integral_angleRegion_sin_sq_cos_sq hδ.le, integral_angleRegion_sin_pow_four hδ.le,
    smul_add, smul_smul, smul_smul, ofReal_smul_matrix, ofReal_smul_matrix]
  congr 1
  · congr 1; field_simp [hnorm_ne]
  · congr 1; field_simp [hnorm_ne]; ring

/-- Exact equivalence of the Haar-averaged error channel with a single-qubit depolarizing channel
of probability `exactDepolProb δ` (`main.tex:322`, `331`, `418`). -/
theorem averagedErrorChannel_eq_depolarizingChannel {δ : ℝ} (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    averagedErrorChannel δ A = depolarizingChannel (exactDepolProb δ) A := by
  set D : ℝ := 2 * δ ^ 2 + Real.cos (2 * δ) - 1 with hD_def
  have hD_ne : D ≠ 0 := ne_of_gt (haarNormConst_pos hδ)
  rw [averagedErrorChannel_eq_pauli_form hδ A, pauli_xyz_conj_sum A, smul_sub,
    depolarizingChannel, exactDepolProb]
  have hcA_real : (8 * δ ^ 2 + Real.cos (4 * δ) - 1) / (16 * D) -
      (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (48 * D) =
      1 - (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (12 * D) := by
    have hAB : (8 * δ ^ 2 + Real.cos (4 * δ) - 1) +
        (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) = 16 * D := by
      rw [hD_def]; ring
    have h48 : (48 * D : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hD_ne
    apply mul_right_cancel₀ h48
    have h1 : (8 * δ ^ 2 + Real.cos (4 * δ) - 1) / (16 * D) * (48 * D) =
        3 * (8 * δ ^ 2 + Real.cos (4 * δ) - 1) := by field_simp [hD_ne]; ring
    have h2 : (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (48 * D) * (48 * D) =
        24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15 := div_mul_cancel₀ _ h48
    have h3 : (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (12 * D) * (48 * D) =
        4 * (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) := by
      field_simp [hD_ne]; ring
    rw [sub_mul, sub_mul, one_mul, h1, h2, h3]
    linarith
  have hcA : (((8 * δ ^ 2 + Real.cos (4 * δ) - 1) / (16 * D) : ℝ) : ℂ) -
      (((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (48 * D) : ℝ) : ℂ) =
      ((1 - (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (12 * D) : ℝ) : ℂ) := by
    exact_mod_cast hcA_real
  have hcI_real : (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (48 * D) * 2 =
      (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (12 * D) / 2 := by
    field_simp [hD_ne]
    ring
  have hcI : (((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
      (48 * D) : ℝ) : ℂ) * (2 * A.trace) =
      (((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
        (12 * D) / 2 : ℝ) : ℂ) * A.trace := by
    rw [← mul_assoc, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, ← Complex.ofReal_mul, hcI_real]
  calc
    (((8 * δ ^ 2 + Real.cos (4 * δ) - 1) / (16 * D) : ℝ) : ℂ) • A +
      ((((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (48 * D) : ℝ) : ℂ) •
        ((2 * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
      (((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (48 * D) : ℝ) : ℂ) • A)
      = ((((8 * δ ^ 2 + Real.cos (4 * δ) - 1) / (16 * D) : ℝ) : ℂ) -
          (((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
            (48 * D) : ℝ) : ℂ)) • A +
        ((((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
            (48 * D) : ℝ) : ℂ) * (2 * A.trace)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [sub_smul, smul_smul]; abel
    _ = _ := by
        rw [hcA, hcI, smul_smul]

/-- For all `δ > 0`, `0 ≤ exactDepolProb δ ≤ 4 / 3`. -/
theorem exactDepolProb_bounds {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ exactDepolProb δ ∧ exactDepolProb δ ≤ 4 / 3 := by
  have hnorm_pos : 0 < 2 * δ ^ 2 + Real.cos (2 * δ) - 1 := haarNormConst_pos hδ
  have hmeas_reg : MeasurableSet (angleRegion δ) := by
    have := angleChangeCLE_preimage_angleRegion δ
    rw [show angleRegion δ = angleChangeCLE.symm ⁻¹' (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) by
      ext q
      have h := Set.ext_iff.mp this (angleChangeCLE.symm q)
      simpa using h]
    exact angleChangeCLE.symm.continuous.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hI2_nonneg : 0 ≤ (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / 16 := by
    rw [← integral_angleRegion_sin_pow_four hδ.le]
    exact setIntegral_nonneg hmeas_reg (fun p _ => by positivity)
  have hI1_nonneg : 0 ≤ (8 * δ ^ 2 + Real.cos (4 * δ) - 1) / 16 := by
    rw [← integral_angleRegion_sin_sq_cos_sq hδ.le]
    exact setIntegral_nonneg hmeas_reg (fun p _ => by positivity)
  unfold exactDepolProb
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    linarith

end AngleIntegralsAndChannel

section Asymptotics

/-- Taylor expansion of the second Haar coefficient (`main.tex:327`):
`(24 δ² + 16 cos(2 δ) - cos(4 δ) - 15) / (16 (2 δ² + cos(2 δ) - 1)) = 2 δ² / 5 + O(δ⁴)`
as `δ → 0`. -/
theorem haarCoeff_sin_pow_four_isBigO :
    (fun δ : ℝ =>
        (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
          (16 * (2 * δ ^ 2 + Real.cos (2 * δ) - 1)) - 2 * δ ^ 2 / 5) =O[𝓝 0]
      (fun δ : ℝ => δ ^ 4) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ δ ^ 4)]
  by_cases h0 : δ = 0
  · subst h0; simp
  · have habs : 0 < |δ| := abs_pos.mpr h0
    set D : ℝ := 2 * δ ^ 2 + Real.cos (2 * δ) - 1
    have hD_pos : 0 < D := by
      have h := haarNormConst_pos habs
      have hcos_abs : Real.cos (2 * |δ|) = Real.cos (2 * δ) := by
        rcases le_total 0 δ with hle | hle
        · rw [abs_of_nonneg hle]
        · rw [abs_of_nonpos hle, mul_neg, Real.cos_neg]
      have hsq_abs : |δ| ^ 2 = δ ^ 2 := sq_abs δ
      dsimp only [D]
      linarith [h, hcos_abs, hsq_abs]
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hc2 := cos_taylor_bounds (2 * δ)
    have hc4 := cos_taylor_bounds (4 * δ)
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith [sq_abs δ]
    have hδ4_nonneg : 0 ≤ δ ^ 4 := by positivity
    have hδ6_le : δ ^ 6 ≤ δ ^ 4 := by nlinarith
    have hδ8_nonneg : 0 ≤ δ ^ 8 := by positivity
    have hD_lb : 26 / 45 * δ ^ 4 ≤ D := by
      dsimp only [D]; nlinarith [hc2.1]
    have hnum_le : |5 * (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) -
        32 * δ ^ 2 * D| ≤ 20 * δ ^ 8 := by
      rw [abs_le]
      dsimp only [D]
      constructor <;> nlinarith [hc2.1, hc2.2, hc4.1, hc4.2]
    have hfrac : (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (16 * D) -
        2 * δ ^ 2 / 5 =
        (5 * (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) - 32 * δ ^ 2 * D) /
        (80 * D) := by
      field_simp [hD_ne]
      ring
    change |(24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (16 * D) -
        2 * δ ^ 2 / 5| ≤ 1 * δ ^ 4
    rw [hfrac, abs_div, abs_of_pos (by positivity : 0 < 80 * D), div_le_iff₀ (by positivity)]
    nlinarith [hnum_le, hD_lb]

/-- Taylor expansion of the first Haar coefficient (`main.tex:326`):
`(8 δ² + cos(4 δ) - 1) / (16 (2 δ² + cos(2 δ) - 1)) = 1 - 2 δ² / 5 + O(δ⁴)` as `δ → 0`. -/
theorem haarCoeff_sin_sq_cos_sq_isBigO :
    (fun δ : ℝ =>
        (8 * δ ^ 2 + Real.cos (4 * δ) - 1) /
          (16 * (2 * δ ^ 2 + Real.cos (2 * δ) - 1)) - (1 - 2 * δ ^ 2 / 5)) =O[𝓝[≠] 0]
      (fun δ : ℝ => δ ^ 4) := by
  have h : (fun δ : ℝ =>
        (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) /
          (16 * (2 * δ ^ 2 + Real.cos (2 * δ) - 1)) - 2 * δ ^ 2 / 5) =O[𝓝[≠] 0]
      (fun δ : ℝ => δ ^ 4) :=
    haarCoeff_sin_pow_four_isBigO.mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  refine (h.neg_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
  set D : ℝ := 2 * δ ^ 2 + Real.cos (2 * δ) - 1 with hD_def
  have hD_pos : 0 < D := by
    have hpos := haarNormConst_pos (abs_pos.mpr hδ)
    have hcos_abs : Real.cos (2 * |δ|) = Real.cos (2 * δ) := by
      rcases le_total 0 δ with hle | hle
      · rw [abs_of_nonneg hle]
      · rw [abs_of_nonpos hle, mul_neg, Real.cos_neg]
    have hsq_abs : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    dsimp only [D]
    linarith [hpos, hcos_abs, hsq_abs]
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  change -((24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (16 * D) -
      2 * δ ^ 2 / 5) = (8 * δ ^ 2 + Real.cos (4 * δ) - 1) / (16 * D) - (1 - 2 * δ ^ 2 / 5)
  have h16 : (16 * D : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hD_ne
  have hAB : (8 * δ ^ 2 + Real.cos (4 * δ) - 1) +
      (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) = 16 * D := by
    rw [hD_def]; ring
  have hdiv : (8 * δ ^ 2 + Real.cos (4 * δ) - 1) / (16 * D) +
      (24 * δ ^ 2 + 16 * Real.cos (2 * δ) - Real.cos (4 * δ) - 15) / (16 * D) = 1 := by
    rw [← add_div, hAB, div_self h16]
  linarith

/-- Taylor expansion of the exact depolarizing probability (`main.tex:331`, `418`):
`exactDepolProb δ = 8 δ² / 15 + O(δ⁴)` as `δ → 0`. -/
theorem exactDepolProb_sub_isBigO :
    (fun δ : ℝ => exactDepolProb δ - 8 * δ ^ 2 / 15) =O[𝓝 0] (fun δ : ℝ => δ ^ 4) := by
  have h := haarCoeff_sin_pow_four_isBigO.const_mul_left (4 / 3 : ℝ)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards with δ
  unfold exactDepolProb
  set D : ℝ := 2 * δ ^ 2 + Real.cos (2 * δ) - 1
  by_cases hD : D = 0
  · simp [hD]; ring
  · field_simp [hD]
    ring

/-- Taylor expansion of `arccos(1 - x)` near `0⁺` (`main.tex:438`):
`arccos(1 - x) = √(2 x) + O(x^{3/2})` as `x → 0⁺`. -/
theorem arccos_one_sub_isBigO :
    (fun x : ℝ => Real.arccos (1 - x) - Real.sqrt (2 * x)) =O[𝓝[≥] 0]
      (fun x : ℝ => x ^ ((3 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
  filter_upwards [hmem] with x ⟨hx0, hx1⟩
  set δ : ℝ := Real.arccos (1 - x)
  have hδ0 : 0 ≤ δ := Real.arccos_nonneg _
  have hδ_le : δ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  have hcos : Real.cos δ = 1 - x := Real.cos_arccos (by linarith) (by linarith)
  have hsin_sq : Real.sin (δ / 2) ^ 2 = x / 2 := by
    have h := Real.cos_two_mul' (δ / 2)
    have h2 : 2 * (δ / 2) = δ := by ring
    rw [h2, hcos] at h
    linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  have hsin_nonneg : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_eq : Real.sin (δ / 2) = Real.sqrt (x / 2) := by
    rw [← Real.sqrt_sq hsin_nonneg, hsin_sq]
  have h2sin : 2 * Real.sin (δ / 2) = Real.sqrt (2 * x) := by
    rw [hsin_eq]
    have hsq1 : (2 * Real.sqrt (x / 2)) ^ 2 = 2 * x := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq2 : (Real.sqrt (2 * x)) ^ 2 = 2 * x := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (x / 2), Real.sqrt_nonneg (2 * x)]
  have hlower : Real.sqrt (2 * x) ≤ δ := by
    rw [← h2sin]
    linarith [Real.sin_le (by linarith : 0 ≤ δ / 2)]
  have hhalf_lt : δ / 2 ≤ 1 := by linarith [Real.pi_lt_four]
  have hcube : δ / 2 - (δ / 2) ^ 3 / 6 ≤ Real.sin (δ / 2) :=
    Real.sin_ge_sub_cube (by linarith)
  have hδ_le_2sqrt : δ / 2 ≤ 6 / 5 * Real.sqrt (x / 2) := by
    have hle1 : (δ / 2) ^ 3 ≤ δ / 2 := by nlinarith [sq_nonneg (δ / 2)]
    rw [← hsin_eq]
    nlinarith
  have hdiff : δ - Real.sqrt (2 * x) ≤ (δ / 2) ^ 3 / 3 := by
    rw [← h2sin]; linarith
  have hpow32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0 (by norm_num)]
    congr 1; norm_num
  have hsqrt_pow : Real.sqrt (x / 2) ^ 3 = x * Real.sqrt x / (2 * Real.sqrt 2) := by
    have hsq : Real.sqrt (x / 2) ^ 2 = x / 2 := Real.sq_sqrt (by positivity)
    rw [pow_succ, hsq, Real.sqrt_div hx0]
    ring
  have hupper : (δ / 2) ^ 3 / 3 ≤ x ^ ((3 : ℝ) / 2) := by
    have h1 : (δ / 2) ^ 3 ≤ (6 / 5 * Real.sqrt (x / 2)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hδ_le_2sqrt 3
    rw [mul_pow, hsqrt_pow] at h1
    rw [hpow32]
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hxsqrt : 0 ≤ x * Real.sqrt x := by positivity
    have h2 : (6 / 5 : ℝ) ^ 3 / (3 * (2 * Real.sqrt 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    calc
      (δ / 2) ^ 3 / 3 ≤ (6 / 5 : ℝ) ^ 3 * (x * Real.sqrt x / (2 * Real.sqrt 2)) / 3 := by
        linarith
      _ = ((6 / 5 : ℝ) ^ 3 / (3 * (2 * Real.sqrt 2))) * (x * Real.sqrt x) := by ring
      _ ≤ 1 * (x * Real.sqrt x) := mul_le_mul_of_nonneg_right h2 hxsqrt
      _ = x * Real.sqrt x := one_mul _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  linarith

/-- Quadratic scaling of the asymptotic depolarizing probability `p = 8 δ² / 15 = O(ε²)`
(`\label{eq:epsilon_quadratic}`, `main.tex:434`). -/
theorem depolProb_asymp_isBigO_sq :
    (fun ε : ℝ => 8 * (errorAngle ε) ^ 2 / 15) =O[𝓝[≥] 0] (fun ε : ℝ => ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
  filter_upwards [hmem] with ε ⟨hε0, hε1⟩
  set δ : ℝ := errorAngle ε
  have hδ0 : 0 ≤ δ := errorAngle_nonneg ε
  have hδ_le : δ ≤ Real.pi / 2 := errorAngle_le_pi_div_two (by nlinarith)
  have hcos : Real.cos δ = 1 - ε ^ 2 / 2 := by linarith [one_sub_cos_errorAngle hε0 (by linarith)]
  have hsin_sq : Real.sin (δ / 2) ^ 2 = ε ^ 2 / 4 := by
    have h := Real.cos_two_mul' (δ / 2)
    have h2 : 2 * (δ / 2) = δ := by ring
    rw [h2, hcos] at h
    linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  have hsin_nonneg : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_eq : Real.sin (δ / 2) = ε / 2 := by
    have hsq : Real.sin (δ / 2) ^ 2 = (ε / 2) ^ 2 := by linarith
    nlinarith
  have hhalf_lt : δ / 2 ≤ 1 := by linarith [Real.pi_lt_four]
  have hcube : δ / 2 - (δ / 2) ^ 3 / 6 ≤ Real.sin (δ / 2) :=
    Real.sin_ge_sub_cube (by linarith)
  have hδ_le_eps : δ ≤ 6 / 5 * ε := by
    have hle1 : (δ / 2) ^ 3 ≤ δ / 2 := by nlinarith [sq_nonneg (δ / 2)]
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  nlinarith

/-- Quadratic scaling of the exact Haar depolarizing probability
`exactDepolProb (errorAngle ε) = O(ε²)` (`\label{eq:epsilon_quadratic}`, `main.tex:434`). -/
theorem exactDepolProb_errorAngle_isBigO_sq :
    (fun ε : ℝ => exactDepolProb (errorAngle ε)) =O[𝓝[≥] 0] (fun ε : ℝ => ε ^ 2) := by
  have hcont : Tendsto errorAngle (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto errorAngle (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [errorAngle_zero] using (continuous_errorAngle.continuousAt (x := 0)).tendsto
    exact ht.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
  have hcomp : (fun ε : ℝ => exactDepolProb (errorAngle ε) - 8 * (errorAngle ε) ^ 2 / 15)
      =O[𝓝[≥] 0] (fun ε : ℝ => (errorAngle ε) ^ 4) :=
    exactDepolProb_sub_isBigO.comp_tendsto hcont
  have h4 : (fun ε : ℝ => (errorAngle ε) ^ 4) =O[𝓝[≥] 0] (fun ε : ℝ => ε ^ 2) := by
    have hsq := depolProb_asymp_isBigO_sq.const_mul_left (15 / 8 : ℝ)
    have herr2 : (fun ε : ℝ => (errorAngle ε) ^ 2) =O[𝓝[≥] 0] (fun ε : ℝ => ε ^ 2) := by
      refine hsq.congr' ?_ EventuallyEq.rfl
      filter_upwards with ε; ring
    have herr4 := herr2.mul herr2
    have heps4 : (fun ε : ℝ => ε ^ 2 * ε ^ 2) =O[𝓝[≥] 0] (fun ε : ℝ => ε ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Icc_mem_nhdsGE (zero_lt_one (α := ℝ))] with ε ⟨hε0, hε1⟩
      simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 * ε ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ ε ^ 2), one_mul]
      have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ε]
    exact (herr4.congr' (by filter_upwards with ε; ring) EventuallyEq.rfl).trans heps4
  have hsum := (hcomp.trans h4).add depolProb_asymp_isBigO_sq
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with ε
  ring

end Asymptotics

end Papers.arxiv_2301_04150
