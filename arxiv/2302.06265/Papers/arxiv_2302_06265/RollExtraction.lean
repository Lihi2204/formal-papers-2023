module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.RotationKinematics
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quaternion Roll Extraction, Gradient Norm, and Lipschitz Error Bounds

Lean 4 formalization of the quaternion-to-roll output map $h(x) = [1\ 0\ 0]\,\bar{h}^{-1}(q/\|q\|)$,
its exact Fréchet derivative and gradient Euclidean norm, the counterexample to the Appendix
A.1(d) Jacobian row norm bound, and the repaired local Lipschitz roll error bound from Nicola
Mimmo and Matteo Zanzi, *High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`).

## Main declarations

- **Quaternion roll extraction & invariance**:
  `Papers.«arxiv-2302.06265».quatRollComplex`, `Papers.«arxiv-2302.06265».quatRollExtract`,
  `Papers.«arxiv-2302.06265».quatRollExtract_smul`,
  `Papers.«arxiv-2302.06265».quatRollExtract_normalize`,
  `Papers.«arxiv-2302.06265».quatRollExtract_eulerToQuat`.
- **Gradient, exact norm, Appendix A.1(d) discrepancy, and repaired Lipschitz bounds**:
  `Papers.«arxiv-2302.06265».quatRollGrad`, `Papers.«arxiv-2302.06265».quatRollGradCLM`,
  `Papers.«arxiv-2302.06265».hasStrictFDerivAt_quatRollExtract`,
  `Papers.«arxiv-2302.06265».hasFDerivAt_quatRollExtract`,
  `Papers.«arxiv-2302.06265».quatRollGrad_norm_eulerToQuat`,
  `Papers.«arxiv-2302.06265».quatRollGrad_appendix_a1_counterexample`,
  `Papers.«arxiv-2302.06265».not_rollError_bound_at_pi`,
  `Papers.«arxiv-2302.06265».abs_sin_half_quatRollExtract_sub_le`,
  `Papers.«arxiv-2302.06265».abs_quatRollExtract_sub_le`.

## Source correspondence

- Section 2 (`\label{eq:hatphi}`, lines 307–310): `quatRollExtract` ($h(\hat{x})$).
- Appendix A.1(d) (lines 1266–1271): `quatRollGrad`, `hasStrictFDerivAt_quatRollExtract`,
  `quatRollGrad_norm_eulerToQuat`, `quatRollGrad_appendix_a1_counterexample`,
  `not_rollError_bound_at_pi`, `abs_quatRollExtract_sub_le`.

## Formalization Notes

- Appendix A.1(d) (line 1271): the Jacobian row norm bound is stated as
  $\sqrt{2} / (2 \cos \bar{\theta})$, whereas the exact Euclidean norm of the gradient of the
  roll extraction map $q \mapsto \phi(q / \|q\|)$ at any unit quaternion
  $q = \bar{h}([\phi, \theta, \psi])$ with $|\theta| < \pi/2$ is $2 / \cos \theta$ (already
  $2 > \sqrt{2}/2$ at $\Theta = 0$); formalized in `quatRollGrad_norm_eulerToQuat` and
  `quatRollGrad_appendix_a1_counterexample`, with the corrected local Lipschitz bound proved in
  `abs_quatRollExtract_sub_le`.
- Section 2 Assumption 4 & Appendix A.1(d) (lines 370–373, 1266–1271): `abs_quatRollExtract_sub_le`
  additionally requires $|\varphi| \le \bar{\varphi} < \pi$ away from the $\mathrm{atan2}$ branch
  cut at $\varphi = \pi$; `not_rollError_bound_at_pi` refutes local Lipschitz continuity under
  $|\theta| \le \bar{\theta} < \pi/2$ alone at $\varphi = \pi$.
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix

/-- Complex number encoding the $(2,2)$ and $(1,2)$ entries of `quatToRotMat q` used to extract
the roll angle via `Complex.arg`. -/
def quatRollComplex (q : Fin 4 → ℝ) : ℂ :=
  ⟨q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2, 2 * (q 0 * q 1 + q 2 * q 3)⟩

theorem quatRollComplex_def (q : Fin 4 → ℝ) : quatRollComplex q =
    ⟨q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2, 2 * (q 0 * q 1 + q 2 * q 3)⟩ := by
  unfold quatRollComplex; rfl

@[simp] theorem quatRollComplex_re (q : Fin 4 → ℝ) :
    (quatRollComplex q).re = q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2 := by
  unfold quatRollComplex; rfl

@[simp] theorem quatRollComplex_im (q : Fin 4 → ℝ) :
    (quatRollComplex q).im = 2 * (q 0 * q 1 + q 2 * q 3) := by
  unfold quatRollComplex; rfl

/-- Roll angle extraction $h(x) = [1\ 0\ 0]\,\bar{h}^{-1}(q / \|q\|)$ expressed canonically as
$\mathrm{atan2}(2(q_0 q_x + q_y q_z),\, q_0^2 - q_x^2 - q_y^2 + q_z^2)$. -/
def quatRollExtract (q : Fin 4 → ℝ) : ℝ := Complex.arg (quatRollComplex q)

theorem quatRollExtract_def (q : Fin 4 → ℝ) :
    quatRollExtract q = Complex.arg (quatRollComplex q) := by
  unfold quatRollExtract; rfl

theorem quatRollComplex_smul (c : ℝ) (q : Fin 4 → ℝ) :
    quatRollComplex (c • q) = (c ^ 2 : ℝ) * quatRollComplex q := by
  apply Complex.ext
  · simp only [quatRollComplex_re, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  · simp only [quatRollComplex_im, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring

/-- Scale invariance of `quatRollExtract`: scaling a quaternion by any nonzero real factor
leaves the extracted roll angle unchanged. -/
theorem quatRollExtract_smul {c : ℝ} (hc : c ≠ 0) (q : Fin 4 → ℝ) :
    quatRollExtract (c • q) = quatRollExtract q := by
  rw [quatRollExtract_def, quatRollComplex_smul, Complex.arg_real_mul _ (sq_pos_of_ne_zero hc)]
  rfl

private lemma fin4_dot_self_nonneg (w : Fin 4 → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

private lemma fin4_sq_le_dot (v : Fin 4 → ℝ) (i : Fin 4) : v i ^ 2 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_four, ← sq]
  fin_cases i <;> dsimp <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private lemma fin4_eq_zero_of_dot_self_eq_zero (w : Fin 4 → ℝ) (hw : w ⬝ᵥ w = 0) : w = 0 := by
  ext i
  exact sq_eq_zero_iff.mp (le_antisymm ((fin4_sq_le_dot w i).trans_eq hw) (sq_nonneg _))

private lemma fin4_euclidean_triangle (u v : Fin 4 → ℝ) :
    Real.sqrt ((u + v) ⬝ᵥ (u + v)) ≤ Real.sqrt (u ⬝ᵥ u) + Real.sqrt (v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have h0 := fin4_dot_self_nonneg ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u)
    have hexp : ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u) ⬝ᵥ ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u) =
        (u ⬝ᵥ u) * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [hexp] at h0
    rcases eq_or_lt_of_le (fin4_dot_self_nonneg u) with hu0 | hu_pos
    · have huz : u = 0 := fin4_eq_zero_of_dot_self_eq_zero u hu0.symm
      simp [huz]
    · nlinarith
  have hcs' : u ⬝ᵥ v ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
    rw [← Real.sqrt_mul (fin4_dot_self_nonneg u)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : (u + v) ⬝ᵥ (u + v) ≤ (Real.sqrt (u ⬝ᵥ u) + Real.sqrt (v ⬝ᵥ v)) ^ 2 := by
    have hadd : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [dotProduct, Pi.add_apply, Fin.sum_univ_four]; ring
    rw [hadd, add_sq, Real.sq_sqrt (fin4_dot_self_nonneg u),
      Real.sq_sqrt (fin4_dot_self_nonneg v)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Normalizing a nonzero quaternion to unit Euclidean norm leaves `quatRollExtract` unchanged. -/
theorem quatRollExtract_normalize {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    quatRollExtract ((Real.sqrt (q ⬝ᵥ q))⁻¹ • q) = quatRollExtract q := by
  have hdot : 0 < q ⬝ᵥ q := lt_of_le_of_ne (fin4_dot_self_nonneg q) fun h0 =>
    hq (fin4_eq_zero_of_dot_self_eq_zero q h0.symm)
  exact quatRollExtract_smul (inv_ne_zero (Real.sqrt_pos.mpr hdot).ne') q

theorem quatRollComplex_eulerToQuat (φ θ ψ : ℝ) :
    quatRollComplex (eulerToQuat ![φ, θ, ψ]) =
      (Real.cos θ : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) := by
  have hrot := quatToRotMat_eulerToQuat ![φ, θ, ψ]
  have h22 := congrArg (fun M => M 2 2) hrot
  have h12 := congrArg (fun M => M 1 2) hrot
  simp only [quatToRotMat_apply, eulerToRotMat_def, Matrix.mul_apply, Fin.sum_univ_three,
    rotX_apply, rotY_apply, rotZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h22 h12
  apply Complex.ext
  · simp only [quatRollComplex_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith [h22]
  · simp only [quatRollComplex_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re]
    linarith [h12]

/-- Exact inversion of `quatRollExtract` on `eulerToQuat ![φ, θ, ψ]` for principal roll angles
$\varphi \in (-\pi, \pi]$ and pitch $|\theta| < \pi/2$. -/
theorem quatRollExtract_eulerToQuat {φ θ ψ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hθ : |θ| < Real.pi / 2) :
    quatRollExtract (eulerToQuat ![φ, θ, ψ]) = φ := by
  rw [quatRollExtract_def, quatRollComplex_eulerToQuat]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  simpa using Complex.arg_mul_cos_add_sin_mul_I hcos hφ

/-- Explicit gradient $\nabla_q h(q) \in \mathbb{R}^4$ of `quatRollExtract` on the slit domain. -/
def quatRollGrad (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2
  let b := 2 * (q 0 * q 1 + q 2 * q 3)
  let r2 := a ^ 2 + b ^ 2
  ![2 * (a * q 1 - b * q 0) / r2, 2 * (a * q 0 + b * q 1) / r2,
    2 * (a * q 3 + b * q 2) / r2, 2 * (a * q 2 - b * q 3) / r2]

theorem quatRollGrad_def (q : Fin 4 → ℝ) : quatRollGrad q =
    ![2 * ((quatRollComplex q).re * q 1 - (quatRollComplex q).im * q 0) /
        Complex.normSq (quatRollComplex q),
      2 * ((quatRollComplex q).re * q 0 + (quatRollComplex q).im * q 1) /
        Complex.normSq (quatRollComplex q),
      2 * ((quatRollComplex q).re * q 3 + (quatRollComplex q).im * q 2) /
        Complex.normSq (quatRollComplex q),
      2 * ((quatRollComplex q).re * q 2 - (quatRollComplex q).im * q 3) /
        Complex.normSq (quatRollComplex q)] := by
  unfold quatRollGrad; simp only [quatRollComplex, Complex.normSq_apply, ← sq]

/-- Continuous linear map $v \mapsto \nabla_q h(q) \cdot v$ representing the Fréchet derivative of
`quatRollExtract` at $q$. -/
def quatRollGradCLM (q : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, quatRollGrad q i • ContinuousLinearMap.proj i

@[simp]
theorem quatRollGradCLM_apply (q v : Fin 4 → ℝ) : quatRollGradCLM q v = quatRollGrad q ⬝ᵥ v := by
  simp [quatRollGradCLM, dotProduct, mul_comm]

theorem hasStrictFDerivAt_quatRollExtract {q : Fin 4 → ℝ}
    (hq : quatRollComplex q ∈ Complex.slitPlane) :
    HasStrictFDerivAt quatRollExtract (quatRollGradCLM q) q := by
  let pr : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hp : ∀ i : Fin 4, HasStrictFDerivAt (fun x : Fin 4 → ℝ => x i) (pr i) q :=
    fun i => (pr i).hasStrictFDerivAt
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hA : HasStrictFDerivAt (fun x : Fin 4 → ℝ => (quatRollComplex x).re)
      (((2 * q 0) • pr 0 - (2 * q 1) • pr 1 - (2 * q 2) • pr 2) + (2 * q 3) • pr 3) q := by
    have hraw := (((hp0.mul hp0).sub (hp1.mul hp1)).sub (hp2.mul hp2)).add (hp3.mul hp3)
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp [quatRollComplex, sq])).congr_fderiv (by ext v; simp [pr]; ring)
  have hB : HasStrictFDerivAt (fun x : Fin 4 → ℝ => (quatRollComplex x).im)
      ((2 : ℝ) • ((q 0 • pr 1 + q 1 • pr 0) + (q 2 • pr 3 + q 3 • pr 2))) q := by
    simpa [quatRollComplex] using ((hp0.mul hp1).add (hp2.mul hp3)).const_mul 2
  have hZ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasStrictFDerivAt.comp q
    (hA.prodMk hB)
  have hZ' : HasStrictFDerivAt quatRollComplex
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((((2 * q 0) • pr 0 - (2 * q 1) • pr 1 - (2 * q 2) • pr 2) + (2 * q 3) • pr 3).prod
          ((2 : ℝ) • ((q 0 • pr 1 + q 1 • pr 0) + (q 2 • pr 3 + q 3 • pr 2))))) q := by
    refine hZ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
  have hArg := Complex.imCLM.hasStrictFDerivAt.comp q
    ((Complex.hasStrictFDerivAt_log_real hq).comp q hZ')
  have hEq : (fun x => Complex.imCLM (Complex.log (quatRollComplex x))) = quatRollExtract := by
    ext x; simp [quatRollExtract_def, Complex.log_im]
  rw [hEq] at hArg
  refine hArg.congr_fderiv ?_
  ext v
  have hns_pos : 0 < Complex.normSq (quatRollComplex q) :=
    Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hq)
  simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_apply,
    one_apply_eq_self, smul_eq_mul, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
    ContinuousLinearMap.proj_apply, pr, quatRollGradCLM_apply, quatRollGrad_def, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply]
  rw [Complex.inv_def, Complex.normSq_apply]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  field_simp [hns_pos.ne']; ring

theorem hasFDerivAt_quatRollExtract {q : Fin 4 → ℝ}
    (hq : quatRollComplex q ∈ Complex.slitPlane) :
    HasFDerivAt quatRollExtract (quatRollGradCLM q) q :=
  (hasStrictFDerivAt_quatRollExtract hq).hasFDerivAt

theorem quatRollGrad_dot_self {q : Fin 4 → ℝ} (hr : quatRollComplex q ≠ 0) :
    quatRollGrad q ⬝ᵥ quatRollGrad q = 4 * (q ⬝ᵥ q) / Complex.normSq (quatRollComplex q) := by
  have hns : Complex.normSq (quatRollComplex q) ≠ 0 := (Complex.normSq_pos.mpr hr).ne'
  rw [quatRollGrad_def]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hns_eq : Complex.normSq (quatRollComplex q) =
      (quatRollComplex q).re ^ 2 + (quatRollComplex q).im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  field_simp [hns]; rw [hns_eq]; ring

theorem quatRollGrad_dot_self_eulerToQuat {φ θ ψ : ℝ} (hθ : Real.cos θ ≠ 0) :
    quatRollGrad (eulerToQuat ![φ, θ, ψ]) ⬝ᵥ quatRollGrad (eulerToQuat ![φ, θ, ψ]) =
      4 / (Real.cos θ) ^ 2 := by
  have hcmplx : quatRollComplex (eulerToQuat ![φ, θ, ψ]) ≠ 0 := by
    rw [quatRollComplex_eulerToQuat]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ) fun h0 => ?_
    have hre : Real.cos φ = 0 := by
      have hr := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re] at hr
      linarith
    have him : Real.sin φ = 0 := by
      have hi := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.zero_im] at hi
      linarith
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [quatRollGrad_dot_self hcmplx, eulerToQuat_dot_self, quatRollComplex_eulerToQuat,
    Complex.normSq_mul, Complex.normSq_ofReal]
  have hunit : Complex.normSq ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) = 1 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [hunit, mul_one, mul_one, ← sq]

/-- Exact Euclidean norm of the gradient of `quatRollExtract` at a unit quaternion
$\bar{h}([\varphi, \theta, \psi])$ with $|\theta| < \pi/2$ equals $2 / \cos \theta$. -/
theorem quatRollGrad_norm_eulerToQuat {φ θ ψ : ℝ} (hθ : |θ| < Real.pi / 2) :
    Real.sqrt (quatRollGrad (eulerToQuat ![φ, θ, ψ]) ⬝ᵥ
        quatRollGrad (eulerToQuat ![φ, θ, ψ])) = 2 / Real.cos θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  rw [quatRollGrad_dot_self_eulerToQuat hcos.ne',
    show (4 : ℝ) / Real.cos θ ^ 2 = (2 / Real.cos θ) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Counterexample to the Appendix A.1(d) bound $\sqrt{2} / (2 \cos \bar{\theta})$:
at $q = \bar{h}(0, 0, 0) = (1, 0, 0, 0)$ (so $\theta = \bar{\theta} = 0$), the true gradient
Euclidean norm is $2$, strictly exceeding $\sqrt{2} / (2 \cos 0) = \sqrt{2} / 2$. -/
theorem quatRollGrad_appendix_a1_counterexample :
    let q := eulerToQuat ![0, 0, 0]
    q = ![1, 0, 0, 0] ∧
      Real.sqrt (quatRollGrad q ⬝ᵥ quatRollGrad q) = 2 ∧
      Real.sqrt 2 / (2 * Real.cos 0) < Real.sqrt (quatRollGrad q ⬝ᵥ quatRollGrad q) := by
  have hq : eulerToQuat ![0, 0, 0] = ![1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp
  have hnorm : Real.sqrt (quatRollGrad (eulerToQuat ![0, 0, 0]) ⬝ᵥ
      quatRollGrad (eulerToQuat ![0, 0, 0])) = 2 := by
    simpa using quatRollGrad_norm_eulerToQuat (φ := 0) (θ := 0) (ψ := 0) (by simp [Real.pi_pos])
  refine ⟨hq, hnorm, ?_⟩
  rw [hnorm, Real.cos_zero, mul_one]
  have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma norm_quatRollComplex_sub_le (p q : Fin 4 → ℝ) :
    ‖quatRollComplex p - quatRollComplex q‖ ≤
      Real.sqrt ((p - q) ⬝ᵥ (p - q)) * Real.sqrt ((p + q) ⬝ᵥ (p + q)) := by
  let u1 : ℂ := ⟨p 0 - q 0, p 1 - q 1⟩
  let u2 : ℂ := ⟨p 0 + q 0, p 1 + q 1⟩
  let v1 : ℂ := ⟨p 3 - q 3, p 2 - q 2⟩
  let v2 : ℂ := ⟨p 3 + q 3, p 2 + q 2⟩
  have hdiff : quatRollComplex p - quatRollComplex q = u1 * u2 + v1 * v2 := by
    apply Complex.ext <;> simp [quatRollComplex, u1, u2, v1, v2] <;> ring
  have hnorm_le : ‖quatRollComplex p - quatRollComplex q‖ ≤ ‖u1‖ * ‖u2‖ + ‖v1‖ * ‖v2‖ := by
    rw [hdiff]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
  have h1 : ‖u1‖ ^ 2 + ‖v1‖ ^ 2 = (p - q) ⬝ᵥ (p - q) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, u1, v1, dotProduct,
      Pi.sub_apply, Fin.sum_univ_four]; ring
  have h2 : ‖u2‖ ^ 2 + ‖v2‖ ^ 2 = (p + q) ⬝ᵥ (p + q) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, u2, v2, dotProduct,
      Pi.add_apply, Fin.sum_univ_four]; ring
  have hsq_rhs : (‖u1‖ * ‖u2‖ + ‖v1‖ * ‖v2‖) ^ 2 ≤
      ((p - q) ⬝ᵥ (p - q)) * ((p + q) ⬝ᵥ (p + q)) := by
    nlinarith [sq_nonneg (‖u1‖ * ‖v2‖ - ‖v1‖ * ‖u2‖), h1, h2]
  have hdot1 : 0 ≤ (p - q) ⬝ᵥ (p - q) := fin4_dot_self_nonneg (p - q)
  refine hnorm_le.trans ?_
  rw [← Real.sqrt_mul hdot1]
  exact Real.le_sqrt_of_sq_le hsq_rhs

private lemma unit_complex_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ((‖z‖⁻¹ : ℝ) : ℂ) * z =
      ((Real.cos (Complex.arg z) : ℝ) : ℂ) + ((Real.sin (Complex.arg z) : ℝ) : ℂ) * Complex.I := by
  have hn : (‖z‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hz).ne'
  have h := congrArg (fun w : ℂ => ((‖z‖⁻¹ : ℝ) : ℂ) * w) (Complex.norm_mul_cos_add_sin_mul_I z)
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hn, Complex.ofReal_one, one_mul] at h
  simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using h.symm

private lemma abs_sin_half_arg_sub_le {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    |Real.sin ((Complex.arg z₁ - Complex.arg z₂) / 2)| ≤ ‖z₁ - z₂‖ / ‖z₂‖ := by
  let u₁ : ℂ := ((‖z₁‖⁻¹ : ℝ) : ℂ) * z₁
  let u₂ : ℂ := ((‖z₂‖⁻¹ : ℝ) : ℂ) * z₂
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hu₁ := unit_complex_of_ne_zero hz₁
  have hu₂ := unit_complex_of_ne_zero hz₂
  have hnorm_diff : ‖u₁ - u₂‖ ^ 2 =
      4 * Real.sin ((Complex.arg z₁ - Complex.arg z₂) / 2) ^ 2 := by
    rw [show u₁ = ((Real.cos (Complex.arg z₁) : ℝ) : ℂ) +
        ((Real.sin (Complex.arg z₁) : ℝ) : ℂ) * Complex.I from hu₁,
      show u₂ = ((Real.cos (Complex.arg z₂) : ℝ) : ℂ) +
        ((Real.sin (Complex.arg z₂) : ℝ) : ℂ) * Complex.I from hu₂,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im]
    have hcs1 := Real.sin_sq_add_cos_sq (Complex.arg z₁)
    have hcs2 := Real.sin_sq_add_cos_sq (Complex.arg z₂)
    have hsub := Real.cos_sub (Complex.arg z₁) (Complex.arg z₂)
    have hhalf := Real.sin_sq_eq_half_sub ((Complex.arg z₁ - Complex.arg z₂) / 2)
    rw [show 2 * ((Complex.arg z₁ - Complex.arg z₂) / 2) = Complex.arg z₁ - Complex.arg z₂
      by ring] at hhalf
    have hsqid : (Real.cos (Complex.arg z₁) - Real.cos (Complex.arg z₂)) *
        (Real.cos (Complex.arg z₁) - Real.cos (Complex.arg z₂)) +
        (Real.sin (Complex.arg z₁) - Real.sin (Complex.arg z₂)) *
        (Real.sin (Complex.arg z₁) - Real.sin (Complex.arg z₂)) =
        (Real.sin (Complex.arg z₁) ^ 2 + Real.cos (Complex.arg z₁) ^ 2) +
          (Real.sin (Complex.arg z₂) ^ 2 + Real.cos (Complex.arg z₂) ^ 2) -
          2 * (Real.cos (Complex.arg z₁) * Real.cos (Complex.arg z₂) +
            Real.sin (Complex.arg z₁) * Real.sin (Complex.arg z₂)) := by ring
    linarith [hcs1, hcs2, hsub, hhalf, hsqid]
  have hu_bound : ‖u₁ - u₂‖ ≤ 2 * (‖z₁ - z₂‖ / ‖z₂‖) := by
    have hdecomp : u₁ - u₂ =
        ((‖z₂‖⁻¹ : ℝ) : ℂ) * (z₁ - z₂) + ((‖z₁‖⁻¹ - ‖z₂‖⁻¹ : ℝ) : ℂ) * z₁ := by
      simp only [u₁, u₂, Complex.ofReal_sub]; ring
    have h1 : ‖((‖z₂‖⁻¹ : ℝ) : ℂ) * (z₁ - z₂)‖ = ‖z₁ - z₂‖ / ‖z₂‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn₂.le),
        inv_mul_eq_div]
    have h2 : ‖((‖z₁‖⁻¹ - ‖z₂‖⁻¹ : ℝ) : ℂ) * z₁‖ ≤ ‖z₁ - z₂‖ / ‖z₂‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show |‖z₁‖⁻¹ - ‖z₂‖⁻¹| * ‖z₁‖ = |‖z₂‖ - ‖z₁‖| / ‖z₂‖ by
          rw [show ‖z₁‖⁻¹ - ‖z₂‖⁻¹ = (‖z₂‖ - ‖z₁‖) / (‖z₁‖ * ‖z₂‖) by
            field_simp [hn₁.ne', hn₂.ne'], abs_div, abs_of_pos (mul_pos hn₁ hn₂)]
          field_simp [hn₁.ne', hn₂.ne']]
      exact div_le_div_of_nonneg_right
        ((abs_norm_sub_norm_le z₂ z₁).trans_eq (norm_sub_rev z₂ z₁)) hn₂.le
    rw [hdecomp]; exact (norm_add_le _ _).trans (by linarith [h1, h2])
  have hsq : 4 * Real.sin ((Complex.arg z₁ - Complex.arg z₂) / 2) ^ 2 ≤
      4 * (‖z₁ - z₂‖ / ‖z₂‖) ^ 2 := by
    rw [← hnorm_diff]; linarith [pow_le_pow_left₀ (norm_nonneg _) hu_bound 2]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (div_nonneg (norm_nonneg _) hn₂.le))

/-- Branch-cut-free roll angle perturbation bound (valid for all $\varphi \in \mathbb{R}$): when
$|\theta| \le \bar{\theta} < \pi/2$ and $\|\hat{q} - q\|_2 \le \cos\bar{\theta}/6$,
$|\sin((h(\hat{q}) - h(q))/2)| \le (3 / \cos\bar{\theta}) \|\hat{q} - q\|_2$. -/
theorem abs_sin_half_quatRollExtract_sub_le {θBar : ℝ} (hθBar0 : 0 ≤ θBar)
    (hθBar : θBar < Real.pi / 2) :
    ∃ δ > 0, ∃ L > 0, ∀ φ θ ψ : ℝ, |θ| ≤ θBar → ∀ qHat : Fin 4 → ℝ,
      Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) ≤ δ →
        |Real.sin ((quatRollExtract qHat - quatRollExtract (eulerToQuat ![φ, θ, ψ])) / 2)| ≤
          L * Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) := by
  have hcosBar : 0 < Real.cos θBar := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθBar⟩
  have hcos_le1 : Real.cos θBar ≤ 1 := Real.cos_le_one θBar
  refine ⟨Real.cos θBar / 6, by positivity, 3 / Real.cos θBar, by positivity, ?_⟩
  intro φ θ ψ hθ qHat hdist
  set q := eulerToQuat ![φ, θ, ψ]
  have hcos_theta : Real.cos θBar ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, hθ.trans hθBar.le |>.trans
      (by linarith [Real.pi_pos])⟩ ⟨hθBar0, hθBar.le |>.trans (by linarith [Real.pi_pos])⟩ hθ
  have hz2_norm : ‖quatRollComplex q‖ = Real.cos θ := by
    rw [quatRollComplex_eulerToQuat, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hcosBar.le.trans hcos_theta)]
    have hu : ‖((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)‖ = 1 := by simp
    rw [hu, mul_one]
  have hqhat_add : Real.sqrt ((qHat + q) ⬝ᵥ (qHat + q)) ≤ 3 := by
    have hsplit : qHat + q = (qHat - q) + ((2 : ℝ) • q) := by ext i; simp; ring
    have h2q_dot : ((2 : ℝ) • q) ⬝ᵥ ((2 : ℝ) • q) = 4 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eulerToQuat_dot_self]
      norm_num
    have h2q : Real.sqrt (((2 : ℝ) • q) ⬝ᵥ ((2 : ℝ) • q)) = 2 := by
      rw [h2q_dot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsplit]
    linarith [fin4_euclidean_triangle (qHat - q) ((2 : ℝ) • q), h2q, hdist, hcos_le1]
  have hcmplx_diff : ‖quatRollComplex qHat - quatRollComplex q‖ ≤
      3 * Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q)) := by
    refine (norm_quatRollComplex_sub_le qHat q).trans ?_
    rw [mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left hqhat_add (Real.sqrt_nonneg _)
  have hz1_ne : quatRollComplex qHat ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, hz2_norm] at hcmplx_diff
    linarith [hdist, hcos_theta, hcosBar]
  have hz2_ne : quatRollComplex q ≠ 0 := by
    rw [← norm_pos_iff, hz2_norm]; exact hcosBar.trans_le hcos_theta
  have hsin := abs_sin_half_arg_sub_le hz1_ne hz2_ne
  rw [hz2_norm] at hsin
  refine hsin.trans ?_
  rw [div_le_iff₀ (hcosBar.trans_le hcos_theta)]
  calc ‖quatRollComplex qHat - quatRollComplex q‖
      ≤ 3 * Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q)) := hcmplx_diff
    _ = (3 / Real.cos θBar) * Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q)) * Real.cos θBar := by
        field_simp [hcosBar.ne']
    _ ≤ (3 / Real.cos θBar) * Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q)) * Real.cos θ := by gcongr

/-- Local Lipschitz roll angle error bound on $|\varphi| \le \bar{\varphi} < \pi$ and
$|\theta| \le \bar{\theta} < \pi/2$, with $\delta > 0$ depending only on
$(\bar{\theta}, \bar{\varphi})$ and Lipschitz constant $L = 3\pi / \cos\bar{\theta}$. -/
theorem abs_quatRollExtract_sub_le {θBar φBar : ℝ} (hθBar0 : 0 ≤ θBar)
    (hθBar : θBar < Real.pi / 2) (hφBar0 : 0 ≤ φBar) (hφBar : φBar < Real.pi) :
    ∃ δ > 0, ∃ L > 0, ∀ φ θ ψ : ℝ, |φ| ≤ φBar → |θ| ≤ θBar → ∀ qHat : Fin 4 → ℝ,
      Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) ≤ δ →
        |quatRollExtract qHat - quatRollExtract (eulerToQuat ![φ, θ, ψ])| ≤
          L * Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) := by
  obtain ⟨δ₀, hδ₀, L₀, hL₀, hsin⟩ := abs_sin_half_quatRollExtract_sub_le hθBar0 hθBar
  have hcosPhi : 0 < Real.cos (φBar / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  let δ₁ := Real.cos (φBar / 2) / (2 * L₀)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ (by positivity), Real.pi * L₀, by positivity, ?_⟩
  intro φ θ ψ hφ hθ qHat hdist
  set q := eulerToQuat ![φ, θ, ψ]
  have hsin_q := hsin φ θ ψ hθ qHat (hdist.trans (min_le_left _ _))
  have hφ_Ioc : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [(abs_le.mp hφ).1], by linarith [(abs_le.mp hφ).2]⟩
  have hq_ext : quatRollExtract q = φ := quatRollExtract_eulerToQuat hφ_Ioc (hθ.trans_lt hθBar)
  have hsin_lt : |Real.sin ((quatRollExtract qHat - φ) / 2)| < Real.cos (φBar / 2) := by
    rw [← hq_ext]
    refine hsin_q.trans_lt ?_
    have h1 := mul_le_mul_of_nonneg_left (hdist.trans (min_le_right _ _)) hL₀.le
    refine h1.trans_lt ?_
    dsimp [δ₁]; field_simp [hL₀.ne']; linarith
  have hdiff_le_pi : |(quatRollExtract qHat - φ) / 2| ≤ Real.pi / 2 := by
    by_contra hnot
    rw [not_le] at hnot
    have hmem : (quatRollComplex qHat).arg ∈ Set.Ioc (-Real.pi) Real.pi :=
      Complex.arg_mem_Ioc (quatRollComplex qHat)
    have harg_eq : quatRollExtract qHat = (quatRollComplex qHat).arg := rfl
    set t := (quatRollExtract qHat - φ) / 2
    have ht_lt_pi : |t| < Real.pi := by
      rw [abs_lt]; constructor <;> dsimp [t] <;>
        linarith [harg_eq, hmem.1, hmem.2, (abs_le.mp hφ).1, (abs_le.mp hφ).2]
    have hsin_abs : |Real.sin t| = Real.sin (Real.pi - |t|) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, Real.sin_pi_sub,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht (abs_lt.mp ht_lt_pi).2.le)]
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht)
          (by linarith [abs_lt.mp ht_lt_pi])
        have hneg : Real.sin t < 0 := by rw [← neg_pos, ← Real.sin_neg]; exact hpos
        rw [abs_of_neg ht, Real.sin_pi_sub, abs_of_neg hneg, Real.sin_neg]
    have hsin_ge : Real.cos (φBar / 2) ≤ |Real.sin t| := by
      rw [hsin_abs, ← Real.sin_pi_div_two_sub]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) ?_
      have hle : |t| ≤ (Real.pi + φBar) / 2 := abs_le.mpr
        ⟨by dsimp [t]; linarith [harg_eq, hmem.1, (abs_le.mp hφ).2],
         by dsimp [t]; linarith [harg_eq, hmem.2, (abs_le.mp hφ).1]⟩
      linarith
    linarith
  have hjordan := Real.mul_abs_le_abs_sin hdiff_le_pi
  have h_abs : |quatRollExtract qHat - φ| ≤
      Real.pi * |Real.sin ((quatRollExtract qHat - φ) / 2)| := by
    rw [show |quatRollExtract qHat - φ| = 2 * |(quatRollExtract qHat - φ) / 2| by
      rw [abs_div, abs_two]; ring]
    calc 2 * |(quatRollExtract qHat - φ) / 2|
        = Real.pi * (2 / Real.pi * |(quatRollExtract qHat - φ) / 2|) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ Real.pi * |Real.sin ((quatRollExtract qHat - φ) / 2)| :=
          mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
  rw [hq_ext]
  calc |quatRollExtract qHat - φ|
      ≤ Real.pi * |Real.sin ((quatRollExtract qHat - φ) / 2)| := h_abs
    _ = Real.pi * |Real.sin ((quatRollExtract qHat - quatRollExtract q) / 2)| := by rw [hq_ext]
    _ ≤ Real.pi * (L₀ * Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q))) :=
        mul_le_mul_of_nonneg_left hsin_q Real.pi_pos.le
    _ = Real.pi * L₀ * Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q)) := by ring

/-- Counterexample at the `atan2` branch cut $\varphi = \pi$: Assumption 4 alone
($|\theta| \le 0 < \pi/2$) without principal-branch roll confinement
$|\varphi| \le \bar{\varphi} < \pi$ admits arbitrarily close unit quaternions $\hat{q}$ near
$q = \bar{h}([\pi, 0, 0])$ whose extracted roll angles jump across $\pm\pi$, refuting any local
Lipschitz roll error bound at $\varphi = \pi$. -/
theorem not_rollError_bound_at_pi :
    ¬ ∃ δ > 0, ∃ L > 0, ∀ φ θ ψ : ℝ, |θ| ≤ 0 → ∀ qHat : Fin 4 → ℝ,
      Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) ≤ δ →
        |quatRollExtract qHat - quatRollExtract (eulerToQuat ![φ, θ, ψ])| ≤
          L * Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ
            (qHat - eulerToQuat ![φ, θ, ψ])) := by
  rintro ⟨δ, hδ, L, hL, hbnd⟩
  let ε : ℝ := min (min δ (Real.pi / 4)) (Real.pi / (2 * L))
  have hε_pos : 0 < ε := lt_min (lt_min hδ (by positivity [Real.pi_pos]))
    (div_pos Real.pi_pos (mul_pos zero_lt_two hL))
  have hε_δ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_pi4 : ε ≤ Real.pi / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hLε : L * ε ≤ Real.pi / 2 := by
    have h1 : ε ≤ Real.pi / (2 * L) := min_le_right _ _
    calc L * ε ≤ L * (Real.pi / (2 * L)) := mul_le_mul_of_nonneg_left h1 hL.le
      _ = Real.pi / 2 := by field_simp [hL.ne']
  let q : Fin 4 → ℝ := eulerToQuat ![Real.pi, 0, 0]
  let qHat : Fin 4 → ℝ := eulerToQuat ![Real.pi + ε, 0, 0]
  have hq_val : q = ![0, 1, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [q, eulerToQuat_zero, eulerToQuat_one, eulerToQuat_two, eulerToQuat_three,
        Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hqHat_val : qHat = ![-Real.sin (ε / 2), Real.cos (ε / 2), 0, 0] := by
    have hcos : Real.cos ((Real.pi + ε) / 2) = -Real.sin (ε / 2) := by
      rw [add_div, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsin : Real.sin ((Real.pi + ε) / 2) = Real.cos (ε / 2) := by
      rw [add_div, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    ext i
    fin_cases i <;>
      simp [qHat, eulerToQuat_zero, eulerToQuat_one, eulerToQuat_two, eulerToQuat_three,
        Real.cos_zero, Real.sin_zero, hcos, hsin]
  have hdot_eq : (qHat - q) ⬝ᵥ (qHat - q) = 4 * Real.sin (ε / 4) ^ 2 := by
    have hs2 : Real.sin (ε / 2) = 2 * Real.sin (ε / 4) * Real.cos (ε / 4) := by
      simpa [show (ε / 2 : ℝ) = 2 * (ε / 4) by ring] using Real.sin_two_mul (ε / 4)
    have hc2 : Real.cos (ε / 2) = Real.cos (ε / 4) ^ 2 - Real.sin (ε / 4) ^ 2 := by
      simpa [show (ε / 2 : ℝ) = 2 * (ε / 4) by ring] using Real.cos_two_mul' (ε / 4)
    have hsc : Real.sin (ε / 4) ^ 2 + Real.cos (ε / 4) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    rw [hq_val, hqHat_val]
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [hs2, hc2]
    nlinarith [sq (Real.sin (ε / 4)), sq (Real.cos (ε / 4))]
  have hdist_le : Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q)) ≤ ε := by
    rw [hdot_eq, show (4 : ℝ) * Real.sin (ε / 4) ^ 2 = (2 * Real.sin (ε / 4)) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_mul, abs_two]
    have hsin_le : |Real.sin (ε / 4)| ≤ |ε / 4| := Real.abs_sin_le_abs
    rw [abs_of_pos (div_pos hε_pos (by norm_num))] at hsin_le
    linarith
  have hq_ext : quatRollExtract q = Real.pi :=
    quatRollExtract_eulerToQuat ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by simpa using Real.pi_div_two_pos)
  have hqHat_cmplx : quatRollComplex qHat =
      quatRollComplex (eulerToQuat ![ε - Real.pi, 0, 0]) := by
    rw [quatRollComplex_eulerToQuat, quatRollComplex_eulerToQuat]
    have hc : Real.cos (Real.pi + ε) = Real.cos (ε - Real.pi) := by
      rw [Real.cos_add, Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
    have hs : Real.sin (Real.pi + ε) = Real.sin (ε - Real.pi) := by
      rw [Real.sin_add, Real.sin_sub, Real.cos_pi, Real.sin_pi]; ring
    rw [hc, hs]
  have hqHat_ext : quatRollExtract qHat = ε - Real.pi := by
    rw [quatRollExtract_def, hqHat_cmplx]
    exact quatRollExtract_eulerToQuat ⟨by linarith, by linarith [Real.pi_pos]⟩
      (by simpa using Real.pi_div_two_pos)
  have hclaim := hbnd Real.pi 0 0 (by simp) qHat (hdist_le.trans hε_δ)
  have hdiff_gt : Real.pi < |quatRollExtract qHat - quatRollExtract q| := by
    rw [hqHat_ext, hq_ext, abs_of_neg (by linarith [Real.pi_pos])]
    linarith [Real.pi_pos]
  have hrhs_le : L * Real.sqrt ((qHat - q) ⬝ᵥ (qHat - q)) ≤ Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left hdist_le hL.le).trans hLε
  linarith [hclaim, hdiff_gt, hrhs_le, Real.pi_pos]

end

end Papers.arxiv_2302_06265

end
