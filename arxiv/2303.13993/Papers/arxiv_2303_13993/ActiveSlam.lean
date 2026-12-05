module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.ClosedLoopStability

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bearing-Only Active SLAM Application (Section 7)

Formalization of Section 7 (`section:application`) of Flayac, Nair, and Shames
(`arXiv:2303.13993v1`) on planar bearing-only Active SLAM kinematics, Jacobian geometry, and
observability Gramian rank conditions:

- First-order planar robot kinematics $x_{t+1} = x_t + \Delta u_t$ (`eq:dyn_simple_int`,
  `simpleIntegratorStep`).
- Bearing-angle sensor $h(x, p) = \frac{p - x}{\Vert p - x \Vert}$ (`eq:obs_bearing`,
  `bearingMeasurement`) and orthogonal sensitivity vector
  $H(x, \bar{p}) = \frac{1}{\Vert x - \bar{p} \Vert^2}
  \begin{bmatrix} x_2 - \bar{p}_2 \\ -(x_1 - \bar{p}_1) \end{bmatrix}$ (`bearingSensitivityVec`),
  together with its rank-one outer product $H(x, p) H(x, p)^T$ (`bearingOuterMat`).
- Exact Fréchet derivative (`hasFDerivAt_bearingMeasurement`) and Jacobian outer-product identity
  $(D_p h(x, p))^T (D_p h(x, p)) = H(x, p) H(x, p)^T$ (`bearing_jacobian_transpose_mul_self`).
- Collinear radial-trajectory degeneracy (`bearing_collinear_gramian_singular`: the bearing
  Gramian is singular with the radial direction in its kernel, explaining why purely radial or
  collinear motion fails observability) versus two-bearing non-collinear positive definiteness
  (`bearing_two_noncollinear_gramian_posDef`: two non-collinear vantage points yield a strictly
  positive definite bearing Gramian).
- Exact $L$-step Observability Gramian formula for planar integrator dynamics with local bearing
  measurements (`simpleIntegrator_bearing_observabilityGramian_eq`).

## Main declarations

* `Papers.arxiv_2303_13993.simpleIntegratorStep`,
  `Papers.arxiv_2303_13993.bearingMeasurement`,
  `Papers.arxiv_2303_13993.bearingSensitivityVec`,
  `Papers.arxiv_2303_13993.bearingOuterMat`: Section 7 equations `eq:dyn_simple_int` and
  `eq:obs_bearing` and the associated bearing outer-product matrix.
* `Papers.arxiv_2303_13993.hasFDerivAt_bearingMeasurement`,
  `Papers.arxiv_2303_13993.bearing_jacobian_transpose_mul_self`: Fréchet derivative of the
  bearing sensor and exact identity $(D_p h)^T (D_p h) = H H^T$.
* `Papers.arxiv_2303_13993.bearing_collinear_gramian_singular`,
  `Papers.arxiv_2303_13993.bearing_two_noncollinear_gramian_posDef`: collinear singularity
  versus two-bearing positive definiteness.
* `Papers.arxiv_2303_13993.simpleIntegrator_bearing_observabilityGramian_eq`: closed-form
  Observability Gramian along planar integrator trajectories avoiding the landmark.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 7 (`\label{section:application}`, lines 627–643): `simpleIntegratorStep`,
    `bearingMeasurement`, `bearingSensitivityVec`, `bearingOuterMat`,
    `hasFDerivAt_bearingMeasurement`, `bearing_jacobian_transpose_mul_self`,
    `bearing_collinear_gramian_singular`, `bearing_two_noncollinear_gramian_posDef`,
    `simpleIntegrator_bearing_observabilityGramian_eq`.

## Formalization notes

All proofs in this module rely only on standard Lean axioms. Joint non-vacuity witnesses live in
`Papers/arxiv_2303_13993/Witnesses.lean` and Case-1 counterexamples live in
`Papers/arxiv_2303_13993/Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Bearing-Only Active SLAM Kinematics and Jacobian Identity (Section 7) -/

section BearingOnlySlam

/-- **Equation `eq:dyn_simple_int`**: first-order planar robot kinematics
$x_{t+1} = x_t + \Delta u_t$. -/
def simpleIntegratorStep (Δ : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + Δ • u

/-- **Equation `eq:obs_bearing`**: unit-vector bearing measurement
$h(x, p) = \frac{p - x}{\Vert p - x \Vert}$ from robot position $x \in \mathbb{R}^2$ to
landmark $p \in \mathbb{R}^2$. -/
noncomputable def bearingMeasurement (x p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ‖p - x‖⁻¹ • (p - x)

/-- Bearing sensitivity vector $H(x, \bar{p}) = \frac{1}{\Vert x - \bar{p} \Vert^2}
\begin{bmatrix} x_2 - \bar{p}_2 \\ -(x_1 - \bar{p}_1) \end{bmatrix}$ from Section 7. -/
noncomputable def bearingSensitivityVec (x p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (x 1 - p 1) / ‖x - p‖ ^ 2 else -(x 0 - p 0) / ‖x - p‖ ^ 2

/-- Rank-one outer product matrix $H(x, p) H(x, p)^T \in \mathbb{R}^{2 \times 2}$. -/
noncomputable def bearingOuterMat (x p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ bearingSensitivityVec x p i * bearingSensitivityVec x p j

/-- Fréchet derivative of $p \mapsto h(x, p) = \frac{p - x}{\Vert p - x \Vert}$ at any
$p \ne x$. -/
theorem hasFDerivAt_bearingMeasurement {x p : EuclideanSpace ℝ (Fin 2)} (hpx : p ≠ x) :
    HasFDerivAt (bearingMeasurement x)
      ((‖p - x‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ((‖p - x‖ ^ 3)⁻¹ • ((innerSL ℝ (p - x)).smulRight (p - x)))) p := by
  have hsub_ne : p - x ≠ 0 := sub_ne_zero.mpr hpx
  have hnorm_ne : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.mpr hsub_ne
  have hnorm_sq_ne : ‖p - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
  have hid : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q - x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p :=
    (hasFDerivAt_id p).sub_const x
  have hinv := (hid.norm_sq).rpow_const (p := (-1 : ℝ) / 2) (Or.inl hnorm_sq_ne)
  have hsmul := hinv.smul hid
  have hfun_eq : ((fun q : EuclideanSpace ℝ (Fin 2) ↦ (‖q - x‖ ^ 2) ^ ((-1 : ℝ) / 2)) •
      fun q : EuclideanSpace ℝ (Fin 2) ↦ q - x) = bearingMeasurement x := by
    funext q
    change ((‖q - x‖ ^ 2) ^ ((-1 : ℝ) / 2)) • (q - x) = ‖q - x‖⁻¹ • (q - x)
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  rw [hfun_eq] at hsmul
  have hp1 : (‖p - x‖ ^ 2) ^ ((-1 : ℝ) / 2) = ‖p - x‖⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  have hp3 : (‖p - x‖ ^ 2) ^ ((-1 : ℝ) / 2 - 1) = (‖p - x‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg (norm_nonneg _)]
  rw [hp1, hp3] at hsmul
  convert hsmul using 1
  ext v i
  simp only [ContinuousLinearMap.comp_id, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hnorm_ne]
  ring

private lemma bearing_norm_sq_eq (x p : EuclideanSpace ℝ (Fin 2)) :
    ‖p - x‖ ^ 2 = (p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- **Section 7 Jacobian identity**: for any $p \ne x$, the Jacobian $J = D_p h(x, p)$ of the
bearing measurement `eq:obs_bearing` satisfies $J^T J = H(x, p) H(x, p)^T$. -/
theorem bearing_jacobian_transpose_mul_self {x p : EuclideanSpace ℝ (Fin 2)} (hpx : p ≠ x) :
    let J := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (bearingMeasurement x) p).toLinearMap
    Jᵀ * J = bearingOuterMat x p := by
  intro J
  have hfderiv : fderiv ℝ (bearingMeasurement x) p =
      (‖p - x‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ((‖p - x‖ ^ 3)⁻¹ • ((innerSL ℝ (p - x)).smulRight (p - x))) :=
    (hasFDerivAt_bearingMeasurement hpx).fderiv
  have hnorm_ne : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpx)
  have hnorm_symm : ‖x - p‖ = ‖p - x‖ := norm_sub_rev x p
  have hnorm_sq : ‖p - x‖ ^ 2 = (p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2 := bearing_norm_sq_eq x p
  have hJ_entry : ∀ i j : Fin 2, J i j =
      (if i = j then ‖p - x‖⁻¹ else 0) -
        ‖p - x‖ ^ (-3 : ℤ) * ((p j - x j) * (p i - x i)) := by
    intro i j
    dsimp only [J]
    rw [hfderiv]
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, EuclideanSpace.basisFun_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, zpow_neg, zpow_ofNat]
    fin_cases i <;> fin_cases j <;> simp
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, hJ_entry, bearingOuterMat, Matrix.of_apply,
    bearingSensitivityVec, hnorm_symm, zpow_neg, zpow_ofNat]
  fin_cases i <;> fin_cases j
  · simp
    have h4 : ‖p - x‖ ^ 4 = (‖p - x‖ ^ 2) ^ 2 := by ring
    have h6 : ‖p - x‖ ^ 6 = (‖p - x‖ ^ 2) ^ 3 := by ring
    field_simp [hnorm_ne]
    rw [hnorm_sq]
    ring
  · simp
    field_simp [hnorm_ne]
    rw [hnorm_sq]
    ring
  · simp
    field_simp [hnorm_ne]
    rw [hnorm_sq]
    ring
  · simp
    field_simp [hnorm_ne]
    rw [hnorm_sq]
    ring

/-- **Radial/collinear degeneracy in bearing-only SLAM (Section 7)**: if all robot positions
$x_0, \dots, x_{L-1}$ lie along a common line through the landmark $\bar{p}$ (so
$x_k - \bar{p} = c_k d$ for some nonzero direction $d \in \mathbb{R}^2$), then $d$ lies in the
kernel of the bearing Observability Gramian $\mathcal{O} = 2 \sum_{k=0}^{L-1} H(x_k, \bar{p})
H(x_k, \bar{p})^T$, so $\mathcal{O} - \delta I$ is never positive semidefinite for $\delta > 0$. -/
theorem bearing_collinear_gramian_singular {L : ℕ}
    (xTraj : Fin L → EuclideanSpace ℝ (Fin 2)) (pbar d : EuclideanSpace ℝ (Fin 2))
    (hd : d ≠ 0) (c : Fin L → ℝ) (hcol : ∀ k, xTraj k - pbar = c k • d) :
    let G := (2 : ℝ) • ∑ k : Fin L, bearingOuterMat (xTraj k) pbar
    G.mulVec d.ofLp = 0 ∧
      ∀ {δ : ℝ}, 0 < δ → ¬ (G - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  intro G
  have horth : ∀ k : Fin L, ∑ j : Fin 2, bearingSensitivityVec (xTraj k) pbar j * d j = 0 := by
    intro k
    have hk0 : xTraj k 0 - pbar 0 = c k * d 0 := by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hcol k)
      simpa using this
    have hk1 : xTraj k 1 - pbar 1 = c k * d 1 := by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (hcol k)
      simpa using this
    rw [Fin.sum_univ_two]
    simp only [bearingSensitivityVec, ↓reduceIte, one_ne_zero, hk0, hk1]
    ring
  have hker : G.mulVec d.ofLp = 0 := by
    ext i
    dsimp only [G]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply]
    have hzero : ∑ k : Fin L, ((bearingOuterMat (xTraj k) pbar).mulVec d.ofLp) i = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, bearingOuterMat, Matrix.of_apply]
      calc ∑ j : Fin 2, bearingSensitivityVec (xTraj k) pbar i *
            bearingSensitivityVec (xTraj k) pbar j * d.ofLp j
          = bearingSensitivityVec (xTraj k) pbar i *
              ∑ j : Fin 2, bearingSensitivityVec (xTraj k) pbar j * d j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [horth k, mul_zero]
    rw [hzero, smul_zero]
  refine ⟨hker, fun {δ} hδ hpsd ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
  have hq := hpsd.2 d.ofLp
  simp only [Matrix.sub_mulVec, hker, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec] at hq
  have hd_pos : 0 < d.ofLp ⬝ᵥ d.ofLp := by
    rw [dotProduct, Fin.sum_univ_two]
    have hd_or : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hd
      ext i
      fin_cases i <;> simp [hall.1, hall.2]
    rcases hd_or with h0 | h1
    · have h0_pos : 0 < d.ofLp 0 * d.ofLp 0 := mul_self_pos.mpr h0
      have h1_nonneg : 0 ≤ d.ofLp 1 * d.ofLp 1 := mul_self_nonneg _
      linarith
    · have h0_nonneg : 0 ≤ d.ofLp 0 * d.ofLp 0 := mul_self_nonneg _
      have h1_pos : 0 < d.ofLp 1 * d.ofLp 1 := mul_self_pos.mpr h1
      linarith
  have hq' : star d.ofLp ⬝ᵥ -(δ • d.ofLp) = -(δ * (d.ofLp ⬝ᵥ d.ofLp)) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, star_trivial]
    ring
  rw [hq'] at hq
  nlinarith

/-- **Non-collinear two-bearing observability (Section 7)**: if two robot positions $x_a, x_b$
are non-collinear with the landmark $\bar{p}$ (i.e. $\det [x_a - \bar{p},\; x_b - \bar{p}] \ne 0$),
then the two-measurement bearing Gramian $2 (H(x_a, \bar{p}) H(x_a, \bar{p})^T +
H(x_b, \bar{p}) H(x_b, \bar{p})^T)$ is strictly positive definite (`Matrix.PosDef`). -/
theorem bearing_two_noncollinear_gramian_posDef
    {xa xb pbar : EuclideanSpace ℝ (Fin 2)}
    (hdet : (xa 0 - pbar 0) * (xb 1 - pbar 1) - (xa 1 - pbar 1) * (xb 0 - pbar 0) ≠ 0) :
    ((2 : ℝ) • (bearingOuterMat xa pbar + bearingOuterMat xb pbar)).PosDef := by
  have hxa_ne : ‖xa - pbar‖ ≠ 0 := by
    intro h0
    have heq : xa = pbar := sub_eq_zero.mp (norm_eq_zero.mp h0)
    simp [heq] at hdet
  have hxb_ne : ‖xb - pbar‖ ≠ 0 := by
    intro h0
    have heq : xb = pbar := sub_eq_zero.mp (norm_eq_zero.mp h0)
    simp [heq] at hdet
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      bearingOuterMat, Matrix.of_apply, star_trivial, smul_eq_mul]
    ring
  · simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add,
      smul_eq_mul, star_trivial]
    have hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
        w ⬝ᵥ (bearingOuterMat x pbar).mulVec w =
          (∑ j : Fin 2, bearingSensitivityVec x pbar j * w j) ^ 2 := by
      intro x
      simp only [dotProduct, Matrix.mulVec, bearingOuterMat, Matrix.of_apply, Fin.sum_univ_two]
      ring
    rw [hquad xa, hquad xb]
    have hnot_both_zero :
        ∑ j : Fin 2, bearingSensitivityVec xa pbar j * w j ≠ 0 ∨
        ∑ j : Fin 2, bearingSensitivityVec xb pbar j * w j ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨ha0, hb0⟩
      rw [Fin.sum_univ_two] at ha0 hb0
      simp only [bearingSensitivityVec, ↓reduceIte, one_ne_zero] at ha0 hb0
      have ha' : (xa 1 - pbar 1) * w 0 - (xa 0 - pbar 0) * w 1 = 0 := by
        have hmul := congr_arg (· * ‖xa - pbar‖ ^ 2) ha0
        simp only [zero_mul] at hmul
        field_simp [hxa_ne] at hmul
        linarith
      have hb' : (xb 1 - pbar 1) * w 0 - (xb 0 - pbar 0) * w 1 = 0 := by
        have hmul := congr_arg (· * ‖xb - pbar‖ ^ 2) hb0
        simp only [zero_mul] at hmul
        field_simp [hxb_ne] at hmul
        linarith
      have hw0 : ((xa 0 - pbar 0) * (xb 1 - pbar 1) -
          (xa 1 - pbar 1) * (xb 0 - pbar 0)) * w 0 = 0 := by
        linear_combination (xa 0 - pbar 0) * hb' - (xb 0 - pbar 0) * ha'
      have hw1 : ((xa 0 - pbar 0) * (xb 1 - pbar 1) -
          (xa 1 - pbar 1) * (xb 0 - pbar 0)) * w 1 = 0 := by
        linear_combination (xa 1 - pbar 1) * hb' - (xb 1 - pbar 1) * ha'
      have hw0_eq : w 0 = 0 := (mul_eq_zero.mp hw0).resolve_left hdet
      have hw1_eq : w 1 = 0 := (mul_eq_zero.mp hw1).resolve_left hdet
      apply hw
      ext i
      fin_cases i <;> simp [hw0_eq, hw1_eq]
    rcases hnot_both_zero with ha_ne | hb_ne
    · have : 0 < (∑ j : Fin 2, bearingSensitivityVec xa pbar j * w j) ^ 2 := sq_pos_of_ne_zero ha_ne
      have : 0 ≤ (∑ j : Fin 2, bearingSensitivityVec xb pbar j * w j) ^ 2 := sq_nonneg _
      linarith
    · have : 0 ≤ (∑ j : Fin 2, bearingSensitivityVec xa pbar j * w j) ^ 2 := sq_nonneg _
      have : 0 < (∑ j : Fin 2, bearingSensitivityVec xb pbar j * w j) ^ 2 := sq_pos_of_ne_zero hb_ne
      linarith

/-- **Section 7 bearing Observability Gramian formula**: for any planar integrator dynamics
$x_{k+1} = x_k + \Delta u_k$ (`eq:dyn_simple_int`) whose observation map $h$ locally agrees
with the bearing sensor `bearingMeasurement` (`eq:obs_bearing`) around $\bar{p}$ along a
trajectory avoiding $\bar{p}$, the $L$-step Observability Gramian equals
$2 \sum_{k=0}^{L-1} H(x_k, \bar{p}) H(x_k, \bar{p})^T$. -/
theorem simpleIntegrator_bearing_observabilityGramian_eq
    (dyn : ParamDynamics 2 2 2 2) (Δ : ℝ)
    (hf : ∀ x u p, dyn.f x u p = simpleIntegratorStep Δ x u)
    (xInit : EuclideanSpace ℝ (Fin 2)) {L : ℕ}
    (uSeq : Fin L → EuclideanSpace ℝ (Fin 2))
    (pbar : EuclideanSpace ℝ (Fin 2))
    (hne : ∀ k : Fin L, pbar ≠ horizonState dyn xInit uSeq pbar k)
    (hh_loc : ∀ k : Fin L, ∀ᶠ p in 𝓝 pbar,
      dyn.h (horizonState dyn xInit uSeq pbar k) p =
        bearingMeasurement (horizonState dyn xInit uSeq pbar k) p) :
    observabilityGramian dyn xInit uSeq pbar =
      (2 : ℝ) • ∑ k : Fin L,
        bearingOuterMat (horizonState dyn xInit uSeq pbar k) pbar := by
  rw [observabilityGramian_eq_two_smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hstate_indep : ∀ p : EuclideanSpace ℝ (Fin 2),
      horizonState dyn xInit uSeq p k = horizonState dyn xInit uSeq pbar k := by
    intro p
    rcases k with ⟨k, hk⟩
    have hnat : ∀ m : ℕ, (hm : m < L) →
        horizonState dyn xInit uSeq p ⟨m, hm⟩ = horizonState dyn xInit uSeq pbar ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [horizonState_succ dyn xInit uSeq p hm,
          horizonState_succ dyn xInit uSeq pbar hm, hf, hf, ih (Nat.lt_of_succ_lt hm)]
    exact hnat k hk
  have hfun_eq : ∀ᶠ p in 𝓝 pbar,
      horizonPredOutput dyn xInit uSeq p k =
        bearingMeasurement (horizonState dyn xInit uSeq pbar k) p := by
    filter_upwards [hh_loc k] with p hp
    rw [horizonPredOutput_def, hstate_indep p, hp]
  have hfd_eq : fderiv ℝ (fun q ↦ horizonPredOutput dyn xInit uSeq q k) pbar =
      fderiv ℝ (bearingMeasurement (horizonState dyn xInit uSeq pbar k)) pbar :=
    Filter.EventuallyEq.fderiv_eq hfun_eq
  have hjac_eq : predOutputJacobian dyn xInit uSeq pbar k =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fderiv ℝ (bearingMeasurement (horizonState dyn xInit uSeq pbar k)) pbar).toLinearMap := by
    simp only [predOutputJacobian_def, hfd_eq]
  rw [hjac_eq]
  exact bearing_jacobian_transpose_mul_self (hne k)

end BearingOnlySlam

end Papers.arxiv_2303_13993

end
