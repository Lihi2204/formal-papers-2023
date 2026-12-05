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

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2305_06612.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.ComputeDegree

/-!
# Green's Integral Matrix, Orthogonal Velocity Rotations, and Perpendicular Gaussian Reduction

This module develops the eight-by-eight Green's integral matrix of the linearized Shakhov model,
orthogonal $O(3)$ velocity rotations aligning any wave vector $\mathbf{k}$, reduction to
$\kappa = \tau |\mathbf{k}|$, and perpendicular Gaussian integration yielding the degree-six
polynomial matrix $\mathbf{M}(w)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.greenIntegralMatrix`,
  `Papers.arxiv_2305_06612.alignedGreenMatrix`,
  `Papers.arxiv_2305_06612.alignedGreenMatrixFirst`, `Papers.arxiv_2305_06612.velRotation`,
  `Papers.arxiv_2305_06612.waveRot`, `Papers.arxiv_2305_06612.waveRotFirst`,
  `Papers.arxiv_2305_06612.basisRotMatrix`,
  `Papers.arxiv_2305_06612.measurePreserving_velMeasure`,
  `Papers.arxiv_2305_06612.det_diagDr_mul_greenIntegralMatrix_sub_one_eq_aligned`:
  eight-by-eight Green's integral matrix, orthogonal velocity-space rotations in $O(3)$, Gaussian
  measure invariance, and block orthogonal conjugation reducing dependence on $\mathbf{k}$ and
  $\tau$ to $\kappa = \tau |\mathbf{k}|$.
- `Papers.arxiv_2305_06612.matrixM`, `Papers.arxiv_2305_06612.matrixMPoly`,
  `Papers.arxiv_2305_06612.matrixMCoeffReal`, `Papers.arxiv_2305_06612.matrixMCoeff`,
  `Papers.arxiv_2305_06612.matrixM_eq_sum_pow`,
  `Papers.arxiv_2305_06612.alignedGreenMatrix_apply_eq_integral_matrixM`: explicit symmetric
  degree-six polynomial matrix $\mathbf{M}(w)$ obtained by integrating out the two perpendicular
  velocity coordinates against the standard Gaussian density.

## Source correspondence

Formalizes the orthogonal rotation and perpendicular Gaussian integration part of Subsection 4.2
of Florian Kogelbauer and Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the
Linearized Shakhov Model*, `arXiv:2305.06612v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter InnerProductSpace MeasureTheory Polynomial Real WithLp
open scoped ENNReal InnerProductSpace Matrix Nat NNReal Topology

/-! ### 1. Green's Integral Matrix and Orthogonal Velocity Rotations -/

/-- Eight-by-eight Green's integral matrix
$G_S(z)_{n,m} = \int_{\mathbb{R}^3} \frac{e_n(\mathbf{v})\,e_m(\mathbf{v})}
{\mathrm{i}\tau(\mathbf{k}\cdot\mathbf{v}) - z}\,d\mu_{\mathbf{v}}$. -/
def greenIntegralMatrix (k : WaveVec) (τ : ℝ) (z : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun n m ↦
    ∫ v : VelSpace,
      (shakhovBasisFun n v : ℂ) * (shakhovBasisFun m v : ℂ) /
        (Complex.I * (τ : ℂ) * (∑ i : Fin 3, (k i : ℂ) * (v i : ℂ)) - z) ∂velMeasure

/-- Defining formula for `greenIntegralMatrix`. -/
theorem greenIntegralMatrix_def (k : WaveVec) (τ : ℝ) (z : ℂ) :
    greenIntegralMatrix k τ z =
      Matrix.of fun n m ↦
        ∫ v : VelSpace,
          (shakhovBasisFun n v : ℂ) * (shakhovBasisFun m v : ℂ) /
            (Complex.I * (τ : ℂ) * (∑ i : Fin 3, (k i : ℂ) * (v i : ℂ)) - z) ∂velMeasure := by
  unfold greenIntegralMatrix; rfl

/-- Entrywise evaluation of `greenIntegralMatrix`. -/
@[simp]
theorem greenIntegralMatrix_apply (k : WaveVec) (τ : ℝ) (z : ℂ) (n m : Fin 8) :
    greenIntegralMatrix k τ z n m =
      ∫ v : VelSpace,
        (shakhovBasisFun n v : ℂ) * (shakhovBasisFun m v : ℂ) /
          (Complex.I * (τ : ℂ) * (∑ i : Fin 3, (k i : ℂ) * (v i : ℂ)) - z) ∂velMeasure := by
  unfold greenIntegralMatrix; rfl

/-- Symmetry of `greenIntegralMatrix` under matrix transposition. -/
theorem greenIntegralMatrix_transpose (k : WaveVec) (τ : ℝ) (z : ℂ) :
    (greenIntegralMatrix k τ z).transpose = greenIntegralMatrix k τ z := by
  ext n m
  simp only [Matrix.transpose_apply, greenIntegralMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)

/-- Complexified eight-by-eight Shakhov relaxation weight matrix
$\mathbf{D}_r = \mathrm{diag}(1, 1, 1, 1, 1, r, r, r)$ for $r \in \mathbb{C}$. -/
def diagDrC (r : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal (fun j : Fin 8 ↦ if j.val < 5 then 1 else r)

/-- Defining formula for `diagDrC`. -/
theorem diagDrC_def (r : ℂ) :
    diagDrC r = Matrix.diagonal (fun j : Fin 8 ↦ if j.val < 5 then 1 else r) := by
  unfold diagDrC; rfl

/-- Compatibility between `diagDrC` on coerced reals and `diagDr`. -/
@[simp]
theorem diagDrC_ofReal (r : ℝ) : diagDrC (r : ℂ) = diagDr r := by
  rw [diagDrC_def, diagDr_def]

/-- Diagonal entry of `diagDrC`. -/
@[simp]
theorem diagDrC_apply_same (r : ℂ) (j : Fin 8) :
    diagDrC r j j = if j.val < 5 then 1 else r := by
  simp [diagDrC]

/-- Off-diagonal entry of `diagDrC`. -/
theorem diagDrC_apply_of_ne (r : ℂ) {i j : Fin 8} (h : i ≠ j) :
    diagDrC r i j = 0 := by
  simp [diagDrC, h]

private lemma sum_waveVec_mul_eq_inner (k : WaveVec) (v : VelSpace) :
    (∑ i : Fin 3, (k i : ℂ) * (v i : ℂ)) = (⟪waveVecToVel k, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [waveVecToVel_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private def householderRefl (m : VelSpace) (hm : m ≠ 0) : VelSpace ≃ₗᵢ[ℝ] VelSpace :=
  let hnsq : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  let f : VelSpace →ₗ[ℝ] VelSpace :=
    { toFun := fun w ↦ w - (2 * ⟪m, w⟫_ℝ / ‖m‖ ^ 2) • m
      map_add' := fun x y ↦ by
        rw [inner_add_right, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_right, RingHom.id_apply, smul_sub,
          show 2 * (c * ⟪m, x⟫_ℝ) / ‖m‖ ^ 2 = c * (2 * ⟪m, x⟫_ℝ / ‖m‖ ^ 2) by ring, mul_smul] }
  let hinv : ∀ w : VelSpace, f (f w) = w := fun w ↦ by
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    have hinner : ⟪m, w - (2 * ⟪m, w⟫_ℝ / ‖m‖ ^ 2) • m⟫_ℝ = -⟪m, w⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnsq]
      ring
    rw [hinner, show 2 * -⟪m, w⟫_ℝ / ‖m‖ ^ 2 = -(2 * ⟪m, w⟫_ℝ / ‖m‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add, sub_add_cancel]
  { toLinearEquiv :=
      { f with
        invFun := f
        left_inv := hinv
        right_inv := hinv }
    norm_map' := fun w ↦ by
      dsimp only [LinearEquiv.coe_coe, LinearEquiv.coe_mk, f, LinearMap.coe_mk, AddHom.coe_mk]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm m w, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      field_simp [hnsq]
      ring }

/-- Orthogonal linear isometry on `VelSpace` mapping `‖ξ‖ • EuclideanSpace.single 2 1` to `ξ`. -/
def velRotation (ξ : VelSpace) : VelSpace ≃ₗᵢ[ℝ] VelSpace :=
  let e₂ : VelSpace := EuclideanSpace.single 2 1
  if _hξ : ξ = 0 then
    LinearIsometryEquiv.refl ℝ VelSpace
  else
    let u : VelSpace := ‖ξ‖⁻¹ • ξ
    if hm : e₂ - u = 0 then
      LinearIsometryEquiv.refl ℝ VelSpace
    else
      householderRefl (e₂ - u) hm

/-- `velRotation ξ` maps `‖ξ‖` times the third basis vector to `ξ`. -/
theorem velRotation_apply_norm_single (ξ : VelSpace) :
    velRotation ξ (‖ξ‖ • EuclideanSpace.single 2 1) = ξ := by
  let e₂ : VelSpace := EuclideanSpace.single 2 1
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  unfold velRotation
  dsimp only
  split_ifs with hξ hm
  · simp [hξ]
  · have hu : e₂ = ‖ξ‖⁻¹ • ξ := sub_eq_zero.mp hm
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    change ‖ξ‖ • e₂ = ξ
    rw [hu, smul_smul, mul_inv_cancel₀ hn, one_smul]
  · have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    let u : VelSpace := ‖ξ‖⁻¹ • ξ
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    let m : VelSpace := e₂ - u
    have hnsq : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
    have hm_inner : 2 * ⟪m, e₂⟫_ℝ = ‖m‖ ^ 2 := by
      dsimp only [m]
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, he₂_norm, hu_norm,
        real_inner_comm u e₂]
      ring
    have hrefl : householderRefl m hm e₂ = u := by
      change e₂ - (2 * ⟪m, e₂⟫_ℝ / ‖m‖ ^ 2) • m = u
      rw [hm_inner, div_self hnsq, one_smul]
      dsimp only [m]
      abel
    rw [map_smul, hrefl]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Inner product with `ξ` after applying `velRotation ξ` isolates the third coordinate `w 2`. -/
theorem inner_velRotation (ξ w : VelSpace) :
    ⟪ξ, velRotation ξ w⟫_ℝ = ‖ξ‖ * w 2 := by
  nth_rw 1 [← velRotation_apply_norm_single ξ]
  rw [(velRotation ξ).inner_map_map, inner_smul_left, RCLike.conj_to_real,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]

/-- Orthogonal velocity rotation aligning `waveVecToVel k` with the third coordinate axis. -/
def waveRot (k : WaveVec) : VelSpace ≃ₗᵢ[ℝ] VelSpace :=
  velRotation (waveVecToVel k)

/-- `waveRot k` maps `(0, 0, waveNumber k)` to `waveVecToVel k`. -/
theorem waveRot_apply_waveNumber_single (k : WaveVec) :
    waveRot k (waveNumber k • EuclideanSpace.single 2 1) = waveVecToVel k := by
  rw [waveRot, waveNumber_eq_norm]
  exact velRotation_apply_norm_single (waveVecToVel k)

/-- Inner product `⟪waveVecToVel k, waveRot k w⟫_ℝ` equals `waveNumber k * w 2`. -/
theorem inner_waveVecToVel_waveRot (k : WaveVec) (w : VelSpace) :
    ⟪waveVecToVel k, waveRot k w⟫_ℝ = waveNumber k * w 2 := by
  rw [waveRot, inner_velRotation, waveNumber_eq_norm]

/-- Orthogonal coordinate swap interchanging the first and third velocity coordinates. -/
def velSwap02 : VelSpace ≃ₗᵢ[ℝ] VelSpace :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)

/-- Orthogonal velocity rotation aligning `waveVecToVel k` with the first coordinate axis
`(waveNumber k, 0, 0)`. -/
def waveRotFirst (k : WaveVec) : VelSpace ≃ₗᵢ[ℝ] VelSpace :=
  velSwap02.trans (waveRot k)

private lemma velSwap02_apply_two (w : VelSpace) : (velSwap02 w) 2 = w 0 := by
  have hsingle : velSwap02 (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 2 1 := by
    simp [velSwap02]
  calc (velSwap02 w) 2
      = ⟪EuclideanSpace.single 2 (1 : ℝ), velSwap02 w⟫_ℝ := by
          rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    _ = ⟪velSwap02 (EuclideanSpace.single 0 (1 : ℝ)), velSwap02 w⟫_ℝ := by rw [hsingle]
    _ = ⟪EuclideanSpace.single 0 (1 : ℝ), w⟫_ℝ := velSwap02.inner_map_map _ _
    _ = w 0 := by rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private lemma velSwap02_apply_zero (w : VelSpace) : (velSwap02 w) 0 = w 2 := by
  have hsingle : velSwap02 (EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 0 1 := by
    simp [velSwap02]
  calc (velSwap02 w) 0
      = ⟪EuclideanSpace.single 0 (1 : ℝ), velSwap02 w⟫_ℝ := by
          rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    _ = ⟪velSwap02 (EuclideanSpace.single 2 (1 : ℝ)), velSwap02 w⟫_ℝ := by rw [hsingle]
    _ = ⟪EuclideanSpace.single 2 (1 : ℝ), w⟫_ℝ := velSwap02.inner_map_map _ _
    _ = w 2 := by rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]

/-- `waveRotFirst k` maps `(waveNumber k, 0, 0)` to `waveVecToVel k`. -/
theorem waveRotFirst_apply_waveNumber_single (k : WaveVec) :
    waveRotFirst k (waveNumber k • EuclideanSpace.single 0 1) = waveVecToVel k := by
  have hswap : velSwap02 (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 2 1 := by
    simp [velSwap02]
  rw [waveRotFirst, LinearIsometryEquiv.trans_apply, map_smul, hswap,
    waveRot_apply_waveNumber_single]

/-- Inner product `⟪waveVecToVel k, waveRotFirst k w⟫_ℝ` equals `waveNumber k * w 0`. -/
theorem inner_waveVecToVel_waveRotFirst (k : WaveVec) (w : VelSpace) :
    ⟪waveVecToVel k, waveRotFirst k w⟫_ℝ = waveNumber k * w 0 := by
  rw [waveRotFirst, LinearIsometryEquiv.trans_apply, inner_waveVecToVel_waveRot,
    velSwap02_apply_two]

/-- Parallel component $\mathbf{v}_{\parallel} = \frac{\mathbf{v}\cdot\mathbf{k}}{|\mathbf{k}|^2}
\mathbf{k}$ of a velocity vector along a wave vector $\mathbf{k}$. -/
def velParallelProj (k : WaveVec) (v : VelSpace) : VelSpace :=
  (⟪v, waveVecToVel k⟫_ℝ / waveNumber k ^ 2) • waveVecToVel k

/-- Orthogonal component $\mathbf{v}_{\perp} = \mathbf{v} - \mathbf{v}_{\parallel}$ of a velocity
vector relative to a wave vector $\mathbf{k}$. -/
def velOrthogonalProj (k : WaveVec) (v : VelSpace) : VelSpace :=
  v - velParallelProj k v

/-- Parallel-orthogonal velocity decomposition $\mathbf{v} = \mathbf{v}_{\parallel} +
\mathbf{v}_{\perp}$. -/
theorem velParallelProj_add_velOrthogonalProj (k : WaveVec) (v : VelSpace) :
    velParallelProj k v + velOrthogonalProj k v = v :=
  add_sub_cancel _ _

/-- For $\mathbf{k} \neq 0$, $\mathbf{v}_{\perp}$ is orthogonal to $\mathbf{k}$. -/
theorem inner_velOrthogonalProj_waveVecToVel {k : WaveVec} (hk : k ≠ 0) (v : VelSpace) :
    ⟪velOrthogonalProj k v, waveVecToVel k⟫_ℝ = 0 := by
  have hpos : 0 < waveNumber k := (waveNumber_pos_iff k).mpr hk
  have hsq : waveNumber k ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  rw [velOrthogonalProj, velParallelProj, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, ← waveNumber_eq_norm, div_mul_cancel₀ _ hsq, sub_self]

/-- Every orthogonal linear isometry on `VelSpace` preserves `gaussDensity3D`. -/
theorem gaussDensity3D_comp_linearIsometryEquiv (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) (w : VelSpace) :
    gaussDensity3D (Q w) = gaussDensity3D w := by
  rw [gaussDensity3D_def, gaussDensity3D_def, Q.norm_map]

/-- Every orthogonal linear isometry $Q \in O(3)$ preserves the Gaussian probability measure
`velMeasure`. -/
theorem measurePreserving_velMeasure (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    MeasurePreserving Q velMeasure velMeasure := by
  classical
  refine ⟨Q.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply Q.continuous.measurable hs, velMeasure_def,
    withDensity_apply _ (hs.preimage Q.continuous.measurable), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage Q.continuous.measurable), ← lintegral_indicator hs]
  have hind : Set.indicator (Q ⁻¹' s) (fun v ↦ ENNReal.ofReal (gaussDensity3D v)) =
      fun v ↦ Set.indicator s (fun w ↦ ENNReal.ofReal (gaussDensity3D w)) (Q v) := by
    ext v
    by_cases hv : Q v ∈ s <;> simp [hv, gaussDensity3D_comp_linearIsometryEquiv]
  rw [hind]
  exact Q.measurePreserving.lintegral_comp_emb Q.toHomeomorph.measurableEmbedding _

/-- Change-of-variables invariance for Bochner integrals against `velMeasure` under $Q \in O(3)$. -/
theorem integral_velMeasure_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) (f : VelSpace → E) :
    (∫ w : VelSpace, f (Q w) ∂velMeasure) = ∫ v : VelSpace, f v ∂velMeasure :=
  (measurePreserving_velMeasure Q).integral_comp Q.toHomeomorph.measurableEmbedding f

/-- Standard $3 \times 3$ orthogonal matrix representation of $Q \in O(3)$ in coordinates. -/
def velIsoMatrix (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ Q (EuclideanSpace.single b 1) a

private lemma euclideanSpace_single_apply (b a : Fin 3) (c : ℝ) :
    (EuclideanSpace.single b c) a = if a = b then c else 0 := by
  simp [EuclideanSpace.single, eq_comm]

private lemma velSpace_eq_sum_single (w : VelSpace) :
    w = ∑ b : Fin 3, w b • EuclideanSpace.single b 1 := by
  ext a
  simp only [PiLp.add_apply, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul,
    euclideanSpace_single_apply]
  fin_cases a <;> simp

private lemma velIsoMatrix_mulVec_coord (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) (w : VelSpace)
    (a : Fin 3) :
    Q w a = ∑ b : Fin 3, velIsoMatrix Q a b * w b := by
  conv_lhs => rw [velSpace_eq_sum_single w, map_sum]
  simp only [Fin.sum_univ_three, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
    velIsoMatrix, Matrix.of_apply]
  ring

private lemma velIsoMatrix_symm (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    velIsoMatrix Q.symm = (velIsoMatrix Q).transpose := by
  ext a b
  simp only [velIsoMatrix, Matrix.of_apply, Matrix.transpose_apply]
  have h1 : Q.symm (EuclideanSpace.single b 1) a =
      ⟪EuclideanSpace.single a 1, Q.symm (EuclideanSpace.single b 1)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  have h2 : Q (EuclideanSpace.single a 1) b =
      ⟪Q (EuclideanSpace.single a 1), EuclideanSpace.single b 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [h1, h2, ← Q.inner_map_map (EuclideanSpace.single a 1) (Q.symm (EuclideanSpace.single b 1)),
    Q.apply_symm_apply]

private lemma velIsoMatrix_refl :
    velIsoMatrix (LinearIsometryEquiv.refl ℝ VelSpace) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [velIsoMatrix]

private lemma velIsoMatrix_trans (Q₁ Q₂ : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    velIsoMatrix (Q₁.trans Q₂) = velIsoMatrix Q₂ * velIsoMatrix Q₁ := by
  ext a b
  simp only [velIsoMatrix, Matrix.of_apply, LinearIsometryEquiv.trans_apply, Matrix.mul_apply]
  rw [velIsoMatrix_mulVec_coord Q₂ (Q₁ (EuclideanSpace.single b 1)) a]
  rfl

/-- Eight-by-eight block orthogonal transformation matrix
$\mathrm{diag}(1, \mathbf{Q}, 1, \mathbf{Q})$ induced on the Shakhov moment basis by
$Q \in O(3)$. -/
def basisRotMatrix (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if hi : 1 ≤ i.val ∧ i.val ≤ 3 then
      if hj : 1 ≤ j.val ∧ j.val ≤ 3 then
        (velIsoMatrix Q ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ : ℂ)
      else 0
    else if i = 4 ∧ j = 4 then 1
    else if hi5 : 5 ≤ i.val then
      if hj5 : 5 ≤ j.val then
        (velIsoMatrix Q ⟨i.val - 5, by omega⟩ ⟨j.val - 5, by omega⟩ : ℂ)
      else 0
    else 0

/-- Defining formula for `basisRotMatrix`. -/
theorem basisRotMatrix_def (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    basisRotMatrix Q =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if hi : 1 ≤ i.val ∧ i.val ≤ 3 then
          if hj : 1 ≤ j.val ∧ j.val ≤ 3 then
            (velIsoMatrix Q ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ : ℂ)
          else 0
        else if i = 4 ∧ j = 4 then 1
        else if hi5 : 5 ≤ i.val then
          if hj5 : 5 ≤ j.val then
            (velIsoMatrix Q ⟨i.val - 5, by omega⟩ ⟨j.val - 5, by omega⟩ : ℂ)
          else 0
        else 0 := by
  unfold basisRotMatrix; rfl

/-- Equivariance of the eight-element Shakhov basis vector $\mathbf{e}(\mathbf{w})$ under
$Q \in O(3)$: $\mathbf{e}(Q\mathbf{w}) = \mathrm{basisRotMatrix}(Q)\,\mathbf{e}(\mathbf{w})$. -/
theorem shakhovBasisFun_comp_eq_basisRotMatrix_mulVec (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace)
    (w : VelSpace) :
    (fun i : Fin 8 ↦ (shakhovBasisFun i (Q w) : ℂ)) =
      basisRotMatrix Q *ᵥ (fun j : Fin 8 ↦ (shakhovBasisFun j w : ℂ)) := by
  ext i
  have hnorm : ‖Q w‖ = ‖w‖ := Q.norm_map w
  have hc0 := velIsoMatrix_mulVec_coord Q w 0
  have hc1 := velIsoMatrix_mulVec_coord Q w 1
  have hc2 := velIsoMatrix_mulVec_coord Q w 2
  rw [Fin.sum_univ_three] at hc0 hc1 hc2
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, basisRotMatrix, Matrix.of_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, shakhovBasisFun_zero,
      shakhovBasisFun_one, shakhovBasisFun_two, shakhovBasisFun_three, shakhovBasisFun_four,
      shakhovBasisFun_five, shakhovBasisFun_six, shakhovBasisFun_seven]
  · norm_num
  · norm_num; push_cast [hc0]; ring
  · norm_num; push_cast [hc1]; ring
  · norm_num; push_cast [hc2]; ring
  · rw [hnorm]; norm_num
  · rw [hnorm]; norm_num; push_cast [hc0]; ring
  · rw [hnorm]; norm_num; push_cast [hc1]; ring
  · rw [hnorm]; norm_num; push_cast [hc2]; ring

/-- Transpose of `basisRotMatrix Q` equals `basisRotMatrix Q.symm`. -/
theorem basisRotMatrix_transpose (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    (basisRotMatrix Q).transpose = basisRotMatrix Q.symm := by
  ext i j
  have h := velIsoMatrix_symm Q
  rw [Matrix.transpose_apply]
  simp only [basisRotMatrix, Matrix.of_apply, h, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `basisRotMatrix` maps the identity isometry to the $8 \times 8$ identity matrix. -/
@[simp]
theorem basisRotMatrix_refl :
    basisRotMatrix (LinearIsometryEquiv.refl ℝ VelSpace) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basisRotMatrix, velIsoMatrix_refl, Matrix.one_apply]

/-- Contravariant composition law for `basisRotMatrix`:
`basisRotMatrix (Q₁.trans Q₂) = basisRotMatrix Q₂ * basisRotMatrix Q₁`. -/
theorem basisRotMatrix_trans (Q₁ Q₂ : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    basisRotMatrix (Q₁.trans Q₂) = basisRotMatrix Q₂ * basisRotMatrix Q₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [basisRotMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_eight,
      velIsoMatrix_trans, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceFinMk, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
    norm_num <;>
    simp [Fin.sum_univ_three]

/-- Orthogonality relation `basisRotMatrix Q * (basisRotMatrix Q)ᵀ = 1`. -/
theorem basisRotMatrix_mul_transpose (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    basisRotMatrix Q * (basisRotMatrix Q).transpose = 1 := by
  rw [basisRotMatrix_transpose, ← basisRotMatrix_trans, LinearIsometryEquiv.symm_trans_self,
    basisRotMatrix_refl]

/-- Orthogonality relation `(basisRotMatrix Q)ᵀ * basisRotMatrix Q = 1`. -/
theorem basisRotMatrix_transpose_mul (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    (basisRotMatrix Q).transpose * basisRotMatrix Q = 1 := by
  rw [basisRotMatrix_transpose, ← basisRotMatrix_trans, LinearIsometryEquiv.self_trans_symm,
    basisRotMatrix_refl]

/-- `diagDrC r` commutes with `basisRotMatrix Q` for every $r \in \mathbb{C}$ and $Q \in O(3)$. -/
theorem diagDrC_mul_basisRotMatrix (r : ℂ) (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    diagDrC r * basisRotMatrix Q = basisRotMatrix Q * diagDrC r := by
  ext i j
  rw [diagDrC_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [basisRotMatrix, mul_comm]

/-- `diagDr r` commutes with `basisRotMatrix Q` for every $r \in \mathbb{R}$ and $Q \in O(3)$. -/
theorem diagDr_mul_basisRotMatrix (r : ℝ) (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace) :
    diagDr r * basisRotMatrix Q = basisRotMatrix Q * diagDr r := by
  simpa using diagDrC_mul_basisRotMatrix (r : ℂ) Q

/-- Canonically aligned eight-by-eight Green's integral matrix along the third velocity
coordinate $w_3$:
$\int_{\mathbb{R}^3} \frac{e_n(\mathbf{w})\,e_m(\mathbf{w})}{\mathrm{i}\kappa w_3 - z}\,
d\mu_{\mathbf{w}}$. -/
def alignedGreenMatrix (κ : ℝ) (z : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun n m ↦
    ∫ w : VelSpace,
      (shakhovBasisFun n w : ℂ) * (shakhovBasisFun m w : ℂ) /
        (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z) ∂velMeasure

/-- Defining formula for `alignedGreenMatrix`. -/
theorem alignedGreenMatrix_def (κ : ℝ) (z : ℂ) :
    alignedGreenMatrix κ z =
      Matrix.of fun n m ↦
        ∫ w : VelSpace,
          (shakhovBasisFun n w : ℂ) * (shakhovBasisFun m w : ℂ) /
            (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z) ∂velMeasure := by
  unfold alignedGreenMatrix; rfl

/-- Entrywise evaluation of `alignedGreenMatrix`. -/
@[simp]
theorem alignedGreenMatrix_apply (κ : ℝ) (z : ℂ) (n m : Fin 8) :
    alignedGreenMatrix κ z n m =
      ∫ w : VelSpace,
        (shakhovBasisFun n w : ℂ) * (shakhovBasisFun m w : ℂ) /
          (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z) ∂velMeasure := by
  unfold alignedGreenMatrix; rfl

/-- Aligned eight-by-eight Green's integral matrix along the first velocity coordinate $w_1$. -/
def alignedGreenMatrixFirst (κ : ℝ) (z : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun n m ↦
    ∫ w : VelSpace,
      (shakhovBasisFun n w : ℂ) * (shakhovBasisFun m w : ℂ) /
        (Complex.I * (κ : ℂ) * (w 0 : ℂ) - z) ∂velMeasure

/-- Entrywise evaluation of `alignedGreenMatrixFirst`. -/
@[simp]
theorem alignedGreenMatrixFirst_apply (κ : ℝ) (z : ℂ) (n m : Fin 8) :
    alignedGreenMatrixFirst κ z n m =
      ∫ w : VelSpace,
        (shakhovBasisFun n w : ℂ) * (shakhovBasisFun m w : ℂ) /
          (Complex.I * (κ : ℂ) * (w 0 : ℂ) - z) ∂velMeasure := by
  unfold alignedGreenMatrixFirst; rfl

private lemma stream_sub_ne_zero {z : ℂ} (hz : z.re ≠ 0) (ω : ℝ) :
    Complex.I * (ω : ℂ) - z ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, zero_sub, Complex.zero_re, neg_eq_zero] at hre
  exact hz hre

private lemma abs_re_le_norm_stream_sub (z : ℂ) (ω : ℝ) :
    |z.re| ≤ ‖Complex.I * (ω : ℂ) - z‖ := by
  have h := Complex.abs_re_le_norm (Complex.I * (ω : ℂ) - z)
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, zero_sub, abs_neg] at h
  exact h

private lemma integrable_shakhovBasisFun_mul_velMeasure (a b : Fin 8) :
    Integrable (fun w : VelSpace ↦ shakhovBasisFun a w * shakhovBasisFun b w) velMeasure := by
  have hm := (memLp_shakhovBasisFun a).integrable_mul (memLp_shakhovBasisFun b)
  have hreal : Integrable (fun w : VelSpace ↦
      ((shakhovBasisFun a w : ℂ) * (shakhovBasisFun b w : ℂ)).re) velMeasure :=
    Complex.reCLM.integrable_comp hm
  refine hreal.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_alignedGreen_entry (κ : ℝ) {z : ℂ} (hz : z.re ≠ 0) (a b : Fin 8) :
    Integrable (fun w : VelSpace ↦
      (shakhovBasisFun a w : ℂ) * (shakhovBasisFun b w : ℂ) /
        (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z)) velMeasure := by
  have hdom := ((integrable_shakhovBasisFun_mul_velMeasure a b).norm).const_mul |z.re|⁻¹
  have hcont : Continuous (fun w : VelSpace ↦
      (shakhovBasisFun a w : ℂ) * (shakhovBasisFun b w : ℂ) /
        (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z)) := by
    refine Continuous.div ?_ ?_ fun w ↦ ?_
    · exact ((Complex.continuous_ofReal.comp (continuous_shakhovBasisFun a)).mul
        (Complex.continuous_ofReal.comp (continuous_shakhovBasisFun b)))
    · have hw2 : Continuous (fun w : VelSpace ↦ w 2) := PiLp.continuous_apply 2 _ 2
      fun_prop
    · simpa [mul_assoc, ← Complex.ofReal_mul] using stream_sub_ne_zero hz (κ * w 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [← Complex.ofReal_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    mul_comm |z.re|⁻¹, ← div_eq_mul_inv]
  have hle : |z.re| ≤ ‖Complex.I * (κ : ℂ) * (w 2 : ℂ) - z‖ := by
    simpa [mul_assoc, ← Complex.ofReal_mul] using abs_re_le_norm_stream_sub z (κ * w 2)
  exact div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hz) hle

/-- Orthogonal conjugation of `greenIntegralMatrix k τ z` to
`alignedGreenMatrix (τ * waveNumber k) z` off the imaginary axis (`z.re ≠ 0`). -/
theorem greenIntegralMatrix_eq_conj_alignedGreenMatrix (k : WaveVec) (τ : ℝ) {z : ℂ}
    (hz : z.re ≠ 0) :
    greenIntegralMatrix k τ z =
      basisRotMatrix (waveRot k) * alignedGreenMatrix (τ * waveNumber k) z *
        (basisRotMatrix (waveRot k)).transpose := by
  set Q := waveRot k
  set R := basisRotMatrix Q
  set κ : ℝ := τ * waveNumber k
  ext n m
  rw [greenIntegralMatrix_apply,
    ← integral_velMeasure_comp_linearIsometryEquiv Q]
  have hfun : ∀ w : VelSpace,
      (shakhovBasisFun n (Q w) : ℂ) * (shakhovBasisFun m (Q w) : ℂ) /
          (Complex.I * (τ : ℂ) * (∑ i : Fin 3, (k i : ℂ) * (Q w i : ℂ)) - z) =
        ∑ a : Fin 8, ∑ b : Fin 8,
          (R n a * R m b) *
            ((shakhovBasisFun a w : ℂ) * (shakhovBasisFun b w : ℂ) /
              (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z)) := fun w ↦ by
    have hrot := shakhovBasisFun_comp_eq_basisRotMatrix_mulVec Q w
    have hn := congr_fun hrot n
    have hm := congr_fun hrot m
    dsimp only [Matrix.mulVec, dotProduct] at hn hm
    have hden : Complex.I * (τ : ℂ) * (∑ i : Fin 3, (k i : ℂ) * (Q w i : ℂ)) - z =
        Complex.I * (κ : ℂ) * (w 2 : ℂ) - z := by
      rw [sum_waveVec_mul_eq_inner, inner_waveVecToVel_waveRot]
      dsimp only [κ]
      push_cast
      ring
    rw [hn, hm, hden, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hfun]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_alignedGreen_entry κ hz a b).const_mul (R n a * R m b)]
  have hinner : ∀ a : Fin 8,
      (∫ w : VelSpace, (∑ b : Fin 8, (R n a * R m b) *
          ((shakhovBasisFun a w : ℂ) * (shakhovBasisFun b w : ℂ) /
            (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z))) ∂velMeasure) =
        ∑ b : Fin 8, R n a * alignedGreenMatrix κ z a b * R.transpose b m := fun a ↦ by
    rw [integral_finsetSum Finset.univ fun b _ ↦
      (integrable_alignedGreen_entry κ hz a b).const_mul (R n a * R m b)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, ← alignedGreenMatrix_apply, Matrix.transpose_apply]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]

private lemma det_conj_basisRotMatrix (Q : VelSpace ≃ₗᵢ[ℝ] VelSpace)
    (A : Matrix (Fin 8) (Fin 8) ℂ) :
    (basisRotMatrix Q * A * (basisRotMatrix Q).transpose).det = A.det := by
  have horth : basisRotMatrix Q * (basisRotMatrix Q).transpose = 1 :=
    basisRotMatrix_mul_transpose Q
  calc
    (basisRotMatrix Q * A * (basisRotMatrix Q).transpose).det
      = (basisRotMatrix Q).det * A.det * (basisRotMatrix Q).transpose.det := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = ((basisRotMatrix Q).det * (basisRotMatrix Q).transpose.det) * A.det := by ring
    _ = (basisRotMatrix Q * (basisRotMatrix Q).transpose).det * A.det := by rw [← Matrix.det_mul]
    _ = A.det := by rw [horth, Matrix.det_one, one_mul]

/-- Rotational invariance of the spectral determinant: for $z \in \mathbb{C}$ with
$\mathrm{Re}\,z \neq 0$, $\det(\mathbf{D}_r G_S(z) - \mathrm{Id})$ depends on $\mathbf{k}$ and
$\tau$ exclusively through $\kappa = \tau |\mathbf{k}|$. -/
theorem det_diagDr_mul_greenIntegralMatrix_sub_one_eq_aligned (k : WaveVec) (τ r : ℝ) {z : ℂ}
    (hz : z.re ≠ 0) :
    (diagDr r * greenIntegralMatrix k τ z - 1).det =
      (diagDr r * alignedGreenMatrix (τ * waveNumber k) z - 1).det := by
  set Q := waveRot k
  set R := basisRotMatrix Q
  have hconj : diagDr r * greenIntegralMatrix k τ z - 1 =
      R * (diagDr r * alignedGreenMatrix (τ * waveNumber k) z - 1) * R.transpose := by
    rw [greenIntegralMatrix_eq_conj_alignedGreenMatrix k τ hz,
      Matrix.mul_assoc R (alignedGreenMatrix _ z) R.transpose,
      ← Matrix.mul_assoc (diagDr r) R, diagDr_mul_basisRotMatrix r Q,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      basisRotMatrix_mul_transpose Q]
    simp only [Matrix.mul_assoc]
    rfl
  rw [hconj, det_conj_basisRotMatrix]

/-- Equivalence of the spectral determinant aligned along the first velocity coordinate $w_1$ and
along the third velocity coordinate $w_3$. -/
theorem alignedGreenMatrixFirst_eq_conj (κ : ℝ) {z : ℂ} (hz : z.re ≠ 0) :
    alignedGreenMatrixFirst κ z =
      basisRotMatrix velSwap02 * alignedGreenMatrix κ z *
        (basisRotMatrix velSwap02).transpose := by
  ext n m
  rw [alignedGreenMatrixFirst_apply,
    ← integral_velMeasure_comp_linearIsometryEquiv velSwap02]
  have hfun : ∀ w : VelSpace,
      (shakhovBasisFun n (velSwap02 w) : ℂ) * (shakhovBasisFun m (velSwap02 w) : ℂ) /
          (Complex.I * (κ : ℂ) * ((velSwap02 w) 0 : ℂ) - z) =
        ∑ a : Fin 8, ∑ b : Fin 8,
          (basisRotMatrix velSwap02 n a * basisRotMatrix velSwap02 m b) *
            ((shakhovBasisFun a w : ℂ) * (shakhovBasisFun b w : ℂ) /
              (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z)) := fun w ↦ by
    have hrot := shakhovBasisFun_comp_eq_basisRotMatrix_mulVec velSwap02 w
    have hn := congr_fun hrot n
    have hm := congr_fun hrot m
    dsimp only [Matrix.mulVec, dotProduct] at hn hm
    have hw0 : (velSwap02 w) 0 = w 2 := velSwap02_apply_zero w
    rw [hn, hm, hw0, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hfun]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_alignedGreen_entry κ hz a b).const_mul _]
  have hinner : ∀ a : Fin 8,
      (∫ w : VelSpace, (∑ b : Fin 8,
          (basisRotMatrix velSwap02 n a * basisRotMatrix velSwap02 m b) *
            ((shakhovBasisFun a w : ℂ) * (shakhovBasisFun b w : ℂ) /
              (Complex.I * (κ : ℂ) * (w 2 : ℂ) - z))) ∂velMeasure) =
        ∑ b : Fin 8, basisRotMatrix velSwap02 n a * alignedGreenMatrix κ z a b *
          (basisRotMatrix velSwap02).transpose b m := fun a ↦ by
    rw [integral_finsetSum Finset.univ fun b _ ↦
      (integrable_alignedGreen_entry κ hz a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, ← alignedGreenMatrix_apply, Matrix.transpose_apply]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]

/-- Determinant identity connecting `greenIntegralMatrix` directly to `alignedGreenMatrixFirst`
along the first velocity coordinate $w_1$. -/
theorem det_diagDr_mul_greenIntegralMatrix_sub_one_eq_alignedFirst (k : WaveVec) (τ r : ℝ)
    {z : ℂ} (hz : z.re ≠ 0) :
    (diagDr r * greenIntegralMatrix k τ z - 1).det =
      (diagDr r * alignedGreenMatrixFirst (τ * waveNumber k) z - 1).det := by
  rw [det_diagDr_mul_greenIntegralMatrix_sub_one_eq_aligned k τ r hz,
    alignedGreenMatrixFirst_eq_conj (τ * waveNumber k) hz]
  have hconj : diagDr r * (basisRotMatrix velSwap02 * alignedGreenMatrix (τ * waveNumber k) z *
        (basisRotMatrix velSwap02).transpose) - 1 =
      basisRotMatrix velSwap02 *
        (diagDr r * alignedGreenMatrix (τ * waveNumber k) z - 1) *
        (basisRotMatrix velSwap02).transpose := by
    rw [Matrix.mul_assoc (basisRotMatrix velSwap02) (alignedGreenMatrix _ z)
        (basisRotMatrix velSwap02).transpose,
      ← Matrix.mul_assoc (diagDr r) (basisRotMatrix velSwap02),
      diagDr_mul_basisRotMatrix r velSwap02,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      basisRotMatrix_mul_transpose velSwap02]
    simp only [Matrix.mul_assoc]
  rw [hconj, det_conj_basisRotMatrix]

/-! ### 2. Integrating Out Perpendicular Velocities: Explicit Matrix $\mathbf{M}(w)$ -/

/-- Explicit $8 \times 8$ symmetric polynomial matrix $\mathbf{M}(w)$ obtained by integrating
$\mathbf{e}(\mathbf{w}) \otimes \mathbf{e}(\mathbf{w})$ over the two perpendicular velocity
variables against the two-dimensional standard Gaussian density. -/
def matrixM (w : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of
    ![![1, 0, 0, w,
        (w ^ 2 - 1) / Real.sqrt 6, 0, 0, w * (w ^ 2 - 3) / Real.sqrt 10],
      ![0, 1, 0, 0,
        0, (w ^ 2 - 1) / Real.sqrt 10, 0, 0],
      ![0, 0, 1, 0,
        0, 0, (w ^ 2 - 1) / Real.sqrt 10, 0],
      ![w, 0, 0, w ^ 2,
        w * (w ^ 2 - 1) / Real.sqrt 6, 0, 0, w ^ 2 * (w ^ 2 - 3) / Real.sqrt 10],
      ![(w ^ 2 - 1) / Real.sqrt 6, 0, 0, w * (w ^ 2 - 1) / Real.sqrt 6,
        (w ^ 4 - 2 * w ^ 2 + 5) / 6, 0, 0, w * (w ^ 4 - 4 * w ^ 2 + 7) / (2 * Real.sqrt 15)],
      ![0, (w ^ 2 - 1) / Real.sqrt 10, 0, 0,
        0, (w ^ 4 - 2 * w ^ 2 + 9) / 10, 0, 0],
      ![0, 0, (w ^ 2 - 1) / Real.sqrt 10, 0,
        0, 0, (w ^ 4 - 2 * w ^ 2 + 9) / 10, 0],
      ![w * (w ^ 2 - 3) / Real.sqrt 10, 0, 0, w ^ 2 * (w ^ 2 - 3) / Real.sqrt 10,
        w * (w ^ 4 - 4 * w ^ 2 + 7) / (2 * Real.sqrt 15), 0, 0,
        w ^ 2 * (w ^ 4 - 6 * w ^ 2 + 13) / 10]]

/-- Symmetry of `matrixM w` under transposition. -/
theorem matrixM_transpose (w : ℂ) : (matrixM w).transpose = matrixM w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Real polynomial matrix $\mathbf{M}_{\mathrm{poly}} \in \mathbb{R}[X]^{8\times 8}$ whose
evaluation at $w \in \mathbb{C}$ is `matrixM w`. -/
def matrixMPoly : Matrix (Fin 8) (Fin 8) ℝ[X] :=
  Matrix.of
    ![![1, 0, 0, X,
        C (Real.sqrt 6)⁻¹ * (X ^ 2 - 1), 0, 0, C (Real.sqrt 10)⁻¹ * (X * (X ^ 2 - 3))],
      ![0, 1, 0, 0,
        0, C (Real.sqrt 10)⁻¹ * (X ^ 2 - 1), 0, 0],
      ![0, 0, 1, 0,
        0, 0, C (Real.sqrt 10)⁻¹ * (X ^ 2 - 1), 0],
      ![X, 0, 0, X ^ 2,
        C (Real.sqrt 6)⁻¹ * (X * (X ^ 2 - 1)), 0, 0,
        C (Real.sqrt 10)⁻¹ * (X ^ 2 * (X ^ 2 - 3))],
      ![C (Real.sqrt 6)⁻¹ * (X ^ 2 - 1), 0, 0, C (Real.sqrt 6)⁻¹ * (X * (X ^ 2 - 1)),
        C (6 : ℝ)⁻¹ * (X ^ 4 - 2 * X ^ 2 + 5), 0, 0,
        C (2 * Real.sqrt 15)⁻¹ * (X * (X ^ 4 - 4 * X ^ 2 + 7))],
      ![0, C (Real.sqrt 10)⁻¹ * (X ^ 2 - 1), 0, 0,
        0, C (10 : ℝ)⁻¹ * (X ^ 4 - 2 * X ^ 2 + 9), 0, 0],
      ![0, 0, C (Real.sqrt 10)⁻¹ * (X ^ 2 - 1), 0,
        0, 0, C (10 : ℝ)⁻¹ * (X ^ 4 - 2 * X ^ 2 + 9), 0],
      ![C (Real.sqrt 10)⁻¹ * (X * (X ^ 2 - 3)), 0, 0,
        C (Real.sqrt 10)⁻¹ * (X ^ 2 * (X ^ 2 - 3)),
        C (2 * Real.sqrt 15)⁻¹ * (X * (X ^ 4 - 4 * X ^ 2 + 7)), 0, 0,
        C (10 : ℝ)⁻¹ * (X ^ 2 * (X ^ 4 - 6 * X ^ 2 + 13))]]

/-- Real $8 \times 8$ coefficient matrices $\mathbf{M}_n \in \mathbb{R}^{8 \times 8}$ in the
monomial expansion $\mathbf{M}(w) = \sum_{n=0}^6 \mathbf{M}_n w^n$. -/
def matrixMCoeffReal (n : ℕ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ (matrixMPoly i j).coeff n

/-- Complexified $8 \times 8$ coefficient matrices $\mathbf{M}_n$. -/
def matrixMCoeff (n : ℕ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (matrixMCoeffReal n).map Complex.ofReal

private lemma matrixMPoly_eval₂_eq_matrixM (w : ℂ) (i j : Fin 8) :
    (matrixMPoly i j).eval₂ Complex.ofRealHom w = matrixM w i j := by
  fin_cases i <;> fin_cases j <;>
    simp [matrixMPoly, matrixM, div_eq_inv_mul]

private lemma natDegree_matrixMPoly_lt_seven (i j : Fin 8) :
    (matrixMPoly i j).natDegree < 7 := by
  have hcmul : ∀ (c : ℝ) {p : ℝ[X]}, p.natDegree < 7 → (C c * p).natDegree < 7 :=
    fun c _ hp ↦ (Polynomial.natDegree_C_mul_le c _).trans_lt hp
  have hd0 : (0 : ℝ[X]).natDegree < 7 := by simp
  have hd1 : (1 : ℝ[X]).natDegree < 7 := by simp
  have hdX : (X : ℝ[X]).natDegree < 7 := by simp
  have hdX2 : (X ^ 2 : ℝ[X]).natDegree < 7 := by simp [Polynomial.natDegree_X]
  have hd2 : (X ^ 2 - 1 : ℝ[X]).natDegree < 7 := by compute_degree!
  have hd3a : (X * (X ^ 2 - 3) : ℝ[X]).natDegree < 7 := by compute_degree!
  have hd3b : (X * (X ^ 2 - 1) : ℝ[X]).natDegree < 7 := by compute_degree!
  have hd4a : (X ^ 2 * (X ^ 2 - 3) : ℝ[X]).natDegree < 7 := by compute_degree!
  have hd4b : (X ^ 4 - 2 * X ^ 2 + 5 : ℝ[X]).natDegree < 7 := by compute_degree!
  have hd4c : (X ^ 4 - 2 * X ^ 2 + 9 : ℝ[X]).natDegree < 7 := by compute_degree!
  have hd5 : (X * (X ^ 4 - 4 * X ^ 2 + 7) : ℝ[X]).natDegree < 7 := by compute_degree!
  have hd6 : (X ^ 2 * (X ^ 4 - 6 * X ^ 2 + 13) : ℝ[X]).natDegree < 7 := by compute_degree!
  fin_cases i <;> fin_cases j <;>
    dsimp only [matrixMPoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons] <;>
    first
      | exact hd0
      | exact hd1
      | exact hdX
      | exact hdX2
      | exact hcmul _ hd2
      | exact hcmul _ hd3a
      | exact hcmul _ hd3b
      | exact hcmul _ hd4a
      | exact hcmul _ hd4b
      | exact hcmul _ hd4c
      | exact hcmul _ hd5
      | exact hcmul _ hd6

/-- Degree-six polynomial expansion $\mathbf{M}(w) = \sum_{n=0}^6 w^n \mathbf{M}_n$. -/
theorem matrixM_eq_sum_pow (w : ℂ) :
    matrixM w = ∑ n ∈ Finset.range 7, (w ^ n) • matrixMCoeff n := by
  ext i j
  rw [← matrixMPoly_eval₂_eq_matrixM w i j,
    Polynomial.eval₂_eq_sum_range' Complex.ofRealHom (natDegree_matrixMPoly_lt_seven i j) w]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixMCoeff, Matrix.map_apply,
    matrixMCoeffReal, Matrix.of_apply, Complex.ofRealHom_eq_coe, mul_comm (w ^ _)]

private lemma one_div_sqrt_two_pi_eq_rpow :
    (1 / Real.sqrt (2 * Real.pi) : ℝ) = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity)]

private lemma gaussDensity1D_eq_one_div_sqrt_mul_exp (w : ℝ) :
    gaussDensity1D w = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-w ^ 2 / 2) := by
  rw [gaussDensity1D_def, one_div_sqrt_two_pi_eq_rpow]

private def perpIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u : Fin 2 → ℝ, gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1)

private lemma perpIntegral_monomial (a b : ℕ) :
    perpIntegral (fun x y ↦ x ^ a * y ^ b) =
      (∫ x : ℝ, gaussDensity1D x * x ^ a) * (∫ y : ℝ, gaussDensity1D y * y ^ b) := by
  unfold perpIntegral
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heq : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (u 0 ^ a * u 1 ^ b)) =
      fun u : Fin 2 → ℝ ↦
        ∏ k : Fin 2, gaussDensity1D (u k) * u k ^ (if k = 0 then a else b) := by
    ext u
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, h10]
    ring
  rw [heq, integral_fintype_prod_volume_eq_prod
    (fun k x ↦ gaussDensity1D x * x ^ (if k = (0 : Fin 2) then a else b)), Fin.prod_univ_two]
  simp

private lemma integrable_perp_monomial (a b : ℕ) :
    Integrable (fun u : Fin 2 → ℝ ↦
      gaussDensity1D (u 0) * gaussDensity1D (u 1) * (u 0 ^ a * u 1 ^ b)) volume := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heq : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (u 0 ^ a * u 1 ^ b)) =
      fun u : Fin 2 → ℝ ↦
        ∏ k : Fin 2, gaussDensity1D (u k) * u k ^ (if k = 0 then a else b) := by
    ext u
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, h10]
    ring
  rw [heq]
  exact Integrable.fintype_prod (f := fun k x ↦ gaussDensity1D x *
      x ^ (if k = (0 : Fin 2) then a else b))
    fun k ↦ integrable_gaussDensity1D_mul_pow _

private lemma perpIntegral_odd_first {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f (-x) y = -f x y) :
    perpIntegral f = 0 := by
  unfold perpIntegral
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrRight fun k : Fin 2 ↦
      if k = 0 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_pi fun k : Fin 2 ↦ by
      fin_cases k
      · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
      · exact MeasurePreserving.id volume
  have hcomp := hmp.integral_comp'
    (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1))
  have heq : (fun u : Fin 2 → ℝ ↦
        gaussDensity1D (e u 0) * gaussDensity1D (e u 1) * f (e u 0) (e u 1)) =
      fun u : Fin 2 → ℝ ↦ -(gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1)) := by
    ext u
    have he0 : e u 0 = -u 0 := rfl
    have he1 : e u 1 = u 1 := rfl
    rw [he0, he1, gaussDensity1D_neg, hf, mul_neg]
  rw [heq, integral_neg] at hcomp
  linarith

private lemma perpIntegral_odd_second {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x (-y) = -f x y) :
    perpIntegral f = 0 := by
  unfold perpIntegral
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrRight fun k : Fin 2 ↦
      if k = 1 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_pi fun k : Fin 2 ↦ by
      fin_cases k
      · exact MeasurePreserving.id volume
      · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
  have hcomp := hmp.integral_comp'
    (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1))
  have heq : (fun u : Fin 2 → ℝ ↦
        gaussDensity1D (e u 0) * gaussDensity1D (e u 1) * f (e u 0) (e u 1)) =
      fun u : Fin 2 → ℝ ↦ -(gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1)) := by
    ext u
    have he0 : e u 0 = u 0 := rfl
    have he1 : e u 1 = -u 1 := rfl
    rw [he0, he1, gaussDensity1D_neg, hf, mul_neg]
  rw [heq, integral_neg] at hcomp
  linarith

private lemma perpIntegral_quad (c₀ c₁ c₂ : ℝ) :
    perpIntegral (fun x y ↦ c₀ + c₁ * (x ^ 2 + y ^ 2) + c₂ * (x ^ 2 + y ^ 2) ^ 2) =
      c₀ + 2 * c₁ + 8 * c₂ := by
  let f00 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₀ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 0 * u 1 ^ 0))
  let f20 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 2 * u 1 ^ 0))
  let f02 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 0 * u 1 ^ 2))
  let f40 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 4 * u 1 ^ 0))
  let f22 : (Fin 2 → ℝ) → ℝ := fun u ↦ (2 * c₂) * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 2 * u 1 ^ 2))
  let f04 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 0 * u 1 ^ 4))
  have hexp : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (c₀ + c₁ * (u 0 ^ 2 + u 1 ^ 2) + c₂ * (u 0 ^ 2 + u 1 ^ 2) ^ 2)) =
      (f00 + (f20 + f02)) + ((f40 + f22) + f04) := by
    ext u
    simp only [Pi.add_apply, f00, f20, f02, f40, f22, f04]
    ring
  unfold perpIntegral
  rw [integral_congr_ae (Filter.Eventually.of_forall (congr_fun hexp))]
  simp only [Pi.add_apply]
  have h00 : Integrable f00 volume := (integrable_perp_monomial 0 0).const_mul c₀
  have h20 : Integrable f20 volume := (integrable_perp_monomial 2 0).const_mul c₁
  have h02 : Integrable f02 volume := (integrable_perp_monomial 0 2).const_mul c₁
  have h40 : Integrable f40 volume := (integrable_perp_monomial 4 0).const_mul c₂
  have h22 : Integrable f22 volume := (integrable_perp_monomial 2 2).const_mul (2 * c₂)
  have h04 : Integrable f04 volume := (integrable_perp_monomial 0 4).const_mul c₂
  have h2002 : Integrable (fun u ↦ f20 u + f02 u) volume := h20.add h02
  have h020 : Integrable (fun u ↦ f00 u + (f20 u + f02 u)) volume := h00.add h2002
  have h4022 : Integrable (fun u ↦ f40 u + f22 u) volume := h40.add h22
  have h424 : Integrable (fun u ↦ f40 u + f22 u + f04 u) volume := h4022.add h04
  rw [integral_add h020 h424, integral_add h00 h2002, integral_add h20 h02,
    integral_add h4022 h04, integral_add h40 h22]
  simp only [f00, f20, f02, f40, f22, f04, integral_const_mul]
  change c₀ * perpIntegral (fun x y ↦ x ^ 0 * y ^ 0) +
      (c₁ * perpIntegral (fun x y ↦ x ^ 2 * y ^ 0) +
       c₁ * perpIntegral (fun x y ↦ x ^ 0 * y ^ 2)) +
      (c₂ * perpIntegral (fun x y ↦ x ^ 4 * y ^ 0) +
       (2 * c₂) * perpIntegral (fun x y ↦ x ^ 2 * y ^ 2) +
       c₂ * perpIntegral (fun x y ↦ x ^ 0 * y ^ 4)) = _
  simp only [perpIntegral_monomial]
  simp only [pow_zero, mul_one, integral_gaussDensity1D,
    integral_gaussDensity1D_mul_sq, integral_gaussDensity1D_mul_pow_four]
  ring

private lemma perpIntegral_x_sq_quad (c₀ c₁ c₂ : ℝ) :
    perpIntegral (fun x y ↦ x ^ 2 * (c₀ + c₁ * (x ^ 2 + y ^ 2) + c₂ * (x ^ 2 + y ^ 2) ^ 2)) =
      c₀ + 4 * c₁ + 24 * c₂ := by
  let f20 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₀ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 2 * u 1 ^ 0))
  let f40 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 4 * u 1 ^ 0))
  let f22 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 2 * u 1 ^ 2))
  let f60 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 6 * u 1 ^ 0))
  let f42 : (Fin 2 → ℝ) → ℝ := fun u ↦ (2 * c₂) * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 4 * u 1 ^ 2))
  let f24 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 2 * u 1 ^ 4))
  have hexp : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (u 0 ^ 2 * (c₀ + c₁ * (u 0 ^ 2 + u 1 ^ 2) + c₂ * (u 0 ^ 2 + u 1 ^ 2) ^ 2))) =
      (f20 + (f40 + f22)) + ((f60 + f42) + f24) := by
    ext u
    simp only [Pi.add_apply, f20, f40, f22, f60, f42, f24]
    ring
  unfold perpIntegral
  rw [integral_congr_ae (Filter.Eventually.of_forall (congr_fun hexp))]
  simp only [Pi.add_apply]
  have h20 : Integrable f20 volume := (integrable_perp_monomial 2 0).const_mul c₀
  have h40 : Integrable f40 volume := (integrable_perp_monomial 4 0).const_mul c₁
  have h22 : Integrable f22 volume := (integrable_perp_monomial 2 2).const_mul c₁
  have h60 : Integrable f60 volume := (integrable_perp_monomial 6 0).const_mul c₂
  have h42 : Integrable f42 volume := (integrable_perp_monomial 4 2).const_mul (2 * c₂)
  have h24 : Integrable f24 volume := (integrable_perp_monomial 2 4).const_mul c₂
  have h4022 : Integrable (fun u ↦ f40 u + f22 u) volume := h40.add h22
  have h242 : Integrable (fun u ↦ f20 u + (f40 u + f22 u)) volume := h20.add h4022
  have h6042 : Integrable (fun u ↦ f60 u + f42 u) volume := h60.add h42
  have h642 : Integrable (fun u ↦ f60 u + f42 u + f24 u) volume := h6042.add h24
  rw [integral_add h242 h642, integral_add h20 h4022, integral_add h40 h22,
    integral_add h6042 h24, integral_add h60 h42]
  simp only [f20, f40, f22, f60, f42, f24, integral_const_mul]
  change c₀ * perpIntegral (fun x y ↦ x ^ 2 * y ^ 0) +
      (c₁ * perpIntegral (fun x y ↦ x ^ 4 * y ^ 0) +
       c₁ * perpIntegral (fun x y ↦ x ^ 2 * y ^ 2)) +
      (c₂ * perpIntegral (fun x y ↦ x ^ 6 * y ^ 0) +
       (2 * c₂) * perpIntegral (fun x y ↦ x ^ 4 * y ^ 2) +
       c₂ * perpIntegral (fun x y ↦ x ^ 2 * y ^ 4)) = _
  simp only [perpIntegral_monomial]
  simp only [pow_zero, mul_one, integral_gaussDensity1D,
    integral_gaussDensity1D_mul_sq, integral_gaussDensity1D_mul_pow_four,
    integral_gaussDensity1D_mul_pow_six]
  ring

private lemma perpIntegral_y_sq_quad (c₀ c₁ c₂ : ℝ) :
    perpIntegral (fun x y ↦ y ^ 2 * (c₀ + c₁ * (x ^ 2 + y ^ 2) + c₂ * (x ^ 2 + y ^ 2) ^ 2)) =
      c₀ + 4 * c₁ + 24 * c₂ := by
  let f02 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₀ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 0 * u 1 ^ 2))
  let f22 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 2 * u 1 ^ 2))
  let f04 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 0 * u 1 ^ 4))
  let f42 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 4 * u 1 ^ 2))
  let f24 : (Fin 2 → ℝ) → ℝ := fun u ↦ (2 * c₂) * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 2 * u 1 ^ 4))
  let f06 : (Fin 2 → ℝ) → ℝ := fun u ↦ c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
    (u 0 ^ 0 * u 1 ^ 6))
  have hexp : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (u 1 ^ 2 * (c₀ + c₁ * (u 0 ^ 2 + u 1 ^ 2) + c₂ * (u 0 ^ 2 + u 1 ^ 2) ^ 2))) =
      (f02 + (f22 + f04)) + ((f42 + f24) + f06) := by
    ext u
    simp only [Pi.add_apply, f02, f22, f04, f42, f24, f06]
    ring
  unfold perpIntegral
  rw [integral_congr_ae (Filter.Eventually.of_forall (congr_fun hexp))]
  simp only [Pi.add_apply]
  have h02 : Integrable f02 volume := (integrable_perp_monomial 0 2).const_mul c₀
  have h22 : Integrable f22 volume := (integrable_perp_monomial 2 2).const_mul c₁
  have h04 : Integrable f04 volume := (integrable_perp_monomial 0 4).const_mul c₁
  have h42 : Integrable f42 volume := (integrable_perp_monomial 4 2).const_mul c₂
  have h24 : Integrable f24 volume := (integrable_perp_monomial 2 4).const_mul (2 * c₂)
  have h06 : Integrable f06 volume := (integrable_perp_monomial 0 6).const_mul c₂
  have h2204 : Integrable (fun u ↦ f22 u + f04 u) volume := h22.add h04
  have h024 : Integrable (fun u ↦ f02 u + (f22 u + f04 u)) volume := h02.add h2204
  have h4224 : Integrable (fun u ↦ f42 u + f24 u) volume := h42.add h24
  have h426 : Integrable (fun u ↦ f42 u + f24 u + f06 u) volume := h4224.add h06
  rw [integral_add h024 h426, integral_add h02 h2204, integral_add h22 h04,
    integral_add h4224 h06, integral_add h42 h24]
  simp only [f02, f22, f04, f42, f24, f06, integral_const_mul]
  change c₀ * perpIntegral (fun x y ↦ x ^ 0 * y ^ 2) +
      (c₁ * perpIntegral (fun x y ↦ x ^ 2 * y ^ 2) +
       c₁ * perpIntegral (fun x y ↦ x ^ 0 * y ^ 4)) +
      (c₂ * perpIntegral (fun x y ↦ x ^ 4 * y ^ 2) +
       (2 * c₂) * perpIntegral (fun x y ↦ x ^ 2 * y ^ 4) +
       c₂ * perpIntegral (fun x y ↦ x ^ 0 * y ^ 6)) = _
  simp only [perpIntegral_monomial]
  simp only [pow_zero, mul_one, integral_gaussDensity1D,
    integral_gaussDensity1D_mul_sq, integral_gaussDensity1D_mul_pow_four,
    integral_gaussDensity1D_mul_pow_six]
  ring

private lemma sqrt_six_mul_sqrt_ten : Real.sqrt 6 * Real.sqrt 10 = 2 * Real.sqrt 15 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
    show (6 : ℝ) * 10 = 2 ^ 2 * 15 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two]

private def vec3 (x y w : ℝ) : VelSpace :=
  toLp 2 ![x, y, w]

private lemma vec3_norm_sq (x y w : ℝ) : ‖vec3 x y w‖ ^ 2 = x ^ 2 + y ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private lemma vec3_apply_zero (x y w : ℝ) : (vec3 x y w) 0 = x := rfl

private lemma vec3_apply_one (x y w : ℝ) : (vec3 x y w) 1 = y := rfl

private lemma vec3_apply_two (x y w : ℝ) : (vec3 x y w) 2 = w := rfl

private lemma shakhovBasisFun_0_vec3 (x y w : ℝ) :
    shakhovBasisFun 0 (vec3 x y w) = 1 :=
  shakhovBasisFun_zero _

private lemma shakhovBasisFun_1_vec3 (x y w : ℝ) :
    shakhovBasisFun 1 (vec3 x y w) = x :=
  shakhovBasisFun_one _

private lemma shakhovBasisFun_2_vec3 (x y w : ℝ) :
    shakhovBasisFun 2 (vec3 x y w) = y :=
  shakhovBasisFun_two _

private lemma shakhovBasisFun_3_vec3 (x y w : ℝ) :
    shakhovBasisFun 3 (vec3 x y w) = w :=
  shakhovBasisFun_three _

private lemma shakhovBasisFun_4_vec3 (x y w : ℝ) :
    shakhovBasisFun 4 (vec3 x y w) = (x ^ 2 + y ^ 2 + w ^ 2 - 3) / Real.sqrt 6 := by
  rw [shakhovBasisFun_four, vec3_norm_sq]

private lemma shakhovBasisFun_5_vec3 (x y w : ℝ) :
    shakhovBasisFun 5 (vec3 x y w) = x * (x ^ 2 + y ^ 2 + w ^ 2 - 5) / Real.sqrt 10 := by
  rw [shakhovBasisFun_five, vec3_norm_sq]; rfl

private lemma shakhovBasisFun_6_vec3 (x y w : ℝ) :
    shakhovBasisFun 6 (vec3 x y w) = y * (x ^ 2 + y ^ 2 + w ^ 2 - 5) / Real.sqrt 10 := by
  rw [shakhovBasisFun_six, vec3_norm_sq]; rfl

private lemma shakhovBasisFun_7_vec3 (x y w : ℝ) :
    shakhovBasisFun 7 (vec3 x y w) = w * (x ^ 2 + y ^ 2 + w ^ 2 - 5) / Real.sqrt 10 := by
  rw [shakhovBasisFun_seven, vec3_norm_sq]; rfl

private lemma perpIntegral_shakhovBasisFun_mul (w : ℝ) (i j : Fin 8) :
    (perpIntegral (fun x y ↦ shakhovBasisFun i (vec3 x y w) *
        shakhovBasisFun j (vec3 x y w)) : ℂ) =
      matrixM (w : ℂ) i j := by
  have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hs10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hs610 : Real.sqrt 6 * Real.sqrt 10 = 2 * Real.sqrt 15 := sqrt_six_mul_sqrt_ten
  have hs106 : Real.sqrt 10 * Real.sqrt 6 = 2 * Real.sqrt 15 := by rw [mul_comm, hs610]
  have eval_even := fun c₀ c₁ c₂ : ℝ ↦ perpIntegral_quad c₀ c₁ c₂
  have eval_x := fun c₀ c₁ c₂ : ℝ ↦ perpIntegral_x_sq_quad c₀ c₁ c₂
  have eval_y := fun c₀ c₁ c₂ : ℝ ↦ perpIntegral_y_sq_quad c₀ c₁ c₂
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk] <;>
    try
      first
      | (rw [perpIntegral_odd_first]; swap
         · intro x y
           simp only [shakhovBasisFun_0_vec3, shakhovBasisFun_1_vec3, shakhovBasisFun_2_vec3,
             shakhovBasisFun_3_vec3, shakhovBasisFun_4_vec3, shakhovBasisFun_5_vec3,
             shakhovBasisFun_6_vec3, shakhovBasisFun_7_vec3, neg_sq]
           ring
         · simp [matrixM])
      | (rw [perpIntegral_odd_second]; swap
         · intro x y
           simp only [shakhovBasisFun_0_vec3, shakhovBasisFun_1_vec3, shakhovBasisFun_2_vec3,
             shakhovBasisFun_3_vec3, shakhovBasisFun_4_vec3, shakhovBasisFun_5_vec3,
             shakhovBasisFun_6_vec3, shakhovBasisFun_7_vec3, neg_sq]
           ring
         · simp [matrixM])
  -- (0, 0)
  · have heq : perpIntegral (fun x y ↦ shakhovBasisFun 0 (vec3 x y w) *
        shakhovBasisFun 0 (vec3 x y w)) = 1 := by
      refine (congr_arg perpIntegral ?_).trans ((eval_even 1 0 0).trans (by ring))
      ext x y; rw [shakhovBasisFun_0_vec3]; ring
    rw [heq]; simp [matrixM]
  -- (0, 3)
  · have heq : perpIntegral (fun x y ↦ shakhovBasisFun 0 (vec3 x y w) *
        shakhovBasisFun 3 (vec3 x y w)) = w := by
      refine (congr_arg perpIntegral ?_).trans ((eval_even w 0 0).trans (by ring))
      ext x y; rw [shakhovBasisFun_0_vec3, shakhovBasisFun_3_vec3]; ring
    rw [heq]; rfl
  -- (0, 4)
  · have h := eval_even ((w ^ 2 - 3) / Real.sqrt 6) ((Real.sqrt 6)⁻¹) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 0 (vec3 x y w) *
        shakhovBasisFun 4 (vec3 x y w)) = (w ^ 2 - 1) / Real.sqrt 6 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_0_vec3, shakhovBasisFun_4_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (0, 7)
  · have h := eval_even (w * (w ^ 2 - 5) / Real.sqrt 10) (w / Real.sqrt 10) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 0 (vec3 x y w) *
        shakhovBasisFun 7 (vec3 x y w)) = w * (w ^ 2 - 3) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_0_vec3, shakhovBasisFun_7_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (1, 1)
  · have heq : perpIntegral (fun x y ↦ shakhovBasisFun 1 (vec3 x y w) *
        shakhovBasisFun 1 (vec3 x y w)) = 1 := by
      refine (congr_arg perpIntegral ?_).trans ((eval_x 1 0 0).trans (by ring))
      ext x y; rw [shakhovBasisFun_1_vec3]; ring
    rw [heq]; simp [matrixM]
  -- (1, 5)
  · have h := eval_x ((w ^ 2 - 5) / Real.sqrt 10) ((Real.sqrt 10)⁻¹) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 1 (vec3 x y w) *
        shakhovBasisFun 5 (vec3 x y w)) = (w ^ 2 - 1) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_1_vec3, shakhovBasisFun_5_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (2, 2)
  · have heq : perpIntegral (fun x y ↦ shakhovBasisFun 2 (vec3 x y w) *
        shakhovBasisFun 2 (vec3 x y w)) = 1 := by
      refine (congr_arg perpIntegral ?_).trans ((eval_y 1 0 0).trans (by ring))
      ext x y; rw [shakhovBasisFun_2_vec3]; ring
    rw [heq]; simp [matrixM]
  -- (2, 6)
  · have h := eval_y ((w ^ 2 - 5) / Real.sqrt 10) ((Real.sqrt 10)⁻¹) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 2 (vec3 x y w) *
        shakhovBasisFun 6 (vec3 x y w)) = (w ^ 2 - 1) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_2_vec3, shakhovBasisFun_6_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (3, 0)
  · have heq : perpIntegral (fun x y ↦ shakhovBasisFun 3 (vec3 x y w) *
        shakhovBasisFun 0 (vec3 x y w)) = w := by
      refine (congr_arg perpIntegral ?_).trans ((eval_even w 0 0).trans (by ring))
      ext x y; rw [shakhovBasisFun_3_vec3, shakhovBasisFun_0_vec3]; ring
    rw [heq]; rfl
  -- (3, 3)
  · have heq : perpIntegral (fun x y ↦ shakhovBasisFun 3 (vec3 x y w) *
        shakhovBasisFun 3 (vec3 x y w)) = w ^ 2 := by
      refine (congr_arg perpIntegral ?_).trans ((eval_even (w ^ 2) 0 0).trans (by ring))
      ext x y; rw [shakhovBasisFun_3_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (3, 4)
  · have h := eval_even (w * (w ^ 2 - 3) / Real.sqrt 6) (w / Real.sqrt 6) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 3 (vec3 x y w) *
        shakhovBasisFun 4 (vec3 x y w)) = w * (w ^ 2 - 1) / Real.sqrt 6 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_3_vec3, shakhovBasisFun_4_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (3, 7)
  · have h := eval_even (w ^ 2 * (w ^ 2 - 5) / Real.sqrt 10) (w ^ 2 / Real.sqrt 10) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 3 (vec3 x y w) *
        shakhovBasisFun 7 (vec3 x y w)) = w ^ 2 * (w ^ 2 - 3) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_3_vec3, shakhovBasisFun_7_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (4, 0)
  · have h := eval_even ((w ^ 2 - 3) / Real.sqrt 6) ((Real.sqrt 6)⁻¹) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 4 (vec3 x y w) *
        shakhovBasisFun 0 (vec3 x y w)) = (w ^ 2 - 1) / Real.sqrt 6 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_4_vec3, shakhovBasisFun_0_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (4, 3)
  · have h := eval_even (w * (w ^ 2 - 3) / Real.sqrt 6) (w / Real.sqrt 6) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 4 (vec3 x y w) *
        shakhovBasisFun 3 (vec3 x y w)) = w * (w ^ 2 - 1) / Real.sqrt 6 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_4_vec3, shakhovBasisFun_3_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (4, 4)
  · have h := eval_even ((w ^ 2 - 3) ^ 2 / 6) (2 * (w ^ 2 - 3) / 6) (1 / 6)
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 4 (vec3 x y w) *
        shakhovBasisFun 4 (vec3 x y w)) = (w ^ 4 - 2 * w ^ 2 + 5) / 6 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by ring))
      ext x y; rw [shakhovBasisFun_4_vec3, div_mul_div_comm, hs6]; ring
    rw [heq]; push_cast; rfl
  -- (4, 7)
  · have h := eval_even (w * (w ^ 2 - 3) * (w ^ 2 - 5) / (2 * Real.sqrt 15))
      (w * (2 * w ^ 2 - 8) / (2 * Real.sqrt 15)) (w / (2 * Real.sqrt 15))
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 4 (vec3 x y w) *
        shakhovBasisFun 7 (vec3 x y w)) =
        w * (w ^ 4 - 4 * w ^ 2 + 7) / (2 * Real.sqrt 15) := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_4_vec3, shakhovBasisFun_7_vec3, div_mul_div_comm, hs610]
      field_simp; ring
    rw [heq]; push_cast; rfl
  -- (5, 1)
  · have h := eval_x ((w ^ 2 - 5) / Real.sqrt 10) ((Real.sqrt 10)⁻¹) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 5 (vec3 x y w) *
        shakhovBasisFun 1 (vec3 x y w)) = (w ^ 2 - 1) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_5_vec3, shakhovBasisFun_1_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (5, 5)
  · have h := eval_x ((w ^ 2 - 5) ^ 2 / 10) (2 * (w ^ 2 - 5) / 10) (1 / 10)
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 5 (vec3 x y w) *
        shakhovBasisFun 5 (vec3 x y w)) = (w ^ 4 - 2 * w ^ 2 + 9) / 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by ring))
      ext x y; rw [shakhovBasisFun_5_vec3, div_mul_div_comm, hs10]; ring
    rw [heq]; push_cast; rfl
  -- (6, 2)
  · have h := eval_y ((w ^ 2 - 5) / Real.sqrt 10) ((Real.sqrt 10)⁻¹) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 6 (vec3 x y w) *
        shakhovBasisFun 2 (vec3 x y w)) = (w ^ 2 - 1) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_6_vec3, shakhovBasisFun_2_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (6, 6)
  · have h := eval_y ((w ^ 2 - 5) ^ 2 / 10) (2 * (w ^ 2 - 5) / 10) (1 / 10)
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 6 (vec3 x y w) *
        shakhovBasisFun 6 (vec3 x y w)) = (w ^ 4 - 2 * w ^ 2 + 9) / 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by ring))
      ext x y; rw [shakhovBasisFun_6_vec3, div_mul_div_comm, hs10]; ring
    rw [heq]; push_cast; rfl
  -- (7, 0)
  · have h := eval_even (w * (w ^ 2 - 5) / Real.sqrt 10) (w / Real.sqrt 10) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 7 (vec3 x y w) *
        shakhovBasisFun 0 (vec3 x y w)) = w * (w ^ 2 - 3) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_7_vec3, shakhovBasisFun_0_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (7, 3)
  · have h := eval_even (w ^ 2 * (w ^ 2 - 5) / Real.sqrt 10) (w ^ 2 / Real.sqrt 10) 0
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 7 (vec3 x y w) *
        shakhovBasisFun 3 (vec3 x y w)) = w ^ 2 * (w ^ 2 - 3) / Real.sqrt 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_7_vec3, shakhovBasisFun_3_vec3]; ring
    rw [heq]; push_cast; rfl
  -- (7, 4)
  · have h := eval_even (w * (w ^ 2 - 3) * (w ^ 2 - 5) / (2 * Real.sqrt 15))
      (w * (2 * w ^ 2 - 8) / (2 * Real.sqrt 15)) (w / (2 * Real.sqrt 15))
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 7 (vec3 x y w) *
        shakhovBasisFun 4 (vec3 x y w)) =
        w * (w ^ 4 - 4 * w ^ 2 + 7) / (2 * Real.sqrt 15) := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by field_simp; ring))
      ext x y; rw [shakhovBasisFun_7_vec3, shakhovBasisFun_4_vec3, div_mul_div_comm, hs106]
      field_simp; ring
    rw [heq]; push_cast; rfl
  -- (7, 7)
  · have h := eval_even (w ^ 2 * (w ^ 2 - 5) ^ 2 / 10) (2 * w ^ 2 * (w ^ 2 - 5) / 10)
      (w ^ 2 / 10)
    have heq : perpIntegral (fun x y ↦ shakhovBasisFun 7 (vec3 x y w) *
        shakhovBasisFun 7 (vec3 x y w)) = w ^ 2 * (w ^ 4 - 6 * w ^ 2 + 13) / 10 := by
      refine (congr_arg perpIntegral ?_).trans (h.trans (by ring))
      ext x y; rw [shakhovBasisFun_7_vec3, div_mul_div_comm, hs10]; ring
    rw [heq]; push_cast; rfl

/-- Integrating out the two perpendicular velocity coordinates reduces `alignedGreenMatrix κ z`
to a one-dimensional Gaussian integral against `matrixM`. -/
theorem alignedGreenMatrix_apply_eq_integral_matrixM (κ : ℝ) {z : ℂ} (hz : z.re ≠ 0)
    (i j : Fin 8) :
    alignedGreenMatrix κ z i j =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ w : ℝ, matrixM (w : ℂ) i j * (Real.exp (-w ^ 2 / 2) : ℂ) /
          (Complex.I * (κ : ℂ) * (w : ℂ) - z) := by
  let g : VelSpace → ℂ := fun v ↦
    (gaussDensity3D v : ℂ) *
      ((shakhovBasisFun i v : ℂ) * (shakhovBasisFun j v : ℂ) /
        (Complex.I * (κ : ℂ) * (v 2 : ℂ) - z))
  have hg_int : Integrable g volume := by
    have h := (integrable_velMeasure_iff
      (fun v : VelSpace ↦ (shakhovBasisFun i v : ℂ) * (shakhovBasisFun j v : ℂ) /
        (Complex.I * (κ : ℂ) * (v 2 : ℂ) - z))).mp
      (integrable_alignedGreen_entry κ hz i j)
    exact h.congr (Filter.Eventually.of_forall fun v ↦ Complex.real_smul)
  have hpi_int : Integrable (fun x : Fin 3 → ℝ ↦ g (toLp 2 x)) volume :=
    (integrable_velSpace_iff_pi g).mp hg_int
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have hprod_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ g (toLp 2 (e.symm p)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hpi_int
  have hsymm_eq : ∀ (w : ℝ) (u : Fin 2 → ℝ), toLp 2 (e.symm (w, u)) = vec3 (u 0) (u 1) w := by
    intro w u
    ext k
    change Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) 2 w u k = vec3 (u 0) (u 1) w k
    fin_cases k
    · exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 w u 0
    · exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 w u 1
    · exact Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) 2 w u
  rw [alignedGreenMatrix_apply, integral_velMeasure_complex, integral_velSpace_eq_pi,
    ← hmp.symm.integral_comp' (fun x : Fin 3 → ℝ ↦ g (toLp 2 x)),
    show (volume : Measure (ℝ × (Fin 2 → ℝ))) =
      (volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)) from rfl,
    MeasureTheory.integral_prod _ hprod_int]
  have hinner : ∀ w : ℝ,
      (∫ u : Fin 2 → ℝ, g (toLp 2 (e.symm (w, u)))) =
        (1 / Real.sqrt (2 * Real.pi) : ℂ) *
          (matrixM (w : ℂ) i j * (Real.exp (-w ^ 2 / 2) : ℂ) /
            (Complex.I * (κ : ℂ) * (w : ℂ) - z)) := fun w ↦ by
    have hrew : (fun u : Fin 2 → ℝ ↦ g (toLp 2 (e.symm (w, u)))) =
        fun u : Fin 2 → ℝ ↦
          ((gaussDensity1D (u 0) * gaussDensity1D (u 1) *
              (shakhovBasisFun i (vec3 (u 0) (u 1) w) *
                shakhovBasisFun j (vec3 (u 0) (u 1) w)) : ℝ) : ℂ) *
            ((gaussDensity1D w : ℂ) / (Complex.I * (κ : ℂ) * (w : ℂ) - z)) := by
      ext u
      dsimp only [g]
      have he2 : e.symm (w, u) 2 = w :=
        Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) 2 w u
      rw [hsymm_eq, he2, gaussDensity3D_eq_prod, Fin.prod_univ_three,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      push_cast
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall (congr_fun hrew)),
      MeasureTheory.integral_mul_const, integral_complex_ofReal]
    change (perpIntegral (fun x y ↦ shakhovBasisFun i (vec3 x y w) *
        shakhovBasisFun j (vec3 x y w)) : ℂ) *
      ((gaussDensity1D w : ℂ) / (Complex.I * (κ : ℂ) * (w : ℂ) - z)) = _
    rw [perpIntegral_shakhovBasisFun_mul w i j, gaussDensity1D_eq_one_div_sqrt_mul_exp]
    push_cast
    ring
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]

end Papers.arxiv_2305_06612

end
