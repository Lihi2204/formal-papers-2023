module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.TrustRegionAlgorithm

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Universal Refutation of Single-Azimuth Pinned Coercivity

Formalizes the universal refutation showing that single-azimuth pinning
`\eqref{eq:newtonstephat}` in Algorithm 1 (`\label{alg:TR}`) fails to eliminate the residual 2D
$\mathrm{SO}(3)/\mathrm{SO}(2)$ rotational gauge symmetry at *every* non-degenerate stationary
point of the unregularized discrete conformal energy $E_C$, together with a standing-hypothesis
non-vacuity witness on `regularSphericalTetrahedron`, proven under standard Lean axioms.

## Main declarations

* `exists_ker_pinnedHessian_of_sphericalGrad_eq_zero_of_sin_ne_zero`: at any non-degenerate
  stationary point with unpinned polar angles away from the poles ($\sin\phi_j \ne 0$ for
  $j \ne i_0$), meridian $\mathrm{SO}(3)$ rotation generates a nonzero kernel vector of
  `pinnedHessian`.
* `not_coercive_pinnedHessianLP_of_sphericalGrad_eq_zero`: at *every* non-degenerate stationary
  point of `sphericalConformalEnergy`, `pinnedHessianLP` fails to be uniformly positive definite
  (coercive), either by pole degeneracy or by meridian $\mathrm{SO}(3)$ invariance.
* `exists_stationary_nonDegenerate_pinned`: standing-hypothesis non-vacuity witness on
  `tetrahedronSurface` with `regularSphericalTetrahedron`, `i₀ = 0`, and `θ₀ = Real.pi / 4`.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 4 (`\label{sec:algorithm}`):
* Eq. (4.2) (`\label{eq:newtonstephat}`), lines 896–916, and Algorithm 1 (`\label{alg:TR}`),
  lines 60, 921–963: universal refutation in `README.md` (`## Refuted Key Results` and
  `## Formalization Notes` §4).
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal Filter Matrix Set
open scoped InnerProductSpace RealInnerProductSpace Topology

section PinnedRefutation

private lemma sph_ortho_decomp (θ φ : ℝ) (hsin : Real.sin φ ≠ 0)
    (w : EuclideanSpace ℝ (Fin 3))
    (h1 : ⟪sphTangentThetaPoint θ φ, w⟫_ℝ = 0)
    (h2 : ⟪sphTangentPhiPoint θ φ, w⟫_ℝ = 0) :
    w = ⟪w, sphCoordPoint θ φ⟫_ℝ • sphCoordPoint θ φ := by
  have h1' : -Real.sin θ * Real.sin φ * w 0 + Real.cos θ * Real.sin φ * w 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [sphTangentThetaPoint_zero, sphTangentThetaPoint_one, sphTangentThetaPoint_two,
      RCLike.inner_apply, conj_trivial] at h1
    linarith
  have h2' : Real.cos θ * Real.cos φ * w 0 + Real.sin θ * Real.cos φ * w 1 -
      Real.sin φ * w 2 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h2
    simp only [sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two,
      RCLike.inner_apply, conj_trivial] at h2
    linarith
  have hip : ⟪w, sphCoordPoint θ φ⟫_ℝ =
      w 0 * (Real.cos θ * Real.sin φ) + w 1 * (Real.sin θ * Real.sin φ) +
        w 2 * Real.cos φ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two, RCLike.inner_apply,
      conj_trivial]
    ring
  have hsin2 : Real.sin φ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hcφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hcθ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  ext c
  apply mul_left_cancel₀ hsin2
  fin_cases c <;> simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul]
  · rw [sphCoordPoint_zero, hip]
    have hid : Real.sin φ ^ 2 * w 0 =
        Real.sin φ ^ 2 *
          ((w 0 * (Real.cos θ * Real.sin φ) + w 1 * (Real.sin θ * Real.sin φ) +
            w 2 * Real.cos φ) * (Real.cos θ * Real.sin φ)) +
          (-Real.sin θ * Real.sin φ * w 0 + Real.cos θ * Real.sin φ * w 1) *
            (-(Real.sin θ * Real.sin φ)) +
          Real.sin φ ^ 2 *
            (Real.cos θ * Real.cos φ * w 0 + Real.sin θ * Real.cos φ * w 1 -
              Real.sin φ * w 2) * (Real.cos θ * Real.cos φ) := by
      ring_nf; rw [hcφ]; ring_nf; rw [hcθ]; ring
    rw [h1', h2'] at hid
    simpa only [zero_mul, add_zero, mul_zero] using hid
  · rw [sphCoordPoint_one, hip]
    have hid : Real.sin φ ^ 2 * w 1 =
        Real.sin φ ^ 2 *
          ((w 0 * (Real.cos θ * Real.sin φ) + w 1 * (Real.sin θ * Real.sin φ) +
            w 2 * Real.cos φ) * (Real.sin θ * Real.sin φ)) +
          (-Real.sin θ * Real.sin φ * w 0 + Real.cos θ * Real.sin φ * w 1) *
            (Real.cos θ * Real.sin φ) +
          Real.sin φ ^ 2 *
            (Real.cos θ * Real.cos φ * w 0 + Real.sin θ * Real.cos φ * w 1 -
              Real.sin φ * w 2) * (Real.sin θ * Real.cos φ) := by
      ring_nf; rw [hcφ]; ring_nf; rw [hcθ]; ring
    rw [h1', h2'] at hid
    simpa only [zero_mul, add_zero, mul_zero] using hid
  · rw [sphCoordPoint_two, hip]
    have hid : Real.sin φ ^ 2 * w 2 =
        Real.sin φ ^ 2 *
          ((w 0 * (Real.cos θ * Real.sin φ) + w 1 * (Real.sin θ * Real.sin φ) +
            w 2 * Real.cos φ) * Real.cos φ) +
          Real.sin φ ^ 2 *
            (Real.cos θ * Real.cos φ * w 0 + Real.sin θ * Real.cos φ * w 1 -
              Real.sin φ * w 2) * (-Real.sin φ) := by
      ring_nf; rw [hcφ]; ring
    rw [h2'] at hid
    simpa only [mul_zero, zero_mul, add_zero] using hid

private noncomputable def rotYSO3 (t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![Real.cos t, 0, Real.sin t], ![0, 1, 0], ![-Real.sin t, 0, Real.cos t]], by
    refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
      · nlinarith [Real.cos_sq_add_sin_sq t]
      · ring
      · ring
      · nlinarith [Real.cos_sq_add_sin_sq t]
    · simp [Matrix.det_fin_three]; nlinarith [Real.cos_sq_add_sin_sq t]⟩

private noncomputable def rotMeridianSO3 (θ₀ t : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZSO3 θ₀ * rotYSO3 t * rotZSO3 (-θ₀)

private lemma rotMeridianSO3_zero (θ₀ : ℝ) : (rotMeridianSO3 θ₀ 0).1 = 1 := by
  have hY : (rotYSO3 0).1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotYSO3]
  have hZ : (rotZSO3 θ₀).1 * (rotZSO3 (-θ₀)).1 = 1 := by
    have hmul : ∀ a b : ℝ,
        ((rotZSO3 θ₀).1 * (rotZSO3 (-θ₀)).1) *ᵥ (sphCoordPoint a b).ofLp =
          (sphCoordPoint a b).ofLp := fun a b ↦ by
      rw [← Matrix.mulVec_mulVec]
      exact congrArg WithLp.ofLp <| by
        change Matrix.toEuclideanLin (rotZSO3 θ₀).1
          (Matrix.toEuclideanLin (rotZSO3 (-θ₀)).1 (sphCoordPoint a b)) = _
        rw [rotZSO3_apply_sphCoordPoint, rotZSO3_apply_sphCoordPoint, neg_add_cancel_right]
    have he0 : (sphCoordPoint 0 (Real.pi / 2)).ofLp = Pi.single (0 : Fin 3) (1 : ℝ) := by
      ext k; fin_cases k <;> simp
    have he1 : (sphCoordPoint (Real.pi / 2) (Real.pi / 2)).ofLp =
        Pi.single (1 : Fin 3) (1 : ℝ) := by
      ext k; fin_cases k <;> simp
    have he2 : (sphCoordPoint 0 0).ofLp = Pi.single (2 : Fin 3) (1 : ℝ) := by
      ext k; fin_cases k <;> simp
    have hcol : ∀ j : Fin 3,
        ((rotZSO3 θ₀).1 * (rotZSO3 (-θ₀)).1) *ᵥ Pi.single j (1 : ℝ) = Pi.single j 1 := by
      intro j
      fin_cases j
      · simpa [← he0] using hmul 0 (Real.pi / 2)
      · simpa [← he1] using hmul (Real.pi / 2) (Real.pi / 2)
      · simpa [← he2] using hmul 0 0
    ext i j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (hcol j) i
  rwa [rotMeridianSO3, Submonoid.coe_mul, Submonoid.coe_mul, hY, Matrix.mul_one]

private lemma rotMeridianSO3_apply_sphCoordPoint (θ₀ φ₀ t : ℝ) :
    Matrix.toEuclideanLin (rotMeridianSO3 θ₀ t).1 (sphCoordPoint θ₀ φ₀) =
      sphCoordPoint θ₀ (φ₀ + t) := by
  have h1 : Matrix.toEuclideanLin (rotZSO3 (-θ₀)).1 (sphCoordPoint θ₀ φ₀) =
      sphCoordPoint 0 φ₀ := by
    rw [rotZSO3_apply_sphCoordPoint, add_neg_cancel]
  have h2 : Matrix.toEuclideanLin (rotYSO3 t).1 (sphCoordPoint 0 φ₀) =
      sphCoordPoint 0 (φ₀ + t) := by
    ext k; fin_cases k
    · simp [rotYSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, Real.sin_add]; ring
    · simp [rotYSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    · simp [rotYSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, Real.cos_add]; ring
  have h3 : Matrix.toEuclideanLin (rotZSO3 θ₀).1 (sphCoordPoint 0 (φ₀ + t)) =
      sphCoordPoint θ₀ (φ₀ + t) := by
    rw [rotZSO3_apply_sphCoordPoint, zero_add]
  apply WithLp.ofLp_injective 2
  change ((rotZSO3 θ₀).1 * (rotYSO3 t).1 * (rotZSO3 (-θ₀)).1) *ᵥ
      (sphCoordPoint θ₀ φ₀).ofLp =
    (sphCoordPoint θ₀ (φ₀ + t)).ofLp
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact congrArg WithLp.ofLp <| by
    change Matrix.toEuclideanLin (rotZSO3 θ₀).1
      (Matrix.toEuclideanLin (rotYSO3 t).1
        (Matrix.toEuclideanLin (rotZSO3 (-θ₀)).1 (sphCoordPoint θ₀ φ₀))) = _
    rw [h1, h2, h3]

private lemma sphTangentPhiPoint_eq_sphCoordPoint (θ φ : ℝ) :
    sphTangentPhiPoint θ φ = sphCoordPoint θ (φ + Real.pi / 2) := by
  ext c; fin_cases c <;> simp [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

private lemma rotMeridianSO3_apply_sphTangentPhiPoint (θ₀ φ₀ t : ℝ) :
    Matrix.toEuclideanLin (rotMeridianSO3 θ₀ t).1 (sphTangentPhiPoint θ₀ φ₀) =
      sphTangentPhiPoint θ₀ (φ₀ + t) := by
  rw [sphTangentPhiPoint_eq_sphCoordPoint, sphTangentPhiPoint_eq_sphCoordPoint, add_right_comm]
  exact rotMeridianSO3_apply_sphCoordPoint θ₀ (φ₀ + Real.pi / 2) t

private lemma differentiable_rotMeridianSO3_entry (θ₀ : ℝ) (i j : Fin 3) :
    Differentiable ℝ (fun t ↦ (rotMeridianSO3 θ₀ t).1 i j) := by
  have hY : ∀ a b : Fin 3, Differentiable ℝ (fun t ↦ (rotYSO3 t).1 a b) := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [rotYSO3]
  have hmul : ∀ t : ℝ, (rotMeridianSO3 θ₀ t).1 i j =
      ∑ k : Fin 3, ∑ m : Fin 3,
        (rotZSO3 θ₀).1 i m * (rotYSO3 t).1 m k * (rotZSO3 (-θ₀)).1 k j := fun t ↦ by
    simp only [rotMeridianSO3, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hmul]
  refine Differentiable.fun_sum fun k _ ↦ Differentiable.fun_sum fun m _ ↦ ?_
  exact ((hY m k).const_mul _).mul_const _

private lemma exists_smooth_sphCoord_rotMeridian (θ₀ a b : ℝ) (hsin : Real.sin b ≠ 0) :
    ∃ θ_fn φ_fn : ℝ → ℝ,
      θ_fn 0 = a ∧ φ_fn 0 = b ∧
      DifferentiableAt ℝ θ_fn 0 ∧ DifferentiableAt ℝ φ_fn 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        sphCoordPoint (θ_fn t) (φ_fn t) =
          Matrix.toEuclideanLin (rotMeridianSO3 θ₀ t).1 (sphCoordPoint a b) := by
  let p : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ Matrix.toEuclideanLin (rotMeridianSO3 θ₀ t).1 (sphCoordPoint a b)
  let x : ℝ → ℝ := fun t ↦ p t 0
  let y : ℝ → ℝ := fun t ↦ p t 1
  let z : ℝ → ℝ := fun t ↦ p t 2
  have hp_diff : ∀ c : Fin 3, Differentiable ℝ (fun t ↦ p t c) := fun c ↦ by
    have heq : (fun t ↦ p t c) = fun t ↦
        ∑ k : Fin 3, (rotMeridianSO3 θ₀ t).1 c k * sphCoordPoint a b k := funext fun t ↦ by
      simp [p, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact Differentiable.fun_sum fun k _ ↦
      (differentiable_rotMeridianSO3_entry θ₀ c k).mul_const _
  have hp0 : p 0 = sphCoordPoint a b := by
    simp [p, rotMeridianSO3_zero, Matrix.toLpLin_apply]
  have hx0 : x 0 = Real.cos a * Real.sin b := by simp [x, hp0]
  have hy0 : y 0 = Real.sin a * Real.sin b := by simp [y, hp0]
  have hz0 : z 0 = Real.cos b := by simp [z, hp0]
  have hnorm_p : ∀ t : ℝ, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1 := fun t ↦ by
    have hnorm := orthogonalLinearIsometry_norm (rotMeridianSO3 θ₀ t).1
      (rotMeridianSO3 θ₀ t).2.1 (sphCoordPoint a b)
    rw [norm_sphCoordPoint] at hnorm
    have hsq : ‖p t‖ ^ 2 = 1 := by dsimp [p]; rw [hnorm, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  let σ : ℝ := if 0 < Real.sin b then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : σ * |Real.sin b| = Real.sin b := by
    dsimp [σ]; split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hneg : Real.sin b < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsin
      rw [abs_of_neg hneg]; ring
  let s : ℝ → ℝ := fun t ↦ σ * √(x t ^ 2 + y t ^ 2)
  have hxy0_pos : 0 < x 0 ^ 2 + y 0 ^ 2 := by
    rw [hx0, hy0]
    have hsq : (Real.cos a * Real.sin b) ^ 2 + (Real.sin a * Real.sin b) ^ 2 =
        Real.sin b ^ 2 := by
      calc (Real.cos a * Real.sin b) ^ 2 + (Real.sin a * Real.sin b) ^ 2
          = (Real.sin a ^ 2 + Real.cos a ^ 2) * Real.sin b ^ 2 := by ring
        _ = Real.sin b ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    rw [hsq]; exact sq_pos_of_ne_zero hsin
  have hs0 : s 0 = Real.sin b := by
    dsimp [s]
    rw [hx0, hy0]
    have hsq : (Real.cos a * Real.sin b) ^ 2 + (Real.sin a * Real.sin b) ^ 2 =
        Real.sin b ^ 2 := by
      calc (Real.cos a * Real.sin b) ^ 2 + (Real.sin a * Real.sin b) ^ 2
          = (Real.sin a ^ 2 + Real.cos a ^ 2) * Real.sin b ^ 2 := by ring
        _ = Real.sin b ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    rw [hsq, Real.sqrt_sq_eq_abs, hσ_abs]
  have hs_diff : DifferentiableAt ℝ s 0 :=
    (((hp_diff 0).differentiableAt.pow 2).add
      ((hp_diff 1).differentiableAt.pow 2)).sqrt hxy0_pos.ne' |>.const_mul σ
  let b_fn : ℝ → ℝ := fun t ↦ Real.cos b * s t - Real.sin b * z t
  let aφ_fn : ℝ → ℝ := fun t ↦ Real.sin b * s t + Real.cos b * z t
  let d_fn : ℝ → ℝ := fun t ↦ (Real.cos a * y t - Real.sin a * x t) / s t
  let aθ_fn : ℝ → ℝ := fun t ↦ (Real.cos a * x t + Real.sin a * y t) / s t
  let θ_fn : ℝ → ℝ := fun t ↦ a + Real.arcsin (d_fn t)
  let φ_fn : ℝ → ℝ := fun t ↦ b + Real.arcsin (b_fn t)
  have hb0 : b_fn 0 = 0 := by dsimp [b_fn]; rw [hs0, hz0]; ring
  have haφ0 : aφ_fn 0 = 1 := by
    dsimp [aφ_fn]; rw [hs0, hz0]; nlinarith [Real.sin_sq_add_cos_sq b]
  have hd0 : d_fn 0 = 0 := by
    dsimp [d_fn]; rw [hx0, hy0, hs0]; field_simp [hsin]; ring
  have haθ0 : aθ_fn 0 = 1 := by
    dsimp [aθ_fn]; rw [hx0, hy0, hs0]
    calc (Real.cos a * (Real.cos a * Real.sin b) + Real.sin a * (Real.sin a * Real.sin b)) /
          Real.sin b
        = ((Real.sin a ^ 2 + Real.cos a ^ 2) * Real.sin b) / Real.sin b := by ring
      _ = Real.sin b / Real.sin b := by rw [Real.sin_sq_add_cos_sq, one_mul]
      _ = 1 := div_self hsin
  have harcsin_diff : DifferentiableAt ℝ Real.arcsin 0 :=
    (Real.hasDerivAt_arcsin (by norm_num) (by norm_num)).differentiableAt
  have hb_diff : DifferentiableAt ℝ b_fn 0 :=
    (hs_diff.const_mul _).sub ((hp_diff 2).differentiableAt.const_mul _)
  have hd_diff : DifferentiableAt ℝ d_fn 0 :=
    (((hp_diff 1).differentiableAt.const_mul _).sub
      ((hp_diff 0).differentiableAt.const_mul _)).div hs_diff (hs0 ▸ hsin)
  have harcsin_hd0 : DifferentiableAt ℝ Real.arcsin (d_fn 0) := by rwa [hd0]
  have harcsin_hb0 : DifferentiableAt ℝ Real.arcsin (b_fn 0) := by rwa [hb0]
  have hθ_diff : DifferentiableAt ℝ θ_fn 0 :=
    (harcsin_hd0.comp 0 hd_diff).const_add a
  have hφ_diff : DifferentiableAt ℝ φ_fn 0 :=
    (harcsin_hb0.comp 0 hb_diff).const_add b
  have hs_cont : ContinuousAt s 0 := hs_diff.continuousAt
  have haφ_cont : ContinuousAt aφ_fn 0 :=
    (hs_cont.const_mul _).add ((DifferentiableAt.continuousAt (hp_diff 2 0)).const_mul _)
  have haθ_cont : ContinuousAt aθ_fn 0 :=
    (((DifferentiableAt.continuousAt (hp_diff 0 0)).const_mul _).add
      ((DifferentiableAt.continuousAt (hp_diff 1 0)).const_mul _)).div hs_cont (hs0 ▸ hsin)
  have hev_s : ∀ᶠ t in 𝓝 (0 : ℝ), s t ≠ 0 :=
    hs_cont.eventually_ne (hs0 ▸ hsin)
  have hev_aφ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < aφ_fn t :=
    haφ_cont.eventually (Ioi_mem_nhds (haφ0 ▸ zero_lt_one))
  have hev_aθ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < aθ_fn t :=
    haθ_cont.eventually (Ioi_mem_nhds (haθ0 ▸ zero_lt_one))
  refine ⟨θ_fn, φ_fn, by simp [θ_fn, hd0, Real.arcsin_zero],
    by simp [φ_fn, hb0, Real.arcsin_zero], hθ_diff, hφ_diff, ?_⟩
  filter_upwards [hev_s, hev_aφ, hev_aθ] with t hst haφt haθt
  have hs_sq : s t ^ 2 = x t ^ 2 + y t ^ 2 := by
    dsimp [s]
    rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt (by positivity)]
  have hsz : s t ^ 2 + z t ^ 2 = 1 := by linarith [hs_sq, hnorm_p t]
  have hφ_id : aφ_fn t ^ 2 + b_fn t ^ 2 = 1 := by
    have hcalc : aφ_fn t ^ 2 + b_fn t ^ 2 =
        (Real.sin b ^ 2 + Real.cos b ^ 2) * (s t ^ 2 + z t ^ 2) := by
      dsimp [aφ_fn, b_fn]; ring
    rw [hcalc, Real.sin_sq_add_cos_sq, hsz, mul_one]
  have hb_bd : b_fn t ∈ Set.Icc (-1 : ℝ) 1 := by
    have hsq : b_fn t ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (aφ_fn t)]
    exact abs_le_of_sq_le_sq' hsq (by norm_num)
  have hcos_arc_b : Real.cos (Real.arcsin (b_fn t)) = aφ_fn t := by
    rw [Real.cos_arcsin, show 1 - b_fn t ^ 2 = aφ_fn t ^ 2 by linarith]
    exact Real.sqrt_sq haφt.le
  have hsin_arc_b : Real.sin (Real.arcsin (b_fn t)) = b_fn t :=
    Real.sin_arcsin hb_bd.1 hb_bd.2
  have hsinφ : Real.sin (φ_fn t) = s t := by
    dsimp [φ_fn]
    rw [Real.sin_add, hcos_arc_b, hsin_arc_b]
    calc Real.sin b * aφ_fn t + Real.cos b * b_fn t
        = (Real.sin b ^ 2 + Real.cos b ^ 2) * s t := by dsimp [aφ_fn, b_fn]; ring
      _ = s t := by rw [Real.sin_sq_add_cos_sq, one_mul]
  have hcosφ : Real.cos (φ_fn t) = z t := by
    dsimp [φ_fn]
    rw [Real.cos_add, hcos_arc_b, hsin_arc_b]
    calc Real.cos b * aφ_fn t - Real.sin b * b_fn t
        = (Real.sin b ^ 2 + Real.cos b ^ 2) * z t := by dsimp [aφ_fn, b_fn]; ring
      _ = z t := by rw [Real.sin_sq_add_cos_sq, one_mul]
  have hθ_id : aθ_fn t ^ 2 + d_fn t ^ 2 = 1 := by
    have hnum : (Real.cos a * x t + Real.sin a * y t) ^ 2 +
        (Real.cos a * y t - Real.sin a * x t) ^ 2 = s t ^ 2 := by
      calc (Real.cos a * x t + Real.sin a * y t) ^ 2 +
            (Real.cos a * y t - Real.sin a * x t) ^ 2
          = (Real.sin a ^ 2 + Real.cos a ^ 2) * (x t ^ 2 + y t ^ 2) := by ring
        _ = x t ^ 2 + y t ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
        _ = s t ^ 2 := hs_sq.symm
    calc aθ_fn t ^ 2 + d_fn t ^ 2
        = ((Real.cos a * x t + Real.sin a * y t) ^ 2 +
            (Real.cos a * y t - Real.sin a * x t) ^ 2) / s t ^ 2 := by
          dsimp [aθ_fn, d_fn]; ring
      _ = s t ^ 2 / s t ^ 2 := by rw [hnum]
      _ = 1 := div_self (pow_ne_zero 2 hst)
  have hd_bd : d_fn t ∈ Set.Icc (-1 : ℝ) 1 := by
    have hsq : d_fn t ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (aθ_fn t)]
    exact abs_le_of_sq_le_sq' hsq (by norm_num)
  have hcos_arc_d : Real.cos (Real.arcsin (d_fn t)) = aθ_fn t := by
    rw [Real.cos_arcsin, show 1 - d_fn t ^ 2 = aθ_fn t ^ 2 by linarith]
    exact Real.sqrt_sq haθt.le
  have hsin_arc_d : Real.sin (Real.arcsin (d_fn t)) = d_fn t :=
    Real.sin_arcsin hd_bd.1 hd_bd.2
  have hcosθ : Real.cos (θ_fn t) = x t / s t := by
    dsimp [θ_fn]
    rw [Real.cos_add, hcos_arc_d, hsin_arc_d]
    calc Real.cos a * aθ_fn t - Real.sin a * d_fn t
        = ((Real.sin a ^ 2 + Real.cos a ^ 2) * x t) / s t := by
          dsimp [aθ_fn, d_fn]; ring
      _ = x t / s t := by rw [Real.sin_sq_add_cos_sq, one_mul]
  have hsinθ : Real.sin (θ_fn t) = y t / s t := by
    dsimp [θ_fn]
    rw [Real.sin_add, hcos_arc_d, hsin_arc_d]
    calc Real.sin a * aθ_fn t + Real.cos a * d_fn t
        = ((Real.sin a ^ 2 + Real.cos a ^ 2) * y t) / s t := by
          dsimp [aθ_fn, d_fn]; ring
      _ = y t / s t := by rw [Real.sin_sq_add_cos_sq, one_mul]
  ext c; fin_cases c <;> dsimp only [Fin.reduceFinMk]
  · rw [sphCoordPoint_zero, hcosθ, hsinφ, div_mul_cancel₀ _ hst]
  · rw [sphCoordPoint_one, hsinθ, hsinφ, div_mul_cancel₀ _ hst]
  · rw [sphCoordPoint_two, hcosφ]

private lemma sphericalGrad_eq_inner_wVec {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (k : V) :
    let w : EuclideanSpace ℝ (Fin 3) :=
      ∑ m : V, diffLaplacian T v (sphCoordMap θ φ) k m • sphCoordMap θ φ m
    sphericalGradTheta T v θ φ k = ⟪sphTangentThetaPoint (θ k) (φ k), w⟫_ℝ ∧
      sphericalGradPhi T v θ φ k = ⟪sphTangentPhiPoint (θ k) (φ k), w⟫_ℝ := by
  intro w
  have hw0 : w 0 = sphP T v θ φ k := by
    simp [w, sphP_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul]
  have hw1 : w 1 = sphQ T v θ φ k := by
    simp [w, sphQ_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul]
  have hw2 : w 2 = sphR T v θ φ k := by
    simp [w, sphR_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul]
  constructor
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sphTangentThetaPoint_zero, sphTangentThetaPoint_one, sphTangentThetaPoint_two,
      RCLike.inner_apply, conj_trivial, hw0, hw1, sphericalGradTheta_apply, sphX_apply,
      sphY_apply]
    ring
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two,
      RCLike.inner_apply, conj_trivial, hw0, hw1, hw2, sphericalGradPhi_apply,
      sphU_apply, sphV_apply, sphW_apply]
    ring

private lemma sphericalHessian_diag_theta_eq_zero_of_sin_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (θ φ : V → ℝ) {j : V} (hsin : Real.sin (φ j) = 0) :
    sphericalHessian T v θ φ (0, j) (0, j) = 0 := by
  have hcol : ∀ q : Fin 3 × V, sphericalJacobian θ φ q (0, j) = 0 := fun ⟨c, k⟩ ↦ by
    simp only [sphericalJacobian_apply, ↓reduceIte]
    split_ifs with hkj
    · subst hkj; fin_cases c <;>
        simp [sphTangentThetaPoint_zero, sphTangentThetaPoint_one, sphTangentThetaPoint_two, hsin]
    · rfl
  have hH1 : sphericalHessianH1 T v θ φ (0, j) (0, j) = 0 := by
    rw [sphericalHessianH1_def, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hcol, mul_zero, Finset.sum_const_zero]
  have hH2 : sphericalHessianH2 T θ φ (0, j) (0, j) = 0 := by
    rw [sphericalHessianH2_def, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hcol, mul_zero, Finset.sum_const_zero]
  have hK : sphericalHessianK T v θ φ (0, j) (0, j) = 0 := by
    simp [sphericalHessianK_apply, sphX_apply, sphY_apply, hsin]
  rw [sphericalHessian_apply, hH1, hH2, hK, sub_zero, sub_zero]

/-- At any non-degenerate stationary point `(θ, φ)` of `sphericalConformalEnergy` satisfying
`∀ j ≠ i₀, Real.sin (φ j) ≠ 0`, `SO(3)` rotation along the fixed meridian $\theta_{i_0}$
generates a nonzero kernel vector of `pinnedHessian`, so `\eqref{eq:newtonstephat}` remains
singular at every interior stationary point (not merely when $D(f) = 0$). -/
theorem exists_ker_pinnedHessian_of_sphericalGrad_eq_zero_of_sin_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V)
    {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ))
    (hStat : sphericalGrad T v θ φ = 0)
    (hsin : ∀ j : V, j ≠ i₀ → Real.sin (φ j) ≠ 0) :
    ∃ wHat : PinnedSphCoord V i₀ → ℝ,
      wHat ≠ 0 ∧
      pinnedHessian T v θ φ i₀ *ᵥ wHat = 0 ∧
      ¬ IsUnit (pinnedHessian T v θ φ i₀) := by
  let θ₀ : ℝ := θ i₀
  have hex : ∀ j : V, ∃ θ_fn φ_fn : ℝ → ℝ,
      θ_fn 0 = θ j ∧ φ_fn 0 = φ j ∧
      DifferentiableAt ℝ θ_fn 0 ∧ DifferentiableAt ℝ φ_fn 0 ∧
      (j = i₀ → (∀ t : ℝ, θ_fn t = θ₀) ∧ (∀ t : ℝ, φ_fn t = φ i₀ + t)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        sphCoordPoint (θ_fn t) (φ_fn t) =
          Matrix.toEuclideanLin (rotMeridianSO3 θ₀ t).1 (sphCoordPoint (θ j) (φ j)) := by
    intro j
    by_cases hji : j = i₀
    · subst hji
      refine ⟨fun _ ↦ θ₀, fun t ↦ φ j + t, rfl, add_zero _, differentiableAt_const θ₀,
        (differentiableAt_id.const_add _), fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Filter.Eventually.of_forall fun t ↦ ?_⟩
      exact (rotMeridianSO3_apply_sphCoordPoint θ₀ (φ j) t).symm
    · obtain ⟨θ_fn, φ_fn, hθ0, hφ0, hθd, hφd, hev⟩ :=
        exists_smooth_sphCoord_rotMeridian θ₀ (θ j) (φ j) (hsin j hji)
      exact ⟨θ_fn, φ_fn, hθ0, hφ0, hθd, hφd, fun h ↦ absurd h hji, hev⟩
  choose θ_fn φ_fn hθ0 hφ0 hθd hφd hi₀ hev using hex
  let u : ℝ → EuclideanSpace ℝ (PinnedSphCoord V i₀) := fun t ↦
    WithLp.toLp 2 fun p : PinnedSphCoord V i₀ ↦
      if p.1.1 = 0 then θ_fn p.1.2 t else φ_fn p.1.2 t
  have hu0 : pinnedAnglesPack i₀ θ₀ (u 0).ofLp = sphAnglesPack θ φ := by
    ext ⟨a, j⟩
    by_cases hp : (a, j) = (0, i₀)
    · rw [hp, pinnedAnglesPack_apply_eq]; simp [θ₀]
    · rw [pinnedAnglesPack_apply_ne _ _ _ hp]
      fin_cases a <;> simp [u, hθ0, hφ0]
  have hu_diff : DifferentiableAt ℝ u 0 := by
    have hpi : DifferentiableAt ℝ
        (fun t (p : PinnedSphCoord V i₀) ↦ if p.1.1 = 0 then θ_fn p.1.2 t else φ_fn p.1.2 t)
        0 := by
      refine differentiableAt_pi.mpr fun p ↦ ?_
      by_cases ha : p.1.1 = 0
      · simpa [ha] using hθd p.1.2
      · simpa [ha] using hφd p.1.2
    exact (EuclideanSpace.equiv (PinnedSphCoord V i₀) ℝ).symm.toContinuousLinearMap
      |>.differentiableAt.comp 0 hpi
  let p₁ : PinnedSphCoord V i₀ := ⟨(1, i₀), by simp⟩
  have hderiv_p₁ : deriv u 0 p₁ = 1 := by
    have hcomp : HasDerivAt (fun t ↦ (EuclideanSpace.proj p₁) (u t))
        ((EuclideanSpace.proj p₁) (deriv u 0)) 0 := by
      change HasDerivAt (⇑(EuclideanSpace.proj p₁) ∘ u) _ 0
      exact (EuclideanSpace.proj p₁).hasFDerivAt.comp_hasDerivAt 0 hu_diff.hasDerivAt
    have heq : (fun t ↦ (EuclideanSpace.proj p₁) (u t)) = fun t ↦ φ i₀ + t :=
      funext fun t ↦ by simp [u, p₁, (hi₀ i₀ rfl).2 t]
    rw [heq] at hcomp
    have hlin : HasDerivAt (fun t : ℝ ↦ φ i₀ + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (φ i₀)
    exact (hcomp.unique hlin).symm ▸ rfl
  have hw_t_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ (u t).ofLp))
          (sphPhiOf (pinnedAnglesPack i₀ θ₀ (u t).ofLp)) =
        rotateMap (rotMeridianSO3 θ₀ t).1 (sphCoordMap θ φ) := by
    filter_upwards [Filter.eventually_all.mpr hev] with t ht
    funext j
    have hθj : sphThetaOf (pinnedAnglesPack i₀ θ₀ (u t).ofLp) j = θ_fn j t := by
      rw [sphThetaOf_apply]
      by_cases hj : j = i₀
      · subst hj; rw [pinnedAnglesPack_apply_eq, (hi₀ j rfl).1 t]
      · have hne : ((0 : Fin 2), j) ≠ (0, i₀) := fun h ↦ hj (congrArg Prod.snd h)
        rw [pinnedAnglesPack_apply_ne _ _ _ hne]; simp [u]
    have hφj : sphPhiOf (pinnedAnglesPack i₀ θ₀ (u t).ofLp) j = φ_fn j t := by
      rw [sphPhiOf_apply]
      have hne : ((1 : Fin 2), j) ≠ (0, i₀) := by simp
      rw [pinnedAnglesPack_apply_ne _ _ _ hne]; simp [u]
    simp only [sphCoordMap_apply, rotateMap_apply, hθj, hφj]
    exact ht j
  have hgrad_ev : ∀ᶠ t in 𝓝 (0 : ℝ), pinnedGradVec T v i₀ θ₀ (u t) = 0 := by
    filter_upwards [hw_t_eq] with t ht
    set θt := sphThetaOf (pinnedAnglesPack i₀ θ₀ (u t).ofLp)
    set φt := sphPhiOf (pinnedAnglesPack i₀ θ₀ (u t).ofLp)
    let U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      orthogonalLinearIsometry (rotMeridianSO3 θ₀ t).1 (rotMeridianSO3 θ₀ t).2.1
    have hcot : cotLaplacian T (sphCoordMap θt φt) = cotLaplacian T (sphCoordMap θ φ) := by
      rw [ht]; exact cotLaplacian_linearIsometry T U (sphCoordMap θ φ)
    have hdiffL : diffLaplacian T v (sphCoordMap θt φt) =
        diffLaplacian T v (sphCoordMap θ φ) := by
      rw [diffLaplacian_def, diffLaplacian_def, hcot]
    let wStar : V → EuclideanSpace ℝ (Fin 3) := fun k ↦
      ∑ m : V, diffLaplacian T v (sphCoordMap θ φ) k m • sphCoordMap θ φ m
    let w_t : V → EuclideanSpace ℝ (Fin 3) := fun k ↦
      ∑ m : V, diffLaplacian T v (sphCoordMap θt φt) k m • sphCoordMap θt φt m
    have hw_t_def (k : V) :
        (∑ m : V, diffLaplacian T v (sphCoordMap θt φt) k m • sphCoordMap θt φt m) =
          w_t k := rfl
    have hw_rot : ∀ k : V, w_t k = U (wStar k) := fun k ↦ by
      dsimp only [w_t, wStar]
      simp_rw [hdiffL, ht, rotateMap_apply,
        ← orthogonalLinearIsometry_apply (rotMeridianSO3 θ₀ t).1 (rotMeridianSO3 θ₀ t).2.1]
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ (map_smul U _ _).symm
    ext ⟨⟨a, j⟩, hpj⟩
    simp only [pinnedGradVec_def, pinnedGrad_def, restrictPinned_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_zero, Pi.zero_apply, sphericalGrad_apply]
    by_cases hj : j = i₀
    · subst hj
      have ha1 : a = 1 := by
        fin_cases a
        · exact absurd rfl hpj
        · rfl
      subst ha1
      have hθt_i₀ : θt j = θ₀ := by
        change sphThetaOf (pinnedAnglesPack j θ₀ (u t).ofLp) j = θ₀
        rw [sphThetaOf_apply, pinnedAnglesPack_apply_eq]
      have hφt_i₀ : φt j = φ j + t := by
        change sphPhiOf (pinnedAnglesPack j θ₀ (u t).ofLp) j = φ j + t
        rw [sphPhiOf_apply, pinnedAnglesPack_apply_ne _ _ _ (by simp)]
        simp [u, (hi₀ j rfl).2 t]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [(sphericalGrad_eq_inner_wVec T v θt φt j).2, hw_t_def j, hθt_i₀, hφt_i₀,
        hw_rot j, ← rotMeridianSO3_apply_sphTangentPhiPoint θ₀ (φ j) t,
        ← orthogonalLinearIsometry_apply (rotMeridianSO3 θ₀ t).1 (rotMeridianSO3 θ₀ t).2.1,
        U.inner_map_map]
      have hstat_i₀ : sphericalGradPhi T v θ φ j = 0 := by
        have h := congrFun hStat (1, j)
        simpa [sphericalGrad_apply] using h
      change ⟪sphTangentPhiPoint (θ j) (φ j), wStar j⟫_ℝ = 0
      rw [← (sphericalGrad_eq_inner_wVec T v θ φ j).2]; exact hstat_i₀
    · have h1 : ⟪sphTangentThetaPoint (θ j) (φ j), wStar j⟫_ℝ = 0 := by
        rw [← (sphericalGrad_eq_inner_wVec T v θ φ j).1]
        have h := congrFun hStat (0, j)
        simpa [sphericalGrad_apply] using h
      have h2 : ⟪sphTangentPhiPoint (θ j) (φ j), wStar j⟫_ℝ = 0 := by
        rw [← (sphericalGrad_eq_inner_wVec T v θ φ j).2]
        have h := congrFun hStat (1, j)
        simpa [sphericalGrad_apply] using h
      have hwj :
          wStar j = ⟪wStar j, sphCoordPoint (θ j) (φ j)⟫_ℝ • sphCoordPoint (θ j) (φ j) :=
        sph_ortho_decomp (θ j) (φ j) (hsin j hj) (wStar j) h1 h2
      have hwt_j : w_t j =
          ⟪wStar j, sphCoordPoint (θ j) (φ j)⟫_ℝ • sphCoordPoint (θt j) (φt j) := by
        calc w_t j = U (wStar j) := hw_rot j
          _ = U (⟪wStar j, sphCoordPoint (θ j) (φ j)⟫_ℝ •
                sphCoordPoint (θ j) (φ j)) := by
              nth_rw 1 [hwj]
          _ = ⟪wStar j, sphCoordPoint (θ j) (φ j)⟫_ℝ • U (sphCoordPoint (θ j) (φ j)) :=
              map_smul U _ _
          _ = ⟪wStar j, sphCoordPoint (θ j) (φ j)⟫_ℝ • sphCoordPoint (θt j) (φt j) := by
              rw [orthogonalLinearIsometry_apply]
              exact congrArg (_ • ·) (congrFun ht j).symm
      split_ifs
      · have hperp :
            ⟪sphTangentThetaPoint (θt j) (φt j), sphCoordPoint (θt j) (φt j)⟫_ℝ = 0 := by
          rw [real_inner_comm, inner_sphCoordPoint_sphTangentThetaPoint]
        rw [(sphericalGrad_eq_inner_wVec T v θt φt j).1, hw_t_def j, hwt_j, inner_smul_right,
          hperp, mul_zero]
      · have hperp :
            ⟪sphTangentPhiPoint (θt j) (φt j), sphCoordPoint (θt j) (φt j)⟫_ℝ = 0 := by
          rw [real_inner_comm, inner_sphCoordPoint_sphTangentPhiPoint]
        rw [(sphericalGrad_eq_inner_wVec T v θt φt j).2, hw_t_def j, hwt_j, inner_smul_right,
          hperp, mul_zero]
  have hderiv_zero : HasDerivAt (fun t ↦ pinnedGradVec T v i₀ θ₀ (u t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (PinnedSphCoord V i₀)))
      |>.congr_of_eventuallyEq hgrad_ev
  have hf_u0 : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ (u 0).ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ (u 0).ofLp))) := by
    simpa [hu0] using hf
  have hderiv_chain := (hasFDerivAt_pinnedGradVec T v i₀ θ₀ hf_u0).comp_hasDerivAt 0
    hu_diff.hasDerivAt
  have hH_mul : pinnedHessianLP T v i₀ θ₀ (u 0) (deriv u 0) = 0 :=
    hderiv_chain.unique hderiv_zero
  have hmul_eq : pinnedHessian T v θ φ i₀ *ᵥ (deriv u 0).ofLp = 0 := by
    have h := congrArg WithLp.ofLp hH_mul
    simpa [pinnedHessianLP_apply, hu0] using h
  have hne : (deriv u 0).ofLp ≠ 0 := fun h0 ↦ by
    have hp := congrFun h0 p₁
    rw [Pi.zero_apply] at hp
    change deriv u 0 p₁ = 0 at hp
    linarith [hderiv_p₁]
  refine ⟨(deriv u 0).ofLp, hne, hmul_eq, fun hunit ↦ ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact hne (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero hmul_eq)

/-- Universal refutation of single-azimuth pinning Eq. (4.2) and
Algorithm 1 local Hessian coercivity: at *every* non-degenerate stationary
point `uStar` (`sphericalGrad = 0`), `pinnedHessianLP` fails to be uniformly positive definite
(either via a pole degeneracy $\sin\phi^*_j = 0$ for some $j \ne i_0$ or via residual
$\mathrm{SO}(3)$ meridian rotation invariance), refuting the claim that fixing $\theta_{i_0}$
alone removes the singularity of $H$ and makes Algorithm 1's single-azimuth Newton Hessian
coercive around stationary points of `discreteConformalEnergy`. -/
theorem not_coercive_pinnedHessianLP_of_sphericalGrad_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    {uStar : EuclideanSpace ℝ (PinnedSphCoord V i₀)}
    (hf : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp))))
    (hStat : sphericalGrad T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp))
      (sphPhiOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp)) = 0) :
    ¬ ∃ μ₀ > 0, ∀ h : EuclideanSpace ℝ (PinnedSphCoord V i₀),
      μ₀ * ‖h‖ ^ 2 ≤ ⟪h, pinnedHessianLP T v i₀ θ₀ uStar h⟫_ℝ := by
  rintro ⟨μ₀, hμ₀, hCoerc⟩
  set θ := sphThetaOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp)
  set φ := sphPhiOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp)
  by_cases hsin : ∀ j : V, j ≠ i₀ → Real.sin (φ j) ≠ 0
  · obtain ⟨wHat, hne, hmul0, _⟩ :=
      exists_ker_pinnedHessian_of_sphericalGrad_eq_zero_of_sin_ne_zero T v i₀ hf hStat hsin
    let h : EuclideanSpace ℝ (PinnedSphCoord V i₀) := WithLp.toLp 2 wHat
    have hh_ne : h ≠ 0 := fun h0 ↦ hne (congrArg WithLp.ofLp h0)
    have hH0 : pinnedHessianLP T v i₀ θ₀ uStar h = 0 := by
      ext p
      simpa [pinnedHessianLP_apply, h] using congrFun hmul0 p
    have hle := hCoerc h
    rw [hH0, inner_zero_right] at hle
    have hpos : 0 < μ₀ * ‖h‖ ^ 2 := mul_pos hμ₀ (sq_pos_of_pos (norm_pos_iff.mpr hh_ne))
    linarith
  · push Not at hsin
    obtain ⟨j, hji, hsin0⟩ := hsin
    let p₀ : PinnedSphCoord V i₀ := ⟨(0, j), fun h ↦ hji (congrArg Prod.snd h)⟩
    let h : EuclideanSpace ℝ (PinnedSphCoord V i₀) := WithLp.toLp 2 (Pi.single p₀ (1 : ℝ))
    have hnorm : ‖h‖ = 1 := by
      have hsq : ‖h‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [h, Pi.single_apply]
      nlinarith [norm_nonneg h]
    have hdiag : pinnedHessian T v θ φ i₀ p₀ p₀ = 0 := by
      simpa [pinnedHessian_def, pinnedMatrix_apply, p₀] using
        sphericalHessian_diag_theta_eq_zero_of_sin_eq_zero T v θ φ hsin0
    have hinner : ⟪h, pinnedHessianLP T v i₀ θ₀ uStar h⟫_ℝ = 0 := by
      simp only [h, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, pinnedHessianLP_apply,
        dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hdiag
    have hle := hCoerc h
    rw [hnorm, one_pow, mul_one, hinner] at hle
    linarith

/-- Standing-hypothesis non-vacuity witness for
`not_coercive_pinnedHessianLP_of_sphericalGrad_eq_zero` and
`exists_ker_pinnedHessian_of_sphericalGrad_eq_zero_of_sin_ne_zero`: on `tetrahedronSurface` with
`v = regularSphericalTetrahedron`, `i₀ = 0`, and `θ₀ = Real.pi / 4`, there exists a
non-degenerate stationary point `uStar` with interior angles in $(0, 2\pi) \times (0, \pi)$ whose
pinned Hessian is both singular and non-coercive. -/
theorem exists_stationary_nonDegenerate_pinned :
    ∃ uStar : EuclideanSpace ℝ (PinnedSphCoord (Fin 4) 0),
      IsNonDegenerateEmbedding tetrahedronSurface
        (sphCoordMap (sphThetaOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp))
          (sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp))) ∧
      sphericalGrad tetrahedronSurface regularSphericalTetrahedron
        (sphThetaOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp))
        (sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp)) = 0 ∧
      (∀ j : Fin 4, j ≠ 0 →
        Real.sin (sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp) j) ≠ 0) ∧
      IsUnitSphereMap
        (sphCoordMap (sphThetaOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp))
          (sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp))) ∧
      (∀ i : Fin 4,
        sphThetaOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp) i ∈
          Set.Ioo 0 (2 * Real.pi) ∧
        sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp) i ∈
          Set.Ioo 0 Real.pi) ∧
      (∃ wHat : PinnedSphCoord (Fin 4) 0 → ℝ,
        wHat ≠ 0 ∧
        pinnedHessian tetrahedronSurface regularSphericalTetrahedron
          (sphThetaOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp))
          (sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp)) 0 *ᵥ
          wHat = 0 ∧
        ¬ IsUnit (pinnedHessian tetrahedronSurface regularSphericalTetrahedron
          (sphThetaOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp))
          (sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp)) 0)) ∧
      ¬ ∃ μ₀ > 0, ∀ h : EuclideanSpace ℝ (PinnedSphCoord (Fin 4) 0),
        μ₀ * ‖h‖ ^ 2 ≤
          ⟪h, pinnedHessianLP tetrahedronSurface regularSphericalTetrahedron
            0 (Real.pi / 4) uStar h⟫_ℝ := by
  let uStar : EuclideanSpace ℝ (PinnedSphCoord (Fin 4) 0) :=
    WithLp.toLp 2 (restrictPinned 0 (sphAnglesPack tetSphTheta tetSphPhi))
  have hpack : pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp =
      sphAnglesPack tetSphTheta tetSphPhi := by
    have hθ0 : tetSphTheta 0 = Real.pi / 4 := by
      rw [tetSphTheta_def]; rfl
    simpa [uStar, hθ0] using
      pinnedAnglesPack_restrictPinned (0 : Fin 4) (sphAnglesPack tetSphTheta tetSphPhi)
  have hθ : sphThetaOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp) = tetSphTheta := by
    rw [hpack, sphThetaOf_sphAnglesPack]
  have hφ : sphPhiOf (pinnedAnglesPack (0 : Fin 4) (Real.pi / 4) uStar.ofLp) = tetSphPhi := by
    rw [hpack, sphPhiOf_sphAnglesPack]
  have hf : IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap tetSphTheta tetSphPhi) := by
    rw [sphCoordMap_tetSph]; exact isNonDegenerateEmbedding_regularSphericalTetrahedron
  have hStat : sphericalGrad tetrahedronSurface regularSphericalTetrahedron
      tetSphTheta tetSphPhi = 0 := by
    have hD : diffLaplacian tetrahedronSurface regularSphericalTetrahedron
        (sphCoordMap tetSphTheta tetSphPhi) = 0 := by
      rw [sphCoordMap_tetSph, diffLaplacian_def, sub_self]
    ext ⟨a, i⟩
    fin_cases a <;> simp [sphericalGrad_apply, sphP_apply, sphQ_apply, sphR_apply, hD]
  have hsin : ∀ j : Fin 4, j ≠ 0 → Real.sin (tetSphPhi j) ≠ 0 := fun j _ ↦ by
    have hmem := tetSphPhi_mem_Ioo j
    exact (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).ne'
  refine ⟨uStar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hθ, hφ]
  · rwa [hθ, hφ]
  · simp_rw [hφ]; exact hsin
  · rw [hθ, hφ, sphCoordMap_tetSph]; exact isUnitSphereMap_regularSphericalTetrahedron
  · intro i; rw [hθ, hφ]; exact ⟨tetSphTheta_mem_Ioo i, tetSphPhi_mem_Ioo i⟩
  · rw [hθ, hφ]; exact exists_pinnedHessian_tet_singular
  · exact not_coercive_pinnedHessianLP_of_sphericalGrad_eq_zero tetrahedronSurface
      regularSphericalTetrahedron 0 (Real.pi / 4) (by rwa [hθ, hφ]) (by rwa [hθ, hφ])

end PinnedRefutation

end Papers.arxiv_2311_18474
