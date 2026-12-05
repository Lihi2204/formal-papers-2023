module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "Linear Fractional
   Self-Maps of the Unit Ball in $\mathbb{C}^N$", arXiv:2310.00787,
   https://arxiv.org/abs/2310.00787v1, DOI: https://doi.org/10.4153/S0008439523000887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2310_00787.Decomposition

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Generalized Ellipsoids and Preservation under Linear Fractional Maps

This module defines generalized ellipsoids in $\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`),
establishes their quadratic-form characterization via positive-definite Hermitian matrices, proves
necessary pole-freeness for invertible ball self-maps, proves that invertible linear fractional
maps preserve generalized ellipsoids whose closure lies in their domain (alongside unconditional
preservation for invertible multi-linear maps and conditional preservation for reflections),
formalizes the Section 4 coordinate-inversion and multi-linear map identities, and verifies
concrete `Fin 2` witnesses on `examplePhi` from `arXiv:2310.00787`.

## Main declarations

* `IsGeneralizedEllipsoid`, `isGeneralizedEllipsoid_def`, `isGeneralizedEllipsoid_iff`,
  `isGeneralizedEllipsoid_ball`, `IsGeneralizedEllipsoid.nonempty`,
  `IsGeneralizedEllipsoid.isOpen`, `IsGeneralizedEllipsoid.isBounded`,
  `IsGeneralizedEllipsoid.convex`, `IsGeneralizedEllipsoid.closure_eq`,
  `IsGeneralizedEllipsoid.image_affine`: generalized ellipsoids in `EuclideanSpace ℂ (Fin n)` as
  affine images of the open unit ball under invertible $\mathbb{C}$-linear maps and translations.
* `isGeneralizedEllipsoid_iff_exists_posDef`: equivalence between generalized ellipsoids and
  sublevel sets `{z | (inner ℂ (z - v) (WithLp.toLp 2 (H *ᵥ (z - v).ofLp))).re < r}` of
  positive-definite Hermitian matrices.
* `LinearFractionalMap.continuousOn_apply_domain`,
  `LinearFractionalMap.norm_C_lt_norm_D_of_mapsTo_ball`: continuity of `φ.apply` on `φ.domain`
  and strict pole-freeness `‖φ.C‖ < ‖φ.D‖` for invertible ball self-maps.
* `LinearFractionalMap.image_isGeneralizedEllipsoid`,
  `LinearFractionalMap.image_ball_isGeneralizedEllipsoid`,
  `LinearFractionalMap.image_isGeneralizedEllipsoid_of_mapsTo_ball`: preservation of generalized
  ellipsoids under invertible linear fractional maps.
* `LinearFractionalMap.IsMultiLinear.image_isGeneralizedEllipsoid`,
  `LinearFractionalMap.IsReflection.image_isGeneralizedEllipsoid`,
  `LinearFractionalMap.coordInversion`, `LinearFractionalMap.coordInversion_quad_mul_normSq`,
  `LinearFractionalMap.coordInversion_quad_mul_normSq_re_im`: Section 4 multi-linear map,
  reflection, and coordinate-inversion quadratic pullback identities.
* `examplePhi_image_ball_eq`, `examplePhi_image_ball_isGeneralizedEllipsoid`,
  `examplePhi_mapsTo_ball`, `exists_image_nonBall_ellipsoid_fin_two`: concrete `Fin 2`
  non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2310.00787`):
  * Section 2, pole-freeness and generalized-ellipsoid preservation: `IsGeneralizedEllipsoid`,
    `LinearFractionalMap.norm_C_lt_norm_D_of_mapsTo_ball`,
    `LinearFractionalMap.image_isGeneralizedEllipsoid`,
    `LinearFractionalMap.image_ball_isGeneralizedEllipsoid`,
    `LinearFractionalMap.image_isGeneralizedEllipsoid_of_mapsTo_ball`.
  * Section 4, Generalized Ellipsoids:
    `LinearFractionalMap.IsReflection.image_isGeneralizedEllipsoid`,
    `LinearFractionalMap.IsMultiLinear.image_isGeneralizedEllipsoid`,
    `LinearFractionalMap.coordInversion`, `LinearFractionalMap.coordInversion_quad_mul_normSq`,
    `LinearFractionalMap.coordInversion_quad_mul_normSq_re_im`,
    `LinearFractionalMap.coordInversion_image_isGeneralizedEllipsoid`,
    `LinearFractionalMap.multiLinear_normSq_eq`.
  * Section 6, concluding example: `examplePhi_image_ball_eq`,
    `examplePhi_image_ball_isGeneralizedEllipsoid`, `examplePhi_mapsTo_ball`,
    `exists_image_nonBall_ellipsoid_fin_two`.

## Formalization Notes

* In Section 4 of `main.tex`, the real-and-imaginary expansion of
  $\mathrm{Im}(z_i \overline{z_N})$ prints the sign
  $+\mathrm{Re}(z_i)\mathrm{Im}(z_N) - \mathrm{Im}(z_i)\mathrm{Re}(z_N)$, whereas
  $\mathrm{Im}(z_i \overline{z_N}) =
  \mathrm{Im}(z_i)\mathrm{Re}(z_N) - \mathrm{Re}(z_i)\mathrm{Im}(z_N)$;
  similarly, the multi-linear expansion writes $\alpha_{ij}$ and $\beta_i$ in place of
  $\alpha_{jk}$ and $\beta_j$. The identities formalized here record the exact algebraic signs
  and indices (`LinearFractionalMap.coordInversion_quad_mul_normSq_re_im` and
  `LinearFractionalMap.multiLinear_normSq_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2310_00787

open scoped ComplexOrder Matrix MatrixOrder

noncomputable section

/-! ### Generalized Ellipsoids -/

section GeneralizedEllipsoids

private def affineHomeomorph {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) ≃ₜ EuclideanSpace ℂ (Fin n) :=
  T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight v)

private lemma re_inner_self_eq_norm_sq {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma inner_toLpLin_self_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (WithLp.toLp 2 (A *ᵥ x.ofLp)) (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
      inner ℂ x (WithLp.toLp 2 ((Aᴴ * A) *ᵥ x.ofLp)) := by
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin n) (Fin n) ℂ) x
  simpa [Matrix.mul_one, Matrix.toLpLin_apply] using h

private lemma det_smul_ne_zero {n : ℕ} {c : ℂ} (hc : c ≠ 0) {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : IsUnit S) : (c • S).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc)
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det S).mp hS))

/-- A generalized ellipsoid in $\mathbb{C}^n$: the image of the open unit ball `Metric.ball 0 1`
under an invertible $\mathbb{C}$-linear transformation composed with a translation. -/
def IsGeneralizedEllipsoid {n : ℕ} (E : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n)), E = (fun z ↦ T z + v) '' Metric.ball 0 1

/-- Unfolded definition of `IsGeneralizedEllipsoid`. -/
theorem isGeneralizedEllipsoid_def {n : ℕ} (E : Set (EuclideanSpace ℂ (Fin n))) :
    IsGeneralizedEllipsoid E =
      ∃ (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
        (v : EuclideanSpace ℂ (Fin n)), E = (fun z ↦ T z + v) '' Metric.ball 0 1 := rfl

/-- Characterization of `IsGeneralizedEllipsoid`. -/
@[grind =]
theorem isGeneralizedEllipsoid_iff {n : ℕ} {E : Set (EuclideanSpace ℂ (Fin n))} :
    IsGeneralizedEllipsoid E ↔
      ∃ (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
        (v : EuclideanSpace ℂ (Fin n)), E = (fun z ↦ T z + v) '' Metric.ball 0 1 :=
  Iff.rfl

/-- The open unit ball `Metric.ball 0 1` in `EuclideanSpace ℂ (Fin n)` is a generalized
ellipsoid. -/
@[simp]
theorem isGeneralizedEllipsoid_ball {n : ℕ} :
    IsGeneralizedEllipsoid (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  ⟨LinearEquiv.refl ℂ _, 0, by simp⟩

/-- Every generalized ellipsoid in $\mathbb{C}^n$ is nonempty. -/
theorem IsGeneralizedEllipsoid.nonempty {n : ℕ} {E : Set (EuclideanSpace ℂ (Fin n))}
    (hE : IsGeneralizedEllipsoid E) : E.Nonempty := by
  rcases hE with ⟨T, v, rfl⟩
  exact ⟨T 0 + v, 0, Metric.mem_ball_self one_pos, rfl⟩

/-- Every generalized ellipsoid in $\mathbb{C}^n$ is open. -/
theorem IsGeneralizedEllipsoid.isOpen {n : ℕ} {E : Set (EuclideanSpace ℂ (Fin n))}
    (hE : IsGeneralizedEllipsoid E) : IsOpen E := by
  rcases hE with ⟨T, v, rfl⟩
  exact (affineHomeomorph T v).isOpenMap _ Metric.isOpen_ball

/-- Every generalized ellipsoid in $\mathbb{C}^n$ is bounded. -/
theorem IsGeneralizedEllipsoid.isBounded {n : ℕ} {E : Set (EuclideanSpace ℂ (Fin n))}
    (hE : IsGeneralizedEllipsoid E) : Bornology.IsBounded E := by
  rcases hE with ⟨T, v, rfl⟩
  have hcomp : IsCompact (affineHomeomorph T v '' Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).image
      (affineHomeomorph T v).continuous
  exact hcomp.isBounded.subset (Set.image_mono Metric.ball_subset_closedBall)

/-- Every generalized ellipsoid in $\mathbb{C}^n$ is convex over $\mathbb{R}$. -/
theorem IsGeneralizedEllipsoid.convex {n : ℕ} {E : Set (EuclideanSpace ℂ (Fin n))}
    (hE : IsGeneralizedEllipsoid E) : Convex ℝ E := by
  rcases hE with ⟨T, v, rfl⟩
  let A : EuclideanSpace ℂ (Fin n) →ᵃ[ℝ] EuclideanSpace ℂ (Fin n) :=
    ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℂ (Fin n)) v).toAffineMap).comp
      (T.restrictScalars ℝ).toLinearMap.toAffineMap
  have hA : (fun z ↦ T z + v) = A := by ext z; simp [A, add_comm]
  rw [hA]
  exact (convex_ball (0 : EuclideanSpace ℂ (Fin n)) 1).affine_image A

/-- The closure of an affine image `(fun z ↦ T z + v) '' Metric.ball 0 1` equals the image of
the closed unit ball `Metric.closedBall 0 1`. -/
theorem IsGeneralizedEllipsoid.closure_eq {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    closure ((fun z ↦ T z + v) '' Metric.ball 0 1) =
      (fun z ↦ T z + v) '' Metric.closedBall 0 1 := by
  let e := affineHomeomorph T v
  change closure (e '' Metric.ball 0 1) = e '' Metric.closedBall 0 1
  rw [← e.image_closure, closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero]

/-- Invertible complex-affine maps preserve generalized ellipsoids. -/
theorem IsGeneralizedEllipsoid.image_affine {n : ℕ} {E : Set (EuclideanSpace ℂ (Fin n))}
    (hE : IsGeneralizedEllipsoid E)
    (S : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (w : EuclideanSpace ℂ (Fin n)) :
    IsGeneralizedEllipsoid ((fun z ↦ S z + w) '' E) := by
  rcases hE with ⟨T, v, rfl⟩
  refine ⟨T.trans S, S v + w, ?_⟩
  ext z
  simp [Set.mem_image, add_assoc]

/-- Quadratic-form characterization: a subset of $\mathbb{C}^n$ is a generalized ellipsoid if and
only if it is a strict sublevel set of a positive-definite Hermitian quadratic form. -/
theorem isGeneralizedEllipsoid_iff_exists_posDef {n : ℕ}
    {E : Set (EuclideanSpace ℂ (Fin n))} :
    IsGeneralizedEllipsoid E ↔
      ∃ (H : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (r : ℝ),
        H.PosDef ∧ 0 < r ∧
          E = {z | (inner ℂ (z - v) (WithLp.toLp 2 (H *ᵥ (z - v).ofLp))).re < r} := by
  constructor
  · rintro ⟨T, v, rfl⟩
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.toEuclideanLin.symm T.symm.toLinearMap
    have hA_eq : ∀ x : EuclideanSpace ℂ (Fin n),
        WithLp.toLp 2 (A *ᵥ x.ofLp) = T.symm x := fun x ↦ by
      have h := LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply T.symm.toLinearMap) x
      rwa [Matrix.toLpLin_apply] at h
    have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦
      congrArg WithLp.ofLp <| T.symm.injective <| by
        rw [← hA_eq, ← hA_eq]
        exact congrArg (WithLp.toLp 2) hxy
    refine ⟨Aᴴ * A, v, 1, Matrix.PosDef.conjTranspose_mul_self A hA_inj, one_pos, ?_⟩
    ext z
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    rw [← inner_toLpLin_self_conjTranspose, hA_eq, re_inner_self_eq_norm_sq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [add_sub_cancel_right] using (sq_lt_one_iff₀ (norm_nonneg u)).2 hu
    · intro hlt
      refine ⟨T.symm (z - v), ?_, by simp⟩
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hlt)
  · rintro ⟨H, v, r, hH, hr, rfl⟩
    let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt H
    have hS_herm : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)).isHermitian
    have hS_sq : S * S = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
    have hS_unit : IsUnit S := hH.isStrictlyPositive.isUnit_cfcSqrt H
    let c : ℝ := (Real.sqrt r)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hr)
    have hL_det : ((c : ℂ) • S).det ≠ 0 :=
      det_smul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') hS_unit
    let Tinv := (((c : ℂ) • S).toEuclideanCLE hL_det).toLinearEquiv
    have hTinv_apply : ∀ x : EuclideanSpace ℂ (Fin n),
        Tinv x = (c : ℂ) • WithLp.toLp 2 (S *ᵥ x.ofLp) := fun x ↦ by
      ext i
      simp [Tinv, Matrix.toEuclideanCLE_apply, Matrix.toLpLin_apply, Matrix.smul_mulVec]
    have h_norm_sq : ∀ x : EuclideanSpace ℂ (Fin n),
        ‖Tinv x‖ ^ 2 = r⁻¹ * (inner ℂ x (WithLp.toLp 2 (H *ᵥ x.ofLp))).re := fun x ↦ by
      rw [hTinv_apply, norm_smul, Complex.norm_of_nonneg hc_pos.le, mul_pow,
        ← re_inner_self_eq_norm_sq, inner_toLpLin_self_conjTranspose, hS_herm.eq, hS_sq]
      rw [show c ^ 2 = r⁻¹ by simp [c, inv_pow, Real.sq_sqrt hr.le]]
    refine ⟨Tinv.symm, v, ?_⟩
    ext z
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨Tinv (z - v), ?_, by simp⟩
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp <| by
        rw [h_norm_sq, one_pow, inv_mul_lt_one₀ hr]
        exact hz
    · rintro ⟨u, hu, rfl⟩
      have hsq : ‖Tinv (Tinv.symm u + v - v)‖ ^ 2 < 1 := by
        simpa [add_sub_cancel_right] using (sq_lt_one_iff₀ (norm_nonneg u)).2 hu
      rwa [h_norm_sq, inv_mul_lt_one₀ hr] at hsq

end GeneralizedEllipsoids

namespace LinearFractionalMap

/-! ### Continuity and Pole-Freeness on the Unit Ball -/

section PoleFree

variable {n : ℕ}

/-- Every linear fractional map `φ.apply` is continuous on its natural domain `φ.domain`. -/
theorem continuousOn_apply_domain (φ : LinearFractionalMap n) :
    ContinuousOn φ.apply φ.domain := by
  have hnum : Continuous φ.num := by
    have hlin : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
        WithLp.toLp 2 (φ.A *ᵥ z.ofLp)) :=
      LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin φ.A)
    have hnum_eq : φ.num = fun z ↦ WithLp.toLp 2 (φ.A *ᵥ z.ofLp) + φ.B := funext (num_apply φ)
    rw [hnum_eq]
    exact hlin.add continuous_const
  have hden : Continuous φ.denom := by
    have hden_eq : φ.denom = fun z ↦ inner ℂ φ.C z + φ.D := funext (denom_apply φ)
    rw [hden_eq]
    exact (continuous_const.inner continuous_id).add continuous_const
  have happly : φ.apply = fun z ↦ (φ.denom z)⁻¹ • φ.num z := funext (apply_def φ)
  rw [happly]
  exact (hden.continuousOn.inv₀ fun _ hz ↦ hz).smul hnum.continuousOn

/-- Any invertible linear fractional map mapping the open unit ball into itself satisfies
`‖φ.C‖ < ‖φ.D‖`, and hence is pole-free on the closed unit ball. -/
theorem norm_C_lt_norm_D_of_mapsTo_ball {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix)
    (hmap : Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)) :
    ‖φ.C‖ < ‖φ.D‖ := by
  by_contra hle
  push Not at hle
  by_cases hC0 : φ.C = 0
  · have hD0 : φ.D = 0 := norm_le_zero_iff.mp (by simpa [hC0] using hle)
    have hmul : Sum.elim (0 : Fin n → ℂ) (fun _ ↦ 1) ᵥ* φ.matrix = 0 := by
      ext (j | ⟨⟩)
      · simp [matrix_def, Matrix.vecMul, dotProduct, hC0]
      · simp [matrix_def, Matrix.vecMul, dotProduct, hD0]
    have hzero := (Matrix.vecMul_injective_iff_isUnit.mpr hφ)
      (hmul.trans (Matrix.zero_vecMul _).symm)
    exact one_ne_zero (congr_fun hzero (Sum.inr ()))
  · have hC_pos : 0 < ‖φ.C‖ := norm_pos_iff.mpr hC0
    have hC_ne : ((‖φ.C‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
    let z₀ : EuclideanSpace ℂ (Fin n) := -(φ.D / ((‖φ.C‖ : ℝ) : ℂ) ^ 2) • φ.C
    have hz₀_norm : ‖z₀‖ ≤ 1 := by
      rw [norm_smul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_mul_eq_mul_div, sq, ← div_div, mul_div_cancel_right₀ _ hC_pos.ne']
      exact (div_le_one hC_pos).mpr hle
    have hz₀_den : φ.denom z₀ = 0 := by
      rw [denom_apply]
      simp [z₀, inner_smul_right, inner_self_eq_norm_sq_to_K, hC_ne]
    let u : EuclideanSpace ℂ (Fin n) := φ.num z₀
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hmul : φ.matrix *ᵥ Sum.elim z₀.ofLp (fun _ ↦ 1) = 0 := by
        ext (i | ⟨⟩)
        · simpa [u, num_apply, matrix_def, Matrix.mulVec, dotProduct] using
            congr_arg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i) hu0
        · simpa [matrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm,
            denom_apply] using hz₀_den
      have hzero := (Matrix.mulVec_injective_iff_isUnit.mpr hφ)
        (hmul.trans (Matrix.mulVec_zero _).symm)
      exact one_ne_zero (congr_fun hzero (Sum.inr ()))
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hv_exists : ∃ v : EuclideanSpace ℂ (Fin n), inner ℂ φ.C v ≠ 0 ∧
        ∀ t : ℝ, 0 < t → t < 1 → ‖z₀ + (t : ℂ) • v‖ < 1 := by
      by_cases hz0 : z₀ = 0
      · refine ⟨((‖φ.C‖ : ℝ) : ℂ)⁻¹ • φ.C, ?_, fun t ht0 ht1 ↦ ?_⟩
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp [sq, hC_ne]
        · rw [hz0, zero_add, norm_smul, norm_smul, norm_inv, Complex.norm_of_nonneg ht0.le,
            Complex.norm_of_nonneg hC_pos.le, inv_mul_cancel₀ hC_pos.ne', mul_one]
          exact ht1
      · have hD_ne : φ.D ≠ 0 := fun hD0 ↦ hz0 (by simp [z₀, hD0])
        refine ⟨-z₀, ?_, fun t _ ht1 ↦ ?_⟩
        · rw [inner_neg_right, neg_ne_zero]
          intro hcz
          apply hD_ne
          rwa [denom_apply, hcz, zero_add] at hz₀_den
        · have hcomb : z₀ + (t : ℂ) • (-z₀) = ((1 - t : ℝ) : ℂ) • z₀ := by
            rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_neg,
              sub_eq_add_neg]
          rw [hcomb, norm_smul, Complex.norm_of_nonneg (sub_nonneg.mpr ht1.le)]
          linarith [mul_le_of_le_one_right (sub_nonneg.mpr ht1.le) hz₀_norm]
    rcases hv_exists with ⟨v, hv_inner, hz_ball⟩
    let a : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.A *ᵥ v.ofLp)
    let K : ℝ := ‖a‖ + ‖inner ℂ φ.C v‖ + 1
    have hK_pos : 0 < K := by positivity
    let t : ℝ := min (1 / 2) (‖u‖ / (2 * K))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hu_pos (mul_pos two_pos hK_pos))
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z : EuclideanSpace ℂ (Fin n) := z₀ + (t : ℂ) • v
    have hz_mem : z ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz_ball t ht_pos ht_lt_one
    have hz0_inner : inner ℂ φ.C z₀ = -φ.D :=
      eq_neg_of_add_eq_zero_left (by simpa [denom_apply] using hz₀_den)
    have hden_eq : φ.denom z = (t : ℂ) * inner ℂ φ.C v := by
      simp only [z, denom_apply, inner_add_right, inner_smul_right, hz0_inner]
      ring
    have hden_pos : 0 < ‖φ.denom z‖ := by
      rw [hden_eq, norm_mul, Complex.norm_of_nonneg ht_pos.le]
      exact mul_pos ht_pos (norm_pos_iff.mpr hv_inner)
    have hnum_eq : φ.num z = u + (t : ℂ) • a := by
      ext i
      simp [z, u, a, num_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
      ring
    have htri : ‖u‖ - t * ‖a‖ ≤ ‖φ.num z‖ := by
      have h := norm_sub_norm_le u (-((t : ℂ) • a))
      rwa [sub_neg_eq_add, ← hnum_eq, norm_neg, norm_smul, Complex.norm_of_nonneg ht_pos.le] at h
    have htK_le : t * K ≤ ‖u‖ / 2 := by
      have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (‖u‖ / (2 * K))) hK_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hK_pos.ne'] at h
    have hlt_K : t * ‖a‖ + t * ‖inner ℂ φ.C v‖ < t * K := by dsimp [K]; nlinarith
    have hden_norm : ‖φ.denom z‖ = t * ‖inner ℂ φ.C v‖ := by
      rw [hden_eq, norm_mul, Complex.norm_of_nonneg ht_pos.le]
    have hgt : ‖φ.denom z‖ < ‖φ.num z‖ := by linarith
    have himg := hmap hz_mem
    rw [Metric.mem_ball, dist_zero_right, apply_def, norm_smul, norm_inv,
      inv_mul_lt_iff₀ hden_pos, mul_one] at himg
    exact not_lt_of_ge himg.le hgt

/-- An invertible linear fractional map mapping the open unit ball into itself is pole-free on
the closed unit ball. -/
theorem closedBall_subset_domain_of_mapsTo_ball {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hmap : Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)) :
    Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ φ.domain :=
  (poleFree_closedBall_iff φ).mpr (norm_C_lt_norm_D_of_mapsTo_ball hφ hmap)

end PoleFree

/-! ### Generalized Ellipsoid Preservation Theorem -/

section EllipsoidPreservation

private lemma vecMulVec_mulVec {n : ℕ} (u v x : Fin n → ℂ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_left_comm, mul_comm]

private lemma inner_hermitian_mulVec_re {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) (x y : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ x (WithLp.toLp 2 (Q *ᵥ y.ofLp))).re =
      (inner ℂ y (WithLp.toLp 2 (Q *ᵥ x.ofLp))).re := by
  have h1 : inner ℂ x (WithLp.toLp 2 (Q *ᵥ y.ofLp)) =
      inner ℂ (WithLp.toLp 2 (Qᴴ *ᵥ x.ofLp)) y := by
    have h := (LinearMap.adjoint_inner_left (Matrix.toEuclideanLin Q) y x).symm
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
    exact h
  rw [hQ.eq] at h1
  rw [h1, ← inner_conj_symm, Complex.conj_re]

private lemma quad_expansion_aux {n : ℕ} (M₁ : Matrix (Fin n) (Fin n) ℂ)
    (C b₁ : EuclideanSpace ℂ (Fin n)) (D : ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 (M₁ *ᵥ w.ofLp) + b₁‖ ^ 2 - ‖inner ℂ C w + D‖ ^ 2 =
      (inner ℂ w (WithLp.toLp 2
        ((M₁ᴴ * M₁ - Matrix.vecMulVec C.ofLp (star C.ofLp)) *ᵥ w.ofLp))).re +
        2 * (inner ℂ w (WithLp.toLp 2 (M₁ᴴ *ᵥ b₁.ofLp) - D • C)).re +
        (‖b₁‖ ^ 2 - ‖D‖ ^ 2) := by
  have h1 : ‖WithLp.toLp 2 (M₁ *ᵥ w.ofLp) + b₁‖ ^ 2 =
      (inner ℂ w (WithLp.toLp 2 ((M₁ᴴ * M₁) *ᵥ w.ofLp))).re +
        2 * (inner ℂ w (WithLp.toLp 2 (M₁ᴴ *ᵥ b₁.ofLp))).re + ‖b₁‖ ^ 2 := by
    rw [← re_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_toLpLin_self_conjTranspose]
    have hadj : inner ℂ (WithLp.toLp 2 (M₁ *ᵥ w.ofLp)) b₁ =
        inner ℂ w (WithLp.toLp 2 (M₁ᴴ *ᵥ b₁.ofLp)) := by
      have h := (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin M₁) w b₁).symm
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
      exact h
    rw [← inner_conj_symm b₁ (WithLp.toLp 2 (M₁ *ᵥ w.ofLp)), hadj]
    simp only [Complex.add_re, Complex.conj_re, re_inner_self_eq_norm_sq]
    ring
  have h2 : ‖inner ℂ C w + D‖ ^ 2 =
      (inner ℂ w (WithLp.toLp 2 (Matrix.vecMulVec C.ofLp (star C.ofLp) *ᵥ w.ofLp))).re +
        2 * (inner ℂ w (D • C)).re + ‖D‖ ^ 2 := by
    have hvec : WithLp.toLp 2 (Matrix.vecMulVec C.ofLp (star C.ofLp) *ᵥ w.ofLp) =
        (inner ℂ C w) • C := by
      ext i
      have hdot : star C.ofLp ⬝ᵥ w.ofLp = inner ℂ C w := by
        simp [dotProduct, PiLp.inner_apply, mul_comm]
      simp [vecMulVec_mulVec, hdot]
    rw [hvec, inner_smul_right, inner_smul_right, ← inner_conj_symm C w]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1, h2]
  have hmat : WithLp.toLp 2 ((M₁ᴴ * M₁ - Matrix.vecMulVec C.ofLp (star C.ofLp)) *ᵥ w.ofLp) =
      WithLp.toLp 2 ((M₁ᴴ * M₁) *ᵥ w.ofLp) -
        WithLp.toLp 2 (Matrix.vecMulVec C.ofLp (star C.ofLp) *ᵥ w.ofLp) := by
    ext i; simp [Matrix.sub_mulVec]
  rw [hmat, inner_sub_right, Complex.sub_re, inner_sub_right, Complex.sub_re]
  ring

private lemma mulVec_M₁_aux {n : ℕ} (ψ : LinearFractionalMap n)
    (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) {L : Matrix (Fin n) (Fin n) ℂ}
    (hL_eq : ∀ x : EuclideanSpace ℂ (Fin n), WithLp.toLp 2 (L *ᵥ x.ofLp) = T.symm x)
    (w : EuclideanSpace ℂ (Fin n)) :
    WithLp.toLp 2 ((L * (ψ.A - Matrix.vecMulVec v.ofLp (star ψ.C.ofLp))) *ᵥ w.ofLp) =
      T.symm (WithLp.toLp 2 (ψ.A *ᵥ w.ofLp) - (inner ℂ ψ.C w) • v) := by
  have hsub : WithLp.toLp 2 ((ψ.A - Matrix.vecMulVec v.ofLp (star ψ.C.ofLp)) *ᵥ w.ofLp) =
      WithLp.toLp 2 (ψ.A *ᵥ w.ofLp) - (inner ℂ ψ.C w) • v := by
    ext i
    have hdot : star ψ.C.ofLp ⬝ᵥ w.ofLp = inner ℂ ψ.C w := by
      simp [dotProduct, PiLp.inner_apply, mul_comm]
    simp [Matrix.sub_mulVec, vecMulVec_mulVec, hdot]
  rw [← hL_eq, ← hsub]
  ext i
  simp [Matrix.mulVec_mulVec]

private lemma posDef_quad_matrix_aux {n : ℕ} {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix)
    (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n))
    (hdom : closure ((fun z ↦ T z + v) '' Metric.ball 0 1) ⊆ φ.domain)
    {L : Matrix (Fin n) (Fin n) ℂ}
    (hL_eq : ∀ x : EuclideanSpace ℂ (Fin n), WithLp.toLp 2 (L *ᵥ x.ofLp) = T.symm x) :
    ((L * (φ.inv.A - Matrix.vecMulVec v.ofLp (star φ.inv.C.ofLp)))ᴴ *
        (L * (φ.inv.A - Matrix.vecMulVec v.ofLp (star φ.inv.C.ofLp))) -
      Matrix.vecMulVec φ.inv.C.ofLp (star φ.inv.C.ofLp)).PosDef := by
  let ψ := φ.inv
  let M₁ := L * (ψ.A - Matrix.vecMulVec v.ofLp (star ψ.C.ofLp))
  let Q := M₁ᴴ * M₁ - Matrix.vecMulVec ψ.C.ofLp (star ψ.C.ofLp)
  obtain ⟨_, hmul_right, hmul_left⟩ := matrix_inv_of_isUnit hφ
  have hψ_unit : IsUnit ψ.matrix := IsUnit.of_mul_eq_one φ.matrix hmul_left
  have hQ_herm : Q.IsHermitian :=
    (Matrix.isHermitian_conjTranspose_mul_self M₁).sub
      (Matrix.posSemidef_vecMulVec_self_star ψ.C.ofLp).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hQ_herm fun w hw ↦ ?_
  have him : (star w ⬝ᵥ Q *ᵥ w).im = 0 :=
    Complex.conj_eq_iff_im.mp
      (by simpa only [Complex.star_def] using hQ_herm.star_dotProduct_mulVec_comm w w)
  refine RCLike.pos_iff.mpr ⟨?_, him⟩
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 w
  have hdot_eq : (star w ⬝ᵥ Q *ᵥ w).re =
      ‖T.symm (WithLp.toLp 2 (ψ.A *ᵥ w) - (inner ℂ ψ.C u) • v)‖ ^ 2 - ‖inner ℂ ψ.C u‖ ^ 2 := by
    have hinner : star w ⬝ᵥ Q *ᵥ w = inner ℂ u (WithLp.toLp 2 (Q *ᵥ u.ofLp)) := by
      simp [u, dotProduct, PiLp.inner_apply, mul_comm]
    rw [hinner]
    simpa [Q, M₁, mulVec_M₁_aux ψ T v hL_eq u] using (quad_expansion_aux M₁ ψ.C 0 0 u).symm
  rw [RCLike.re_to_complex]
  change 0 < (star w ⬝ᵥ Q *ᵥ w).re
  rw [hdot_eq]
  by_contra hle
  push Not at hle
  by_cases hCu : inner ℂ ψ.C u = 0
  · have hT0 : T.symm (WithLp.toLp 2 (ψ.A *ᵥ w)) = 0 := by
      have h0 : ‖T.symm (WithLp.toLp 2 (ψ.A *ᵥ w))‖ ^ 2 ≤ 0 := by simpa [hCu] using hle
      exact norm_eq_zero.mp (le_antisymm
        (by nlinarith [norm_nonneg (T.symm (WithLp.toLp 2 (ψ.A *ᵥ w)))]) (norm_nonneg _))
    have hA0 : ψ.A *ᵥ w = 0 :=
      congrArg WithLp.ofLp (T.symm.injective (hT0.trans (map_zero T.symm).symm))
    have hmul0 : ψ.matrix *ᵥ Sum.elim w (fun _ ↦ 0) = 0 := by
      ext (i | ⟨⟩)
      · simpa [ψ.matrix_def, Matrix.mulVec, dotProduct] using congr_fun hA0 i
      · simpa [ψ.matrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using hCu
    have hzero := (Matrix.mulVec_injective_iff_isUnit.mpr hψ_unit)
      (hmul0.trans (Matrix.mulVec_zero _).symm)
    exact hw (funext fun i ↦ congr_fun hzero (Sum.inl i))
  · let α : ℂ := inner ℂ ψ.C u
    let y : EuclideanSpace ℂ (Fin n) := α⁻¹ • u
    have hCy : inner ℂ ψ.C y = 1 := by rw [inner_smul_right]; exact inv_mul_cancel₀ hCu
    let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (ψ.A *ᵥ y.ofLp)
    have hz_eq : z = α⁻¹ • WithLp.toLp 2 (ψ.A *ᵥ w) := by
      ext i; simp [z, y, u, Matrix.mulVec_smul]
    have hT_norm : ‖T.symm (z - v)‖ ≤ 1 := by
      have hT_sub : T.symm (z - v) = α⁻¹ • T.symm (WithLp.toLp 2 (ψ.A *ᵥ w) - α • v) := by
        rw [hz_eq, ← map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hCu, one_smul]
      have hsq : ‖T.symm (z - v)‖ ^ 2 ≤ 1 := by
        rw [hT_sub, norm_smul, norm_inv, mul_pow, inv_pow, ← div_eq_inv_mul,
          div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hCu))]
        linarith
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq
    have hz_cl : z ∈ closure ((fun x ↦ T x + v) '' Metric.ball 0 1) := by
      rw [IsGeneralizedEllipsoid.closure_eq T v]
      refine ⟨T.symm (z - v), ?_, by simp⟩
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hprod : φ.matrix *ᵥ (ψ.matrix *ᵥ Sum.elim y.ofLp (fun _ ↦ 0)) =
        Sum.elim y.ofLp (fun _ ↦ 0) := by
      rw [Matrix.mulVec_mulVec, hmul_right, Matrix.one_mulVec]
    have hψ_vec : ψ.matrix *ᵥ Sum.elim y.ofLp (fun _ ↦ 0) = Sum.elim z.ofLp (fun _ ↦ 1) := by
      ext (i | ⟨⟩)
      · simp [ψ.matrix_def, Matrix.mulVec, dotProduct, z]
      · simpa [ψ.matrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using hCy
    rw [hψ_vec] at hprod
    have hden0 : φ.denom z = 0 := by
      simpa [φ.matrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm,
        denom_apply] using congr_fun hprod (Sum.inr ())
    exact hdom hz_cl hden0

private lemma image_mem_iff_quad_neg_aux {n : ℕ} {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (T : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n))
    (hdom : closure ((fun z ↦ T z + v) '' Metric.ball 0 1) ⊆ φ.domain)
    (w : EuclideanSpace ℂ (Fin n)) :
    w ∈ φ.apply '' ((fun z ↦ T z + v) '' Metric.ball 0 1) ↔
      ‖T.symm (φ.inv.num w - (φ.inv.denom w) • v)‖ ^ 2 - ‖φ.inv.denom w‖ ^ 2 < 0 := by
  let ψ := φ.inv
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hw_dom, hψ_eq⟩ := apply_inv_left hφ (hdom (subset_closure hz))
    have hden_pos : 0 < ‖ψ.denom (φ.apply z)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_dom)
    have hz_norm : ‖T.symm (z - v)‖ ^ 2 < 1 := by
      rcases hz with ⟨u, hu, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hu
      simpa [add_sub_cancel_right] using (sq_lt_one_iff₀ (norm_nonneg u)).2 hu
    rw [← hψ_eq, apply_def] at hz_norm
    have hlin : T.symm ((ψ.denom (φ.apply z))⁻¹ • ψ.num (φ.apply z) - v) =
        (ψ.denom (φ.apply z))⁻¹ • T.symm (ψ.num (φ.apply z) - ψ.denom (φ.apply z) • v) := by
      rw [map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hw_dom,
        one_smul]
    rw [hlin, norm_smul, norm_inv, mul_pow, inv_pow, ← div_eq_inv_mul, div_lt_one hden_pos]
      at hz_norm
    linarith
  · intro hF_neg
    have hden_sq_pos : 0 < ‖ψ.denom w‖ ^ 2 := by
      linarith [sq_nonneg ‖T.symm (ψ.num w - (ψ.denom w) • v)‖]
    have hw_dom : w ∈ ψ.domain := by
      rw [mem_domain_iff]
      exact norm_ne_zero_iff.mp (sq_pos_iff.mp hden_sq_pos)
    obtain ⟨_, hφ_eq⟩ := apply_inv_right hφ hw_dom
    have hlin : T.symm (ψ.apply w - v) =
        (ψ.denom w)⁻¹ • T.symm (ψ.num w - (ψ.denom w) • v) := by
      rw [apply_def, map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul,
        inv_mul_cancel₀ hw_dom, one_smul]
    have hz_norm : ‖T.symm (ψ.apply w - v)‖ ^ 2 < 1 := by
      rw [hlin, norm_smul, norm_inv, mul_pow, inv_pow, ← div_eq_inv_mul, div_lt_one hden_sq_pos]
      linarith
    have hψ_mem : ψ.apply w ∈ (fun z ↦ T z + v) '' Metric.ball 0 1 := by
      refine ⟨T.symm (ψ.apply w - v), ?_, by simp⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz_norm)
    exact ⟨ψ.apply w, hψ_mem, hφ_eq⟩

/-- **Generalized Ellipsoid Preservation Theorem (Cowen–MacCluer / Pilla)**: if `φ` has an
invertible associated matrix (`IsUnit φ.matrix`) and `E` is a generalized ellipsoid whose closure
lies in `φ.domain`, then `φ.apply '' E` is a generalized ellipsoid. -/
theorem image_isGeneralizedEllipsoid {n : ℕ} {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix)
    {E : Set (EuclideanSpace ℂ (Fin n))} (hE : IsGeneralizedEllipsoid E)
    (hdom : closure E ⊆ φ.domain) :
    IsGeneralizedEllipsoid (φ.apply '' E) := by
  rcases hE with ⟨T, v, rfl⟩
  let ψ := φ.inv
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.toEuclideanLin.symm T.symm.toLinearMap
  have hL_eq : ∀ x : EuclideanSpace ℂ (Fin n), WithLp.toLp 2 (L *ᵥ x.ofLp) = T.symm x := fun x ↦ by
    have h := LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply T.symm.toLinearMap) x
    rwa [Matrix.toLpLin_apply] at h
  let M₁ : Matrix (Fin n) (Fin n) ℂ := L * (ψ.A - Matrix.vecMulVec v.ofLp (star ψ.C.ofLp))
  let b₁ : EuclideanSpace ℂ (Fin n) := T.symm (ψ.B - ψ.D • v)
  let Q : Matrix (Fin n) (Fin n) ℂ := M₁ᴴ * M₁ - Matrix.vecMulVec ψ.C.ofLp (star ψ.C.ofLp)
  let p : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (M₁ᴴ *ᵥ b₁.ofLp) - ψ.D • ψ.C
  let c₀ : ℝ := ‖b₁‖ ^ 2 - ‖ψ.D‖ ^ 2
  have hF_eq : ∀ w : EuclideanSpace ℂ (Fin n),
      ‖T.symm (ψ.num w - (ψ.denom w) • v)‖ ^ 2 - ‖ψ.denom w‖ ^ 2 =
        (inner ℂ w (WithLp.toLp 2 (Q *ᵥ w.ofLp))).re + 2 * (inner ℂ w p).re + c₀ := fun w ↦ by
    have hnum_sub : T.symm (ψ.num w - (ψ.denom w) • v) =
        WithLp.toLp 2 (M₁ *ᵥ w.ofLp) + b₁ := by
      have hsplit : ψ.num w - (ψ.denom w) • v =
          (WithLp.toLp 2 (ψ.A *ᵥ w.ofLp) - (inner ℂ ψ.C w) • v) + (ψ.B - ψ.D • v) := by
        rw [num_apply, denom_apply, add_smul]
        abel
      rw [hsplit, map_add, ← mulVec_M₁_aux ψ T v hL_eq w]
    rw [hnum_sub, denom_apply]
    exact quad_expansion_aux M₁ ψ.C b₁ ψ.D w
  have hQ_pos : Q.PosDef := posDef_quad_matrix_aux hφ T v hdom hL_eq
  have hQ_mul_inv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_pos.isUnit)
  let v₀ : EuclideanSpace ℂ (Fin n) := -WithLp.toLp 2 (Q⁻¹ *ᵥ p.ofLp)
  have hQv₀ : WithLp.toLp 2 (Q *ᵥ v₀.ofLp) = -p := by
    ext i
    have hv₀ : v₀.ofLp = -(Q⁻¹ *ᵥ p.ofLp) := rfl
    rw [hv₀, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hQ_mul_inv, Matrix.one_mulVec]
    rfl
  let r : ℝ := (inner ℂ v₀ (WithLp.toLp 2 (Q *ᵥ v₀.ofLp))).re - c₀
  have hcomplete : ∀ w : EuclideanSpace ℂ (Fin n),
      (inner ℂ (w - v₀) (WithLp.toLp 2 (Q *ᵥ (w - v₀).ofLp))).re =
        (inner ℂ w (WithLp.toLp 2 (Q *ᵥ w.ofLp))).re + 2 * (inner ℂ w p).re + c₀ + r := fun w ↦ by
    have hdiff : WithLp.toLp 2 (Q *ᵥ (w - v₀).ofLp) = WithLp.toLp 2 (Q *ᵥ w.ofLp) + p := by
      ext i
      have hwv : (w - v₀).ofLp = w.ofLp + -v₀.ofLp := sub_eq_add_neg _ _
      have hp_eq : p.ofLp = -(Q *ᵥ v₀.ofLp) := by
        simpa using (congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ -x.ofLp) hQv₀).symm
      rw [hwv, Matrix.mulVec_add, Matrix.mulVec_neg]
      simp [hp_eq]
    rw [hdiff, inner_add_right, inner_sub_left, inner_sub_left, Complex.add_re, Complex.sub_re,
      Complex.sub_re]
    have hsymm : (inner ℂ v₀ (WithLp.toLp 2 (Q *ᵥ w.ofLp))).re = -(inner ℂ w p).re := by
      rw [inner_hermitian_mulVec_re hQ_pos.isHermitian v₀ w, hQv₀, inner_neg_right, Complex.neg_re]
    have hv₀p : (inner ℂ v₀ p).re = -(inner ℂ v₀ (WithLp.toLp 2 (Q *ᵥ v₀.ofLp))).re := by
      have hp_eq : p = -WithLp.toLp 2 (Q *ᵥ v₀.ofLp) := by rw [hQv₀, neg_neg]
      rw [hp_eq, inner_neg_right, Complex.neg_re]
    dsimp [r]
    linarith
  have hmem_iff : ∀ w : EuclideanSpace ℂ (Fin n),
      w ∈ φ.apply '' ((fun z ↦ T z + v) '' Metric.ball 0 1) ↔
        (inner ℂ (w - v₀) (WithLp.toLp 2 (Q *ᵥ (w - v₀).ofLp))).re < r := fun w ↦ by
    rw [image_mem_iff_quad_neg_aux hφ T v hdom w, hF_eq, hcomplete]
    constructor <;> intro h <;> linarith
  have hw₁_mem : φ.apply v ∈ φ.apply '' ((fun z ↦ T z + v) '' Metric.ball 0 1) :=
    ⟨v, ⟨0, Metric.mem_ball_self one_pos, by simp⟩, rfl⟩
  have hr_pos : 0 < r := by
    have hlt := (hmem_iff (φ.apply v)).mp hw₁_mem
    have hnonneg : 0 ≤ (inner ℂ (φ.apply v - v₀)
        (WithLp.toLp 2 (Q *ᵥ (φ.apply v - v₀).ofLp))).re := by
      have hinner : star (φ.apply v - v₀).ofLp ⬝ᵥ Q *ᵥ (φ.apply v - v₀).ofLp =
          inner ℂ (φ.apply v - v₀) (WithLp.toLp 2 (Q *ᵥ (φ.apply v - v₀).ofLp)) := by
        simp [dotProduct, PiLp.inner_apply, mul_comm]
      rw [← hinner]
      exact hQ_pos.posSemidef.re_dotProduct_nonneg _
    linarith
  exact isGeneralizedEllipsoid_iff_exists_posDef.mpr ⟨Q, v₀, r, hQ_pos, hr_pos, Set.ext hmem_iff⟩

/-- Every invertible linear fractional map satisfying `‖φ.C‖ < ‖φ.D‖` maps the open unit ball
to a generalized ellipsoid. -/
theorem image_ball_isGeneralizedEllipsoid {n : ℕ} {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hCD : ‖φ.C‖ < ‖φ.D‖) :
    IsGeneralizedEllipsoid (φ.apply '' Metric.ball 0 1) :=
  image_isGeneralizedEllipsoid hφ isGeneralizedEllipsoid_ball <| by
    rw [closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero, poleFree_closedBall_iff]
    exact hCD

/-- Every invertible linear fractional map mapping the open unit ball into itself maps the open
unit ball to a generalized ellipsoid. -/
theorem image_isGeneralizedEllipsoid_of_mapsTo_ball {n : ℕ} {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hmap : Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)) :
    IsGeneralizedEllipsoid (φ.apply '' Metric.ball 0 1) :=
  image_ball_isGeneralizedEllipsoid hφ (norm_C_lt_norm_D_of_mapsTo_ball hφ hmap)

end EllipsoidPreservation

/-! ### Section 4 Proof-Structure Maps and Quadratic Pullback Identities -/

section SectionFour

/-- Every reflection maps every generalized ellipsoid whose closure lies in its domain to a
generalized ellipsoid. -/
theorem IsReflection.image_isGeneralizedEllipsoid {n : ℕ} {φ : LinearFractionalMap n}
    (hφ : φ.IsReflection) {E : Set (EuclideanSpace ℂ (Fin n))}
    (hE : IsGeneralizedEllipsoid E) (hdom : closure E ⊆ φ.domain) :
    IsGeneralizedEllipsoid (φ.apply '' E) :=
  LinearFractionalMap.image_isGeneralizedEllipsoid hφ.isUnit_matrix hE hdom

/-- Affine evaluation formula for a multi-linear map. -/
theorem IsMultiLinear.apply_eq {n : ℕ} {φ : LinearFractionalMap n} (hmulti : φ.IsMultiLinear)
    (z : EuclideanSpace ℂ (Fin n)) :
    φ.apply z = WithLp.toLp 2 ((φ.D⁻¹ • φ.A) *ᵥ z.ofLp) + φ.D⁻¹ • φ.B := by
  ext i
  simp [apply_def, num_apply, denom_apply, hmulti.1, Matrix.smul_mulVec]

/-- An invertible multi-linear map has an invertible linear part `φ.A`. -/
theorem IsMultiLinear.isUnit_A_of_isUnit_matrix {n : ℕ} {φ : LinearFractionalMap n}
    (hmulti : φ.IsMultiLinear) (hφ : IsUnit φ.matrix) : IsUnit φ.A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : φ.A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hmul : φ.matrix *ᵥ Sum.elim (x - y) (fun _ ↦ 0) = 0 := by
    ext (i | ⟨⟩)
    · simpa [matrix_def, Matrix.mulVec, dotProduct] using congr_fun hsub i
    · simp [matrix_def, Matrix.mulVec, dotProduct, hmulti.1]
  have hzero := (Matrix.mulVec_injective_iff_isUnit.mpr hφ)
    (hmul.trans (Matrix.mulVec_zero _).symm)
  exact sub_eq_zero.mp (funext fun i ↦ congr_fun hzero (Sum.inl i))

/-- Multi-linear maps with invertible associated matrices preserve generalized ellipsoids
unconditionally (with no extra domain hypothesis). -/
theorem IsMultiLinear.image_isGeneralizedEllipsoid {n : ℕ} {φ : LinearFractionalMap n}
    (hmulti : φ.IsMultiLinear) (hφ : IsUnit φ.matrix) {E : Set (EuclideanSpace ℂ (Fin n))}
    (hE : IsGeneralizedEllipsoid E) :
    IsGeneralizedEllipsoid (φ.apply '' E) := by
  have hdet : (φ.D⁻¹ • φ.A).det ≠ 0 :=
    det_smul_ne_zero (inv_ne_zero hmulti.2) (hmulti.isUnit_A_of_isUnit_matrix hφ)
  let S : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    ((φ.D⁻¹ • φ.A).toEuclideanCLE hdet).toLinearEquiv
  have happly : φ.apply = fun z ↦ S z + φ.D⁻¹ • φ.B := by
    funext z
    rw [hmulti.apply_eq]
    congr 1
    exact (Matrix.toEuclideanCLE_apply _ hdet z).symm
  rw [happly]
  exact hE.image_affine S (φ.D⁻¹ • φ.B)

/-- Real-and-imaginary norm-squared expansion of a multi-linear affine expression
$\sum_j |\beta_j + \sum_k \alpha_{jk} z_k|^2$ from Section 4. -/
theorem multiLinear_normSq_eq {n m : ℕ} (α : Fin m → Fin n → ℂ) (β : Fin m → ℂ)
    (z : Fin n → ℂ) :
    ∑ j, ‖β j + ∑ k, α j k * z k‖ ^ 2 =
      ∑ j, ((β j).re + ∑ k, ((α j k).re * (z k).re - (α j k).im * (z k).im)) ^ 2 +
        ∑ j, ((β j).im + ∑ k, ((α j k).im * (z k).re + (α j k).re * (z k).im)) ^ 2 := by
  have hsum_re : ∀ s : Finset (Fin n), ∀ f : Fin n → ℂ, (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re := by
    intro s f; induction s using Finset.cons_induction <;> simp [*]
  have hsum_im : ∀ s : Finset (Fin n), ∀ f : Fin n → ℂ, (∑ k ∈ s, f k).im = ∑ k ∈ s, (f k).im := by
    intro s f; induction s using Finset.cons_induction <;> simp [*]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    hsum_re, hsum_im]
  simp only [Complex.mul_re, Complex.mul_im]
  simp_rw [add_comm ((α j _).re * (z _).im)]
  ring

/-- Canonical Section 4 coordinate inversion on $\mathbb{C}^{n+1}$:
$z \mapsto (z_1 / z_{n+1}, \dots, z_n / z_{n+1}, 1 / z_{n+1})$. -/
def coordInversion (n : ℕ) : LinearFractionalMap (n + 1) where
  A := Matrix.diagonal (Fin.lastCases 0 (fun _ ↦ 1))
  B := EuclideanSpace.single (Fin.last n) 1
  C := EuclideanSpace.single (Fin.last n) 1
  D := 0

/-- Unfolded definition of `LinearFractionalMap.coordInversion`. -/
theorem coordInversion_def (n : ℕ) :
    coordInversion n =
      { A := Matrix.diagonal (Fin.lastCases 0 (fun _ ↦ 1))
        B := EuclideanSpace.single (Fin.last n) 1
        C := EuclideanSpace.single (Fin.last n) 1
        D := 0 } := rfl

/-- Denominator evaluation for `LinearFractionalMap.coordInversion`. -/
theorem coordInversion_denom (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1))) :
    (coordInversion n).denom z = z (Fin.last n) := by
  simp [coordInversion_def, denom_apply, EuclideanSpace.inner_single_left]

/-- Domain membership characterization for `LinearFractionalMap.coordInversion`. -/
theorem mem_domain_coordInversion_iff (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1))) :
    z ∈ (coordInversion n).domain ↔ z (Fin.last n) ≠ 0 := by
  rw [mem_domain_iff, coordInversion_denom]

@[simp]
theorem coordInversion_apply_castSucc (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1))) (i : Fin n) :
    (coordInversion n).apply z i.castSucc = z i.castSucc / z (Fin.last n) := by
  rw [apply_def, PiLp.smul_apply, coordInversion_denom, num_apply, PiLp.add_apply]
  simp [coordInversion_def, Matrix.mulVec_diagonal, Fin.castSucc_ne_last, div_eq_inv_mul]

@[simp]
theorem coordInversion_apply_last (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1))) :
    (coordInversion n).apply z (Fin.last n) = (z (Fin.last n))⁻¹ := by
  rw [apply_def, PiLp.smul_apply, coordInversion_denom, num_apply, PiLp.add_apply]
  simp [coordInversion_def, Matrix.mulVec_diagonal]

/-- The coordinate inversion is an involution under `LinearFractionalMap.comp`. -/
@[simp]
theorem coordInversion_comp_self (n : ℕ) :
    (coordInversion n).comp (coordInversion n) = LinearFractionalMap.id (n + 1) := by
  rw [← ofMatrix_matrix ((coordInversion n).comp (coordInversion n)), matrix_comp,
    ← ofMatrix_matrix (LinearFractionalMap.id (n + 1)), matrix_id]
  congr 1
  ext (i | ⟨⟩) (j | ⟨⟩)
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp [matrix_def, coordInversion_def, Matrix.one_apply, Matrix.diagonal_apply,
        Fin.castSucc_ne_last]
    · simp [matrix_def, coordInversion_def, Matrix.diagonal_apply, Fin.castSucc_ne_last]
    · simp [matrix_def, coordInversion_def, Matrix.diagonal_apply, (Fin.castSucc_ne_last _).symm]
    · simp [matrix_def, coordInversion_def, Matrix.diagonal_apply, Fin.castSucc_ne_last]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      simp [matrix_def, coordInversion_def, Matrix.diagonal_apply, Fin.castSucc_ne_last]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl <;>
      simp [matrix_def, coordInversion_def, Matrix.diagonal_apply, Fin.castSucc_ne_last]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    simp [matrix_def, coordInversion_def, Fin.castSucc_ne_last]

/-- The associated matrix of `coordInversion n` is invertible. -/
theorem isUnit_matrix_coordInversion (n : ℕ) : IsUnit (coordInversion n).matrix := by
  refine IsUnit.of_mul_eq_one (coordInversion n).matrix ?_
  rw [← matrix_comp, coordInversion_comp_self, matrix_id]

private lemma normSq_mul_div_re {z w : ℂ} (hw : w ≠ 0) :
    ‖w‖ ^ 2 * (z / w).re = (z * starRingEnd ℂ w).re := by
  have hw_sq : (‖w‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hdiv : z / w = (z * starRingEnd ℂ w) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hw (Complex.ofReal_ne_zero.mpr hw_sq),
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj w]
    ring
  rw [hdiv, Complex.div_ofReal_re, mul_div_cancel₀ _ hw_sq]

private lemma normSq_mul_div_im {z w : ℂ} (hw : w ≠ 0) :
    ‖w‖ ^ 2 * (z / w).im = (z * starRingEnd ℂ w).im := by
  have hw_sq : (‖w‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hdiv : z / w = (z * starRingEnd ℂ w) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hw (Complex.ofReal_ne_zero.mpr hw_sq),
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj w]
    ring
  rw [hdiv, Complex.div_ofReal_im, mul_div_cancel₀ _ hw_sq]

/-- Clearing `‖z (Fin.last n)‖ ^ 2` in the Section 4 quadratic pullback along
`coordInversion n` on `{z | z (Fin.last n) ≠ 0}`. -/
theorem coordInversion_quad_mul_normSq (n : ℕ) (α β γ : Fin (n + 1) → ℝ) (δ : ℝ)
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z (Fin.last n) ≠ 0) :
    ‖z (Fin.last n)‖ ^ 2 *
        (∑ i, α i * ‖(coordInversion n).apply z i‖ ^ 2 +
          ∑ i, β i * ((coordInversion n).apply z i).re +
          ∑ i, γ i * ((coordInversion n).apply z i).im + δ) =
      ∑ i : Fin n, α i.castSucc * ‖z i.castSucc‖ ^ 2 + α (Fin.last n) +
        ∑ i : Fin n, β i.castSucc * (z i.castSucc * starRingEnd ℂ (z (Fin.last n))).re +
        β (Fin.last n) * (starRingEnd ℂ (z (Fin.last n))).re +
        ∑ i : Fin n, γ i.castSucc * (z i.castSucc * starRingEnd ℂ (z (Fin.last n))).im +
        γ (Fin.last n) * (starRingEnd ℂ (z (Fin.last n))).im +
        δ * ‖z (Fin.last n)‖ ^ 2 := by
  have hw_sq : ‖z (Fin.last n)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [coordInversion_apply_castSucc, coordInversion_apply_last, norm_div, norm_inv,
    div_pow, inv_pow, mul_add, Finset.mul_sum]
  have h1 : ∑ i : Fin n, ‖z (Fin.last n)‖ ^ 2 *
      (α i.castSucc * (‖z i.castSucc‖ ^ 2 / ‖z (Fin.last n)‖ ^ 2)) =
      ∑ i : Fin n, α i.castSucc * ‖z i.castSucc‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by field_simp [hw_sq]
  have h2 : ‖z (Fin.last n)‖ ^ 2 * (α (Fin.last n) * (‖z (Fin.last n)‖ ^ 2)⁻¹) =
      α (Fin.last n) := by field_simp [hw_sq]
  have h3 : ∑ i : Fin n,
      ‖z (Fin.last n)‖ ^ 2 * (β i.castSucc * (z i.castSucc / z (Fin.last n)).re) =
      ∑ i : Fin n, β i.castSucc * (z i.castSucc * starRingEnd ℂ (z (Fin.last n))).re :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, normSq_mul_div_re hz]
  have h4 : ‖z (Fin.last n)‖ ^ 2 * (β (Fin.last n) * (z (Fin.last n))⁻¹.re) =
      β (Fin.last n) * (starRingEnd ℂ (z (Fin.last n))).re := by
    rw [mul_left_comm]; simpa using congrArg (β (Fin.last n) * ·) (normSq_mul_div_re (z := 1) hz)
  have h5 : ∑ i : Fin n,
      ‖z (Fin.last n)‖ ^ 2 * (γ i.castSucc * (z i.castSucc / z (Fin.last n)).im) =
      ∑ i : Fin n, γ i.castSucc * (z i.castSucc * starRingEnd ℂ (z (Fin.last n))).im :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, normSq_mul_div_im hz]
  have h6 : ‖z (Fin.last n)‖ ^ 2 * (γ (Fin.last n) * (z (Fin.last n))⁻¹.im) =
      γ (Fin.last n) * (starRingEnd ℂ (z (Fin.last n))).im := by
    rw [mul_left_comm]; simpa using congrArg (γ (Fin.last n) * ·) (normSq_mul_div_im (z := 1) hz)
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Real-and-imaginary coordinate expansion of the cleared quadratic form in Section 4. -/
theorem coordInversion_quad_mul_normSq_re_im (n : ℕ) (α β γ : Fin (n + 1) → ℝ) (δ : ℝ)
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z (Fin.last n) ≠ 0) :
    ‖z (Fin.last n)‖ ^ 2 *
        (∑ i, α i * ‖(coordInversion n).apply z i‖ ^ 2 +
          ∑ i, β i * ((coordInversion n).apply z i).re +
          ∑ i, γ i * ((coordInversion n).apply z i).im + δ) =
      ∑ i : Fin n, α i.castSucc * ‖z i.castSucc‖ ^ 2 + α (Fin.last n) +
        ∑ i : Fin n, β i.castSucc * ((z i.castSucc).re * (z (Fin.last n)).re) +
        ∑ i : Fin n, β i.castSucc * ((z i.castSucc).im * (z (Fin.last n)).im) +
        β (Fin.last n) * (z (Fin.last n)).re +
        ∑ i : Fin n, γ i.castSucc * ((z i.castSucc).im * (z (Fin.last n)).re) -
        ∑ i : Fin n, γ i.castSucc * ((z i.castSucc).re * (z (Fin.last n)).im) -
        γ (Fin.last n) * (z (Fin.last n)).im +
        δ * ‖z (Fin.last n)‖ ^ 2 := by
  rw [coordInversion_quad_mul_normSq n α β γ δ hz]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_add, mul_sub,
    mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The Section 4 coordinate inversion maps every generalized ellipsoid `E` with
`∀ z ∈ closure E, z (Fin.last n) ≠ 0` to a generalized ellipsoid. -/
theorem coordInversion_image_isGeneralizedEllipsoid (n : ℕ)
    {E : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hE : IsGeneralizedEllipsoid E)
    (hdom : ∀ z ∈ closure E, z (Fin.last n) ≠ 0) :
    IsGeneralizedEllipsoid ((coordInversion n).apply '' E) :=
  image_isGeneralizedEllipsoid (isUnit_matrix_coordInversion n) hE fun z hz ↦ by
    rw [mem_domain_coordInversion_iff]
    exact hdom z hz

end SectionFour

end LinearFractionalMap

/-! ### Concrete `Fin 2` Non-Vacuity Witnesses -/

section ConcreteWitness

private lemma finTwo_normSq_lt_one_iff {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ Metric.ball 0 1 ↔ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mpr (by simpa using h)
    rwa [Real.sq_sqrt (by positivity), one_pow] at hsq
  · have hsqrt := Real.sqrt_lt_sqrt (by positivity) h
    rw [Real.sqrt_one] at hsqrt
    simpa using hsqrt

private noncomputable def examplePhiTargetLin :
    EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  (M.toEuclideanCLE hdet).toLinearEquiv

private lemma examplePhiTargetLin_apply (u : EuclideanSpace ℂ (Fin 2)) :
    examplePhiTargetLin u =
      WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ) * u 0, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u 1] := by
  ext i
  fin_cases i <;>
    simp [examplePhiTargetLin, Matrix.toEuclideanCLE_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]

private lemma examplePhiTargetLin_symm_apply (w : EuclideanSpace ℂ (Fin 2)) :
    examplePhiTargetLin.symm w =
      WithLp.toLp 2 ![((2 : ℝ) : ℂ) * w 0, ((Real.sqrt 2 : ℝ) : ℂ) * w 1] := by
  apply examplePhiTargetLin.injective
  rw [LinearEquiv.apply_symm_apply, examplePhiTargetLin_apply]
  ext i
  fin_cases i
  · simp
  · have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      norm_cast
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
    dsimp
    rw [← mul_assoc, hsq, one_mul]

private noncomputable def examplePhiTargetCenter : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 0]

private lemma examplePhi_ball_denom_ne {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : -z 0 + 3 ≠ 0 := by
  have hz' := examplePhi_closedBall_subset_domain (Metric.ball_subset_closedBall hz)
  rw [LinearFractionalMap.mem_domain_iff, examplePhi_denom] at hz'
  exact hz'

/-- Exact affine-ellipsoid formula for `examplePhi.apply '' Metric.ball 0 1` in $\mathbb{C}^2$:
it equals `(fun z ↦ T z + v) '' Metric.ball 0 1` with `T ≠ LinearEquiv.refl ℂ _` and
`v = (1 / 2, 0) ≠ 0`. -/
theorem examplePhi_image_ball_eq :
    ∃ (T : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (v : EuclideanSpace ℂ (Fin 2)),
      T ≠ LinearEquiv.refl ℂ _ ∧ v ≠ 0 ∧
        examplePhi.apply '' Metric.ball 0 1 = (fun z ↦ T z + v) '' Metric.ball 0 1 := by
  refine ⟨examplePhiTargetLin, examplePhiTargetCenter, ?_, ?_, ?_⟩
  · intro hT
    have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0)
      (LinearEquiv.congr_fun hT (WithLp.toLp 2 ![1, 0]))
    rw [examplePhiTargetLin_apply] at h0
    simp at h0
  · intro hv
    have hv0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hv
    simp [examplePhiTargetCenter] at hv0
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz_norm : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 := finTwo_normSq_lt_one_iff.mp hz
      have hden_ne : -z 0 + 3 ≠ 0 := examplePhi_ball_denom_ne hz
      have hden_pos : 0 < ‖-z 0 + 3‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
      refine ⟨examplePhiTargetLin.symm (examplePhi.apply z - examplePhiTargetCenter), ?_, by simp⟩
      rw [finTwo_normSq_lt_one_iff, examplePhiTargetLin_symm_apply]
      have hfst : ((2 : ℝ) : ℂ) * (examplePhi.apply z 0 - examplePhiTargetCenter 0) =
          (3 * z 0 - 1) / (-z 0 + 3) := by
        simp [examplePhiTargetCenter, examplePhi_apply_fst]
        field_simp [hden_ne]
        ring
      have hsnd : ((Real.sqrt 2 : ℝ) : ℂ) * (examplePhi.apply z 1 - examplePhiTargetCenter 1) =
          (2 * ((Real.sqrt 2 : ℝ) : ℂ) * z 1) / (-z 0 + 3) := by
        simp [examplePhiTargetCenter, examplePhi_apply_snd]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      rw [hfst, hsnd, norm_div, norm_div, div_pow, div_pow, ← add_div, div_lt_one hden_pos]
      have hnum2 : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * z 1‖ ^ 2 = 8 * ‖z 1‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      have hid : ‖-z 0 + 3‖ ^ 2 - (‖3 * z 0 - 1‖ ^ 2 + 8 * ‖z 1‖ ^ 2) =
          8 * (1 - (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.mul_re, Complex.mul_im]
        norm_num; ring
      rw [hnum2]; linarith
    · rintro ⟨u, hu, rfl⟩
      have hu_sq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 < 1 := finTwo_normSq_lt_one_iff.mp hu
      let w := examplePhiTargetLin u + examplePhiTargetCenter
      have hw0_eq : w 0 = ((1 / 2 : ℝ) : ℂ) * u 0 + 1 / 2 := by
        simp [w, examplePhiTargetLin_apply, examplePhiTargetCenter]
      have hw1_eq : w 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u 1 := by
        simp [w, examplePhiTargetLin_apply, examplePhiTargetCenter]
      have hw_quad : 4 * ‖w 0 - 1 / 2‖ ^ 2 + 2 * ‖w 1‖ ^ 2 < 1 := by
        rw [hw0_eq, add_sub_cancel_right, hw1_eq, norm_mul, norm_mul,
          Complex.norm_of_nonneg (by norm_num),
          Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, mul_pow,
          inv_pow, Real.sq_sqrt (by norm_num)]
        linarith
      have hw_den : w 0 + 1 ≠ 0 := by
        intro h0
        rw [eq_neg_of_add_eq_zero_left h0] at hw_quad
        norm_num at hw_quad
        linarith [sq_nonneg ‖w 1‖]
      let z : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(3 * w 0 - 1) / (w 0 + 1), 2 * w 1 / (w 0 + 1)]
      have hz_mem : z ∈ Metric.ball 0 1 := by
        rw [finTwo_normSq_lt_one_iff]
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, div_pow, ← add_div,
          div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hw_den))]
        have hnum2 : ‖2 * w 1‖ ^ 2 = 4 * ‖w 1‖ ^ 2 := by
          rw [norm_mul, Complex.norm_ofNat, mul_pow]; norm_num
        have hid : ‖w 0 + 1‖ ^ 2 - (‖3 * w 0 - 1‖ ^ 2 + 4 * ‖w 1‖ ^ 2) =
            2 * (1 - (4 * ‖w 0 - 1 / 2‖ ^ 2 + 2 * ‖w 1‖ ^ 2)) := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
          norm_num; ring
        rw [hnum2]; linarith
      refine ⟨z, hz_mem, ?_⟩
      ext i
      fin_cases i <;> dsimp
      · rw [examplePhi_apply_fst]
        simp only [z, Matrix.cons_val_zero]
        change _ = w 0
        field_simp [hw_den]; ring
      · rw [examplePhi_apply_snd]
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
        change _ = w 1
        field_simp [hw_den]; ring

/-- `examplePhi.apply '' Metric.ball 0 1` is a generalized ellipsoid in $\mathbb{C}^2$. -/
theorem examplePhi_image_ball_isGeneralizedEllipsoid :
    IsGeneralizedEllipsoid (examplePhi.apply '' Metric.ball 0 1) :=
  LinearFractionalMap.image_ball_isGeneralizedEllipsoid isUnit_examplePhi_matrix
    ((examplePhi.poleFree_closedBall_iff).mp examplePhi_closedBall_subset_domain)

/-- `examplePhi` maps the open unit ball in $\mathbb{C}^2$ into itself. -/
theorem examplePhi_mapsTo_ball :
    Set.MapsTo examplePhi.apply (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 := finTwo_normSq_lt_one_iff.mp hz
  have hden_ne : -z 0 + 3 ≠ 0 := examplePhi_ball_denom_ne hz
  rw [finTwo_normSq_lt_one_iff, examplePhi_apply_fst, examplePhi_apply_snd, norm_div, norm_div,
    div_pow, div_pow, ← add_div, div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hden_ne))]
  have hnum2 : ‖2 * z 1‖ ^ 2 = 4 * ‖z 1‖ ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat, mul_pow]; norm_num
  have hid : ‖-z 0 + 3‖ ^ 2 - (‖z 0 + 1‖ ^ 2 + 4 * ‖z 1‖ ^ 2) =
      4 * (1 - (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) + 4 * ((1 - (z 0).re) ^ 2 + (z 0).im ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im]
    norm_num; ring
  have hnonneg : 0 ≤ (1 - (z 0).re) ^ 2 + (z 0).im ^ 2 := by positivity
  rw [hnum2]; linarith

/-- Non-vacuity `Fin 2` witness for `LinearFractionalMap.image_isGeneralizedEllipsoid` on a
non-ball generalized ellipsoid `E = (fun z ↦ T z + v) '' Metric.ball 0 1` with `T ≠ 1` and
`v ≠ 0`. -/
theorem exists_image_nonBall_ellipsoid_fin_two :
    ∃ (φ : LinearFractionalMap 2)
      (T : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (v : EuclideanSpace ℂ (Fin 2)),
      IsUnit φ.matrix ∧ T ≠ LinearEquiv.refl ℂ _ ∧ v ≠ 0 ∧
        closure ((fun z ↦ T z + v) '' Metric.ball 0 1) ⊆ φ.domain ∧
        IsGeneralizedEllipsoid (φ.apply '' ((fun z ↦ T z + v) '' Metric.ball 0 1)) := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 8, 0]
  have hT_ne : examplePhiTargetLin ≠ LinearEquiv.refl ℂ _ := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0)
      (LinearEquiv.congr_fun h (WithLp.toLp 2 ![1, 0]))
    rw [examplePhiTargetLin_apply] at h0
    simp at h0
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
    simp [v] at h0
  have hcl :
      closure ((fun z ↦ examplePhiTargetLin z + v) '' Metric.ball 0 1) ⊆ examplePhi.domain := by
    rw [IsGeneralizedEllipsoid.closure_eq examplePhiTargetLin v]
    refine Set.Subset.trans ?_ examplePhi_closedBall_subset_domain
    rintro - ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hu_sq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two] at hu
      have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mpr (by simpa using hu)
      rwa [Real.sq_sqrt (by positivity), one_pow] at hsq
    have hTu_le : ‖examplePhiTargetLin u‖ ≤ 3 / 4 := by
      rw [examplePhiTargetLin_apply, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      have hsq : ‖((1 / 2 : ℝ) : ℂ) * u 0‖ ^ 2 +
          ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u 1‖ ^ 2 ≤ (3 / 4) ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by norm_num),
          Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, mul_pow,
          inv_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num)] at hsqrt
      simpa using hsqrt
    have hv_le : ‖v‖ = 1 / 8 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp [v]
    calc ‖examplePhiTargetLin u + v‖ ≤ ‖examplePhiTargetLin u‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 3 / 4 + 1 / 8 := add_le_add hTu_le hv_le.le
      _ ≤ 1 := by norm_num
  exact ⟨examplePhi, examplePhiTargetLin, v, isUnit_examplePhi_matrix, hT_ne, hv_ne, hcl,
    LinearFractionalMap.image_isGeneralizedEllipsoid isUnit_examplePhi_matrix
      ⟨examplePhiTargetLin, v, rfl⟩ hcl⟩

end ConcreteWitness

end

end Papers.arxiv_2310_00787
