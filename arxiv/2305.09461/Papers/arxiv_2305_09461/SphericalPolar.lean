module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2305_09461.LocallyCompactHaar
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Topology.Algebra.OrthogonalGroup

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Orthogonal group transitivity and product polar coordinates

This module develops the spherical symmetry and product-space polar-coordinate formulas used in
Sections 1, 3, and 4 of Li–Fu–Hang (*Sharp constants for a class of linear integral operators on
higher-dimensional product spaces*, `arXiv:2305.09461`).

## Main declarations

* `orthLinearIsometryEquiv` and `specialOrthLinearIsometryEquiv`: linear isometric equivalences of
  `EuclideanSpace ℝ (Fin d)` induced by elements of `Matrix.orthogonalGroup (Fin d) ℝ` and
  `Matrix.specialOrthogonalGroup (Fin d) ℝ`.
* `exists_orthogonalGroup_sphere_eq` and `exists_specialOrthogonalGroup_sphere_eq`: transitivity of
  `O(d)` on `S^{d-1}` for all `d ≥ 1` and of `SO(d)` on `S^{d-1}` for all `d ≥ 2`.
* `lintegral_toSphere_orth_comp` and `integral_toSphere_orth_comp`: orthogonal invariance of the
  spherical surface measure `volume.toSphere` on `S^{d-1}`.
* `toSphere_real_univ_euclidean`: the surface area formula
  `ω_{d-1} = 2 π^{d/2} / Γ(d/2)` for `d ≥ 1`.
* `ProdSpace`, `prodVolume`, `prodSphereMeasure`, `lintegral_prodVolume_eq_prodSphere_multHaarPi`,
  `lintegral_prodVolume_eq_multHaarPi_prodSphere`, and `integral_prodVolume_of_nonneg`:
  multi-factor polar-coordinate integration on `∏ i : Fin m, ℝ^{n_i}` decomposed into
  `∏ i : Fin m, S^{n_i - 1}` and `(0, ∞)^m` equipped with `multHaarPi m`.

## Source correspondence

* Section 1, Lemma `lem:main_1` (eq. `(11)`), and Section 3, eqs. `(main_11)`, `(17)`, `(main_27)`:
  spherical invariance under `O(nᵢ)` (`nᵢ ≥ 1`) and `SO(nᵢ)` (`nᵢ ≥ 2`), and multi-factor polar
  coordinates.
* Section 4, eqs. `(425)`, `(448)`: unit sphere surface area `ω_{nᵢ - 1} = 2 π^{nᵢ/2} / Γ(nᵢ/2)`.
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2305_09461

section OrthogonalSphereAction

/-- Canonical unit vector `e₁ = (1, 0, …, 0)` on `S^{d-1}` for `d ≥ 1`. -/
noncomputable def unitBasisZero {d : ℕ} (hd : 1 ≤ d) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

@[simp]
theorem coe_unitBasisZero {d : ℕ} (hd : 1 ≤ d) :
    (unitBasisZero hd : EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single ⟨0, hd⟩ 1 :=
  rfl

/-- Linear isometric equivalence of `EuclideanSpace ℝ (Fin d)` induced by an orthogonal matrix
`R ∈ O(d)`. -/
noncomputable def orthLinearIsometryEquiv {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (R.1 *ᵥ WithLp.ofLp x)
  invFun x := WithLp.toLp 2 ((R⁻¹).1 *ᵥ WithLp.ofLp x)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]
  left_inv x := by
    ext i
    have hmul : (R⁻¹).1 * R.1 = 1 := Subtype.ext_iff.mp (inv_mul_cancel R)
    simp only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  right_inv x := by
    ext i
    have hmul : R.1 * (R⁻¹).1 = 1 := Subtype.ext_iff.mp (mul_inv_cancel R)
    simp only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  norm_map' x := by
    have horth : R.1ᵀ * R.1 = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      exact Unitary.coe_star_mul_self R
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← EuclideanSpace.dotProduct_ofLp_self, ← EuclideanSpace.dotProduct_ofLp_self]
    change (R.1 *ᵥ WithLp.ofLp x) ⬝ᵥ (R.1 *ᵥ WithLp.ofLp x) = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x
    simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]

@[simp]
theorem orthLinearIsometryEquiv_apply {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthLinearIsometryEquiv R x = WithLp.toLp 2 (R.1 *ᵥ WithLp.ofLp x) :=
  rfl

@[simp]
theorem orthLinearIsometryEquiv_symm_apply {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (orthLinearIsometryEquiv R).symm x = orthLinearIsometryEquiv R⁻¹ x :=
  rfl

/-- Measurable equivalence on the unit sphere `S^{d-1}` induced by an orthogonal matrix
`R ∈ O(d)`. -/
noncomputable def orthSphereEquiv {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ᵐ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun u := ⟨orthLinearIsometryEquiv R u.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere u⟩
  invFun u := ⟨orthLinearIsometryEquiv R⁻¹ u.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere u⟩
  left_inv u := Subtype.ext ((orthLinearIsometryEquiv R).symm_apply_apply u.1)
  right_inv u := Subtype.ext ((orthLinearIsometryEquiv R).apply_symm_apply u.1)
  measurable_toFun :=
    (orthLinearIsometryEquiv R).continuous.measurable.subtype_map fun x hx => by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx
  measurable_invFun :=
    (orthLinearIsometryEquiv R⁻¹).continuous.measurable.subtype_map fun x hx => by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx

@[simp]
theorem coe_orthSphereEquiv_apply {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (orthSphereEquiv R u : EuclideanSpace ℝ (Fin d)) = orthLinearIsometryEquiv R u.1 :=
  rfl

/-- Linear isometric equivalence induced by a special orthogonal matrix `R ∈ SO(d)`. -/
noncomputable def specialOrthLinearIsometryEquiv {d : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  orthLinearIsometryEquiv ⟨R.1, R.2.1⟩

@[simp]
theorem specialOrthLinearIsometryEquiv_apply {d : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    specialOrthLinearIsometryEquiv R x = WithLp.toLp 2 (R.1 *ᵥ WithLp.ofLp x) :=
  rfl

/-- **Transitivity of `SO(d)` on `S^{d-1}` for `d ≥ 2`**: for any two unit vectors `b, y ∈ S^{d-1}`
in dimension `d ≥ 2`, there exists `R ∈ SO(d)` mapping `b` to `y`. -/
theorem exists_specialOrthogonalGroup_sphere_eq {d : ℕ} (hd : 2 ≤ d)
    (b y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin d) ℝ,
      specialOrthLinearIsometryEquiv R b.1 = y.1 := by
  by_cases hne : y ≠ -b
  · refine ⟨TauCeti.sphereRotation b y, ?_⟩
    ext i
    exact congr_fun (TauCeti.sphereRotation_mulVec hne) i
  · push Not at hne
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let v : EuclideanSpace ℝ (Fin d) :=
      (b.1 i1) • EuclideanSpace.single i0 1 - (b.1 i0) • EuclideanSpace.single i1 1
    have hv_norm_sq : ‖v‖ ^ 2 = (b.1 i0) ^ 2 + (b.1 i1) ^ 2 := by
      have horth : @inner ℝ _ _
          ((b.1 i1) • EuclideanSpace.single i0 (1 : ℝ))
          ((b.1 i0) • EuclideanSpace.single i1 (1 : ℝ)) = 0 := by
        simp [inner_smul_left, inner_smul_right, hi01]
      rw [norm_sub_sq_real, horth, norm_smul, norm_smul,
        PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    let u_raw : EuclideanSpace ℝ (Fin d) :=
      if v = 0 then EuclideanSpace.single i0 1 else (‖v‖⁻¹) • v
    have hu_norm : ‖u_raw‖ = 1 := by
      dsimp only [u_raw]
      split_ifs with hv0
      · rw [PiLp.norm_single, norm_one]
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    let w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨u_raw, mem_sphere_zero_iff_norm.mpr hu_norm⟩
    have hinner_bw : @inner ℝ _ _ b.1 w.1 = 0 := by
      dsimp only [w, u_raw]
      split_ifs with hv0
      · have hv_sq0 : (b.1 i0) ^ 2 + (b.1 i1) ^ 2 = 0 := by
          rw [← hv_norm_sq, hv0, norm_zero]; norm_num
        have hbi0 : b.1 i0 = 0 := by nlinarith [sq_nonneg (b.1 i0), sq_nonneg (b.1 i1)]
        rw [EuclideanSpace.inner_single_right]
        simp [hbi0]
      · rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
          EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
        simp only [starRingEnd_apply, star_trivial, one_mul]
        ring
    have hw_ne_neg_b : w ≠ -b := by
      intro hwb
      have h1 : @inner ℝ _ _ b.1 w.1 = -1 := by
        have hcoe : (w : EuclideanSpace ℝ (Fin d)) = -b.1 := congrArg Subtype.val hwb
        rw [hcoe, inner_neg_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere b, one_pow]
      linarith
    have hnegb_ne_neg_w : -b ≠ -w := by
      intro h
      have hbw : b = w := neg_inj.mp h
      have h1 : @inner ℝ _ _ b.1 w.1 = 1 := by
        have hcoe : (w : EuclideanSpace ℝ (Fin d)) = b.1 := congrArg Subtype.val hbw.symm
        rw [hcoe, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow]
      linarith
    let R1 := TauCeti.sphereRotation b w
    let R2 := TauCeti.sphereRotation w (-b)
    refine ⟨R2 * R1, ?_⟩
    rw [hne]
    ext i
    have h1 : (R1.1 *ᵥ WithLp.ofLp b.1) = WithLp.ofLp w.1 :=
      TauCeti.sphereRotation_mulVec hw_ne_neg_b
    have h2 : (R2.1 *ᵥ WithLp.ofLp w.1) = WithLp.ofLp ((-b : sphere _ 1).1) :=
      TauCeti.sphereRotation_mulVec hnegb_ne_neg_w
    simp only [specialOrthLinearIsometryEquiv_apply, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      h1, h2, WithLp.ofLp_toLp]

/-- **Transitivity of `O(d)` on `S^{d-1}` for all `d ≥ 1`**: for any two unit vectors
`b, y ∈ S^{d-1}`, there exists `R ∈ O(d)` mapping `b` to `y`. -/
theorem exists_orthogonalGroup_sphere_eq {d : ℕ} (hd : 1 ≤ d)
    (b y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ R : Matrix.orthogonalGroup (Fin d) ℝ,
      orthLinearIsometryEquiv R b.1 = y.1 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hb_sq : (b.1 0) ^ 2 = 1 := by
      have hn : ‖b.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hn
      exact hn
    have hy_sq : (y.1 0) ^ 2 = 1 := by
      have hn : ‖y.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hn
      exact hn
    have hcases : y.1 0 = b.1 0 ∨ y.1 0 = -(b.1 0) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hy_sq.trans hb_sq.symm)
    rcases hcases with hpos | hneg
    · refine ⟨1, ?_⟩
      ext i; fin_cases i
      simp [hpos]
    · have hneg_mem : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
        rw [Unitary.mem_iff]
        simp
      refine ⟨⟨-1, hneg_mem⟩, ?_⟩
      ext i; fin_cases i
      simp [hneg, Matrix.neg_mulVec]
  · obtain ⟨R, hR⟩ := exists_specialOrthogonalGroup_sphere_eq hd2 b y
    exact ⟨⟨R.1, R.2.1⟩, hR⟩

/-- Every orthogonal transformation `R ∈ O(d)` preserves Lebesgue measure `volume` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem measurePreserving_orthLinearIsometryEquiv {d : ℕ}
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (orthLinearIsometryEquiv R) volume volume :=
  (orthLinearIsometryEquiv R).measurePreserving

/-- Every orthogonal transformation `R ∈ O(d)` preserves the spherical surface measure
`volume.toSphere` on `S^{d-1}`. -/
theorem measurePreserving_orthSphereEquiv {d : ℕ}
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (orthSphereEquiv R) volume.toSphere volume.toSphere := by
  refine ⟨(orthSphereEquiv R).measurable, ?_⟩
  have hmap := (orthLinearIsometryEquiv R).map_toSphere volume
  rw [(measurePreserving_orthLinearIsometryEquiv R).map_eq] at hmap
  exact hmap

/-- Lower Lebesgue integration on `S^{d-1}` is invariant under `orthSphereEquiv R`. -/
theorem lintegral_toSphere_orth_comp {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞) :
    ∫⁻ u, g (orthSphereEquiv R u) ∂volume.toSphere = ∫⁻ u, g u ∂volume.toSphere :=
  (measurePreserving_orthSphereEquiv R).lintegral_comp_emb (orthSphereEquiv R).measurableEmbedding g

/-- Bochner integration on `S^{d-1}` is invariant under `orthSphereEquiv R`. -/
theorem integral_toSphere_orth_comp {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → E) :
    ∫ u, g (orthSphereEquiv R u) ∂volume.toSphere = ∫ u, g u ∂volume.toSphere :=
  (measurePreserving_orthSphereEquiv R).integral_comp (orthSphereEquiv R).measurableEmbedding g

/-- **Surface area of the unit sphere `S^{d-1} ⊂ ℝ^d`** for `d ≥ 1`:
`ω_{d-1} = volume.toSphere.real univ = 2 π^{d/2} / Γ(d/2)`. -/
theorem toSphere_real_univ_euclidean {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd2_ne : (d : ℝ) / 2 ≠ 0 := by positivity
  have hgamma : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one hd2_ne
  have hpi_pow : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      one_div_mul_eq_div]
  rw [hball, hgamma, hpi_pow]
  field_simp [hd2_ne]

theorem toSphere_univ_euclidean_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by
  rw [toSphere_real_univ_euclidean hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have hpi_pos : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

end OrthogonalSphereAction

section ProductPolarCoordinates

/-- Higher-dimensional product space `ℝ^{n₁} × ⋯ × ℝ^{n_m}` represented as a dependent product
of Euclidean spaces `EuclideanSpace ℝ (Fin (n i))`. -/
abbrev ProdSpace {m : ℕ} (n : Fin m → ℕ) : Type :=
  ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i))

/-- Product Lebesgue measure on `ProdSpace n`. -/
noncomputable def prodVolume {m : ℕ} (n : Fin m → ℕ) : Measure (ProdSpace n) :=
  Measure.pi fun i : Fin m => (volume : Measure (EuclideanSpace ℝ (Fin (n i))))

theorem prodVolume_def {m : ℕ} (n : Fin m → ℕ) :
    prodVolume n =
      Measure.pi fun i : Fin m => (volume : Measure (EuclideanSpace ℝ (Fin (n i)))) :=
  rfl

instance instSigmaFiniteProdVolume {m : ℕ} (n : Fin m → ℕ) : SigmaFinite (prodVolume n) := by
  rw [prodVolume_def]
  infer_instance

/-- Product unit sphere `S^{n₁ - 1} × ⋯ × S^{n_m - 1}`. -/
abbrev ProdSphere {m : ℕ} (n : Fin m → ℕ) : Type :=
  ∀ i : Fin m, sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1

/-- Product spherical surface measure on `ProdSphere n`. -/
noncomputable def prodSphereMeasure {m : ℕ} (n : Fin m → ℕ) : Measure (ProdSphere n) :=
  Measure.pi fun i : Fin m => (volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere

/-- Unfolding lemma for `prodSphereMeasure`. -/
theorem prodSphereMeasure_def {m : ℕ} (n : Fin m → ℕ) :
    prodSphereMeasure n =
      Measure.pi fun i : Fin m => (volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere :=
  rfl

instance instIsFiniteMeasureProdSphereMeasure {m : ℕ} (n : Fin m → ℕ) :
    IsFiniteMeasure (prodSphereMeasure n) := by
  rw [prodSphereMeasure_def]
  infer_instance

/-- Polar scaling map `(t, u) ↦ (t₁ • u₁, …, t_m • u_m)` from `(0, ∞)^m × ∏ᵢ S^{nᵢ - 1}` into
`ProdSpace n`. -/
def radialSphereScale {m : ℕ} {n : Fin m → ℕ}
    (t : Fin m → PosReal) (u : ProdSphere n) : ProdSpace n :=
  fun i => (t i : ℝ) • (u i : EuclideanSpace ℝ (Fin (n i)))

@[simp]
theorem radialSphereScale_apply {m : ℕ} {n : Fin m → ℕ}
    (t : Fin m → PosReal) (u : ProdSphere n) (i : Fin m) :
    radialSphereScale t u i = (t i : ℝ) • (u i : EuclideanSpace ℝ (Fin (n i))) :=
  rfl

theorem measurable_radialSphereScale {m : ℕ} (n : Fin m → ℕ) :
    Measurable (Function.uncurry (radialSphereScale (n := n))) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have ht : Measurable fun p : (Fin m → PosReal) × ProdSphere n => (p.1 i : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)
  have hu : Measurable fun p : (Fin m → PosReal) × ProdSphere n =>
      (p.2 i : EuclideanSpace ℝ (Fin (n i))) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
  exact ht.smul hu

private theorem lintegral_euclidean_eq_toSphere_multHaarPos {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂volume =
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ t : PosReal, ENNReal.ofReal ((t : ℝ) ^ d) * f ((t : ℝ) • (u : EuclideanSpace ℝ (Fin d)))
          ∂multHaarPos ∂volume.toSphere := by
  have hne0 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h => by
      have h0 := congr_fun (congrArg WithLp.ofLp h) ⟨0, hd⟩
      simp at h0⟩⟩
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf]
  refine lintegral_congr fun u => ?_
  rw [finrank_euclideanSpace, Fintype.card_fin,
    lintegral_multHaarPos_eq fun r : ℝ =>
      ENNReal.ofReal (r ^ d) * f (r • (u : EuclideanSpace ℝ (Fin d)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hr_pow : r ^ (d - 1) = r ^ d / r := by
    rcases Nat.exists_eq_succ_of_ne_zero hne0 with ⟨k, rfl⟩
    simp [pow_succ, mul_div_cancel_right₀ _ hr.ne']
  rw [hr_pow, ENNReal.ofReal_div_of_pos hr, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    mul_comm (ENNReal.ofReal r)⁻¹, ← mul_assoc]

/-- **Multi-factor polar-coordinate formula for nonnegative measurable functions**:
integration over `∏ᵢ ℝ^{nᵢ}` decomposes into integration over `∏ᵢ S^{nᵢ - 1}` and `(0, ∞)^m`
(with product Haar measure `multHaarPi m`) with radial Jacobian `∏ᵢ tᵢ^{nᵢ}`. -/
theorem lintegral_prodVolume_eq_prodSphere_multHaarPi {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {f : ProdSpace n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂prodVolume n =
      ∫⁻ u : ProdSphere n,
        ∫⁻ t : Fin m → PosReal,
          ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) * f (radialSphereScale t u)
          ∂multHaarPi m ∂prodSphereMeasure n := by
  induction m with
  | zero =>
    rw [lintegral_unique, lintegral_unique, lintegral_unique]
    simp only [prodVolume, prodSphereMeasure, multHaarPi_def, Measure.pi_univ,
      Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul, mul_one]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    let n' : Fin k → ℕ := fun i => n i.succ
    have hn' : ∀ i, 1 ≤ n' i := fun i => hn i.succ
    let e_space : ProdSpace n ≃ᵐ EuclideanSpace ℝ (Fin (n 0)) × ProdSpace n' :=
      MeasurableEquiv.piFinSuccAbove (fun i => EuclideanSpace ℝ (Fin (n i))) 0
    let e_sph : ProdSphere n ≃ᵐ
        sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1 × ProdSphere n' :=
      MeasurableEquiv.piFinSuccAbove (fun i => sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1) 0
    let e_pos : (Fin (k + 1) → PosReal) ≃ᵐ PosReal × (Fin k → PosReal) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => PosReal) 0
    have hmp_space : MeasurePreserving e_space (prodVolume n) (volume.prod (prodVolume n')) :=
      measurePreserving_piFinSuccAbove
        (fun i => (volume : Measure (EuclideanSpace ℝ (Fin (n i))))) 0
    have hmp_sph : MeasurePreserving e_sph (prodSphereMeasure n)
        (volume.toSphere.prod (prodSphereMeasure n')) :=
      measurePreserving_piFinSuccAbove
        (fun i => (volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere) 0
    have hmp_pos : MeasurePreserving e_pos (multHaarPi (k + 1))
        (multHaarPos.prod (multHaarPi k)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => multHaarPos) 0
    rw [← hmp_space.symm.lintegral_comp_emb e_space.symm.measurableEmbedding]
    change ∫⁻ a, (f ∘ e_space.symm) a ∂(volume.prod (prodVolume n')) = _
    rw [lintegral_prod_symm (f ∘ e_space.symm) (hf.comp e_space.symm.measurable).aemeasurable]
    simp only [Function.comp_apply]
    have h_step0 : (∫⁻ y : ProdSpace n',
        ∫⁻ x0 : EuclideanSpace ℝ (Fin (n 0)), f (e_space.symm (x0, y)) ∂volume ∂prodVolume n') =
        ∫⁻ u0 : sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1,
          ∫⁻ y : ProdSpace n',
            ∫⁻ t0 : PosReal,
              ENNReal.ofReal ((t0 : ℝ) ^ n 0) *
                f (e_space.symm ((t0 : ℝ) • u0.1, y)) ∂multHaarPos ∂prodVolume n'
          ∂volume.toSphere := by
      have h_inner0 : ∀ y : ProdSpace n',
          (∫⁻ x0 : EuclideanSpace ℝ (Fin (n 0)), f (e_space.symm (x0, y)) ∂volume) =
            ∫⁻ u0 : sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1,
              ∫⁻ t0 : PosReal,
                ENNReal.ofReal ((t0 : ℝ) ^ n 0) *
                  f (e_space.symm ((t0 : ℝ) • u0.1, y)) ∂multHaarPos ∂volume.toSphere := by
        intro y
        exact lintegral_euclidean_eq_toSphere_multHaarPos (hn 0)
          ((hf.comp e_space.symm.measurable).comp (measurable_id.prodMk measurable_const))
      simp_rw [h_inner0]
      have hm_step0 : Measurable (Function.uncurry fun (y : ProdSpace n')
          (u0 : sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1) =>
          ∫⁻ t0 : PosReal,
            ENNReal.ofReal ((t0 : ℝ) ^ n 0) *
              f (e_space.symm ((t0 : ℝ) • u0.1, y)) ∂multHaarPos) := by
        refine Measurable.lintegral_prod_right'
          (f := fun q : (ProdSpace n' × sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1) × PosReal =>
            ENNReal.ofReal ((q.2 : ℝ) ^ n 0) * f (e_space.symm ((q.2 : ℝ) • q.1.2.1, q.1.1))) ?_
        refine (Measurable.ennreal_ofReal (measurable_subtype_coe.pow_const _)).comp measurable_snd
          |>.mul (hf.comp (e_space.symm.measurable.comp ?_))
        exact ((measurable_subtype_coe.comp measurable_snd).smul
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_fst.comp measurable_fst)
      exact lintegral_lintegral_swap hm_step0.aemeasurable
    rw [h_step0]
    have h_ih : ∀ u0 : sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1,
        (∫⁻ y : ProdSpace n',
          ∫⁻ t0 : PosReal,
            ENNReal.ofReal ((t0 : ℝ) ^ n 0) *
              f (e_space.symm ((t0 : ℝ) • u0.1, y)) ∂multHaarPos ∂prodVolume n') =
        ∫⁻ u' : ProdSphere n',
          ∫⁻ t' : Fin k → PosReal,
            ENNReal.ofReal (∏ i : Fin k, (t' i : ℝ) ^ n' i) *
              ∫⁻ t0 : PosReal,
                ENNReal.ofReal ((t0 : ℝ) ^ n 0) *
                  f (e_space.symm ((t0 : ℝ) • u0.1, radialSphereScale t' u'))
                ∂multHaarPos ∂multHaarPi k ∂prodSphereMeasure n' := by
      intro u0
      have hm_inner : Measurable fun y : ProdSpace n' =>
          ∫⁻ t0 : PosReal,
            ENNReal.ofReal ((t0 : ℝ) ^ n 0) *
              f (e_space.symm ((t0 : ℝ) • u0.1, y)) ∂multHaarPos := by
        refine Measurable.lintegral_prod_right'
          (f := fun q : ProdSpace n' × PosReal =>
            ENNReal.ofReal ((q.2 : ℝ) ^ n 0) * f (e_space.symm ((q.2 : ℝ) • u0.1, q.1))) ?_
        refine (Measurable.ennreal_ofReal (measurable_subtype_coe.pow_const _)).comp measurable_snd
          |>.mul (hf.comp (e_space.symm.measurable.comp ?_))
        exact ((measurable_subtype_coe.comp measurable_snd).smul measurable_const).prodMk
          measurable_fst
      exact ih hn' hm_inner
    simp_rw [h_ih]
    rw [← hmp_sph.symm.lintegral_comp_emb e_sph.symm.measurableEmbedding,
      lintegral_prod _ (by
        have hm_rhs :
            Measurable fun a : sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1 × ProdSphere n' =>
            ∫⁻ t : Fin (k + 1) → PosReal,
              ENNReal.ofReal (∏ i : Fin (k + 1), (t i : ℝ) ^ n i) *
                f (radialSphereScale t (e_sph.symm a)) ∂multHaarPi (k + 1) := by
          refine Measurable.lintegral_prod_right'
            (f := fun p : (sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1 × ProdSphere n') ×
              (Fin (k + 1) → PosReal) =>
              ENNReal.ofReal (∏ i : Fin (k + 1), (p.2 i : ℝ) ^ n i) *
                f (radialSphereScale p.2 (e_sph.symm p.1))) ?_
          have h1 :
              Measurable fun p : (sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1 × ProdSphere n') ×
              (Fin (k + 1) → PosReal) =>
              ENNReal.ofReal (∏ i : Fin (k + 1), (p.2 i : ℝ) ^ n i) :=
            (Finset.measurable_prod _ fun i _ =>
              (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
                measurable_snd)).pow_const _).ennreal_ofReal
          have h2 :
              Measurable fun p : (sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1 × ProdSphere n') ×
              (Fin (k + 1) → PosReal) =>
              f (radialSphereScale p.2 (e_sph.symm p.1)) :=
            hf.comp ((measurable_radialSphereScale n).comp
              (measurable_snd.prodMk (e_sph.symm.measurable.comp measurable_fst)))
          exact h1.mul h2
        exact hm_rhs.aemeasurable)]
    refine lintegral_congr fun u => lintegral_congr fun u' => ?_
    rw [← hmp_pos.symm.lintegral_comp_emb e_pos.symm.measurableEmbedding,
      lintegral_prod_symm _ (by
        have hm_pos : Measurable fun a : PosReal × (Fin k → PosReal) =>
            ENNReal.ofReal (∏ i : Fin (k + 1), (e_pos.symm a i : ℝ) ^ n i) *
              f (radialSphereScale (e_pos.symm a) (e_sph.symm (u, u'))) := by
          have h1 : Measurable fun a : PosReal × (Fin k → PosReal) =>
              ENNReal.ofReal (∏ i : Fin (k + 1), (e_pos.symm a i : ℝ) ^ n i) :=
            (Finset.measurable_prod _ fun i _ =>
              (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
                e_pos.symm.measurable)).pow_const _).ennreal_ofReal
          have h2 : Measurable fun a : PosReal × (Fin k → PosReal) =>
              f (radialSphereScale (e_pos.symm a) (e_sph.symm (u, u'))) :=
            hf.comp ((measurable_radialSphereScale n).comp
              (e_pos.symm.measurable.prodMk measurable_const))
          exact h1.mul h2
        exact hm_pos.aemeasurable)]
    refine lintegral_congr fun t' => ?_
    rw [← lintegral_const_mul _ (by
      refine (Measurable.ennreal_ofReal (measurable_subtype_coe.pow_const _)).mul
        (hf.comp (e_space.symm.measurable.comp ?_))
      exact ((measurable_subtype_coe.comp measurable_id).smul measurable_const).prodMk
        measurable_const)]
    refine lintegral_congr fun t0 => ?_
    have hprod_eq : ENNReal.ofReal (∏ i : Fin (k + 1), (e_pos.symm (t0, t') i : ℝ) ^ n i) =
        ENNReal.ofReal (∏ i : Fin k, (t' i : ℝ) ^ n' i) *
          ENNReal.ofReal ((t0 : ℝ) ^ n 0) := by
      rw [Fin.prod_univ_succ, mul_comm]
      change ENNReal.ofReal ((∏ i : Fin k, (t' i : ℝ) ^ n' i) * (t0 : ℝ) ^ n 0) = _
      exact ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (t' i).2.le _)
    have hpt_eq : e_space.symm ((t0 : ℝ) • u.1, radialSphereScale t' u') =
        radialSphereScale (e_pos.symm (t0, t')) (e_sph.symm (u, u')) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    rw [hprod_eq, hpt_eq, mul_assoc]

/-- **Multi-factor polar-coordinate formula with radial integral outermost**. -/
theorem lintegral_prodVolume_eq_multHaarPi_prodSphere {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {f : ProdSpace n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂prodVolume n =
      ∫⁻ t : Fin m → PosReal,
        ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
          ∫⁻ u : ProdSphere n, f (radialSphereScale t u) ∂prodSphereMeasure n
        ∂multHaarPi m := by
  rw [lintegral_prodVolume_eq_prodSphere_multHaarPi hn hf]
  have hm : Measurable (Function.uncurry fun (u : ProdSphere n) (t : Fin m → PosReal) =>
      ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) * f (radialSphereScale t u)) := by
    have h1 : Measurable fun p : ProdSphere n × (Fin m → PosReal) =>
        ENNReal.ofReal (∏ i : Fin m, (p.2 i : ℝ) ^ n i) :=
      (Finset.measurable_prod _ fun i _ =>
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
          measurable_snd)).pow_const _).ennreal_ofReal
    have h2 : Measurable fun p : ProdSphere n × (Fin m → PosReal) =>
        f (radialSphereScale p.2 p.1) :=
      hf.comp ((measurable_radialSphereScale n).comp (measurable_snd.prodMk measurable_fst))
    exact h1.mul h2
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun t => ?_
  exact lintegral_const_mul _ (hf.comp ((measurable_radialSphereScale n).comp
    (measurable_const.prodMk measurable_id)))

/-- **Multi-factor polar-coordinate formula for nonnegative integrable functions**. -/
theorem integral_prodVolume_of_nonneg {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {f : ProdSpace n → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂prodVolume n =
      (∫⁻ u : ProdSphere n,
        ∫⁻ t : Fin m → PosReal,
          ENNReal.ofReal ((∏ i : Fin m, (t i : ℝ) ^ n i) * f (radialSphereScale t u))
          ∂multHaarPi m ∂prodSphereMeasure n).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable,
    lintegral_prodVolume_eq_prodSphere_multHaarPi hn hf_meas.ennreal_ofReal]
  congr 1
  refine lintegral_congr fun u => lintegral_congr fun t => ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (t i).2.le _)]

end ProductPolarCoordinates

end Papers.arxiv_2305_09461
