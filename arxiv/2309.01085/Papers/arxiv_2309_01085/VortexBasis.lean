/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01085.CylindricalModes
public import Papers.arxiv_2309_01085.SingleVortexSpace

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Cylindrical Position Kets, Kelvin Occupation Basis, and Composite Single-Vortex Basis

Formalizes the orthonormal single-vortex basis kets `|⟨w⟩⟩ = |m, ℓ, k⟩ ⊗ |s⟩ ⊗ |n₁, …, n_M⟩`
across the confined cylindrical position space, internal harmonic-oscillator space, and `M`-mode
bosonic Kelvin Fock space for Sections 4 and 5 of S. V. Talalov, *The quantum vortices dynamics:
spatio-temporal scale hierarchy and origin of turbulence* (`arXiv:2309.01085`,
`Talalov_oct24.tex`, lines 545–549, 585–590, 802–807, and 828–832)
under standard Lean axioms:

* **Part 1 (`lines 585–590, 804, 831`)**: `L²` orthogonality
  `inner_cylindricalNeumannModeLp_eq_zero_of_ne` of 3D cylindrical Bessel–Fourier Neumann modes in
  `PositionSpace R₀ R₁`, normalized kets `cylindricalPositionKet`, `norm_cylindricalPositionKet`,
  and `inner_cylindricalPositionKet`.
* **Part 2 (`lines 545–549, 804, 829`)**: multi-mode Kelvin occupation kets
  `kelvinOccupationKet M n` in `KelvinModeSpace M`, `kelvinOccupationKet_zero`,
  `orthonormal_kelvinOccupationKet`, and coherent-state overlap
  `inner_kelvinOccupationKet_coherentState`.
* **Part 3 (`lines 802–807, 828–832`)**: finite cutoff multi-index `VortexModeCutoff K M`,
  cardinality bound `two_le_card_vortexModeCutoff`, composite single-vortex basis kets
  `confinedVortexBasisKet R₀ R₁ K M`, and `orthonormal_confinedVortexBasisKet`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2309_01085

open Filter InnerProductSpace MeasureTheory Set Submodule SymmetricFock TauCeti
open PaperLib.SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real Topology

/-! ## Part 1: Orthogonality and Normalization of Confined Cylindrical Position Modes -/

section CylindricalPositionBasis

private def cylFactorLIE : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)
    where
  toFun w := WithLp.toLp 2 ![w.ofLp.1 0, w.ofLp.1 1, w.ofLp.2]
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 ![x 0, x 1], x 2)
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp
  left_inv w := WithLp.ofLp_injective 2 (Prod.ext (by ext i; fin_cases i <;> simp) rfl)
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    dsimp only
    simp only [Real.norm_eq_abs, sq_abs]
    rfl

private lemma setIntegral_cylinderDomain_mul {R₀ R₁ : ℝ} (hR₀ : 0 < R₀)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (Z : ℝ → ℝ) :
    ∫ x in cylinderDomain R₀ R₁, F (WithLp.toLp 2 ![x 0, x 1]) * Z (x 2) =
      (∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, F p) *
        ∫ z in Ioo 0 (2 * π * R₁), Z z := by
  let e : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).trans
      cylFactorLIE.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume :=
    cylFactorLIE.measurePreserving.comp
      (WithLp.volume_preserving_toLp (U := EuclideanSpace ℝ (Fin 2)) (V := ℝ))
  have hpre : e ⁻¹' cylinderDomain R₀ R₁ =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ ×ˢ Ioo 0 (2 * π * R₁) := by
    ext ⟨p, z⟩
    simp only [e, MeasurableEquiv.trans_apply, Homeomorph.toMeasurableEquiv_coe,
      LinearIsometryEquiv.coe_toHomeomorph, MeasurableEquiv.coe_toLp, mem_preimage,
      mem_cylinderDomain, cylFactorLIE, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Set.mem_prod, Metric.mem_ball,
      dist_zero_right, mem_Ioo]
    have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    rw [← sq_lt_sq₀ (norm_nonneg p) hR₀.le, hnorm]
  rw [← he_mp.setIntegral_preimage_emb e.measurableEmbedding
      (fun x ↦ F (WithLp.toLp 2 ![x 0, x 1]) * Z (x 2)) (cylinderDomain R₀ R₁), hpre]
  have hval : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ,
      F (WithLp.toLp 2 ![(e q) 0, (e q) 1]) * Z ((e q) 2) = F q.1 * Z q.2 := fun ⟨p, z⟩ ↦ by
    have hp : WithLp.toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> simp
    simp [e, cylFactorLIE, hp]
  simp_rw [hval]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul]

private lemma intervalIntegral_cos_axial_eq_zero {R₁ : ℝ} (hR₁ : 0 < R₁) {n : ℤ} (hn : n ≠ 0) :
    ∫ z in (0 : ℝ)..(2 * π * R₁), Real.cos ((n : ℝ) * z / (2 * R₁)) = 0 := by
  set ω : ℝ := (n : ℝ) / (2 * R₁)
  have hω : ω ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hn) (by positivity)
  have hd : ∀ z ∈ uIcc (0 : ℝ) (2 * π * R₁),
      HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y) / ω) (Real.cos ((n : ℝ) * z / (2 * R₁))) z :=
    fun z _ ↦ ((((hasDerivAt_id' z).const_mul ω).sin).div_const ω).congr_deriv <| by
      dsimp only [ω]; field_simp [hω, hR₁.ne']
  have hint : IntervalIntegrable (fun z : ℝ ↦ Real.cos ((n : ℝ) * z / (2 * R₁)))
      volume 0 (2 * π * R₁) :=
    (by fun_prop : Continuous fun z : ℝ ↦ Real.cos ((n : ℝ) * z / (2 * R₁))).intervalIntegrable
      0 (2 * π * R₁)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.sin_zero, zero_div,
    sub_zero, show ω * (2 * π * R₁) = (n : ℝ) * π by dsimp only [ω]; field_simp [hR₁.ne'],
    Real.sin_int_mul_pi, zero_div]

private lemma setIntegral_axial_cos_mul_eq_zero {R₁ : ℝ} (hR₁ : 0 < R₁) {m₁ m₂ : ℕ}
    (hm : m₁ ≠ m₂) :
    ∫ z in Ioo 0 (2 * π * R₁),
      Real.cos ((m₁ : ℝ) * z / (2 * R₁)) * Real.cos ((m₂ : ℝ) * z / (2 * R₁)) = 0 := by
  have hle : 0 ≤ 2 * π * R₁ := by positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  let n₁ : ℤ := (m₁ : ℤ) - (m₂ : ℤ)
  let n₂ : ℤ := (m₁ : ℤ) + (m₂ : ℤ)
  have htrig : ∀ z : ℝ,
      Real.cos ((m₁ : ℝ) * z / (2 * R₁)) * Real.cos ((m₂ : ℝ) * z / (2 * R₁)) =
        (1 / 2 : ℝ) * (Real.cos ((n₁ : ℝ) * z / (2 * R₁)) +
          Real.cos ((n₂ : ℝ) * z / (2 * R₁))) := fun z ↦ by
    have h1 : (n₁ : ℝ) * z / (2 * R₁) = (m₁ : ℝ) * z / (2 * R₁) - (m₂ : ℝ) * z / (2 * R₁) := by
      dsimp only [n₁]; push_cast; ring
    have h2 : (n₂ : ℝ) * z / (2 * R₁) = (m₁ : ℝ) * z / (2 * R₁) + (m₂ : ℝ) * z / (2 * R₁) := by
      dsimp only [n₂]; push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [htrig, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add
      ((by fun_prop :
          Continuous fun z : ℝ ↦ Real.cos ((n₁ : ℝ) * z / (2 * R₁))).intervalIntegrable
        0 (2 * π * R₁))
      ((by fun_prop :
          Continuous fun z : ℝ ↦ Real.cos ((n₂ : ℝ) * z / (2 * R₁))).intervalIntegrable
        0 (2 * π * R₁)),
    intervalIntegral_cos_axial_eq_zero hR₁ (by dsimp only [n₁]; omega),
    intervalIntegral_cos_axial_eq_zero hR₁ (by dsimp only [n₂]; omega), add_zero, mul_zero]

private lemma intervalIntegral_cos_angular_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ θ in (-π)..π, Real.cos ((n : ℝ) * θ) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hd : ∀ θ ∈ uIcc (-π) π,
      HasDerivAt (fun y : ℝ ↦ Real.sin ((n : ℝ) * y) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ :=
    fun θ _ ↦ ((((hasDerivAt_id' θ).const_mul (n : ℝ)).sin).div_const (n : ℝ)).congr_deriv <| by
      field_simp [hnR]
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)) volume (-π) π :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)).intervalIntegrable (-π) π
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_neg, Real.sin_neg,
    Real.sin_int_mul_pi, neg_zero, zero_div, sub_zero]

private lemma setIntegral_angular_cos_mul_eq_zero {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≠ ℓ₂) :
    ∫ θ in Ioo (-π) π, Real.cos ((ℓ₁ : ℝ) * θ) * Real.cos ((ℓ₂ : ℝ) * θ) = 0 := by
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  let n₁ : ℤ := (ℓ₁ : ℤ) - (ℓ₂ : ℤ)
  let n₂ : ℤ := (ℓ₁ : ℤ) + (ℓ₂ : ℤ)
  have htrig : ∀ θ : ℝ, Real.cos ((ℓ₁ : ℝ) * θ) * Real.cos ((ℓ₂ : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos ((n₁ : ℝ) * θ) + Real.cos ((n₂ : ℝ) * θ)) := fun θ ↦ by
    have h1 : (n₁ : ℝ) * θ = (ℓ₁ : ℝ) * θ - (ℓ₂ : ℝ) * θ := by dsimp only [n₁]; push_cast; ring
    have h2 : (n₂ : ℝ) * θ = (ℓ₁ : ℝ) * θ + (ℓ₂ : ℝ) * θ := by dsimp only [n₂]; push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [htrig, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((n₁ : ℝ) * θ)).intervalIntegrable (-π) π)
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((n₂ : ℝ) * θ)).intervalIntegrable (-π) π),
    intervalIntegral_cos_angular_eq_zero (by dsimp only [n₁]; omega),
    intervalIntegral_cos_angular_eq_zero (by dsimp only [n₂]; omega), add_zero, mul_zero]

private lemma setIntegral_unitDisk_eq_zero_of_ne_order {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≠ ℓ₂) (s₁ s₂ : ℝ) :
    ∫ q in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.unitDiskBesselCosMode ℓ₁ s₁ q * Real.unitDiskBesselCosMode ℓ₂ s₂ q = 0 := by
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ Real.unitDiskBesselCosMode ℓ₁ s₁ q * Real.unitDiskBesselCosMode ℓ₂ s₂ q
  let rad : ℝ → ℝ := fun r ↦ r * Real.besselJ (ℓ₁ : ℝ) (s₁ * r) * Real.besselJ (ℓ₂ : ℝ) (s₂ * r)
  let ang : ℝ → ℝ := fun θ ↦ Real.cos ((ℓ₁ : ℝ) * θ) * Real.cos ((ℓ₂ : ℝ) * θ)
  have hball : L ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z; simp [Metric.mem_ball]
  rw [← L.measurePreserving.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding f
      (Metric.ball 0 1), hball, ← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have hEq : EqOn (fun p : ℝ × ℝ ↦
        p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ f (L z)) (Complex.polarCoord.symm p))
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π).indicator fun p : ℝ × ℝ ↦ rad p.1 * ang p.2)
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr : 0 < r, hθ : θ ∈ Ioo (-π) π⟩
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hL : L (Complex.polarCoord.symm (r, θ)) = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
        := by
      ext i; fin_cases i
      · simp [L, Complex.polarCoord_symm_apply, Complex.cos_ofReal_re]
      · simp [L, Complex.polarCoord_symm_apply, Complex.sin_ofReal_re]
    by_cases hr1 : r < 1
    · have hm1 : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
      have hm2 : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := ⟨⟨hr, hr1⟩, hθ⟩
      dsimp only
      rw [indicator_of_mem hm1, indicator_of_mem hm2, smul_eq_mul]
      dsimp only [f, rad, ang]
      rw [hL, Real.unitDiskBesselCosMode_polar, Real.unitDiskBesselCosMode_polar]; ring
    · have hm1 : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
      have hm2 : (r, θ) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := fun h ↦ hr1 h.1.2
      dsimp only
      rw [indicator_of_notMem hm1, indicator_of_notMem hm2, smul_zero]
  have hmeas_rect : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [setIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hEq,
    setIntegral_indicator hmeas_rect,
    show _root_.polarCoord.target ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) = Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π
      from inter_eq_self_of_subset_right (prod_mono (fun _ hr ↦ hr.1) subset_rfl),
    Measure.volume_eq_prod, setIntegral_prod_mul rad ang]
  dsimp only [ang]
  rw [setIntegral_angular_cos_mul_eq_zero hℓ, mul_zero]

private lemma setIntegral_unitDisk_eq_zero_of_ne_radial (ℓ : ℕ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk : k₁ ≠ k₂) :
    ∫ q in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k₁) q *
        Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k₂) q = 0 := by
  obtain ⟨u₁, hu₁, he₁⟩ := PDE.exists_value_ae_eq_unitDiskBesselCosMode_and_energyFormH1_eq
    ℓ (Real.besselJ_besselJNatZero ℓ hk₁)
  obtain ⟨u₂, hu₂, he₂⟩ := PDE.exists_value_ae_eq_unitDiskBesselCosMode_and_energyFormH1_eq
    ℓ (Real.besselJ_besselJNatZero ℓ hk₂)
  have hsym : Real.besselJNatZero ℓ k₁ ^ 2 *
        ⟪W1p.value (u₁ : W1p volume PDE.openUnitDisk 2),
          W1p.value (u₂ : W1p volume PDE.openUnitDisk 2)⟫_ℝ =
      Real.besselJNatZero ℓ k₂ ^ 2 *
        ⟪W1p.value (u₁ : W1p volume PDE.openUnitDisk 2),
          W1p.value (u₂ : W1p volume PDE.openUnitDisk 2)⟫_ℝ := by
    rw [← he₁ u₂, PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_comm,
      ← PDE.energyFormH1_one_zero_zero_eq_inner, he₂ u₁, real_inner_comm]
  have hj_ne : Real.besselJNatZero ℓ k₁ ^ 2 - Real.besselJNatZero ℓ k₂ ^ 2 ≠ 0 := by
    have hne : Real.besselJNatZero ℓ k₁ ≠ Real.besselJNatZero ℓ k₂ :=
      (Real.strictMono_besselJNatZero ℓ).injective.ne hk
    have hpos1 := Real.besselJNatZero_pos ℓ hk₁
    have hpos2 := Real.besselJNatZero_pos ℓ hk₂
    exact fun h0 ↦ hne ((sq_eq_sq₀ hpos1.le hpos2.le).mp (sub_eq_zero.mp h0))
  have hmul0 : (Real.besselJNatZero ℓ k₁ ^ 2 - Real.besselJNatZero ℓ k₂ ^ 2) *
      ⟪W1p.value (u₁ : W1p volume PDE.openUnitDisk 2),
        W1p.value (u₂ : W1p volume PDE.openUnitDisk 2)⟫_ℝ = 0 := by
    rw [sub_mul, sub_eq_zero]; exact hsym
  have hinn0 := (mul_eq_zero.mp hmul0).resolve_left hj_ne
  rw [W1p.inner_value_eq_setIntegral, integral_congr_ae (by
      filter_upwards [hu₁, hu₂] with q hq1 hq2; rw [hq1, hq2]),
    PDE.coe_openUnitDisk] at hinn0
  exact hinn0

private lemma unitDiskBesselCosMode_div_smul {R₀ : ℝ} (hR₀ : 0 < R₀) (ℓ : ℕ) (s : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    Real.unitDiskBesselCosMode ℓ (s / R₀) (R₀ • q) = Real.unitDiskBesselCosMode ℓ s q := by
  rw [Real.unitDiskBesselCosMode_def, Real.unitDiskBesselCosMode_def]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hc : (⟨R₀ * q 0, R₀ * q 1⟩ : ℂ) = (R₀ : ℂ) * (⟨q 0, q 1⟩ : ℂ) :=
    Complex.ext (by simp) (by simp)
  rw [hc, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    show (s / R₀ / 2) ^ ℓ * (R₀ ^ ℓ * ((⟨q 0, q 1⟩ : ℂ) ^ ℓ).re) =
        (s / 2) ^ ℓ * ((⟨q 0, q 1⟩ : ℂ) ^ ℓ).re by
      rw [← mul_assoc, ← mul_pow]; congr 2; field_simp [hR₀.ne'],
    show (s / R₀) ^ 2 * ((R₀ * q 0) ^ 2 + (R₀ * q 1) ^ 2) = s ^ 2 * (q 0 ^ 2 + q 1 ^ 2) by
      field_simp [hR₀.ne']]

private lemma setIntegral_disk_eq_zero_of_ne {R₀ : ℝ} (hR₀ : 0 < R₀)
    {ℓ₁ k₁ ℓ₂ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : (ℓ₁, k₁) ≠ (ℓ₂, k₂)) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
      Real.unitDiskBesselCosMode ℓ₁ (Real.besselJNatZero ℓ₁ k₁ / R₀) p *
        Real.unitDiskBesselCosMode ℓ₂ (Real.besselJNatZero ℓ₂ k₂ / R₀) p = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    Real.unitDiskBesselCosMode ℓ₁ (Real.besselJNatZero ℓ₁ k₁ / R₀) p *
      Real.unitDiskBesselCosMode ℓ₂ (Real.besselJNatZero ℓ₂ k₂ / R₀) p
  have hunit : ∫ q in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f (R₀ • q) = 0 := by
    have hscale : ∀ q : EuclideanSpace ℝ (Fin 2), f (R₀ • q) =
        Real.unitDiskBesselCosMode ℓ₁ (Real.besselJNatZero ℓ₁ k₁) q *
          Real.unitDiskBesselCosMode ℓ₂ (Real.besselJNatZero ℓ₂ k₂) q := fun q ↦ by
      dsimp only [f]
      rw [unitDiskBesselCosMode_div_smul hR₀, unitDiskBesselCosMode_div_smul hR₀]
    simp_rw [hscale]
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ
      exact setIntegral_unitDisk_eq_zero_of_ne_radial ℓ₁ hk₁ hk₂
        (fun hk ↦ hne (Prod.ext rfl hk))
    · exact setIntegral_unitDisk_eq_zero_of_ne_order hℓ _ _
  have hcomp := Measure.setIntegral_comp_smul_of_pos f
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) hR₀ (μ := volume)
  rw [hunit, smul_ball hR₀.ne' 0 1, smul_zero, Real.norm_of_nonneg hR₀.le, mul_one,
    smul_eq_mul] at hcomp
  exact (mul_eq_zero.mp hcomp.symm).resolve_left (inv_ne_zero (pow_ne_zero _ hR₀.ne'))

/-- Pairwise `L²` orthogonality of confined 3D Bessel–Fourier Neumann modes in
`PositionSpace R₀ R₁` (`Talalov_oct24.tex`, lines 585–590, 804, 831). -/
theorem inner_cylindricalNeumannModeLp_eq_zero_of_ne {R₀ R₁ : ℝ}
    {m₁ ℓ₁ k₁ m₂ ℓ₂ k₂ : ℕ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : (m₁, ℓ₁, k₁) ≠ (m₂, ℓ₂, k₂)) :
    ⟪cylindricalNeumannModeLp R₀ R₁ m₁ ℓ₁ k₁,
      cylindricalNeumannModeLp R₀ R₁ m₂ ℓ₂ k₂⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪cylindricalNeumannModeLp R₀ R₁ m₁ ℓ₁ k₁ x,
        cylindricalNeumannModeLp R₀ R₁ m₂ ℓ₂ k₂ x⟫_ℂ)
      =ᵐ[volume.restrict (cylinderDomain R₀ R₁)]
      fun x ↦ (((Real.unitDiskBesselCosMode ℓ₁ (Real.besselJNatZero ℓ₁ k₁ / R₀)
            (WithLp.toLp 2 ![x 0, x 1]) *
          Real.unitDiskBesselCosMode ℓ₂ (Real.besselJNatZero ℓ₂ k₂ / R₀)
            (WithLp.toLp 2 ![x 0, x 1])) *
        (Real.cos ((m₁ : ℝ) * x 2 / (2 * R₁)) *
          Real.cos ((m₂ : ℝ) * x 2 / (2 * R₁))) : ℝ) : ℂ) := by
    filter_upwards [coeFn_cylindricalNeumannModeLp R₀ R₁ m₁ ℓ₁ k₁,
      coeFn_cylindricalNeumannModeLp R₀ R₁ m₂ ℓ₂ k₂] with x hx₁ hx₂
    rw [hx₁, hx₂, cylindricalNeumannMode_def, cylindricalNeumannMode_def, RCLike.inner_apply,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, setIntegral_cylinderDomain_mul hR₀
    (fun p ↦ Real.unitDiskBesselCosMode ℓ₁ (Real.besselJNatZero ℓ₁ k₁ / R₀) p *
      Real.unitDiskBesselCosMode ℓ₂ (Real.besselJNatZero ℓ₂ k₂ / R₀) p)
    (fun z ↦ Real.cos ((m₁ : ℝ) * z / (2 * R₁)) * Real.cos ((m₂ : ℝ) * z / (2 * R₁)))]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [setIntegral_disk_eq_zero_of_ne hR₀ hk₁ hk₂ (fun h ↦ hne (Prod.ext rfl h)),
      zero_mul, Complex.ofReal_zero]
  · rw [setIntegral_axial_cos_mul_eq_zero hR₁ hm, mul_zero, Complex.ofReal_zero]

/-- Normalized single-vortex confined cylindrical position ket `|m, ℓ, k⟩ ∈ PositionSpace R₀ R₁`
(`Talalov_oct24.tex`, lines 585–590, 804, 831). -/
def cylindricalPositionKet (R₀ R₁ : ℝ) (m ℓ k : ℕ) : PositionSpace R₀ R₁ :=
  ((‖cylindricalNeumannModeLp R₀ R₁ m ℓ k‖⁻¹ : ℝ) : ℂ) •
    cylindricalNeumannModeLp R₀ R₁ m ℓ k

/-- Unfolding formula for `cylindricalPositionKet`. -/
lemma cylindricalPositionKet_def (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    cylindricalPositionKet R₀ R₁ m ℓ k =
      ((‖cylindricalNeumannModeLp R₀ R₁ m ℓ k‖⁻¹ : ℝ) : ℂ) •
        cylindricalNeumannModeLp R₀ R₁ m ℓ k := rfl

/-- Unit `L²` norm `‖cylindricalPositionKet R₀ R₁ m ℓ k‖ = 1` for `0 < R₀, R₁` and `1 ≤ k`. -/
theorem norm_cylindricalPositionKet {R₀ R₁ : ℝ} (m ℓ : ℕ) {k : ℕ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hk : 1 ≤ k) :
    ‖cylindricalPositionKet R₀ R₁ m ℓ k‖ = 1 := by
  rw [cylindricalPositionKet_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (cylindricalNeumannModeLp_ne_zero m hR₀ hR₁ hk))]

/-- Non-vanishing of `cylindricalPositionKet R₀ R₁ m ℓ k` for `0 < R₀, R₁` and `1 ≤ k`. -/
theorem cylindricalPositionKet_ne_zero {R₀ R₁ : ℝ} (m ℓ : ℕ) {k : ℕ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hk : 1 ≤ k) :
    cylindricalPositionKet R₀ R₁ m ℓ k ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cylindricalPositionKet m ℓ hR₀ hR₁ hk]
  exact one_ne_zero

/-- Kronecker-delta inner product of normalized cylindrical position kets in
`PositionSpace R₀ R₁`. -/
theorem inner_cylindricalPositionKet {R₀ R₁ : ℝ} {m₁ ℓ₁ k₁ m₂ ℓ₂ k₂ : ℕ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    ⟪cylindricalPositionKet R₀ R₁ m₁ ℓ₁ k₁,
      cylindricalPositionKet R₀ R₁ m₂ ℓ₂ k₂⟫_ℂ =
      if (m₁, ℓ₁, k₁) = (m₂, ℓ₂, k₂) then 1 else 0 := by
  split_ifs with heq
  · obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [inner_self_eq_norm_sq_to_K, norm_cylindricalPositionKet m₁ ℓ₁ hR₀ hR₁ hk₁]; simp
  · rw [cylindricalPositionKet_def, cylindricalPositionKet_def, inner_smul_left, inner_smul_right,
      inner_cylindricalNeumannModeLp_eq_zero_of_ne hR₀ hR₁ hk₁ hk₂ heq, mul_zero, mul_zero]

end CylindricalPositionBasis

/-! ## Part 2: Multi-Mode Kelvin Occupation Kets in `KelvinModeSpace M` -/

section KelvinOccupationBasis

section FockListHelpers

private def repAppend {α : Type*} : ℕ → α → List α → List α
  | 0, _, l => l
  | k + 1, f, l => f :: repAppend k f l

private lemma repAppend_zero {α : Type*} (f : α) (l : List α) : repAppend 0 f l = l := rfl

private lemma repAppend_succ {α : Type*} (k : ℕ) (f : α) (l : List α) :
    repAppend (k + 1) f l = f :: repAppend k f l := rfl

private lemma repAppend_eq_replicate_append {α : Type*} (k : ℕ) (f : α) (l : List α) :
    repAppend k f l = List.replicate k f ++ l := by
  induction k with
  | zero => rfl
  | succ m ih => simp [repAppend, List.replicate_succ, ih]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Iterated bosonic creation vector `(∏_{f ∈ l} a^*(f)) |0⟩` in `SymSector H l.length`. -/
def fockListSector : ∀ (l : List H), SymSector H l.length
  | [] => symPow 0 0
  | f :: l => createSector l.length f (fockListSector l)

@[simp, grind =] theorem fockListSector_nil :
    fockListSector ([] : List H) = symPow 0 (0 : H) := rfl

@[simp, grind =] theorem fockListSector_cons (f : H) (l : List H) :
    fockListSector (f :: l) = createSector l.length f (fockListSector l) := rfl

private def fockListVec (l : List H) : SymFock H :=
  sectorIncl l.length (fockListSector l)

private lemma fockListVec_def (l : List H) :
    fockListVec l = sectorIncl l.length (fockListSector l) := rfl

private lemma fockListVec_nil :
    fockListVec ([] : List H) = sectorIncl 0 (symPow 0 (0 : H)) := rfl

private lemma fockListVec_cons (f : H) (l : List H) :
    fockListVec (f :: l) =
      sectorIncl (l.length + 1) (createSector l.length f (fockListSector l)) := rfl

private lemma fockListVec_cons_sector (f : H) (l : List H) :
    fockListVec (f :: l) = sectorIncl (l.length + 1) (fockListSector (f :: l)) := rfl

private lemma inner_sectorIncl_eq_of_ne {n m : ℕ} (h : n ≠ m)
    (ψ : SymSector H n) (φ : SymSector H m) :
    ⟪sectorIncl n ψ, sectorIncl m φ⟫_ℂ = 0 := by
  rw [inner_sectorIncl_left, sectorIncl_apply_of_ne h, inner_zero_right]

private lemma inner_sectorIncl_createSector_left (n k : ℕ) (f : H)
    (ψ : SymSector H n) (φ : SymSector H (k + 1)) :
    ⟪sectorIncl (n + 1) (createSector n f ψ), sectorIncl (k + 1) φ⟫_ℂ =
      ⟪sectorIncl n ψ, sectorIncl k (annihilSector k f φ)⟫_ℂ := by
  rw [inner_sectorIncl_left, inner_sectorIncl_left]
  by_cases hnk : n = k
  · subst hnk; rw [sectorIncl_apply_same, sectorIncl_apply_same, inner_createSector_left]
  · rw [sectorIncl_apply_of_ne (fun h ↦ hnk (Nat.succ.inj h)), sectorIncl_apply_of_ne hnk,
      inner_zero_right, inner_zero_right]

private lemma annihilSector_fockListSector_of_ortho (g : H) :
    ∀ (h₀ : H) (l₀ : List H), ⟪g, h₀⟫_ℂ = 0 → (∀ h ∈ l₀, ⟪g, h⟫_ℂ = 0) →
      annihilSector l₀.length g (fockListSector (h₀ :: l₀)) = 0
  | h₀, [], hg₀, _ => by
    have h0 := annihilSector_createSector_zero g h₀ (symPow 0 (0 : H))
    rw [hg₀, zero_smul] at h0
    exact h0
  | h₀, h₁ :: l₁, hg₀, hgl => by
    have hccr := annihilSector_createSector_succ l₁.length g h₀ (fockListSector (h₁ :: l₁))
    have ih := annihilSector_fockListSector_of_ortho g h₁ l₁
      (hgl h₁ List.mem_cons_self) (fun u hu ↦ hgl u (List.mem_cons_of_mem _ hu))
    rw [ih, map_zero, sub_zero, hg₀, zero_smul] at hccr
    exact hccr

private lemma annihilSector_fockListSector_repAppend {f : H} (hf : ‖f‖ = 1) {l : List H}
    (hfl : ∀ h ∈ l, ⟪f, h⟫_ℂ = 0) (k : ℕ) :
    annihilSector (repAppend k f l).length f (fockListSector (repAppend (k + 1) f l)) =
      ((k + 1 : ℕ) : ℂ) • fockListSector (repAppend k f l) := by
  have hff : ⟪f, f⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf]; simp
  induction k with
  | zero =>
    have h1 : (1 : ℂ) = ((0 + 1 : ℕ) : ℂ) := by norm_num
    cases l with
    | nil =>
      have h0 := annihilSector_createSector_zero f f (symPow 0 (0 : H))
      rw [hff, h1] at h0
      exact h0
    | cons h₀ l₀ =>
      have hccr := annihilSector_createSector_succ l₀.length f f (fockListSector (h₀ :: l₀))
      have han0 := annihilSector_fockListSector_of_ortho f h₀ l₀
        (hfl h₀ List.mem_cons_self) (fun u hu ↦ hfl u (List.mem_cons_of_mem _ hu))
      rw [han0, map_zero, sub_zero, hff, h1] at hccr
      exact hccr
  | succ m ih =>
    let ψ : SymSector H ((repAppend m f l).length + 1) :=
      createSector (repAppend m f l).length f (fockListSector (repAppend m f l))
    have hccr := annihilSector_createSector_succ (repAppend m f l).length f f ψ
    have hih : createSector (repAppend m f l).length f
        (annihilSector (repAppend m f l).length f ψ) = ((m + 1 : ℕ) : ℂ) • ψ :=
      (congrArg (createSector (repAppend m f l).length f) ih).trans
        (map_smul (createSector (repAppend m f l).length f) ((m + 1 : ℕ) : ℂ) _)
    have hnum : (1 : ℂ) + ((m + 1 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hih, hff, sub_eq_iff_eq_add, ← add_smul, hnum] at hccr
    exact hccr

private lemma sectorIncl_annihilSector_repAppend {f : H} (hf : ‖f‖ = 1) {l : List H}
    (hfl : ∀ h ∈ l, ⟪f, h⟫_ℂ = 0) (m : ℕ) :
    sectorIncl (repAppend m f l).length
        (annihilSector (repAppend m f l).length f
          (createSector (repAppend m f l).length f (fockListSector (repAppend m f l)))) =
      ((m + 1 : ℕ) : ℂ) • fockListVec (repAppend m f l) :=
  (congrArg (sectorIncl (repAppend m f l).length)
    (annihilSector_fockListSector_repAppend hf hfl m)).trans (map_smul _ _ _)

private lemma inner_fockListVec_repAppend {f : H} (hf : ‖f‖ = 1) (k₁ k₂ : ℕ)
    {l₁ l₂ : List H} (hl₁ : ∀ h ∈ l₁, ⟪f, h⟫_ℂ = 0) (hl₂ : ∀ h ∈ l₂, ⟪f, h⟫_ℂ = 0) :
    ⟪fockListVec (repAppend k₁ f l₁), fockListVec (repAppend k₂ f l₂)⟫_ℂ =
      (if k₁ = k₂ then (k₁.factorial : ℂ) else 0) * ⟪fockListVec l₁, fockListVec l₂⟫_ℂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => simp [repAppend]
    | succ m₂ =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, zero_mul]
      cases l₁ with
      | nil =>
        rw [repAppend_zero, repAppend_succ, fockListVec_nil, fockListVec_cons,
          inner_sectorIncl_eq_of_ne (Nat.zero_ne_add_one _)]
      | cons h₀ l₀ =>
        rw [repAppend_zero, repAppend_succ, fockListVec_cons_sector, fockListVec_cons,
          ← inner_conj_symm, inner_sectorIncl_createSector_left,
          annihilSector_fockListSector_of_ortho f h₀ l₀ (hl₁ h₀ List.mem_cons_self)
            (fun u hu ↦ hl₁ u (List.mem_cons_of_mem _ hu)),
          map_zero, inner_zero_right, map_zero]
  | succ m₁ ih =>
    cases k₂ with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_mul]
      cases l₂ with
      | nil =>
        rw [repAppend_succ, repAppend_zero, fockListVec_cons, fockListVec_nil,
          inner_sectorIncl_eq_of_ne (Nat.add_one_ne_zero _)]
      | cons h₀ l₀ =>
        rw [repAppend_succ, repAppend_zero, fockListVec_cons, fockListVec_cons_sector,
          inner_sectorIncl_createSector_left,
          annihilSector_fockListSector_of_ortho f h₀ l₀ (hl₂ h₀ List.mem_cons_self)
            (fun u hu ↦ hl₂ u (List.mem_cons_of_mem _ hu)),
          map_zero, inner_zero_right]
    | succ m₂ =>
      rw [repAppend_succ, repAppend_succ, fockListVec_cons, fockListVec_cons,
        inner_sectorIncl_createSector_left, sectorIncl_annihilSector_repAppend hf hl₂ m₂,
        inner_smul_right, ← fockListVec_def, ih m₂]
      by_cases hm : m₁ = m₂
      · subst hm
        simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      · simp [hm]

private lemma inner_fockListVec_flatMap_replicate {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℂ v) :
    ∀ (idx : List ι), idx.Nodup → ∀ (a b : ι → ℕ),
      ⟪fockListVec (idx.flatMap fun i ↦ List.replicate (a i) (v i)),
        fockListVec (idx.flatMap fun i ↦ List.replicate (b i) (v i))⟫_ℂ =
        (idx.map fun i ↦ if a i = b i then ((a i).factorial : ℂ) else 0).prod
  | [], _, _, _ => by
    change ⟪vacuum, vacuum⟫_ℂ = 1
    exact inner_vacuum_self
  | i :: idx, hnodup, a, b => by
    obtain ⟨hi_not_mem, hnodup_tail⟩ := List.nodup_cons.mp hnodup
    have horth : ∀ (c : ι → ℕ) (h : H),
        h ∈ (idx.flatMap fun j ↦ List.replicate (c j) (v j)) → ⟪v i, h⟫_ℂ = 0 := by
      intro c h hh
      rw [List.mem_flatMap] at hh
      obtain ⟨j, hj_mem, hh_rep⟩ := hh
      rw [(List.mem_replicate.mp hh_rep).2]
      classical
      have hij : i ≠ j := fun heq ↦ hi_not_mem (heq ▸ hj_mem)
      simp [orthonormal_iff_ite.mp hv, hij]
    rw [List.flatMap_cons, List.flatMap_cons, ← repAppend_eq_replicate_append,
      ← repAppend_eq_replicate_append,
      inner_fockListVec_repAppend (hv.norm_eq_one i) (a i) (b i) (horth a) (horth b),
      inner_fockListVec_flatMap_replicate hv idx hnodup_tail a b, List.map_cons, List.prod_cons]

private lemma inner_fockListSector_symPow (l : List H) (z : H) :
    ⟪fockListSector l, symPow l.length z⟫_ℂ =
      ((Real.sqrt (l.length.factorial : ℝ) : ℝ) : ℂ) * (l.map fun f ↦ ⟪f, z⟫_ℂ).prod := by
  induction l with
  | nil => simp
  | cons f l₀ ih =>
    change ⟪createSector l₀.length f (fockListSector l₀), symPow (l₀.length + 1) z⟫_ℂ = _
    rw [inner_createSector_left, annihilSector_symPow, inner_smul_right, ih, List.length_cons,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity : 0 ≤ ((l₀.length : ℝ) + 1)), Complex.ofReal_mul,
      List.map_cons, List.prod_cons]
    ring

end FockListHelpers

/-- Ordered list of single-mode Kelvin basis vectors with multiplicities `n : Fin M → ℕ`. -/
def kelvinModeList (M : ℕ) (n : Fin M → ℕ) : List (EuclideanSpace ℂ (Fin M)) :=
  (List.finRange M).flatMap fun i ↦ List.replicate (n i) (kelvinBasisVec M i)

/-- Unfolding formula for `kelvinModeList`. -/
lemma kelvinModeList_def (M : ℕ) (n : Fin M → ℕ) :
    kelvinModeList M n =
      (List.finRange M).flatMap fun i ↦ List.replicate (n i) (kelvinBasisVec M i) := rfl

@[simp, grind =] theorem kelvinModeList_zero (M : ℕ) : kelvinModeList M 0 = [] := by
  simp [kelvinModeList_def]

/-- Normalized multi-mode Kelvin occupation ket
`|n₁, …, n_M⟩ = (∏_i (n_i!)^{-1/2}) (∏_i (â_i⁺)^{n_i}) |0⟩ ∈ KelvinModeSpace M`
(`Talalov_oct24.tex`, lines 545–549, 804, 829). -/
def kelvinOccupationKet (M : ℕ) (n : Fin M → ℕ) : KelvinModeSpace M :=
  (((∏ i : Fin M, (Real.sqrt ((n i).factorial : ℝ))⁻¹ : ℝ) : ℂ)) •
    sectorIncl (kelvinModeList M n).length (fockListSector (kelvinModeList M n))

/-- Unfolding formula for `kelvinOccupationKet`. -/
lemma kelvinOccupationKet_def (M : ℕ) (n : Fin M → ℕ) :
    kelvinOccupationKet M n =
      (((∏ i : Fin M, (Real.sqrt ((n i).factorial : ℝ))⁻¹ : ℝ) : ℂ)) •
        sectorIncl (kelvinModeList M n).length (fockListSector (kelvinModeList M n)) := rfl

/-- At zero occupation `n = 0`, `kelvinOccupationKet M 0` equals `kelvinVacuum M`. -/
@[simp, grind =] theorem kelvinOccupationKet_zero (M : ℕ) :
    kelvinOccupationKet M 0 = kelvinVacuum M := by
  have hnil : sectorIncl (kelvinModeList M 0).length (fockListSector (kelvinModeList M 0)) =
      sectorIncl 0 (symPow 0 (0 : EuclideanSpace ℂ (Fin M))) := by
    rw [kelvinModeList_zero]; rfl
  rw [kelvinOccupationKet_def, hnil, kelvinVacuum_def, vacuum_def]
  simp

/-- Orthonormality of the multi-mode Kelvin occupation kets `|n₁, …, n_M⟩` in
`KelvinModeSpace M` (`Talalov_oct24.tex`, lines 545–549). -/
theorem orthonormal_kelvinOccupationKet (M : ℕ) :
    Orthonormal ℂ (kelvinOccupationKet M) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [kelvinOccupationKet_def, kelvinOccupationKet_def, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← fockListVec_def, ← fockListVec_def, kelvinModeList_def,
    kelvinModeList_def, inner_fockListVec_flatMap_replicate (orthonormal_kelvinBasisVec M)
      (List.finRange M) (List.nodup_finRange M) a b, ← Fin.prod_univ_def]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hpos : (0 : ℝ) < (a i).factorial := Nat.cast_pos.mpr (a i).factorial_pos
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (a i).factorial_ne_zero)]
  · simp only [hab, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : Fin M, a i ≠ b i := Function.ne_iff.mp hab
    have hp0 : (∏ j : Fin M, if a j = b j then ((a j).factorial : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hp0, mul_zero, mul_zero]

@[simp, grind =] theorem norm_kelvinOccupationKet (M : ℕ) (n : Fin M → ℕ) :
    ‖kelvinOccupationKet M n‖ = 1 :=
  (orthonormal_kelvinOccupationKet M).norm_eq_one n

/-- Kronecker-delta inner product of `kelvinOccupationKet M`. -/
@[grind =] theorem inner_kelvinOccupationKet (M : ℕ) (a b : Fin M → ℕ) :
    ⟪kelvinOccupationKet M a, kelvinOccupationKet M b⟫_ℂ = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_kelvinOccupationKet M) a b

/-- Exact overlap of `kelvinOccupationKet M n` with a bosonic coherent state `coherentState z` in
`KelvinModeSpace M`. -/
theorem inner_kelvinOccupationKet_coherentState (M : ℕ) (n : Fin M → ℕ)
    (z : EuclideanSpace ℂ (Fin M)) :
    ⟪kelvinOccupationKet M n, coherentState z⟫_ℂ =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) *
        ∏ i : Fin M, (((Real.sqrt ((n i).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          ⟪kelvinBasisVec M i, z⟫_ℂ ^ (n i) := by
  have hprod_list : ∀ idx : List (Fin M),
      (((idx.flatMap fun i ↦ List.replicate (n i) (kelvinBasisVec M i)).map
          fun f ↦ ⟪f, z⟫_ℂ).prod) =
        (idx.map fun i ↦ ⟪kelvinBasisVec M i, z⟫_ℂ ^ (n i)).prod := by
    intro idx
    induction idx with
    | nil => rfl
    | cons i idx ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons, ih]
  let N := (kelvinModeList M n).length
  have hposN : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
  have hcancel : (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hposN).ne', Complex.ofReal_one]
  rw [kelvinOccupationKet_def, coherentState_def, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_sectorIncl_left, expVec_apply, inner_smul_right,
    inner_fockListSector_symPow, ← mul_assoc (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ),
    hcancel, one_mul, kelvinModeList_def, hprod_list (List.finRange M), ← Fin.prod_univ_def,
    Complex.ofReal_prod, mul_left_comm, Finset.prod_mul_distrib]

end KelvinOccupationBasis

/-! ## Part 3: Cutoff Multi-Index `VortexModeCutoff K M` and Composite Orthonormal Basis -/

/-- Finite energy-cutoff multi-index `⟨w⟩ = (m, ℓ, k, s, n₁, …, n_M)` (`lines 802–806, 831`). -/
def VortexModeCutoff (K M : ℕ) : Type :=
  {w : ℕ × ℕ × ℕ × ℕ × (Fin M → ℕ) //
    w.1 ≤ K ∧ w.2.1 ≤ K ∧ 1 ≤ w.2.2.1 ∧ w.2.2.1 ≤ K ∧ w.2.2.2.1 ≤ K ∧ ∀ j, w.2.2.2.2 j ≤ K}

/-- Decidable equality on `VortexModeCutoff K M`. -/
instance instDecidableEqVortexModeCutoff (K M : ℕ) : DecidableEq (VortexModeCutoff K M) :=
  fun u v ↦ decidable_of_iff
    (u.1.1 = v.1.1 ∧ u.1.2.1 = v.1.2.1 ∧ u.1.2.2.1 = v.1.2.2.1 ∧
      u.1.2.2.2.1 = v.1.2.2.2.1 ∧ ∀ j : Fin M, u.1.2.2.2.2 j = v.1.2.2.2.2 j)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ Subtype.ext <| Prod.ext h1 <| Prod.ext h2 <|
      Prod.ext h3 <| Prod.ext h4 <| funext h5,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩⟩

/-- Finite-type instance on `VortexModeCutoff K M`. -/
instance instFintypeVortexModeCutoff (K M : ℕ) : Fintype (VortexModeCutoff K M) :=
  Fintype.subtype (Finset.Iic K ×ˢ (Finset.Iic K ×ˢ (Finset.Icc 1 K ×ˢ
    (Finset.Iic K ×ˢ Fintype.piFinset (fun _ : Fin M ↦ Finset.Iic K))))) fun _ ↦ by
    simp only [Finset.mem_product, Finset.mem_Iic, Finset.mem_Icc, Fintype.mem_piFinset]; tauto

/-- Non-emptiness of `VortexModeCutoff K M` for `1 ≤ K`. -/
theorem nonempty_vortexModeCutoff {K : ℕ} (hK : 1 ≤ K) (M : ℕ) :
    Nonempty (VortexModeCutoff K M) :=
  ⟨⟨(0, 0, 1, 0, fun _ ↦ 0),
    ⟨Nat.zero_le K, Nat.zero_le K, le_rfl, hK, Nat.zero_le K, fun _ ↦ Nat.zero_le K⟩⟩⟩

/-- Every cutoff `1 ≤ K` admits at least two distinct single-vortex mode indices. -/
theorem two_le_card_vortexModeCutoff {K : ℕ} (hK : 1 ≤ K) (M : ℕ) :
    2 ≤ Fintype.card (VortexModeCutoff K M) := by
  let w₀ : VortexModeCutoff K M := ⟨(0, 0, 1, 0, fun _ ↦ 0),
    ⟨Nat.zero_le K, Nat.zero_le K, le_rfl, hK, Nat.zero_le K, fun _ ↦ Nat.zero_le K⟩⟩
  let w₁ : VortexModeCutoff K M := ⟨(1, 0, 1, 0, fun _ ↦ 0),
    ⟨hK, Nat.zero_le K, le_rfl, hK, Nat.zero_le K, fun _ ↦ Nat.zero_le K⟩⟩
  have hne : w₀ ≠ w₁ := fun h ↦ by
    have h1 := congrArg (fun x : VortexModeCutoff K M ↦ x.1.1) h
    exact Nat.zero_ne_one h1
  exact Fintype.one_lt_card_iff.mpr ⟨w₀, w₁, hne⟩

/-- Composite confined single-vortex basis ket
`|⟨w⟩⟩ = |m, ℓ, k⟩ ⊗̂ |s⟩ ⊗̂ |n₁, …, n_M⟩ ∈ SingleVortexSpace (PositionSpace R₀ R₁) M`
(`Talalov_oct24.tex`, lines 802–807, 828–832). -/
def confinedVortexBasisKet (R₀ R₁ : ℝ) (K M : ℕ) (w : VortexModeCutoff K M) :
    SingleVortexSpace (PositionSpace R₀ R₁) M :=
  vortexPureState (cylindricalPositionKet R₀ R₁ w.1.1 w.1.2.1 w.1.2.2.1)
    (oscillatorKet w.1.2.2.2.1) (kelvinOccupationKet M w.1.2.2.2.2)

/-- Unfolding formula for `confinedVortexBasisKet`. -/
lemma confinedVortexBasisKet_def (R₀ R₁ : ℝ) (K M : ℕ) (w : VortexModeCutoff K M) :
    confinedVortexBasisKet R₀ R₁ K M w =
      vortexPureState (cylindricalPositionKet R₀ R₁ w.1.1 w.1.2.1 w.1.2.2.1)
        (oscillatorKet w.1.2.2.2.1) (kelvinOccupationKet M w.1.2.2.2.2) := rfl

/-- Orthonormality of the composite single-vortex cutoff basis `confinedVortexBasisKet R₀ R₁ K M`
for `0 < R₀` and `0 < R₁` (`Talalov_oct24.tex`, lines 802–807, 828–832). -/
theorem orthonormal_confinedVortexBasisKet {R₀ R₁ : ℝ} (K M : ℕ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    Orthonormal ℂ (confinedVortexBasisKet R₀ R₁ K M) := by
  rw [orthonormal_iff_ite]
  intro w₁ w₂
  rw [confinedVortexBasisKet_def, confinedVortexBasisKet_def, inner_vortexPureState,
    inner_cylindricalPositionKet hR₀ hR₁ w₁.2.2.2.1 w₂.2.2.2.1, inner_oscillatorKet,
    inner_kelvinOccupationKet]
  by_cases hw : w₁ = w₂
  · subst hw; simp
  · simp only [hw, ↓reduceIte]
    by_cases hp : (w₁.1.1, w₁.1.2.1, w₁.1.2.2.1) = (w₂.1.1, w₂.1.2.1, w₂.1.2.2.1)
    · by_cases hs : w₁.1.2.2.2.1 = w₂.1.2.2.2.1
      · have hn : w₁.1.2.2.2.2 ≠ w₂.1.2.2.2.2 := fun hn ↦ hw <| Subtype.ext <| by
          rcases w₁ with ⟨⟨m₁, ℓ₁, k₁, s₁, n₁⟩, hw₁⟩
          rcases w₂ with ⟨⟨m₂, ℓ₂, k₂, s₂, n₂⟩, hw₂⟩
          dsimp only at hp hs hn
          obtain ⟨rfl, hp'⟩ := Prod.mk.inj hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
          subst hs hn; rfl
        simp [hp, hs, hn]
      · simp [hp, hs]
    · simp [hp]

end Papers.arxiv_2309_01085
end
